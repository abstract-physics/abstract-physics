// Layout of a finished PDF, page by page, from the printed page itself (macOS, PDFKit).
//   swiftc -O page_layout.swift -o page_layout && ./page_layout file.pdf ...
// A line is written for every page with ink outside the margins of one inch (three points are allowed for
// hanging punctuation), a page less than half full that is not the first or the last or the end of the contents,
// a gap of more than 60 points inside a page, or a heading as the last line of a page.
import PDFKit
import AppKit
var found = 0
for path in CommandLine.arguments.dropFirst() {
let doc = PDFDocument(url: URL(fileURLWithPath: path))!
let W = 612*2, H = 792*2
for p in 0..<doc.pageCount {
  let rep = NSBitmapImageRep(bitmapDataPlanes: nil, pixelsWide: W, pixelsHigh: H, bitsPerSample: 8, samplesPerPixel: 1, hasAlpha: false, isPlanar: false, colorSpaceName: .deviceWhite, bytesPerRow: W, bitsPerPixel: 8)!
  let c = NSGraphicsContext(bitmapImageRep: rep)!.cgContext
  c.setFillColor(CGColor(gray: 1, alpha: 1)); c.fill(CGRect(x: 0, y: 0, width: W, height: H)); c.scaleBy(x: 2, y: 2)
  doc.page(at: p)!.draw(with: .mediaBox, to: c)
  let d = rep.bitmapData!
  var minX = W, maxX = 0, lastY = 0; var gap = 0, run = 0, gapAt = 0; var seen = false
  for y in 0..<H {
    var ink = false
    for x in 0..<W where d[y*W+x] < 160 { if y < 1450 { minX = min(minX,x); maxX = max(maxX,x) }; ink = true }
    if y < 1450 { if ink { seen = true; if run > gap { gap = run; gapAt = y }; run = 0; lastY = y } else if seen { run += 1 } }
  }
  var notes = ""
  if minX < 137 { notes += " LEFT \(Double(minX)/2)" }
  if maxX > 1087 { notes += " RIGHT \(Double(maxX)/2)" }
  if lastY < 800 && p > 0 && p < doc.pageCount-1 { notes += " SHORT ends \(lastY/2)" }
  if gap > 120 { notes += " GAP \(gap/2) before y=\(gapAt/2)" }
  let lines = (doc.page(at: p)!.string ?? "").split(separator: "\n").map{ $0.trimmingCharacters(in: .whitespaces) }.filter{ !$0.isEmpty }
  if lines.count > 2 { let l = lines[lines.count-2]; if l.range(of: "^([0-9]+[ab]?|[MLR])\\.[0-9.]* ?[A-Z][^.]*$", options: .regularExpression) != nil { notes += " HEADING-LAST: \(l.prefix(60))" } }
  if !notes.isEmpty { print("  page \(p+1):\(notes)"); found += 1 }
}
}
print("page_layout: \(found) problems")
exit(found == 0 ? 0 : 1)
