// Prints, as tab-separated lines, what a reader meets when following the links of a PDF:
//   LINK <page> <text under the link> <page of the destination> <text at the destination>
//   MARK <label of the bookmark> <page> <text at the destination>
//   TOC  <whole line of the contents> <page of the destination> <text at the destination>
import PDFKit
import Foundation
let doc = PDFDocument(url: URL(fileURLWithPath: CommandLine.arguments[1]))!
func clean(_ s: String?) -> String { (s ?? "").replacingOccurrences(of: "\n", with: " ").replacingOccurrences(of: "\t", with: " ") }
func at(_ d: PDFDestination) -> (Int, String) {
    guard let q = d.page else { return (0, "") }
    let y = d.point.y
    let s = q.selection(for: NSRect(x: 50, y: y - 34, width: 520, height: 36))?.string ?? ""
    return (doc.index(for: q) + 1, clean(s))
}
for i in 0..<doc.pageCount {
    let p = doc.page(at: i)!
    for an in p.annotations {
        guard let d = an.destination ?? (an.action as? PDFActionGoTo)?.destination else { continue }
        let b = an.bounds, (n, there) = at(d)
        let line = clean(p.selection(for: NSRect(x: 50, y: b.midY - 2, width: 520, height: 4))?.string)
        if i < 6 && b.minX > 500 && line.range(of: #"\d+\s*$"#, options: .regularExpression) != nil { print("TOC\t\(line)\t\(n)\t\(there)"); continue }
        let before = clean(p.selection(for: NSRect(x: b.minX - 42, y: b.midY - 2, width: 41, height: 4))?.string)
        print("LINK\t\(i + 1)\t\(clean(p.selection(for: b.insetBy(dx: 0.5, dy: 1))?.string))\t\(n)\t\(there)\t\(before)")
    }
}
func walk(_ o: PDFOutline) { for k in 0..<o.numberOfChildren { let c = o.child(at: k)!; if let d = c.destination ?? (c.action as? PDFActionGoTo)?.destination { let (n, there) = at(d); print("MARK\t\(clean(c.label))\t\(n)\t\(there)") }; walk(c) } }
if let r = doc.outlineRoot { walk(r) }
