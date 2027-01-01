#!/usr/bin/env python3
"""Every reference of the five papers is written in one of the fixed forms, and the lists agree with the text and with one another.

forms (after "- Label (year) — "):
  journal    Authors, Title, *Journal* (series) volume (year) pages.                 with an arXiv number after the pages where there is one
  academy    Authors, Title, *Proceedings* (place, year) pages.                      volumes that carry only the year
  book       Authors, *Title*, edition, series, Publisher, Place, year.
  part       Authors, Title, in *Book*, ..., year, pp. a–b.   or   chapter n of *Book*, ...
  preprint   Authors, Title, arXiv:number (year).
  report     Institution, Title, ..., https://...
tests: the authors are joined by commas and a last "and"; initials before the family name; the label names the first author (and the
second, or "et al.") and the year of the entry; page ranges with an en dash, rising; journal names from one list; one work is written
in the same way in every paper; no entry twice; alphabetical order; every entry is cited and every citation is listed (in the typeset
source, in the order of citation).

usage: check_references.py            prints "check_references: N entries, M problems"
"""
import collections
import pathlib
import re
import sys
import unicodedata

ROOT = pathlib.Path(__file__).resolve().parent.parent
PAPERS = ["foundations", "classical-physics", "quantum-physics", "unified-theory", "arithmetic-tensor-geometry"]
PAGES = r"(?:[A-Z]?\d+(?:–[A-Z]?\d+)?(?:, \d+–\d+)*)"
ARXIV = r"arXiv:(?:\d{4}\.\d{4,5}|[a-z-]+/\d{7})(?:v\d+)?"
GROUPS = ("OpenAI", "The mathlib Community", "National Institute of Standards and Technology")
NAME = r"(?:[A-ZÀ-ÞŁŚ][a-zà-ÿ]{0,2}\.(?:[ -]?[A-ZÀ-Þ][a-z]?\.)*) (?:(?:von|van|de|der|den|du|la|le|di|'t) )*[A-ZÀ-Þ][\w'’.-]+(?: (?:den )?[A-ZÀ-Þ][\w'’-]+)?(?:, Jr\.)?"
AU = r"(?P<au>%s(?:(?:, | and )%s)*(?: et al\.)?|%s)" % (NAME, NAME, "|".join(GROUPS))
FORMS = {
    "journal": re.compile(r"^" + AU + r", (?P<ti>(?:[^*]|\*\w\*)+), \*(?P<jo>[^*]+)\*(?: \(\d+\))? [A-Z]?\d+(?:/\d+)?(?: \(\d+\))? \((?P<yr>\d{4})\) (?P<pp>" + PAGES + r")(?:, " + ARXIV + r")?(?:; cited through [^*]+)?\.$"),
    "academy": re.compile(r"^" + AU + r", (?P<ti>(?:[^*]|\*\w\*)+), \*(?P<jo>[^*]+)\* \((?:[A-Z]\w+, )?(?P<yr>\d{4})\) (?P<pp>" + PAGES + r")\.$"),
    "preprint": re.compile(r"^" + AU + r", (?P<ti>(?:[^*]|\*\w\*)+), " + ARXIV + r" \((?P<yr>\d{4})\)\.$"),
    "part": re.compile(r"^" + AU + r", (?P<ti>(?:[^*]|\*\w\*)+), (?:in|chapter \d+ of) \*(?P<jo>[^*]+)\*, .+, [A-Z]\w+(?: \w+)?, (?P<yr>\d{4})(?:, pp\. (?P<pp>\d+–\d+))?\.$"),
    "book": re.compile(r"^" + AU + r", \*(?P<ti>[^*]+)\*, .+, (?P<yr>\d{4})(?: \(.+\))?\.$"),
    "volumes": re.compile(r"^" + AU + r", \*(?P<ti>[^*]+)\*, vols?\. .+, (?P<yr>\d{4}) and \d{4}\.$"),
    "report": re.compile(r"^(?P<au>OpenAI|National Institute of Standards and Technology), (?P<ti>.+), https://\S+?(?: \(.+\))?\.$"),
}


def plain(s):
    s = s.replace("Neumark", "Naimark")     # the two spellings of one name, in the label and in the original paper
    return re.sub(r"[^a-z ]", "", unicodedata.normalize("NFKD", s.replace("ß", "ss").replace("ł", "l").replace("ø", "o")).encode("ascii", "ignore").decode().lower())


def split_authors(a):
    return re.split(r", | and ", a)


def entry(label, text, out):
    for form, pat in FORMS.items():
        m = pat.match(text)
        if m:
            break
    else:
        out.append("in none of the fixed forms: %s — %s" % (label, text[:110]))
        return None, None
    au = m.group("au")
    lab, year = re.match(r"(.+) \((\d{4})[a-z]?(?:, \d{4})?\)$", label).groups()
    if au not in GROUPS:
        short = au.endswith(" et al.")
        names = split_authors(au.replace(" et al.", "").replace(", Jr.", ""))
        if len(names) > 1 and not short and not re.search(r"[^,] and [^,]+$", au):
            out.append("authors not joined by a last 'and': " + label)
        for n in names:
            if not re.fullmatch(NAME, n):
                out.append("name not in the form 'A. B. Family': %s in %s" % (n, label))
        fam = [plain(re.sub(r"^(?:\S+\.[ ]?)+ ?", "", n)) for n in names]
        want = [plain(x) for x in re.split(r", | and ", lab.replace(" et al.", ""))]
        if any(w.split()[-1] not in f for w, f in zip(want, fam)) or (" et al." not in lab and len(want) != len(names)) or (" et al." in lab and len(names) < 3 and not short):
            out.append("label and authors differ: %s / %s" % (label, au))
    if m.groupdict().get("yr") and m.group("yr") not in re.findall(r"\d{4}", label):
        out.append("label and year differ: %s / %s" % (label, m.group("yr")))
    if re.search(r"\*Annalen der Physik\* (?!\(\d\) )", text):
        out.append("Annalen der Physik without the number of the series: " + label)
    if "*Sitzungsberichte der" in text and "Preußischen" in text and "(Berlin, " not in text:
        out.append("proceedings without the place: " + label)
    for a, b in re.findall(r"(\d+)–(?:[A-Z])?(\d+)", (m.groupdict().get("pp") or "")):
        if int(b) <= int(a):
            out.append("pages do not rise: %s, %s–%s" % (label, a, b))
    if re.search(r"\d-\d", m.groupdict().get("pp") or "") or "  " in text or "..": 
        if "  " in text or re.search(r"(?<!\.)\.\.(?!\.)", text) or " ," in text:
            out.append("stray space or full stop: " + label)
    return form, m.groupdict().get("jo") if form in ("journal", "academy") else None


def main():
    out, works, journals, forms, n = [], collections.defaultdict(dict), collections.Counter(), collections.Counter(), 0
    for p in PAPERS:
        rows = []
        for l in (ROOT / "papers" / p / "references.md").read_text().splitlines():
            if not l.startswith("- "):
                continue
            m = re.match(r"- (.+? \(\d{4}[a-z]?(?:, \d{4})?\)) — (.+)$", l)
            if not m:
                out.append("%s: not 'Label (year) — entry': %s" % (p, l[:80]))
                continue
            n += 1
            here = []
            form, jo = entry(m.group(1), m.group(2), here)
            out += ["%s: %s" % (p, h) for h in here]
            forms[form] += 1
            if jo:
                journals[jo] += 1
            title = re.sub(r"\W", "", (FORMS[form].match(m.group(2)).group("ti") if form else m.group(2)).lower())
            works[title][p] = re.sub(r" \(preprint; [^()]*\)\.$", ".", m.group(2))     # a remark on the use of a preprint belongs to the paper
            rows.append(m.group(1))
        if len(rows) != len(set(rows)):
            out.append(p + ": an entry stands twice")
        order = [re.sub(r"^(?:von|de|van|the) ", "", plain(re.sub(r" \(.*| and .*|, .*| et al\.", "", r))) for r in rows]
        for a, b, x in zip(order, order[1:], rows[1:]):
            if b < a:
                out.append("%s: not in alphabetical order at %s" % (p, x))
        tex = (ROOT / "papers" / p / "tex" / "main.tex").read_text()
        cited = list(dict.fromkeys(k for g in re.findall(r"\\cite\{([\w,]+)\}", tex) for k in g.split(",")))
        items = re.findall(r"\\bibitem\{(\w+)\}", tex)
        if cited != items:
            out.append("%s: the numbered list and the order of citation differ (%s)" % (p, sorted(set(cited) ^ set(items))[:4]))
        own = [i for i in items if not i.startswith("companion")]
        if len(own) != len(rows):
            out.append("%s: %d entries in the list, %d typeset" % (p, len(rows), len(own)))
    for t, w in works.items():
        if len(set(w.values())) > 1:
            out.append("one work written in two ways (%s): %s" % (", ".join(w), list(w.values())[0][:70]))
    short = {}
    for j in journals:                       # one journal under two names
        k = re.sub(r"\W|the|die|der|of|and", "", j.lower())
        if k in short:
            out.append("one journal under two names: %s / %s" % (j, short[k]))
        short[k] = j
        if re.search(r"\w\.(?:\s|$)", j):
            out.append("abbreviated name of a journal: " + j)
    for o in out:
        print("  " + o)
    print("forms: " + ", ".join("%s %d" % (k, v) for k, v in forms.most_common()))
    print("check_references: %d entries, %d problems" % (n, len(out)))
    return 1 if out else 0


if __name__ == "__main__":
    sys.exit(main())
