import re,pathlib,sys
R=pathlib.Path(__file__).resolve().parent.parent/'papers'
ID=re.compile(r"\b((?:I|II|III|IV|ATG)\.\d\d[ab]?\.[A-Z]\d\d)\b")
defined={}
for p in R.glob('*/statements/*.md'):
    for l in p.read_text().splitlines():
        m=re.match(r"\| ((?:I|II|III|IV|ATG)\.\d\d[ab]?\.[A-Z]\d\d) \| ([^|]*)\| ([^|]*)\|",l)
        if m: defined[m.group(1)]=m.group(3).strip()
bad=0
for p in sorted(list(R.glob('*/*.md'))+list(R.glob('*/statements/*.md'))):
    if p.name in('claims.md','formal_map.md'): continue
    for i in sorted(set(ID.findall(p.read_text()))):
        if i not in defined: print(p.parent.name+'/'+p.name,i,'UNDEFINED'); bad+=1
print('undefined references:',bad)
if len(sys.argv)>1:
    for i in sys.argv[1:]: print(i,'=',defined.get(i))
sys.exit(1 if bad else 0)
