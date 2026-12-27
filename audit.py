"""Ordered Lean audit for this source layout. Python 3.11 or later."""
from pathlib import Path
import sys, re, tomllib

def require(test,msg):
    if not test:
        raise ValueError(msg)

def check(root):
    project = root/'formal'
    script = root/'P71Audit.lean'
    if not script.exists():
        script = project/script.name
    modules = tomllib.loads((project/'lakefile.toml').read_text())['lean_lib'][0]['roots']
    require(set(project.glob('*.lean'))-{script} == {project/(m+'.lean') for m in modules},'modules')
    names = []
    for m in modules:
        names += ['P71.'+x for x in re.findall(
            r'^(?:@\[simp\] )?(?:noncomputable )?(?:def|abbrev|theorem|lemma) (\w+)',
            (project/(m+'.lean')).read_text(),re.M)]
    checks = re.findall(r'^#(?:print|check) (P71\.\w+)\s*$',script.read_text(),re.M)
    prints = re.findall(r'^#print axioms (P71\.\w+)\s*$',script.read_text(),re.M)
    require(checks == prints == names and len(set(names))==len(names),'audit inventory')
    return names

def audit(s,names):
    pos = 0
    result = {}
    for name in names:
        end = re.search(r"^'([^']+)' (does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])[ \t]*\n",s[pos:],re.M)
        require(end and end[1]==name,'missing or out of order '+name)
        typ = s[pos:pos+end.start()]
        require(re.match(r'^(?:@\[reducible\] )?(?:(?:def|theorem) )?'+re.escape(name)+r'(?:\.\{[^}]*\})? ',typ)
                and re.search(r' :\s+\S',typ) and not re.search(r"^'|^(?:def |theorem )?P71\.\w+ ",typ.split('\n',1)[1],re.M),'type '+name)
        ax = [] if end[3] is None else [x.strip() for x in end[3].split(',')]
        require(len(ax)==len(set(ax)) and set(ax)<={'propext','Classical.choice','Quot.sound'},'untrusted '+name)
        result[name]=ax
        pos += end.end()
    require(not s[pos:].strip(),'trailing output')
    return result

if __name__ == '__main__':
    n = check(Path(sys.argv[2]) if len(sys.argv)>2 else Path(__file__).resolve().parent)
    s = Path(sys.argv[1]).read_text()
    good = audit(s,n)
    a = "'P71.solution' depends on axioms: [propext, Classical.choice, Quot.sound]"
    b = "'P71.Edge' does not depend on any axioms"
    multi = s.replace(a,a.replace(', Quot',',\n Quot'))
    require(multi!=s and audit(multi,n)==good,'multiline')
    for label, bad in [
        ('reordered',s.replace(a,'@TEMP@').replace(b,a).replace('@TEMP@',b)),
        ('missing',s.replace(a,'')),('duplicate',s.replace(a,a+'\n'+a)),
        ('truncated',s.replace(a,a[:-1])),('unexpected',multi.replace(' Quot.sound]', ' sorryAx]')),
        ('wrong target',s.replace(a,a.replace('solution','solutions'))),
        ('wrong header',s.replace('P71.solution {','P71.solutions {')),
        ('trailing',s+'unparsed\n')]:
        try: audit(bad,n)
        except ValueError: print('rejected',label)
        else: raise ValueError('accepted '+label)
    print('OK',len(good),'ordered declarations, multiline,',sorted(set().union(*good.values())))
