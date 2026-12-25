"""Mechanically compare the exact typed constructor clause/tag table across
existing Lean M12 Data, benchmark CakeML source, and HOL4 shallow model.
This is source-table identity evidence; not a machine semantics refinement."""
from pathlib import Path
import re,json,hashlib
root=Path(__file__).parent
def norm(s):return re.sub(r'\s+','',s)
# tag, Lean constructor, CML constructor, result sort, exact input sorts/var names.
table=[
 ('termVar','var','Var','term',[('nat','n')]),('termZero','zero','Zero','term',[]),('termSucc','succ','Succ','term',[('term','a')]),('termAdd','add','Add','term',[('term','a'),('term','b')]),('termMul','mul','Mul','term',[('term','a'),('term','b')]),
 ('formBot','bot','Bot','form',[]),('formEq','eq','Eq','form',[('term','a'),('term','b')]),('formMem','mem','Mem','form',[('term','a'),('nat','i')]),('formImp','imp','Imp','form',[('form','a'),('form','b')]),('formAllN','allN','AllN','form',[('form','p')]),('formAllS','allS','AllS','form',[('form','p')]),
 ('lawRefl','refl','Refl','law',[('term','a')]),('lawInjective','injective','Injective','law',[('term','a'),('term','b')]),('lawNonzero','nonzero','Nonzero','law',[('term','a')]),('lawAddZero','addZero','AddZero','law',[('term','a')]),('lawAddSucc','addSucc','AddSucc','law',[('term','a'),('term','b')]),('lawMulZero','mulZero','MulZero','law',[('term','a')]),('lawMulSucc','mulSucc','MulSucc','law',[('term','a'),('term','b')]),
 ('proofHole','hole','Hole','proof',[]),('proofHyp','hyp','Hyp','proof',[]),('proofLaw','law','Law','proof',[('law','l')]),('proofIntro','intro','Intro','proof',[('proof','d')]),('proofApp','app','App','proof',[('form','a'),('proof','f'),('proof','x')]),('proofDne','dne','Dne','proof',[('proof','d')]),('proofGenN','genN','GenN','proof',[('proof','d')]),('proofGenS','genS','GenS','proof',[('proof','d')]),('proofSpecN','specN','SpecN','proof',[('form','p'),('term','t'),('proof','d')]),('proofSpecS','specS','SpecS','proof',[('form','p'),('nat','i'),('proof','d')]),('proofSubst','subst','Subst','proof',[('form','p'),('term','a'),('term','b'),('proof','e'),('proof','d')]),('proofInd','ind','Ind','proof',[('form','p')]),('proofComp','comp','Comp','proof',[('form','p')])]
files={'lean':root/'lean-lite/Main.lean','cake':root/'checker.cml','hol':root/'hol-pa/peanisWireScript.sml'}
src={k:Path(p).read_text() for k,p in files.items()}
ls=src['lean']; ids=re.findall(r'\.(\w+)',ls.split('def tags : Array Tag := #[')[1].split(']')[0]);assert ids==[x[0] for x in table]
for i,(tag,lean,cake,rs,args) in enumerate(table):
    vs=[v for _,v in args]; largs=','.join('.'+k+' '+v for k,v in args)
    lbody='.'+lean+(' '+' '.join(vs) if vs else '')
    if not vs:l=norm(f'| .{tag},[{largs}] => some (.{rs} {lbody})')
    else:l=norm(f'| .{tag},[{largs}] => some (.{rs} ({lbody}))')
    assert l in norm(ls),(i,'lean',l)
    cargs=','.join('V'+k.title()+' '+v for k,v in args)
    cbody=cake if not vs else cake+(' '+vs[0] if len(vs)==1 else '('+','.join(vs)+')')
    cval='V'+rs.title()+((' '+cbody) if not vs else ('('+cbody+')'))
    c=norm(f'({i},[{cargs}])=>Some({cval})')
    assert c in norm(src['cake']),(i,'cake',c)
    hargs=';'.join('V'+k.title()+' '+v for k,v in args)
    hbody='P'+cake+(' '+' '.join(vs) if vs else '')
    hval='V'+rs.title()+(' ('+hbody+')' if vs else ' '+hbody)
    h=norm(f'({i},[{hargs}]) => SOME ({hval})')
    assert h in norm(src['hol']),(i,'hol',h)
# no hidden extra constructor clauses
assert len(re.findall(r'(?m)^\s*\|\s*\.\w+,\[',ls.split('def construct')[1].split('def makeConst')[0]))==31
assert len(re.findall(r'\(\d+,\[',src['cake'].split('fun construct')[1].split('fun mkconst')[0]))==31
assert len(re.findall(r'\(\d+,\[',src['hol'].split('Definition construct_def')[1].split('End')[0]))==31
report={'all_31_constructor_clauses_match':True,'hashes':{k:hashlib.sha256(p.read_bytes()).hexdigest() for k,p in files.items()},'tags':[{'id':i,'tag':t[0],'constructor':t[1],'out':t[3],'args':t[4]} for i,t in enumerate(table)]}
(root/'constructor-tie.json').write_text(json.dumps(report,indent=2)+'\n')
print('31 exact constructor clause/tag mappings matched across three source languages.')
