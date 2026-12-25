"""Square comparison of signed magnitudes: independent PA support tasks."""
from pathlib import Path
import json,sys
sys.path.insert(0,'peanlib-public/survey/signed-rational')
from signed_tasks import V,add,mul,eq,le,imp,neg,conj,alln,ex,alls,gen,gens,obtain,intro,mp,have,trans,symm,rw,congr,use,witness,both,dne,absurd,lower
a,b,k,t=map(V,['a','b','k','t']);s=lambda x:['s',x];lt=lambda x,y:['lt',x,y];sq=lambda x:mul(x,x);iff=lambda A,B:['iff',A,B]
L=lt(a,b);LT=lt(sq(a),sq(b));U=le(a,b);LE=le(sq(a),sq(b));E=eq(a,b);EQ=eq(sq(a),sq(b))
def under_neq(a,b):return neg(eq(a,b))
def apply(A,raw,proof='hyp'):return mp(A,raw,proof)
# strict a<b gives b=a+1+k; square gap is 1+2a(k+1)+k²+2k.
gap=add(s(a),k)
W=add(add(mul(mul(2,a),s(k)),mul(k,k)),mul(2,k))
strict_name='int_two_square_strict'
strict=(alls([a,b],imp(L,LT)),
        gens([a,b],intro(obtain(k,eq(gap,b),'hyp',rw(b,gap,symm('hyp'),witness(W,'ring'))))))
mon_name='int_two_square_le_backward'
LBA=le(b,a);NBA=neg(eq(b,a));TBA=lt(b,a);TS=lt(sq(b),sq(a));SBA=le(sq(b),sq(a));ES=eq(sq(b),sq(a))
# If a²≤b² but ¬a≤b, then b<a and b²<a². Convert strict to weak;
# antisymmetry contradicts its inequality.
contradiction=mp(ES,mp(TS,use('lt_ne',sq(b),sq(a)),'hyp'),'hyp')
HES=have(ES,mp(LE,mp(SBA,use('le_antisymm',sq(b),sq(a)),'hyp'),'hyp'),contradiction)
HSBA=have(SBA,mp(TS,mp(le(sq(b),s(sq(b))),use('le_trans',sq(b),s(sq(b)),sq(a)),use('le_succ',sq(b))),'hyp'),HES)
HTS=have(TS,mp(TBA,use(strict_name,b,a),'hyp'),HSBA)
HTBA=have(TBA,mp(NBA,mp(LBA,use('lt_of_le_ne',b,a),'hyp'),'hyp'),HTS)
HNBA=have(NBA,intro(mp(U,'hyp',mp(eq(a,b),use('le_of_eq',a,b),symm('hyp')))),HTBA)
HLBA=have(LBA,mp(neg(U),use('le_of_not_le',a,b),'hyp'),HNBA)
back=(alls([a,b],imp(LE,U)),gens([a,b],intro(dne(intro(HLBA)))))
weak=(alls([a,b],iff(U,LE)),
      gens([a,b],both(intro(mp(U,mp(U,use('mul_le_mul',a,b,a,b),'hyp'),'hyp')),
                     intro(mp(LE,use(mon_name,a,b),'hyp')))))
# Converse strict: square strict ⇒ square weak ⇒ weak; equality of a,b
# would force equal squares and contradict square strict.
weak_by_strict=mp(LT,mp(le(sq(a),s(sq(a))),use('le_trans',sq(a),s(sq(a)),sq(b)),use('le_succ',sq(a))),'hyp')
strict_back=have(LE,weak_by_strict,
  have(U,mp(LE,use(mon_name,a,b),'hyp'),
    have(neg(E),intro(mp(EQ,mp(LT,use('lt_ne',sq(a),sq(b)),'hyp'),rw(a,b,'hyp','rfl'))),
       mp(neg(E),mp(U,use('lt_of_le_ne',a,b),'hyp'),'hyp'))))
strictiff=(alls([a,b],iff(L,LT)),gens([a,b],both(intro(mp(L,use(strict_name,a,b),'hyp')),intro(strict_back))))
eqback=have(LE,mp(EQ,use('le_of_eq',sq(a),sq(b)),'hyp'),
  have(U,mp(LE,use(mon_name,a,b),'hyp'),
   have(SBA,mp(ES,use('le_of_eq',sq(b),sq(a)),symm('hyp')),
    have(LBA,mp(SBA,use(mon_name,b,a),'hyp'),
      mp(LBA,mp(U,use('le_antisymm',a,b),'hyp'),'hyp')))))
eqiff=(alls([a,b],iff(E,EQ)),gens([a,b],both(intro(rw(a,b,'hyp','rfl')),intro(eqback))))
gapdiff=(alls([b,k],eq(add(add(b,k),0),add(b,k))),gens([b,k],use('add_zero',add(b,k))))
withinmax=(alls([a,b,t],imp(le(a,t),imp(le(b,t),['within',a,b,t]))),gens([a,b,t],use('within_max',a,b,t)))
items={'int_two_gap_difference':gapdiff,'int_two_abs_within_max':withinmax,strict_name:strict,mon_name:back,'int_two_square_le_iff':weak,'int_two_square_lt_iff':strictiff,'int_two_square_eq_iff':eqiff}
def make(name,formula,proof,rows=()):
 task=['pa',lower(formula),'?'];draft=['pa',lower(formula),lower(proof)]
 if rows:draft[2]=['library',[[id,lower(items[id][0]),lower(items[id][1])] for id in rows],draft[2]]
 return task,draft
w=Path('int-tranche-two');(w/'tasks').mkdir(exist_ok=True);(w/'proofs').mkdir(exist_ok=True)
for name,(formula,proof) in items.items():
 deps=() if name in (strict_name,'int_two_gap_difference','int_two_abs_within_max') else (strict_name,) if name==mon_name else (strict_name,mon_name)
 for d,v in zip(('tasks','proofs'),make(name,formula,proof,deps)):
  (w/d/(name+'.json')).write_text(json.dumps(v,separators=(',',':'))+'\n')

