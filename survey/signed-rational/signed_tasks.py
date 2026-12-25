#!/usr/bin/env python3
"""Generate pinned PA goals and candidate certificates for signed natural pairs.
This is an untrusted proof generator: peanis check/verify/emit must accept each task.
"""
from pathlib import Path
import json

class V(str): pass
def add(x,y):return ["+",x,y]
def mul(x,y):return ["*",x,y]
def eq(x,y):return ["=",x,y]
def le(x,y):return ["le",x,y]
def imp(x,y):return ["imp",x,y]
def neg(x):return ["not",x]
def conj(x,y):return ["and",x,y]
def alln(v,f):return ("bound","all",v,f)
def ex(v,f):return ("bound","ex",v,f)
def alls(vs,f):
    for v in reversed(vs): f=alln(v,f)
    return f
def gen(v,D):return ("proofbind","gen",v,D)
def gens(vs,D):
    for v in reversed(vs):D=gen(v,D)
    return D
def obtain(v,F,D,E):return ("proofbind","obtain",v,F,D,E)
def intro(D):return ["intro",D]
def mp(A,D,E):return ["mp",A,D,E]
def have(A,D,E):return ["have",A,D,E]
def trans(t,D,E):return ["trans",t,D,E]
def symm(D):return ["symm",D]
def rw(a,b,D,E):return ["rw",a,b,D,E]
def congr(v,F,a,b,D):return ("proofbind","congr",v,F,a,b,D)
def use(name,*vs):return ["use",name,*vs]
def witness(t,D):return ["witness",t,D]
def both(D,E):return ["both",D,E]
def dne(D):return ["dne",D]
def absurd(D):return ["absurd",D]

def lower(x,env=()):
    if isinstance(x,V):return ["v",env.index(x)]
    if isinstance(x,tuple):
        typ,op,v,*rest=x
        if typ=="bound":return [op,lower(rest[0],(v,*env))]
        if typ=="proofbind":
            if op=="gen":return [op,lower(rest[0],(v,*env))]
            if op=="obtain":
                F,D,E=rest
                return [op,lower(F,(v,*env)),lower(D,env),lower(E,(v,*env))]
            if op=="congr":
                F,a,b,D=rest
                return [op,lower(F,(v,*env)),lower(a,env),lower(b,env),lower(D,env)]
        raise ValueError(x)
    if isinstance(x,list):return [lower(y,env) for y in x]
    return x

a,b,p,n,q,m,k,r,s,x,y,z,u,v = (V(x) for x in 'a b p n q m k r s x y z u v'.split())
def norm(p,n):return eq(mul(p,n),0)
def equiv(a,b,p,n):return eq(add(a,n),add(b,p))
def graph(a,b,p,n):return conj(norm(p,n),equiv(a,b,p,n))
def total(a,b):
    outp,outn=V("outp"),V("outn")
    return ex(outp,ex(outn,graph(a,b,outp,outn)))

# The witness of b≤a is p, with n=0; the witness of a≤b is n, p=0.
G=total(a,b); A=le(b,a); B=le(a,b)
branch_a=obtain(k,eq(add(b,k),a),"hyp",
    mp(G,"hyp",witness(k,witness(0,both(use("mul_zero",k),
       trans(a,use("add_zero",a),symm("hyp")))))))
branch_b=obtain(k,eq(add(a,k),b),"hyp",
    mp(G,"hyp",witness(0,witness(k,both(use("zero_mul",k),
       trans(b,"hyp",symm(use("add_zero",b))))))))
total_proof=gens([a,b],dne(intro(
    have(neg(A),intro(branch_a),
         have(B,mp(neg(A),use("le_of_not_le",b,a),"hyp"),branch_b)))))
tasks={
 'signed_normalize_total':(alls([a,b],G),total_proof),
}
def add_raw(a,b,p,n):return add(a,p),add(b,n)
def mul_raw(a,b,p,n):return add(mul(a,p),mul(b,n)),add(mul(b,p),mul(a,n))
# Use normalization theorem as a separate closed local library row; this
# preserves the task pin, and the checker independently checks its proof.
def derived(name,vs,L,R):
    g=alls(vs,total(L,R))
    lib=["library", [["signed_normalize_total",lower(tasks["signed_normalize_total"][0]),lower(tasks["signed_normalize_total"][1])]],
         lower(gens(vs,use("signed_normalize_total",L,R)))]
    return lower(g),lib
extra={
 'signed_add_total':derived('signed_add_total',[a,b,p,n],*add_raw(a,b,p,n)),
 'signed_mul_total':derived('signed_mul_total',[a,b,p,n],*mul_raw(a,b,p,n)),
 'signed_neg_total':derived('signed_neg_total',[a,b],b,a),
}
# The graph is invariant under canceling a shared Nat offset.
tasks['signed_cancel_offset']=(alls([a,b,k],equiv(add(a,k),add(b,k),a,b)),gens([a,b,k],"ring"))
# Witness an integer whose natural absolute value is the supplied Nat.
# Normalized code p*x=0 and p+x = desired magnitude.
absG=ex(p,ex(n,conj(norm(p,n),eq(add(p,n),a))))
tasks['signed_natabs_surjective']=(alln(a,absG),gen(a,witness(a,witness(0,both(use("mul_zero",a),use("add_zero",a))))))
# Logical normalization consequence: if p*n=0 and n!=0, then p=0.
predN=ex(k,eq(n,["s",k]))
norm_for_n=norm(p,n)
mul_eq=eq(mul(p,["s",k]),mul(0,["s",k]))
proof_eq=trans(mul(p,n),congr(v,mul(p,v),["s",k],n,symm("hyp")),
               trans(0,"hyp",symm(use("zero_mul",["s",k]))))
tasks['signed_nonzero_negative_forces_zero_positive']=(alls([p,n],imp(norm_for_n,imp(neg(eq(n,0)),eq(p,0)))),
  gens([p,n],intro(intro(obtain(k,eq(n,["s",k]),
       mp(neg(eq(n,0)),use("pred_exists",n),"hyp"),
       have(mul_eq,proof_eq,mp(mul_eq,use("mul_cancel_pos",p,0,k),"hyp")))))))

# PA canonicality: nonnegative coordinate pairs with zero product represent
# each difference uniquely; this does not appeal to integers or quotients.
def by_cases(A,G,Dpos,Dneg):
    return dne(intro(have(neg(A),intro(mp(G,"hyp",Dpos)),mp(G,"hyp",Dneg))))
def neg_zero_of_pos_nonzero(p,n):
    H=norm(n,p)
    proveH=trans(mul(p,n),use("mul_comm",n,p),"hyp")
    return have(H,proveH,mp(neg(eq(p,0)),mp(H,use("signed_nonzero_negative_forces_zero_positive",n,p),"hyp"),"hyp"))
def eq_from_zeros(a,b):return trans(0,"hyp",symm("hyp"))
UG=conj(eq(p,q),eq(n,m))
# Both positive coordinates vanish.
case00=both(eq_from_zeros(p,q),
  trans(add(n,q),rw(q,0,"hyp",symm(use("add_zero",n))),
       trans(add(p,m),symm("hyp"),rw(p,0,"hyp",use("zero_add",m)))))
# Only p=0, q≠0: m=0 then n+q=0, contradicting q≠0.
case01=have(eq(m,0),neg_zero_of_pos_nonzero(q,m),
    have(eq(add(n,q),0),
       trans(add(p,m),symm("hyp"),rw(p,0,"hyp",rw(m,0,"hyp",use("add_zero",0)))),
       absurd(mp(eq(q,0),"hyp",mp(eq(add(n,q),0),use("sum_eq_zero",n,q),"hyp")))))
# p≠0, q=0: n=0 and m+p=0 force p=0.
case10=have(eq(n,0),neg_zero_of_pos_nonzero(p,n),
    have(eq(add(m,p),0),
       trans(add(p,m),use("add_comm",m,p),
         trans(add(n,q),"hyp",rw(n,0,"hyp",rw(q,0,"hyp",use("add_zero",0))))),
       absurd(mp(eq(p,0),"hyp",mp(eq(add(m,p),0),use("sum_eq_zero",m,p),"hyp")))))
# p,q≠0: n=m=0, cross addition eliminates zero.
case11=have(eq(n,0),neg_zero_of_pos_nonzero(p,n),
    have(eq(m,0),neg_zero_of_pos_nonzero(q,m),
       both(trans(add(p,m),rw(m,0,"hyp",symm(use("add_zero",p))),
              trans(add(n,q),"hyp",rw(n,0,"hyp",use("zero_add",q)))),
            eq_from_zeros(n,m))))
unique_formula=alls([p,n,q,m],imp(norm(p,n),imp(norm(q,m),imp(equiv(p,n,q,m),UG))))
unique_proof=gens([p,n,q,m],intro(intro(intro(
  by_cases(eq(p,0),UG,by_cases(eq(q,0),UG,case00,case01),by_cases(eq(q,0),UG,case10,case11))))))
helper_name="signed_nonzero_negative_forces_zero_positive"
def librow(name):return [name,lower(tasks[name][0]),lower(tasks[name][1])]
extra['signed_normalize_unique']=(lower(unique_formula),["library",[librow(helper_name)],lower(unique_proof)])
# Equality of differences is transitive; cancel common c+d from both sides.
P=equiv(a,b,p,n); Q=equiv(p,n,q,m); R=equiv(a,b,q,m)
K=add(p,n); S=eq(add(add(a,m),K),add(add(b,q),K))
M1=add(add(a,n),add(p,m))
M2=add(add(b,p),add(n,q))
transProof=trans(M1,"ring",trans(M2,
  rw(add(a,n),add(b,p),"hyp",rw(add(p,m),add(n,q),"hyp","rfl")),"ring"))
tasks['signed_eq_trans']=(alls([a,b,p,n,q,m],imp(P,imp(Q,R))),
    gens([a,b,p,n,q,m],intro(intro(have(S,transProof,
      mp(S,use("add_right_cancel",add(a,m),add(b,q),K),"hyp"))))))
# Difference equality symmetry is rearrangement of the summands.
tasks['signed_eq_symm']=(alls([a,b,p,n],imp(equiv(a,b,p,n),equiv(p,n,a,b))),
    gens([a,b,p,n],intro(trans(add(b,p),"ring",trans(add(a,n),symm("hyp"),"ring")))))


# Functionality of normalization, as an explicit 6-variable graph theorem.
R1=equiv(a,b,p,n);R2=equiv(a,b,q,m);R3=equiv(p,n,a,b);R4=equiv(p,n,q,m)
FG=conj(eq(p,q),eq(n,m))
functional_formula=alls([a,b,p,n,q,m],imp(norm(p,n),imp(norm(q,m),imp(R1,imp(R2,FG)))))
functional_proof=gens([a,b,p,n,q,m],intro(intro(intro(intro(
  have(R3,mp(R1,use("signed_eq_symm",a,b,p,n),"hyp"),
    have(R4,mp(R2,mp(R3,use("signed_eq_trans",p,n,a,b,q,m),"hyp"),"hyp"),
       mp(R4,mp(norm(q,m),mp(norm(p,n),use("signed_normalize_unique",p,n,q,m),"hyp"),"hyp"),"hyp"))))))))
base_rows=[librow(helper_name),["signed_normalize_unique",lower(unique_formula),lower(unique_proof)],
    librow("signed_eq_trans"),librow("signed_eq_symm")]
extra['signed_normalize_graph_functional']=(lower(functional_formula),["library",base_rows,lower(functional_proof)])
# Rational field identities use existing positive denominator offset semantics.
# No rational quotient or added rules: qeq expands to an ordinary Nat equation.
d,e,f = V("d"),V("e"),V("f")
Aq=[a,b,d];Bq=[p,n,e];Cq=[q,m,f]
def qeq(X,Y):return ["qeq",X,Y]
def qadd(X,Y):return ["q+",X,Y]
def qmul(X,Y):return ["q*",X,Y]
def qneg(X):return ["qneg",X]
def qlemma(name,vs,F):
    tasks[name]=(alls(vs,F),gens(vs,"ring"))
qlemma('rational_code_add_comm',[a,b,d,p,n,e],qeq(qadd(Aq,Bq),qadd(Bq,Aq)))
qlemma('rational_code_mul_comm',[a,b,d,p,n,e],qeq(qmul(Aq,Bq),qmul(Bq,Aq)))
qlemma('rational_code_add_zero',[a,b,d],qeq(qadd(Aq,[0,0,0]),Aq))
qlemma('rational_code_add_neg',[a,b,d],qeq(qadd(Aq,qneg(Aq)),[0,0,0]))
qlemma('rational_code_mul_one',[a,b,d],qeq(qmul(Aq,[1,0,0]),Aq))
qlemma('rational_code_mul_zero',[a,b,d],qeq(qmul(Aq,[0,0,0]),[0,0,0]))
qlemma('rational_code_scale_equiv',[a,b,d,k],qeq(Aq,[mul(a,["s",k]),mul(b,["s",k]),add(add(d,k),mul(d,k))]))
qlemma('rational_code_add_assoc',[a,b,d,p,n,e,q,m,f],qeq(qadd(qadd(Aq,Bq),Cq),qadd(Aq,qadd(Bq,Cq))))
qlemma('rational_code_mul_assoc',[a,b,d,p,n,e,q,m,f],qeq(qmul(qmul(Aq,Bq),Cq),qmul(Aq,qmul(Bq,Cq))))


# qadd associativity over arbitrary offsets can exceed the naive expanded
# ring budget. Prove a small numerator lemma, then rewrite the exact target.
def assoc_num_left(a,p,q,d,e,f):return add(mul(add(mul(a,e),mul(p,d)),f),mul(q,mul(d,e)))
def assoc_num_right(a,p,q,d,e,f):return add(mul(a,mul(e,f)),mul(add(mul(p,f),mul(q,e)),d))
tasks['rational_add_assoc_numerator']=(alls([a,p,q,d,e,f],eq(assoc_num_left(a,p,q,d,e,f),assoc_num_right(a,p,q,d,e,f))),
  gens([a,p,q,d,e,f],"ring"))
D,E,F=["s",d],["s",e],["s",f]
LP=assoc_num_left(a,p,q,D,E,F);RP=assoc_num_right(a,p,q,D,E,F)
LN=assoc_num_left(b,n,m,D,E,F);RN=assoc_num_right(b,n,m,D,E,F)
LD=mul(mul(D,E),F);RD=mul(D,mul(E,F))
assoc_cert=gens([a,b,d,p,n,e,q,m,f],
  rw(LP,RP,use("rational_add_assoc_numerator",a,p,q,D,E,F),
     rw(LN,RN,use("rational_add_assoc_numerator",b,n,m,D,E,F),
        rw(LD,RD,use("mul_assoc",D,E,F),
           use("add_comm",mul(RP,RD),mul(RN,RD))))))
extra["rational_code_add_assoc"]=(lower(tasks["rational_code_add_assoc"][0]),
    ["library",[librow("rational_add_assoc_numerator")],lower(assoc_cert)])
del tasks["rational_code_add_assoc"]


# The naive multiplication-association ring tree checks at the untrusted
# layer but exhausted a kernel run. Factor the numerator identity separately.
def mul_assoc_left(a,b,p,n,q,m):return add(mul(add(mul(a,p),mul(b,n)),q),mul(add(mul(b,p),mul(a,n)),m))
def mul_assoc_right(a,b,p,n,q,m):return add(mul(a,add(mul(p,q),mul(n,m))),mul(b,add(mul(n,q),mul(p,m))))
tasks['rational_mul_assoc_numerator']=(alls([a,b,p,n,q,m],eq(mul_assoc_left(a,b,p,n,q,m),mul_assoc_right(a,b,p,n,q,m))),
    gens([a,b,p,n,q,m],"ring"))
MLP=mul_assoc_left(a,b,p,n,q,m);MRP=mul_assoc_right(a,b,p,n,q,m)
MLN=mul_assoc_left(b,a,p,n,q,m);MRN=mul_assoc_right(b,a,p,n,q,m)
mul_assoc_cert=gens([a,b,d,p,n,e,q,m,f],
    rw(MLP,MRP,use("rational_mul_assoc_numerator",a,b,p,n,q,m),
       rw(MLN,MRN,use("rational_mul_assoc_numerator",b,a,p,n,q,m),
          rw(LD,RD,use("mul_assoc",D,E,F),
             use("add_comm",mul(MRP,RD),mul(MRN,RD))))))
extra["rational_code_mul_assoc"]=(lower(tasks["rational_code_mul_assoc"][0]),
    ["library",[librow("rational_mul_assoc_numerator")],lower(mul_assoc_cert)])
del tasks["rational_code_mul_assoc"]

def save(out):
    out.mkdir(exist_ok=True,parents=True)
    (out/'tasks').mkdir(exist_ok=True);(out/'drafts').mkdir(exist_ok=True)
    for name,(F,D) in tasks.items():
        form=lower(F);proof=lower(D)
        (out/'tasks'/f'{name}.json').write_text(json.dumps(['pa',form,'?'],separators=(',',':'))+'\n')
        (out/'drafts'/f'{name}.json').write_text(json.dumps(['pa',form,proof],separators=(',',':'))+'\n')
    for name,(form,proof) in extra.items():
        (out/'tasks'/f'{name}.json').write_text(json.dumps(['pa',form,'?'],separators=(',',':'))+'\n')
        (out/'drafts'/f'{name}.json').write_text(json.dumps(['pa',form,proof],separators=(',',':'))+'\n')
if __name__=='__main__':save(Path('signed-work'))
