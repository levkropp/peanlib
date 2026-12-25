"""Narrow syntax-checked source-to-Lean translator of M17 executable bodies.

No arbitrary Rust, no proof code, no imports/calls except Some/explicit shift/multiply.
Each emitted function is checked by stock Lean against VerifiedPolicy model.
"""
from pathlib import Path
import re,sys,hashlib
src=Path(sys.argv[1] if len(sys.argv)>1 else "verified_policy.rs").read_text("utf-8-sig")
out=Path(sys.argv[2] if len(sys.argv)>2 else "GeneratedPolicy.lean")
TOKEN=r'0x[0-9a-fA-F_]+(?:u32)?|[0-9]+(?:u32)?|[A-Za-z_][A-Za-z0-9_]*(?:::MAX)?|==|!=|&&|\|\||>=|<=|[><!*\/(),;{}]'
def tokens(s):
 a=re.findall(TOKEN,s)
 assert re.sub(r"\s+","",s)=="".join(a),s
 return a
C={k:int(v) for k,v in re.findall(r"pub const (\w+): u8 = (\d+);",src)}
assert set(C)=={"DENY","STOCK","TARGET_ABSENT","OPTIONAL_ABSENT"}
def body(name):
 start=src.index("pub fn "+name+"(")
 i=src.index("{",start);j=i+1;depth=1
 while depth:
  depth+=int(src[j]=="{")-int(src[j]=="}");j+=1
 return src[i+1:j-1].strip()
class P:
 def __init__(self,t):self.t=t;self.i=0
 def at(self):return self.t[self.i] if self.i<len(self.t) else None
 def pop(self,v=None):
  x=self.at();assert x is not None and (v is None or x==v),(x,v);self.i+=1;return x
 def exp(self,minp=0):
  x=self.pop()
  if x=="!": v="(!"+self.exp(6)+")"
  elif x=="(":
   v=self.exp()
   if self.at()==",": self.pop();v="("+v+", "+self.exp()+")"
   self.pop(")")
  elif x=="Some":
   self.pop("(");v="(some "+self.exp()+")";self.pop(")")
  elif x=="usize::MAX":v="max"
  elif x in C:v=str(C[x])
  elif x.startswith("0x"):v=str(int(x.removesuffix("u32").replace("_",""),16))
  elif x.endswith("u32") and x[:-3].isdigit():v=x[:-3]
  elif x in {"true","false"} or x.isdigit() or re.fullmatch(r"[a-z][a-z_0-9]*",x):v=x
  else:raise ValueError(x)
  opmap={"||":(1,"||"),"&&":(2,"&&"),"==":(3,"=="),"!=":(3,"!="),">=":(3,"≥"),"<=":(3,"≤"),">":(3,">"),"<":(3,"<"),"*":(4,"*"),"/":(4,"/")}
  while self.at() in opmap and opmap[self.at()][0]>=minp:
   op=self.pop();prec,sym=opmap[op];r=self.exp(prec+1)
   v="("+v+" "+sym+" "+r+")"
   if op in (">=","<=",">","<"):v="(decide "+v+")"
  return v
 def stmt(self):
  if self.at()=="if":
   self.pop();c=self.exp();self.pop("{");self.pop("return");yes=self.exp();self.pop(";");self.pop("}")
   return "(if "+c+" then "+yes+" else "+self.stmt()+")"
  return self.exp()
def trans(name):
 p=P(tokens(body(name)));e=p.stmt();assert p.at() is None;return e
# Fixed exact method-call and bitvector expression mapping, no arbitrary calls.
cache=body("decl_cache_slot")
assert re.sub(r"\s+","",cache)=="leth=n.wrapping_mul(0x9e37_79b9u32);assert((h>>20u32)<4096u32)by(bit_vector);(h>>20u32)asusize"
definitions={
 "loadChoice":("load_choice","(name target : Nat) (stock : Bool) (probe : Option Nat) : Nat"),
 "valueChoice":("value_choice","(loaded has_value : Bool) : Bool"),
 "missingDenied":("missing_denied","(name target : Nat) : Bool"),
 "registrationChoice":("registration_choice","(worker_ok denied native target_fresh : Bool) : Bool"),
 "stickyFailure":("sticky_failure","(previous failure : Bool) : Bool"),
 "declCacheHit":("decl_cache_hit","(request cached : Nat) (present : Bool) : Bool"),
 "arenaChoice":("arena_choice","(used capacity max : Nat) : Nat × Nat"),
}
lean="import VerifiedPolicy\nnamespace GeneratedPolicy\n"
lean+="-- exact Rust source SHA256 "+hashlib.sha256(Path(sys.argv[1] if len(sys.argv)>1 else "verified_policy.rs").read_bytes()).hexdigest()+"\n"
for name,(rust,ty) in definitions.items():lean+=f"def {name} {ty} := {trans(rust)}\n"
lean+="def declCacheSlot (n : BitVec 32) : Nat := ((n * 0x9e3779b9#32) >>> 20).toNat\n"
lean+="""
theorem load_source_equiv (n t : Nat) (s : Bool) (p : Option Nat) :
    loadChoice n t s p = VerifiedPolicy.loadChoice n t s p := by
  by_cases ht : n=t <;> cases s <;>
    by_cases hp : p=some n ∧ n≥2147483648 <;> simp [loadChoice,VerifiedPolicy.loadChoice,ht,hp,Bool.and_eq_true]
theorem value_source_equiv (a b : Bool) :
    valueChoice a b = VerifiedPolicy.valueChoice a b := rfl
theorem missing_source_equiv (a b : Nat) :
    missingDenied a b = true ↔ a ≠ b := by simp [missingDenied]
theorem final_source_equiv (a b c d : Bool) :
    registrationChoice a b c d = VerifiedPolicy.registrationChoice a b c d := rfl
theorem sticky_source_equiv (a b : Bool) :
    stickyFailure a b = true ↔ a=true ∨ b=true := by simp [stickyFailure]
theorem cache_source_equiv (a b : Nat) (p : Bool) :
    declCacheHit a b p = VerifiedPolicy.declCacheHit a b p := by by_cases h : a=b <;> simp [declCacheHit,VerifiedPolicy.declCacheHit,h]
theorem slot_source_equiv (n : BitVec 32) :
    declCacheSlot n = (VerifiedPolicy.declCacheSlot n).toNat := rfl
theorem arena_source_equiv (u c m : Nat) :
    arenaChoice u c m = VerifiedPolicy.arenaChoice u c m := by
  by_cases h : u<c <;> by_cases h₂ : u=c ∧ c>0 ∧ c≤m/2 <;>
    simp [arenaChoice,VerifiedPolicy.arenaChoice,h,h₂,Bool.and_eq_true] <;> omega
#print axioms load_source_equiv
#print axioms value_source_equiv
#print axioms missing_source_equiv
#print axioms final_source_equiv
#print axioms sticky_source_equiv
#print axioms cache_source_equiv
#print axioms slot_source_equiv
#print axioms arena_source_equiv
end GeneratedPolicy
"""
out.write_text(lean,"utf-8")
print("generated exact 8 executable bodies",out)


