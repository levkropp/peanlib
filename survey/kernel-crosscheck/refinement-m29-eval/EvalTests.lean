import EvalMachine
open Lean4Lean CompactDependent NativeEval RawReadback EvalMachine
namespace EvalTests
def n := Expr.nat 7
def s := Expr.sort (.param 0)
def f := Expr.const `f [.param 0]
def term : Expr := .app (.app f n) s
def ls : List VLevel := [.succ .zero]
def vals : Array RExpr := #[instL ls (toR f),instL ls (toR n),instL ls (toR s),instL ls (toR term),.nat 999]
def ts : Array Expr := #[f,n,s,term]
def obs : Obs where
  terms i:=ts[i]?
  levels i:=if i=0 then some ls else if i=1 then some [.zero] else none
  values i:=vals[i]?
def key (i:Nat) (sub:Nat:=0) : CacheKey:=⟨i,NativeSource.emptyEnv,sub⟩
def good : List Event := [.miss (key 0) 0 [],.miss (key 1) 1 [],.miss (key 2) 2 [],
  .miss (key 3) 3 [0,1,2],.hit (key 3) 3 3]
def ok (xs:List Event) : Bool := (run obs xs #[]).isSome
example : ok good=true := by decide
example : ok (good.take 3++[.miss (key 3) 3 [0,2,1]])=false := by decide
example : ok (good.take 3++[.miss (key 3) 3 [0,1]])=false := by decide
example : ok (good.take 3++[.miss (key 3) 3 [0,1,2,2]])=false := by decide
example : ok (good.take 3++[.miss (key 3) 4 [0,1,2]])=false := by decide
example : ok (good.take 3++[.miss (key 3 1) 3 [0,1,2]])=false := by decide
example : ok [Event.miss ⟨0,17,0⟩ 0 []]=false := by decide
example : ok (good.take 4++[.hit (key 3 1) 3 3])=false := by decide
example : ok (good.take 4++[.hit (key 3) 4 3])=false := by decide
example : ok [.hit (key 0) 0 0]=false := by decide
example : ok [Event.miss (key 0) 4 []]=false := by decide
example : ok (good.take 3++[.miss (key 3) 3 [0,1,9]])=false := by decide
def rows : List Row := [
  ⟨0,true,.constant `g []⟩,
  ⟨1,true,.small 9 0⟩,
  ⟨2,true,.app 0 32 none (List.replicate 32 1)⟩,
  ⟨3,true,.app 0 33 (some 2) [1]⟩,
  ⟨4,true,.app 0 64 (some 2) (List.replicate 32 1)⟩,
  ⟨5,true,.app 0 65 (some 4) [1]⟩]
def checkRows (rs:List Row) : Bool := (RawReadback.decode rs #[]).isSome
example : checkRows rows=true := by decide
example : checkRows (rows.take 3++[⟨3,true,.app 0 33 (some 1) [1]⟩])=false := by decide
example : checkRows (rows.take 3++[⟨3,true,.app 1 33 (some 2) [1]⟩])=false := by decide
example : checkRows (rows.take 3++[⟨3,true,.app 0 33 (some 2) [1,1]⟩])=false := by decide
example : checkRows (rows.take 3++[⟨3,true,.app 0 33 (some 4) [1]⟩])=false := by decide
example : checkRows [⟨0,true,.small (2^32) 0⟩]=false := by decide
example : checkRows [⟨0,false,.small 7 0⟩]=false := by decide
example : checkRows [⟨1,true,.small 7 0⟩]=false := by decide
example : checkRows [⟨0,true,.large 7⟩]=false := by decide
theorem sound_run : ∃ ps, run obs good #[]=some ps := by
  have h:ok good=true := by decide
  unfold ok at h
  cases hr:run obs good #[] with
  | none=>simp [hr] at h
  | some ps=>exact ⟨ps,rfl⟩
#print axioms sound_run
end EvalTests