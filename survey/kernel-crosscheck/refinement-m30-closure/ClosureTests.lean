import ClosureLink
import EnvArena
open Lean4Lean CompactDependent OpenSlots ClosureTrim RawEnv EnvProjection ClosureMachine ClosureLink
namespace ClosureTests
def A : RExpr := .const `Nat []
def B : RExpr := .app (.bvar 0) (.bvar 1)
def t : RExpr := .pi A B
-- Captured runtime local #37 is an outer de Bruijn variable; application
-- body uses bound #0 and lifted outer #1.
def orig : RawSlots := [some 37,some 900]
def kept : RawSlots := [some 37,none]
def rawValues : Nat→Nat→Option RExpr
  | 1,37=>some (.bvar 0)
  | 1,38=>some (.nat 4)
  | 1,39=>some (.app (.nat 4) (.bvar 0))
  | 1,40=>some A
  | 1,41=>some A
  | 1,42=>some (.nat 99)
  | _,_=>none
def node : ClosureNode := ⟨.pi,1,2,0,some 40⟩
def obs : Obs where
  terms i:=if i=1 then some t else if i=2 then some (.bvar 0) else none
  subs i:=if i=0 then some [] else none
  envs i:=if i=1 then some orig else if i=2 then some kept else if i=3 then some (some 38::kept) else none
  values:=rawValues
  closures i:=if i=70 then some node else none
def ck : Key := ⟨1,1,0,1⟩
def ik : InstKey := ⟨70,38,3,39,1⟩
def accepted (o:Obs) (k:Key) (v:Nat) : Bool := (checkClosure o k v).isSome
def instantiated (o:Obs) (k:InstKey) : Bool := (checkInst o k).isSome
example : accepted obs ck 70=true := by decide
example : instantiated obs ik=true := by decide
example : (checkBVar obs ⟨2,1,0,1⟩ 37).isSome=true := by decide
example : (checkBVar obs ⟨2,1,0,1⟩ 38).isSome=false := by decide
example : accepted {obs with closures:=fun _=>some {node with env:=1}} ck 70=true := by decide
example : accepted {obs with envs:=fun i=>if i=2 then some [none,none] else obs.envs i} ck 70=false := by decide
example : accepted {obs with envs:=fun i=>if i=2 then some [some 38,none] else obs.envs i} ck 70=false := by decide
example : accepted {obs with closures:=fun _=>some {node with dom:=some 42}} ck 70=false := by decide
example : accepted {obs with closures:=fun _=>some {node with expr:=2}} ck 70=false := by decide
example : accepted {obs with closures:=fun _=>some {node with sub:=1}} ck 70=false := by decide
example : accepted {obs with closures:=fun _=>some {node with kind:=.lam}} ck 70=false := by decide
example : instantiated {obs with envs:=fun i=>if i=3 then some (some 37::[some 38,none]) else obs.envs i} ik=false := by decide
example : instantiated obs {ik with out:=42}=false := by decide
example : instantiated obs {ik with ctx:=2}=false := by decide
example : fvarRead [17,37,91] 37=some (.bvar 1) := by decide
example : fvarRead [17,91] 37=none := by decide
example : fvarRead [17,37,91] 91=some (.bvar 0) := by decide
def rawRows : List EnvArena.Row := [
  ⟨0,0,.empty,[]⟩,
  ⟨1,7,.run [some 37,some 38] 0 2,[some 37,some 38]⟩,
  ⟨2,9,.dense [none] 1 3 (some (1,1)),[none,some 37,some 38]⟩,
  ⟨3,10,.sparse [true,false,true] [37,38] 3,[some 38,none,some 37]⟩]
example : (EnvArena.decode rawRows #[]).isSome=true := by decide
example : (EnvArena.decode (rawRows.take 2++[⟨2,9,.dense [none] 1 3 (some (0,1)),[none,some 37,some 38]⟩]) #[]).isSome=false := by decide
example : (EnvArena.decode (rawRows.take 2++[⟨2,9,.dense [none] 1 3 (some (1,1)),[some 37,none,some 38]⟩]) #[]).isSome=false := by decide
example : (EnvArena.decode (rawRows.take 2++[⟨2,9,.sparse [true,false,true] [37] 3,[some 38,none,some 37]⟩]) #[]).isSome=false := by decide
end ClosureTests