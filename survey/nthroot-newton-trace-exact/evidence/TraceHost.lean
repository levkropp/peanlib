import Replay
import GraphBridge
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Lean.Elab.Command
namespace Peanlib.NthRootTrace
private instance decLt (a b:Nat):Decidable (Nat.lt a b) := Nat.decLt a b
private instance decLe (a b:Nat):Decidable (Nat.le a b) := Nat.decLe a b
open Peanlib.Compare
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
abbrev P (a n x:Nat):=nTrace (fun _ x=>x*a) n x
abbrev PowerTotal := ∀a n:Nat,nEx (P a n)
abbrev Good (n a g:Nat):=∀p,P g n.succ.succ p→nle p a
abbrev Upper (n a g:Nat):=∀p,P g.succ n.succ.succ p→nle a.succ p
abbrev Choice (g h x:Nat):=nPair (nle h.succ g→x=h) (nle g h→x=g)
abbrev Step (n a g x:Nat):=nEx fun p=>nEx fun q=>nEx fun h=>nPair (P g n.succ p) (nPair (nQuot a p q) (nPair (nQuot (q+n.succ*g) n.succ.succ h) (Choice g h x)))
abbrev Rule (n a f A B:Nat):=∀j u w,nle j.succ f→nCell A B j u→nCell A B j.succ w→Step n a u w
abbrev Total := ∀ n a g f:Nat,nEx fun A=>nEx fun B=>nPair (nCell A B 0 g) (Rule n a f A B)
abbrev Correct := ∀ n a f g A B y:Nat,Upper n a g→nle g f→nCell A B 0 g→Rule n a f A B→nCell A B f y→nPair (Good n a y) (Upper n a y)
abbrev Initial := ∀n a,Upper n a a
abbrev Strict := ∀c b n x y:Nat,nle c.succ b→P c n.succ x→P b n.succ y→nle x.succ y
abbrev Newton := ∀n a b B q h z:Nat,nle 1 b→P b n B→nQuot a B q→nQuot (q+n*b) n.succ h→P h.succ n.succ z→nle a.succ z
abbrev Bundle := nPair PowerTotal (nPair Total (nPair Correct (nPair Initial (nPair Strict Newton))))
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "missing PA export"
  let ty:=mkConst `Peanlib.NthRootTrace.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "full Newton trace bundle mismatch"
  addDecl (.thmDecl {name:=`Peanlib.NthRootTrace.certified,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})
theorem powerTotal : PowerTotal := fun a n no=>certified (fun f _=>f a n no)
theorem total : Total := fun n a g f no=>certified (fun _ rest=>rest (fun t _=>t n a g f no))
theorem correct : Correct := fun n a f g A B y hu hg h0 hr hy no=>certified (fun _ rest=>rest (fun _ r=>r (fun t _=>t n a f g A B y hu hg h0 hr hy no)))
theorem initial : Initial := fun n a p hp no=>certified (fun _ rest=>rest (fun _ r=>r (fun _ r=>r (fun t _=>t n a p hp no))))
theorem strict : Strict := fun c b n x y hc hx hy no=>certified (fun _ rest=>rest (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun t _=>t c b n x y hc hx hy no)))))

def candidate (n a g:Nat):Nat := Nat.div (Nat.add (Nat.div a (Nat.pow g n.succ)) (Nat.mul n.succ g)) n.succ.succ
def next (n a g:Nat):Nat := if Nat.lt (candidate n a g) g then candidate n a g else g
def go (n a:Nat):Nat→Nat→Nat
 | 0,g=>g
 | f+1,g=>if Nat.lt (candidate n a g) g then go n a f (candidate n a g) else g
def root : Nat→Nat→Nat
 | 0,_=>1
 | 1,a=>a
 | n+2,a=>go n a a a
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  for (a,b) in [(mkConst `Peanlib.NthRootTrace.go,mkConst `Nat.nthRoot.go),(mkConst `Peanlib.NthRootTrace.root,mkConst `Nat.nthRoot)] do
    let .ok true := Kernel.isDefEq env {} a b | throwError "clean entire root/loop not definitionally exact: {a}"

theorem nextDecode (n a g x:Nat)(hs:Step n a g x):x=next n a g := by
  apply Decidable.byContradiction;intro no
  apply hs;intro p hp;apply hp;intro q hq;apply hq;intro h hh;apply hh
  intro hp rest;apply rest;intro hq rest;apply rest;intro hhh hc
  have ep := (nPowerIff powerTotal _ _ _).mp hp
  have eq := (ndivIff _ _ _).mp hq
  have eh := (ndivIff _ _ _).mp hhh
  have actual:h=candidate n a g := by rw [eh,eq,ep];rfl
  apply hc;intro hlt hge
  apply no
  unfold next
  split
  · rename_i H;exact (hlt ((nleIff _ _).mpr (actual.symm ▸ H))).trans actual
  · rename_i H;exact hge ((nleIff _ _).mpr (Nat.le_of_not_gt (fun z=>H (actual ▸ z))))

theorem freeze (n a g k:Nat)(h:¬Nat.lt (candidate n a g) g):go n a k g=g := by
  cases k with
  | zero=>rfl
  | succ k=>change (if Nat.lt (candidate n a g) g then go n a k (candidate n a g) else g)=g;rw [if_neg h]

theorem goStep (n a k g:Nat):go n a k.succ g=go n a k (next n a g) := by
  change (if Nat.lt (candidate n a g) g then go n a k (candidate n a g) else g)=go n a k (next n a g)
  unfold next
  split
  · rfl
  · rename_i h;exact (freeze n a g k h).symm

def read (a b i:Nat):Nat := Nat.mod a (cellMod b i)
theorem readCell (a b i:Nat):nCell a b i (read a b i) := by
  intro reject
  apply reject ((nltIff _ _).mpr (Nat.mod_lt _ (Nat.zero_lt_succ _)))
  intro no
  apply no (Nat.div a (cellMod b i))
  exact (splitNat (Nat.zero_lt_succ _) a).symm.trans (congrArg (fun z:Nat=>Nat.add z (read a b i)) (Nat.mul_comm (cellMod b i) (Nat.div a (cellMod b i))))

theorem traceEnd (n a f A B:Nat)(rule:Rule n a f A B) : ∀ k i, Nat.le (i+k) f→go n a k (read A B i)=read A B (i+k) := by
  intro k;induction k with
  | zero=>intro i _;rfl
  | succ k ih=>
    intro i hi
    have hi' : Nat.lt i f := Nat.lt_of_lt_of_le (Nat.succ_le_succ (Nat.le_add_right i k)) hi
    have step := nextDecode n a (read A B i) (read A B i.succ) (rule i _ _ ((nltIff _ _).mpr hi') (readCell _ _ _) (readCell _ _ _))
    rw [goStep,←step]
    have eqIdx : i.succ+k=i+k.succ := (Nat.succ_add i k).trans (Nat.add_succ i k).symm
    have out := ih i.succ (eqIdx.symm ▸ hi)
    rw [eqIdx] at out
    exact out

theorem goBounds (n a f g:Nat)(hu:Nat.lt a (Nat.pow g.succ n.succ.succ))(hg:Nat.le g f):
 Nat.le (Nat.pow (go n a f g) n.succ.succ) a ∧ Nat.lt a (Nat.pow (go n a f g).succ n.succ.succ) := by
  apply Decidable.byContradiction;intro reject
  apply total n a g f;intro A hA;apply hA;intro B trace;apply trace;intro h0 hr
  let y := read A B f
  have eq0:=singleCell (readCell A B 0) h0
  have eqY : go n a f g=y := by
    have e:=traceEnd n a f A B hr f 0 (by rw [Nat.zero_add];exact Nat.le_refl _)
    rw [eq0,Nat.zero_add] at e
    exact e
  have upperG:Upper n a g := by
    intro p hp
    exact (nltIff _ _).mpr ((nPowerIff powerTotal _ _ _).mp hp |>.symm ▸ hu)
  apply correct n a f g A B y upperG ((nleIff _ _).mpr hg) h0 hr (readCell _ _ _)
  intro lower upper
  apply reject
  rw [eqY]
  exact ⟨(nleIff _ _).mp (lower _ ((nPowerIff powerTotal _ _ _).mpr rfl)),(nltIff _ _).mp (upper _ ((nPowerIff powerTotal _ _ _).mpr rfl))⟩

theorem rootBounds (n a:Nat)(hn:n≠0):Nat.le (Nat.pow (root n a) n) a ∧ Nat.lt a (Nat.pow (root n a).succ n) := by
  cases n with
  | zero=>exact False.elim (hn rfl)
  | succ n=>cases n with
    | zero=>change Nat.le (Nat.mul 1 a) a ∧ Nat.lt a (Nat.mul 1 a.succ);rw [show Nat.mul 1 a=a from Nat.one_mul a,show Nat.mul 1 a.succ=a.succ from Nat.one_mul _];exact ⟨Nat.le_refl _,Nat.lt_succ_self _⟩
    | succ n=>
      exact goBounds n a a a ((nltIff _ _).mp (initial n a _ ((nPowerIff powerTotal _ _ _).mpr rfl))) (Nat.le_refl _)

theorem succNeZero (n:Nat): n.succ≠0 := fun e=>Nat.noConfusion e
theorem powStrict (n a b:Nat)(hn:n≠0)(h:Nat.lt a b):Nat.lt (Nat.pow a n) (Nat.pow b n) := by
  cases n with
  | zero=>exact False.elim (hn rfl)
  | succ n=>exact (nltIff _ _).mp (strict a b n _ _ ((nltIff _ _).mpr h) ((nPowerIff powerTotal _ _ _).mpr rfl) ((nPowerIff powerTotal _ _ _).mpr rfl))
theorem powMono (n a b:Nat)(h:Nat.le a b):Nat.le (Nat.pow a n) (Nat.pow b n) :=
  match n with
  | 0=>Nat.le_refl 1
  | n+1=>match Nat.decEq a b with
    | isTrue e=>e ▸ Nat.le_refl _
    | isFalse e=>Nat.le_of_lt (powStrict n.succ a b (succNeZero _) (Nat.lt_of_le_of_ne h e))

#print axioms certified
#print axioms nextDecode
#print axioms goStep
#print axioms freeze
#print axioms traceEnd
#print axioms readCell
#print axioms goBounds
#print axioms Nat.lt_of_le_of_ne
#print axioms Nat.le_of_lt
#print axioms Nat.decEq
#print axioms Nat.succ_ne_zero
#print axioms Nat.lt_of_lt_of_le
#print axioms Nat.le_add_right
#print axioms Nat.succ_le_succ
#print axioms Nat.succ_add
#print axioms Nat.add_succ
#print axioms Nat.zero_add
#print axioms Nat.mul_comm
#print axioms splitNat
#print axioms rootBounds
#print axioms powStrict
#print axioms powMono
end Peanlib.NthRootTrace
