import Mathlib.Data.List.Basic
import Lean
namespace Peanlib.ScopeListSum
theorem undo (x z : Nat) : x+z-x=z := by
  induction x with
  | zero => exact Nat.zero_add z
  | succ x ih => exact (congrArg (fun a => a-x.succ) (Nat.succ_add x z)).trans ((Nat.succ_sub_succ (x+z) x).trans ih)

theorem readSub {a b z : Nat} (h : a+z=b) : z=b-a := (undo a z).symm.trans (congrArg (fun w => w-a) h)

theorem addSub {x y : Nat} (h : x≤y) : x+(y-x)=y := by
  obtain ⟨z,e⟩ := Nat.le.dest h
  exact (congrArg (fun v => x+v) (readSub e)).symm.trans e

theorem splitFuel (m : Nat) (hm : 0<m) (fuel n : Nat) (hn : n<fuel) :
    m * Nat.div.go m hm fuel n hn + Nat.modCore.go m hm fuel n hn = n := by
  induction fuel generalizing n with
  | zero => exact False.elim (Nat.not_lt_zero _ hn)
  | succ k ih =>
    rw [Nat.div.go,Nat.modCore.go]
    by_cases h : m≤n
    · rw [dif_pos h,dif_pos h,Nat.mul_succ,Nat.add_comm (_ * _),Nat.add_assoc]
      exact (congrArg (fun r => m+r) (ih _ (Nat.div_rec_fuel_lemma hm h hn))).trans (addSub h)
    · rw [dif_neg h,dif_neg h]; exact Nat.zero_add _

theorem splitCore {m : Nat} (hm : 0<m) (n : Nat) : m*(n/m)+Nat.modCore n m=n := by
  change m*Nat.div n m+Nat.modCore n m=n
  unfold Nat.div Nat.modCore
  rw [dif_pos hm,dif_pos hm]
  exact splitFuel m hm _ n _

theorem remSmall {m n : Nat} (h : n<m) : Nat.modCore n m=n := by
  have hm : 0<m := Nat.lt_of_le_of_lt (Nat.zero_le n) h
  unfold Nat.modCore
  rw [dif_pos hm,Nat.modCore.go,dif_neg (Nat.not_le_of_lt h)]

theorem splitNat {m : Nat} (hm : 0<m) (n : Nat) : m*(n/m)+n%m=n := by
  have e : n%m=Nat.modCore n m := by
    cases n with
    | zero => exact (remSmall hm).symm
    | succ n =>
      change (if m≤n.succ then Nat.modCore n.succ m else n.succ)=_
      by_cases h : m≤n.succ
      · exact if_pos h
      · exact (if_neg h).trans (remSmall (Nat.lt_of_not_ge h)).symm
  exact (congrArg (fun r => m*(n/m)+r) e).trans (splitCore hm n)

theorem digitDecrease {b n : Nat} (hb : 2 ≤ b) (hn : 0<n) : n/b<n := by
  apply Nat.lt_of_not_ge
  intro h
  have bp : 0<b := Nat.lt_of_lt_of_le (by decide : 0<2) hb
  have split := splitNat bp n
  have qle : n+n ≤ n/b+n/b := Nat.add_le_add h h
  have dle : n/b+n/b ≤ b*(n/b) := by
    have a := Nat.mul_le_mul_right (n/b) hb
    rw [show 2*(n/b)=(n/b)+(n/b) from (Nat.succ_mul 1 _).trans (congrArg (fun x=>x+n/b) (Nat.one_mul _))] at a
    exact a
  have rle : b*(n/b) ≤ n := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq split)
  have bad := Nat.le_trans (Nat.le_trans qle dle) rle
  exact Nat.not_lt_of_ge bad ((Nat.add_zero n) ▸ Nat.add_lt_add_left hn n)

end Peanlib.ScopeListSum
namespace Peanlib.ScopeListSum

abbrev NatPS := PSigma (fun _ : Nat => Nat)

def bitPairMeasure (p : NatPS) : Nat := PSigma.casesOn p (fun n _=>n)

def cleanBitwiseStep (f : Bool→Bool→Bool) (p : NatPS)
    (rec : (q : NatPS) → InvImage (fun x y : Nat=>x<y) bitPairMeasure q p → Nat) : Nat :=
  PSigma.casesOn (motive := fun p : NatPS => ((q : NatPS) → InvImage (fun x y : Nat=>x<y) bitPairMeasure q p → Nat)→Nat) p
    (fun n m r =>
      if h : n=0 then
        if _h' : f false true=true then m else 0
      else if _h' : m=0 then
        if _h'' : f true false=true then n else 0
      else
        let n' := n/2
        let m' := m/2
        let b1 := n%2=1
        let b2 := m%2=1
        let val := r ⟨n',m'⟩ (digitDecrease (Nat.le_refl 2) (Nat.pos_of_ne_zero h))
        if _h'' : f (decide b1) (decide b2)=true then val+val+1 else val+val) rec

def cleanNatBitwise (f : Bool→Bool→Bool) (n m : Nat) : Nat :=
  WellFounded.Nat.fix bitPairMeasure (cleanBitwiseStep f) ⟨n,m⟩

def cleanLand (n m : Nat) : Nat := cleanNatBitwise and n m

end Peanlib.ScopeListSum
namespace Peanlib.ScopeListSum
universe u v
def cleanHasNotBitCF (m n:Nat) : Prop := cleanLand 1 (Nat.shiftRight m n)≠1
-- The generated sparse cases use exactly this primitive recursor with a proof
-- of the impossible constructor tag. The only proof field is irrelevant.
def sparseNilCF {α:Type u} {motive:List α→Sort v} (t:List α)
    (nil:motive []) (other:cleanHasNotBitCF 1 t.ctorIdx→motive t) : motive t :=
  @List.rec α (fun t=> (cleanHasNotBitCF 1 t.ctorIdx→motive t)→motive t)
    (fun _=>nil) (fun _a _l _ e=>e (show cleanHasNotBitCF 1 1 from by unfold cleanHasNotBitCF;decide)) t other

def sparseConsCF {α:Type u} {motive:List α→Sort v} (t:List α)
    (cons:∀ a l,motive (a::l)) (other:cleanHasNotBitCF 2 t.ctorIdx→motive t) : motive t :=
  @List.rec α (fun t=>(cleanHasNotBitCF 2 t.ctorIdx→motive t)→motive t)
    (fun e=>e (show cleanHasNotBitCF 2 0 from by unfold cleanHasNotBitCF;decide)) (fun a l _ _=>cons a l) t other

def basicForallSparseCF {α:Type u} (p:α→Prop) (l:List α) : Prop :=
  List.brecOn (motive:=fun _=>Prop) l (fun x f=>
    List.casesOn (motive:=fun t=>List.below (motive:=fun _=>Prop) t→Prop) x (fun _=>True)
      (fun a t=>sparseNilCF (motive:=fun t=>List.below (motive:=fun _=>Prop) (a::t)→Prop) t
        (fun _=>p a) (fun _ f=>p a ∧ f.1)) f)

def basicLastISparseCF {α:Type u} [Inhabited α] (l:List α) : α :=
  List.brecOn (motive:=fun _=>α) l (fun x f=>
    List.casesOn (motive:=fun t=>List.below (motive:=fun _=>α) t→α) x (fun _=>default)
      (fun a t=>List.casesOn (motive:=fun t=>List.below (motive:=fun _=>α) (a::t)→α) t (fun _=>a)
        (fun b s=>sparseNilCF (motive:=fun s=>List.below (motive:=fun _=>α) (a::b::s)→α) s
          (fun _=>b) (fun _ f=>f.2.1))) f)

def basicBangSparseCF {α:Type u} [Inhabited α] (l:List α) (n:Nat) : α :=
  List.brecOn (motive:=fun _=>Nat→α) l (fun x f n=>
    sparseConsCF (motive:=fun t=>List.below (motive:=fun _=>Nat→α) t→α) x
      (fun a t=>Nat.casesOn (motive:=fun _=>List.below (motive:=fun _=>Nat→α) (a::t)→α) n
        (fun _=>a) (fun n f=>f.1 n))
      (fun _ _=>panicWithPosWithDecl "Init.GetElem" "List.get!Internal" 333 18 "invalid index") f) n
end Peanlib.ScopeListSum

open Lean Elab Command
run_cmd
  let env←getEnv
  let u:=Level.param `u
  for (a,b) in [(``List.Forall,``Peanlib.ScopeListSum.basicForallSparseCF),(``List.getLastI,``Peanlib.ScopeListSum.basicLastISparseCF),(``List.get!Internal,``Peanlib.ScopeListSum.basicBangSparseCF)] do
    match Kernel.isDefEq env {} (mkConst a [u]) (mkConst b [u]) with
    | .ok x=>logInfo m!"{a} defeq {x}"
    | .error _=>logInfo m!"{a} error"
