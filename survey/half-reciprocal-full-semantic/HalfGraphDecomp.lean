import HalfReciprocalFullGraph
import SmoothRange
import SubsetView
namespace Peanlib.HalfGraphDecomp
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.SmoothFilterPilot
open Peanlib.SmoothSubsetView Peanlib.SmoothCountExact
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384

abbrev SquareFreeCF (a:Nat) := ∀ x : Nat, x*x∣a → x=1
abbrev DecompLaw := ∀ n:Nat, NLt 0 n → NEx fun a => NEx fun b =>
  NPair (NLt 0 a) (NPair (NLt 0 b) (NPair (b*b*a=n) (∀ k, DvdGraphPA (k*k) a → k=1)))
abbrev SFUniqueLaw := ∀ d e:Nat, NLt 0 d → NLt 0 e →
 (∀ k, DvdGraphPA (k*k) d → k=1) → (∀ k, DvdGraphPA (k*k) e → k=1) →
 (∀ p, PrimePA p → DvdGraphPA p d → DvdGraphPA p e) →
 (∀ p, PrimePA p → DvdGraphPA p e → DvdGraphPA p d) → d=e
abbrev RootLaw := ∀ x d y N t:Nat, NLt 0 d → x*x*d=y → NLe y N →
  NPair (NLe (t*t) N) (NLt N (t.succ*t.succ)) → NLe x t
abbrev RankBoundLaw := ∀ q r M N:Nat, NLt q M → NLt r N → NLt (q*N+r) (M*N)
abbrev RankUniqueLaw := ∀ q r p t N:Nat, NLt r N → NLt t N → q*N+r=p*N+t → NPair (q=p) (r=t)

def boundExists (P:Nat→Prop) (dec:∀ x,Decidable (P x)) : (n:Nat) → Decidable (∃ x:Nat,x≤n ∧ P x)
  | 0 =>
    match dec 0 with
    | .isTrue h=>.isTrue ⟨0,Nat.le_refl 0,h⟩
    | .isFalse h=>.isFalse (fun ⟨x,hx,q⟩=>h (Nat.eq_zero_of_le_zero hx ▸ q))
  | n+1 =>
    match dec (n+1) with
    | .isTrue h=>.isTrue ⟨n+1,Nat.le_refl _,h⟩
    | .isFalse h=>
      match boundExists P dec n with
      | .isTrue h=>.isTrue (by obtain ⟨x,l,q⟩:=h; exact ⟨x,Nat.le.step l,q⟩)
      | .isFalse g=>.isFalse (fun ⟨x,l,q⟩=>by
          by_cases e:x=n+1
          · exact h (e ▸ q)
          · exact g ⟨x,Nat.le_of_lt_succ (Nat.lt_of_le_of_ne l e),q⟩)

def dvdDecisionCF (a b:Nat) : Decidable (a∣b) :=
  @decidable_of_iff' _ _ (dvdMod a b) (Nat.decEq (b%a) 0)

def squareBad (a x:Nat) := x*x∣a ∧ x≠1
def squareBadDecision (a x:Nat) : Decidable (squareBad a x) := by
  unfold squareBad
  let : Decidable (x*x∣a) := dvdDecisionCF _ _
  infer_instance

def squarefreeDecision (a:Nat) : Decidable (SquareFreeCF a) := by
  by_cases ha : a=0
  · subst a
    exact .isFalse (fun h=>Nat.noConfusion (h 0 ⟨0,rfl⟩))
  let d := boundExists (squareBad a) (squareBadDecision a) a
  exact match d with
  | .isTrue h=>.isFalse (by obtain ⟨x,_,hd,ne⟩:=h; exact fun sf=>ne (sf x hd))
  | .isFalse no=>.isTrue (fun x hd=>Decidable.byContradiction
      (fun ne=>no ⟨x,dvdSmaller (dvdComposes ⟨x,rfl⟩ hd) ha,hd,ne⟩))

abbrev DecompBody (n a b:Nat) := 0<a ∧ 0<b ∧ b*b*a=n ∧ SquareFreeCF a
def decompBodyDecision (n a b:Nat) : Decidable (DecompBody n a b) := by
  unfold DecompBody
  let : Decidable (SquareFreeCF a) := squarefreeDecision a
  infer_instance

abbrev BoundedDecomp (n:Nat) := ∃ a:Nat,a≤n ∧ ∃ b:Nat,b≤n ∧ DecompBody n a b
def boundedDecompDecision (n:Nat) : Decidable (BoundedDecomp n) :=
  boundExists (fun a=>∃ b:Nat,b≤n ∧ DecompBody n a b)
    (fun a=>boundExists (DecompBody n a) (decompBodyDecision n a) n) n

theorem boundedDecompPA (law:DecompLaw) (n:Nat) (hn:0<n) : BoundedDecomp n := by
  let : Decidable (BoundedDecomp n) := boundedDecompDecision n
  apply Decidable.byContradiction
  intro bad
  apply law n ((nLtIff 0 n).mpr hn)
  intro a hA; apply hA; intro b hB; apply hB
  intro ha rest; apply rest; intro hb rest2; apply rest2
  intro e sf
  have pa := (nLtIff 0 a).mp ha
  have pb := (nLtIff 0 b).mp hb
  have sf' : SquareFreeCF a := fun x hd=>sf x ((nDvdIff (x*x) a).mpr hd)
  have da : a∣n := ⟨b*b,e.symm.trans (Nat.mul_comm (b*b) a)⟩
  have db : b∣n := ⟨b*a,e.symm.trans (Peanlib.Compare.mulAssoc _ _ _)⟩
  exact bad ⟨a,dvdSmaller da (Nat.ne_of_gt hn),b,dvdSmaller db (Nat.ne_of_gt hn),pa,pb,e,sf'⟩

private theorem chooseEmpty {p:Nat→Prop} (h:∃ a ∈ ([]:List Nat),p a) : False := by
  obtain ⟨a,ha,_⟩ := h; cases ha
private theorem chooseTail {p:Nat→Prop} {a:Nat} {l:List Nat} (h:¬p a) (hEx:∃ b ∈ a::l,p b) : ∃ b∈l,p b := by
  obtain ⟨b,hb,hpb⟩ := hEx
  cases hb with
  | head => exact (h hpb).elim
  | tail _ hbl => exact ⟨b,hbl,hpb⟩
def chooseXCF (p:Nat→Prop) (dp:DecidablePred p) : (l:List Nat) → (∃ a∈l,p a) → {a // a∈l ∧ p a}
  | [],hp => (chooseEmpty hp).elim
  | x::xs,hp =>
    let _ : Decidable (p x) := dp x
    if h:p x then ⟨x,List.Mem.head _,h⟩ else
      match chooseXCF p dp xs (chooseTail h hp) with
      | ⟨a,ha⟩ => ⟨a,List.Mem.tail x ha.1,ha.2⟩

def DecompChoice (law:DecompLaw) (n:Nat) (hn:0<n) : {ab:Nat×Nat // DecompBody n ab.1 ab.2} := by
  let P := fun a=>∃ b:Nat,b≤n ∧ DecompBody n a b
  let dp : DecidablePred P := fun a=>boundExists (DecompBody n a) (decompBodyDecision n a) n
  have h : ∃ a∈List.range (n+1),P a := by
    obtain ⟨a,ha,h⟩:=boundedDecompPA law n hn
    exact ⟨a,(cleanRangeMem _ _).mpr (Nat.lt_succ_of_le ha),h⟩
  let a := chooseXCF P dp (List.range (n+1)) h
  have hb : ∃ b∈List.range (n+1),DecompBody n a.val b := by
    obtain ⟨b,hb,h⟩:=a.property.2
    exact ⟨b,(cleanRangeMem _ _).mpr (Nat.lt_succ_of_le hb),h⟩
  let b := chooseXCF (DecompBody n a.val) (decompBodyDecision n a.val) (List.range (n+1)) hb
  exact ⟨(a.val,b.val),b.property.2⟩


end Peanlib.HalfGraphDecomp
#print axioms Peanlib.HalfGraphDecomp.DecompChoice

