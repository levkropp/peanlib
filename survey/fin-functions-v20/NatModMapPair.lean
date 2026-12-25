import NatModMapList
namespace Peanlib.NatModMapPair
open Peanlib.FinTableBase
open Peanlib.NatModList hiding Cert
abbrev PairInput (a b e f n m:Nat) := ∀ i x y,NLt i n→Cell a b i x→Cell e f i y→ModRel m x y
abbrev PairLaw (op:Nat→Nat→Nat) (start:Nat) := ∀ a b c d e f g h n m,Steps op a b c d n→Steps op e f g h n→
  Cell c d 0 start→Cell g h 0 start→PairInput a b e f n m→∀ k y z,NLe k n→Cell c d k y→Cell g h k z→ModRel m y z
abbrev Cert := NPair AppendLaw (NPair (PairLaw Nat.add 0) (PairLaw Nat.mul 1))
theorem append (cert:Cert) : AppendLaw := fun a b n y no=>cert (fun h _=>h a b n y no)
theorem sumLaw (cert:Cert) : PairLaw Nat.add 0 :=
  fun a b c d e f g h n m s1 s2 i1 i2 inp k y z hk hy hz no=>cert (fun _ q=>q (fun law _=>law a b c d e f g h n m s1 s2 i1 i2 inp k y z hk hy hz no))
theorem prodLaw (cert:Cert) : PairLaw Nat.mul 1 :=
  fun a b c d e f g h n m s1 s2 i1 i2 inp k y z hk hy hz no=>cert (fun _ q=>q (fun _ law=>law a b c d e f g h n m s1 s2 i1 i2 inp k y z hk hy hz no))
theorem mapLength {α:Type u} (f:α→Nat) (l:List α) : (l.map f).length=l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg Nat.succ ih
theorem readMapPair {α:Type u} (f g:α→Nat) (l:List α) (i:Nat) (hi:i<l.length) :
    ∃ a∈l,readNat (l.map f) i=f a ∧ readNat (l.map g) i=g a := by
  induction l generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih =>
    cases i with
    | zero => exact ⟨a,.head _,rfl,rfl⟩
    | succ i =>
      obtain ⟨b,hb,ef,eg⟩ := ih i (Nat.lt_of_succ_lt_succ hi)
      exact ⟨b,.tail a hb,ef,eg⟩
theorem mapSteps {α:Type u} (op:Nat→Nat→Nat) (start:Nat) (f:α→Nat) (l:List α) {a b c d:Nat}
    (t:Table a b l.length (readNat (l.map f))) (u:Table c d (l.length+1) (scan op (l.map f) start)) :
    Steps op a b c d l.length := by
  have e := mapLength f l
  have t' := Eq.mpr (congrArg (fun z=>Table a b z (readNat (l.map f))) e) t
  have u' := Eq.mpr (congrArg (fun z=>Table c d (z+1) (scan op (l.map f) start)) e) u
  exact Eq.mp (congrArg (Steps op a b c d) e) (stepCode op (l.map f) start t' u')
theorem pairCode {α:Type u} (m:Nat) (f g:α→Nat) (l:List α) {a b e f':Nat}
    (t:Table a b l.length (readNat (l.map f))) (u:Table e f' l.length (readNat (l.map g)))
    (h:∀x∈l,Nat.ModEq m (f x) (g x)) : PairInput a b e f' l.length m := by
  intro i x y hi hx hy
  obtain ⟨a',ha,ef,eg⟩ := readMapPair f g l i ((nLtIff _ _).mp hi)
  have ex := (cellUnique hx (t i hi)).trans ef
  have ey := (cellUnique hy (u i hi)).trans eg
  exact Eq.mpr (congrArg₂ (ModRel m) ex ey) ((Peanlib.Compare.nModEqIff m _ _).mpr (h a' ha))
theorem foldPair {α:Type u} (cert:Cert) (op:Nat→Nat→Nat) (start m:Nat) (l:List α) (f g:α→Nat)
    (law:PairLaw op start) (h:∀x∈l,Nat.ModEq m (f x) (g x)) :
    Nat.ModEq m (scan op (l.map f) start l.length) (scan op (l.map g) start l.length) := by
  apply (Peanlib.Compare.nModEqIff m _ _).mp
  intro no
  let F := readNat (l.map f)
  let G := readNat (l.map g)
  let S := scan op (l.map f) start
  let T := scan op (l.map g) start
  apply tableExists (append cert) F l.length
  intro a ha
  apply ha
  intro b tf
  apply tableExists (append cert) S (l.length+1)
  intro c hc
  apply hc
  intro d ts
  apply tableExists (append cert) G l.length
  intro e he
  apply he
  intro f' tg
  apply tableExists (append cert) T (l.length+1)
  intro g' hg
  apply hg
  intro h' tt
  exact law a b c d e f' g' h' l.length m (mapSteps op start f l tf ts) (mapSteps op start g l tg tt)
    (ts 0 ((nLtIff _ _).mpr (Nat.succ_pos _))) (tt 0 ((nLtIff _ _).mpr (Nat.succ_pos _)))
    (pairCode m f g l tf tg h) l.length _ _ ((nLeIff _ _).mpr (Nat.le_refl _))
    (ts l.length ((nLtIff _ _).mpr (Nat.lt_succ_self _))) (tt l.length ((nLtIff _ _).mpr (Nat.lt_succ_self _))) no
theorem sumMap (cert:Cert) {α:Type u} (m:Nat) (l:List α) (f g:α→Nat)
    (h:∀x∈l,Nat.ModEq m (f x) (g x)) : Nat.ModEq m (sumNat (l.map f)) (sumNat (l.map g)) := by
  have ef := (congrArg (scan Nat.add (l.map f) 0) (mapLength f l).symm).trans ((scanSumEnd (l.map f) 0).trans (Nat.zero_add _))
  have eg := (congrArg (scan Nat.add (l.map g) 0) (mapLength g l).symm).trans ((scanSumEnd (l.map g) 0).trans (Nat.zero_add _))
  exact Eq.mp (congrArg₂ (Nat.ModEq m) ef eg) (foldPair cert Nat.add 0 m l f g (sumLaw cert) h)
theorem prodMap (cert:Cert) {α:Type u} (m:Nat) (l:List α) (f g:α→Nat)
    (h:∀x∈l,Nat.ModEq m (f x) (g x)) : Nat.ModEq m (prodNat (l.map f)) (prodNat (l.map g)) := by
  have ef := (congrArg (scan Nat.mul (l.map f) 1) (mapLength f l).symm).trans ((scanProdEnd (l.map f) 1).trans (Nat.one_mul _))
  have eg := (congrArg (scan Nat.mul (l.map g) 1) (mapLength g l).symm).trans ((scanProdEnd (l.map g) 1).trans (Nat.one_mul _))
  exact Eq.mp (congrArg₂ (Nat.ModEq m) ef eg) (foldPair cert Nat.mul 1 m l f g (prodLaw cert) h)
end Peanlib.NatModMapPair
#print axioms Peanlib.NatModMapPair.append
#print axioms Peanlib.NatModMapPair.sumLaw
#print axioms Peanlib.NatModMapPair.prodLaw
#print axioms Peanlib.NatModMapPair.mapLength
#print axioms Peanlib.NatModMapPair.readMapPair
#print axioms Peanlib.NatModMapPair.mapSteps
#print axioms Peanlib.NatModMapPair.pairCode
#print axioms Peanlib.NatModMapPair.foldPair
#print axioms Peanlib.NatModMapPair.sumMap
#print axioms Peanlib.NatModMapPair.prodMap
