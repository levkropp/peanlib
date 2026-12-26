import ExactNat
namespace Peanlib.ModCharIntExact
open Peanlib.Compare Peanlib.ModChar Peanlib.ModCharExact
set_option maxRecDepth 4096
theorem shiftRem (m n:Nat) (hm:0<m) : (n+1)%m=((n%m)+1)%m := by
  apply Decidable.byContradiction
  intro deny
  apply Replay.exportedNegative
  intro previous signed
  apply signed
  intro shift nested
  exact deny (shift n m (n/m) (n%m) ((n+1)/m) ((n+1)%m) (((n%m)+1)/m) (((n%m)+1)%m) (splitNat hm n).symm (splitNat hm (n+1)).symm (splitNat hm ((n%m)+1)).symm ((nltIff _ _).mpr (Nat.mod_lt _ hm)) ((nltIff _ _).mpr (Nat.mod_lt _ hm)))
theorem nestedRem (m b n d : Nat) (h:m=b*d) (hm:0<m) (hb:0<b) : n%b=(n%m)%b := by
  apply Decidable.byContradiction
  intro deny
  apply Replay.exportedNegative
  intro previous signed
  apply signed
  intro shift nested
  exact deny (nested n m b (n/m) (n%m) d (n/b) (n%b) ((n%m)/b) ((n%m)%b) h (splitNat hm n).symm (splitNat hb n).symm (splitNat hb (n%m)).symm ((nltIff _ _).mpr (Nat.mod_lt _ hb)) ((nltIff _ _).mpr (Nat.mod_lt _ hb)))
def castI (m : Nat) (a : Int) (hm:0<m) : Fin m := @Fin.intCast m ⟨Nat.ne_of_gt hm⟩ a
def sres (m:Nat) : Int → Nat
 | .ofNat n => n%m
 | .negSucc n => m-(n%m+1)
theorem intModRes (m : Nat) (a : Int) (hm:0<m) : a % (m:Int)=Int.ofNat (sres m a) := by
  cases a with
  | ofNat n => rfl
  | negSucc n =>
    change Int.subNatNat m (n%m+1) = Int.ofNat (m-(n%m+1))
    unfold Int.subNatNat
    rw [subZero (Nat.mod_lt n hm)]
theorem castIRes (m : Nat) (a : Int) (hm : 0<m) (hself:m%m=0) : (castI m a hm).val = sres m a := by
  cases a with
  | ofNat n =>
    rfl
  | negSucc n =>
    change (m-((n+1)%m))%m = m-(n%m+1)
    rw [shiftRem m n hm]
    cases Nat.eq_or_lt_of_le (Nat.mod_lt n hm) with
    | inl h => rw [show n%m+1=m from h,hself,Nat.sub_zero,hself,Nat.sub_self]
    | inr h =>
      have H : n%m+1<m := h
      rw [smallRem m (n%m+1) H,smallRem m (m-(n%m+1)) (Nat.sub_lt hm (Nat.succ_pos _))]
theorem intModVal (m:Nat) (a:Int) (hm:0<m) (hself:m%m=0) : a%(m:Int)=Int.ofNat ((castI m a hm).val) := (intModRes m a hm).trans (congrArg Int.ofNat (castIRes m a hm hself).symm)
theorem castIMod (m:Nat) (a:Int) (hm:0<m) (hself:m%m=0) : castI m a hm=castI m (a%(m:Int)) hm := by
  rw [intModVal m a hm hself]
  apply Fin.ext
  rw [castIRes m (Int.ofNat (castI m a hm).val) hm hself]
  change (castI m a hm).val = ((castI m a hm).val)%m
  exact (smallRem m _ (castI m a hm).isLt).symm
theorem parity4 (a:Int) : (castI 2 a (by decide)).val = ((castI 4 a (by decide)).val)%2 := by
  rw [castIRes 2 a (by decide) rfl,castIRes 4 a (by decide) rfl]
  cases a with
  | ofNat n => exact nestedRem 4 2 n 2 rfl (by decide) (by decide)
  | negSucc n =>
    change 2-(n%2+1) = (4-(n%4+1))%2
    rw [nestedRem 4 2 n 2 rfl (by decide) (by decide)]
    rcases range4 (n%4) (Nat.mod_lt _ (by decide)) with h0 | h1 | h2 | h3
    · rw [h0]
    · rw [h1]
    · rw [h2]
    · rw [h3]
theorem parity8 (a:Int) : (castI 2 a (by decide)).val = ((castI 8 a (by decide)).val)%2 := by
  rw [castIRes 2 a (by decide) rfl,castIRes 8 a (by decide) rfl]
  cases a with
  | ofNat n => exact nestedRem 8 2 n 4 rfl (by decide) (by decide)
  | negSucc n =>
    change 2-(n%2+1) = (8-(n%8+1))%2
    rw [nestedRem 8 2 n 4 rfl (by decide) (by decide)]
    rcases range8 (n%8) (Nat.mod_lt _ (by decide)) with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
    · rw [h0]
    · rw [h1]
    · rw [h2]
    · rw [h3]
    · rw [h4]
    · rw [h5]
    · rw [h6]
    · rw [h7]
theorem nested84 (a:Int) : (castI 4 a (by decide)).val = ((castI 8 a (by decide)).val)%4 := by
  rw [castIRes 4 a (by decide) rfl,castIRes 8 a (by decide) rfl]
  cases a with
  | ofNat n => exact nestedRem 8 4 n 2 rfl (by decide) (by decide)
  | negSucc n =>
    change 4-(n%4+1) = (8-(n%8+1))%4
    rw [nestedRem 8 4 n 2 rfl (by decide) (by decide)]
    rcases range8 (n%8) (Nat.mod_lt _ (by decide)) with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
    · rw [h0]
    · rw [h1]
    · rw [h2]
    · rw [h3]
    · rw [h4]
    · rw [h5]
    · rw [h6]
    · rw [h7]
theorem char4IntMod : ∀ n:Int, char4 (castI 4 n (by decide)) = char4 (castI 4 (n%4) (by decide)) := fun n => congrArg char4 (castIMod 4 n (by decide) rfl)
theorem char4IntIf : ∀ n:Int, char4 (castI 4 n (by decide)) = if n%2=0 then 0 else if n%4=1 then 1 else -1 := by
  intro n
  have e2 : n % (2:Int) = Int.ofNat ((castI 2 n (by decide)).val) := intModVal 2 n (by decide) rfl
  have eM : n % (4:Int) = Int.ofNat ((castI 4 n (by decide)).val) := intModVal 4 n (by decide) rfl
  rw [e2,eM,parity4 n]
  rcases range4 (castI 4 n (by decide)).val (castI 4 n (by decide)).isLt with h0 | h1 | h2 | h3
  · have E : castI 4 n (by decide) = (⟨0, by decide⟩ : Fin 4) := Fin.ext h0
    rw [E]
    rfl
  · have E : castI 4 n (by decide) = (⟨1, by decide⟩ : Fin 4) := Fin.ext h1
    rw [E]
    rfl
  · have E : castI 4 n (by decide) = (⟨2, by decide⟩ : Fin 4) := Fin.ext h2
    rw [E]
    rfl
  · have E : castI 4 n (by decide) = (⟨3, by decide⟩ : Fin 4) := Fin.ext h3
    rw [E]
    rfl
theorem char4Int1 : ∀ {n:Int}, n%4=1 → char4 (castI 4 n (by decide))=1 := by
  intro n h
  have H : (castI 4 n (by decide)).val = 1 := Int.ofNat.inj ((intModVal 4 n (by decide) rfl).symm.trans h)
  have E : castI 4 n (by decide) = (⟨1, by decide⟩ : Fin 4) := Fin.ext H
  rw [E]
  rfl
theorem char4Int3 : ∀ {n:Int}, n%4=3 → char4 (castI 4 n (by decide))=-1 := by
  intro n h
  have H : (castI 4 n (by decide)).val = 3 := Int.ofNat.inj ((intModVal 4 n (by decide) rfl).symm.trans h)
  have E : castI 4 n (by decide) = (⟨3, by decide⟩ : Fin 4) := Fin.ext H
  rw [E]
  rfl
theorem char8IntMod : ∀ n:Int, char8 (castI 8 n (by decide)) = char8 (castI 8 (n%8) (by decide)) := fun n => congrArg char8 (castIMod 8 n (by decide) rfl)
theorem char8IntIf : ∀ n:Int, char8 (castI 8 n (by decide)) = if n%2=0 then 0 else if n%8=1 ∨ n%8=7 then 1 else -1 := by
  intro n
  have e2 : n % (2:Int) = Int.ofNat ((castI 2 n (by decide)).val) := intModVal 2 n (by decide) rfl
  have eM : n % (8:Int) = Int.ofNat ((castI 8 n (by decide)).val) := intModVal 8 n (by decide) rfl
  rw [e2,eM,parity8 n]
  rcases range8 (castI 8 n (by decide)).val (castI 8 n (by decide)).isLt with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · have E : castI 8 n (by decide) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h0
    rw [E]
    rfl
  · have E : castI 8 n (by decide) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h1
    rw [E]
    rfl
  · have E : castI 8 n (by decide) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h2
    rw [E]
    rfl
  · have E : castI 8 n (by decide) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h3
    rw [E]
    rfl
  · have E : castI 8 n (by decide) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h4
    rw [E]
    rfl
  · have E : castI 8 n (by decide) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h5
    rw [E]
    rfl
  · have E : castI 8 n (by decide) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h6
    rw [E]
    rfl
  · have E : castI 8 n (by decide) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h7
    rw [E]
    rfl
theorem char8pIntIf : ∀ n:Int, char8p (castI 8 n (by decide)) = if n%2=0 then 0 else if n%8=1 ∨ n%8=3 then 1 else -1 := by
  intro n
  have e2 : n % (2:Int) = Int.ofNat ((castI 2 n (by decide)).val) := intModVal 2 n (by decide) rfl
  have eM : n % (8:Int) = Int.ofNat ((castI 8 n (by decide)).val) := intModVal 8 n (by decide) rfl
  rw [e2,eM,parity8 n]
  rcases range8 (castI 8 n (by decide)).val (castI 8 n (by decide)).isLt with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · have E : castI 8 n (by decide) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h0
    rw [E]
    rfl
  · have E : castI 8 n (by decide) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h1
    rw [E]
    rfl
  · have E : castI 8 n (by decide) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h2
    rw [E]
    rfl
  · have E : castI 8 n (by decide) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h3
    rw [E]
    rfl
  · have E : castI 8 n (by decide) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h4
    rw [E]
    rfl
  · have E : castI 8 n (by decide) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h5
    rw [E]
    rfl
  · have E : castI 8 n (by decide) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h6
    rw [E]
    rfl
  · have E : castI 8 n (by decide) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h7
    rw [E]
    rfl
theorem productFinite : ∀ a : ZMod 8, char8p a = char4 (castN 4 a.val (by decide)) * char8 a := by
  intro a
  change Fin 8 at a
  rcases range8 a.val a.isLt with h0|h1|h2|h3|h4|h5|h6|h7
  · have E : a=(⟨0, by decide⟩ : Fin 8) := Fin.ext h0
    rw [E]
    rfl
  · have E : a=(⟨1, by decide⟩ : Fin 8) := Fin.ext h1
    rw [E]
    rfl
  · have E : a=(⟨2, by decide⟩ : Fin 8) := Fin.ext h2
    rw [E]
    rfl
  · have E : a=(⟨3, by decide⟩ : Fin 8) := Fin.ext h3
    rw [E]
    rfl
  · have E : a=(⟨4, by decide⟩ : Fin 8) := Fin.ext h4
    rw [E]
    rfl
  · have E : a=(⟨5, by decide⟩ : Fin 8) := Fin.ext h5
    rw [E]
    rfl
  · have E : a=(⟨6, by decide⟩ : Fin 8) := Fin.ext h6
    rw [E]
    rfl
  · have E : a=(⟨7, by decide⟩ : Fin 8) := Fin.ext h7
    rw [E]
    rfl
theorem productInt : ∀ a : Int, char8p (castI 8 a (by decide)) = char4 (castI 4 a (by decide)) * char8 (castI 8 a (by decide)) := by
  intro a
  have E : castI 4 a (by decide) = castN 4 (castI 8 a (by decide)).val (by decide) := Fin.ext (nested84 a)
  rw [E]
  exact productFinite (castI 8 a (by decide))
end Peanlib.ModCharIntExact
#print axioms Peanlib.ModCharIntExact.shiftRem
#print axioms Peanlib.ModCharIntExact.nestedRem
#print axioms Peanlib.ModCharIntExact.intModRes
#print axioms Peanlib.ModCharIntExact.castIRes
#print axioms Peanlib.ModCharIntExact.intModVal
#print axioms Peanlib.ModCharIntExact.castIMod
#print axioms Peanlib.ModCharIntExact.parity4
#print axioms Peanlib.ModCharIntExact.parity8
#print axioms Peanlib.ModCharIntExact.nested84
#print axioms Peanlib.ModCharIntExact.char4IntMod
#print axioms Peanlib.ModCharIntExact.char8IntMod
#print axioms Peanlib.ModCharIntExact.char4IntIf
#print axioms Peanlib.ModCharIntExact.char8IntIf
#print axioms Peanlib.ModCharIntExact.char8pIntIf
#print axioms Peanlib.ModCharIntExact.char4Int1
#print axioms Peanlib.ModCharIntExact.char4Int3
#print axioms Peanlib.ModCharIntExact.productFinite
#print axioms Peanlib.ModCharIntExact.productInt
