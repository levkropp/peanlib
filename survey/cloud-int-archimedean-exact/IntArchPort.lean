import WordPort
import CleanSignedClasses
import Mathlib.Algebra.Order.Archimedean.Basic
namespace Peanlib.CloudIntArch
open Peanlib.CloudNatCastMapPrime Peanlib.SignedEncoding Peanlib.CleanSignedClasses
local instance (priority:=4000) cleanACM : AddCommMonoid Int := Peanlib.CleanSignedClasses.addComm
local instance (priority:=4000) cleanP : PartialOrder Int where
  toPreorder := Peanlib.CleanSignedClasses.preorder
  le_antisymm := by
    intro x y h k
    let a:=encode x
    let b:=encode y
    have hx : decode a=x:=decode_encode x
    have hy : decode b=y:=decode_encode y
    have h1:Le a b := (le_iff a b).mpr (hx.symm ▸ hy.symm ▸ h)
    have h2:Le b a := (le_iff b a).mpr (hy.symm ▸ hx.symm ▸ k)
    change b.pos+a.neg≤b.neg+a.pos at h2
    have h3:a.neg+b.pos≤a.pos+b.neg := (Nat.add_comm b.pos a.neg) ▸ (Nat.add_comm b.neg a.pos) ▸ h2
    have e:Eqv a b := Nat.le_antisymm h1 h3
    exact hx ▸ hy ▸ ((eqv_iff _ _).mp e)
local instance (priority:=4000) cleanPre : Preorder Int := cleanP.toPreorder
local instance (priority:=4000) cleanLE : LE Int := cleanPre.toLE
local instance (priority:=4000) cleanLT : LT Int := cleanPre.toLT
private theorem mulBound (n m:Nat) (hm:0<m) : n≤n*m := by
  refine propagate (fun n=>n≤n*m) ?_ ?_ n
  · rw [Nat.zero_mul]
  · intro k ih;rw [Nat.succ_mul];exact Nat.add_le_add ih hm
theorem intArch : Archimedean Int := ⟨by
  intro x y hy
  cases x with
  | ofNat n =>
    cases y with
    | ofNat m =>
      have h : decode (encode 0)<decode (encode (Int.ofNat m)):=by rw [decode_encode,decode_encode];exact hy
      have hm':=(rawLtIff (encode 0) (encode (Int.ofNat m))).mpr h
      change 0+0<0+m at hm'
      rw [Nat.zero_add,Nat.zero_add] at hm'
      have hm:0<m:=hm'
      refine ⟨n,?_⟩
      change Int.ofNat n ≤ Int.ofNat (n*m)
      have hraw:Le (encode (Int.ofNat n)) (encode (Int.ofNat (n*m))):=by
        change n+0≤0+(n*m)
        rw [Nat.add_zero,Nat.zero_add]
        exact mulBound n m hm
      have h:=(le_iff _ _).mp hraw
      rw [decode_encode,decode_encode] at h
      exact h
    | negSucc m=>
      have h:decode (encode 0)<decode (encode (Int.negSucc m)):=by rw [decode_encode,decode_encode];exact hy
      have h':=(rawLtIff (encode 0) (encode (Int.negSucc m))).mpr h
      change 0+(m+1)<0+0 at h'
      rw [Nat.zero_add] at h'
      exact False.elim (Nat.not_lt_zero _ h')
  | negSucc n =>
    refine ⟨0,?_⟩
    change Int.negSucc n≤Int.mul (Int.ofNat 0) y
    have e:=zeroMulCF y
    change Int.mul (Int.ofNat 0) y=Int.ofNat 0 at e
    rw [e]
    have hraw:Le (encode (Int.negSucc n)) (encode (Int.ofNat 0)):=by
      change 0+0≤(n+1)+0
      exact Nat.zero_le _
    have h:=(le_iff _ _).mp hraw
    rw [decode_encode,decode_encode] at h
    exact h⟩
end Peanlib.CloudIntArch
