import Replay
import NNRatCoreSupport
import SignedEncoding
import IntSemantic
import Mathlib.Algebra.Star.Rat
namespace Peanlib.CloudConcreteStar
open Peanlib.Compare Peanlib.RatCoreBridge Peanlib.SignedEncoding
abbrev NatLaw := ∀ a:Nat,a=a
abbrev IntLaw := ∀ p n:Nat,Eqv ⟨p,n⟩ ⟨p,n⟩
abbrev RatLaw := ∀ p n d:Nat,nPair (Eqv ⟨p,n⟩ ⟨p,n⟩) (d=d)
theorem bundle : nPair NatLaw (nPair IntLaw RatLaw) := Replay.exportedNegative
theorem eqNat (a:Nat) : a=a := Decidable.byContradiction (fun no=>bundle (fun l _=>no (l a)))
theorem eqInt (a:Int) : a=a := by
 let c:=encode a
 have hx:decode c=a:=decode_encode a
 exact Decidable.byContradiction (fun no=>bundle (fun _ rest=>rest (fun l _=>no (hx ▸ ((eqv_iff c c).mp (l c.pos c.neg))))))
theorem eqRat (a:Rat) : a=a := by
 let c:=encode a.num
 have hx:decode c=a.num:=decode_encode a.num
 have hn:a.num=a.num := Decidable.byContradiction (fun no=>bundle (fun _ rest=>rest (fun _ r=>r c.pos c.neg a.den (fun l _=>no (hx ▸ ((eqv_iff c c).mp l))))))
 have hd:a.den=a.den := Decidable.byContradiction (fun no=>bundle (fun _ rest=>rest (fun _ r=>r c.pos c.neg a.den (fun _ d=>no d))))
 exact ratFields hn hd
theorem exactNat : @TrivialStar Nat ⟨id⟩ := ⟨eqNat⟩
theorem exactInt : @TrivialStar Int ⟨id⟩ := ⟨eqInt⟩
theorem exactRat : @TrivialStar Rat ⟨id⟩ := ⟨eqRat⟩
#print axioms exactNat
#print axioms exactInt
#print axioms exactRat
end Peanlib.CloudConcreteStar
