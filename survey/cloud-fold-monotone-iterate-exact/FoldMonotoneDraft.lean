import CastMapPrimePort
import Mathlib.Order.Monotone.Basic
namespace Peanlib.CloudFoldMonotone
open Peanlib.CloudNatCastMapPrime
universe u v
private theorem finiteList {T:Type u} (P:List T→Prop) (h0:P []) (hs:∀ x l,P l→P (x::l)) (l:List T) : P l := by
  refine propagate (fun n=>∀ l:List T,l.length=n→P l) ?_ ?_ l.length l rfl
  · intro l h
    cases l with
    | nil=>exact h0
    | cons x t=>exact False.elim (Nat.noConfusion h)
  · intro n ih l h
    cases l with
    | nil=>exact False.elim (Nat.noConfusion h)
    | cons x t=>exact hs x t (ih t (Nat.succ.inj h))
variable {A:Type u} {B:Type v}
theorem foldlMono [Preorder A] {f:A→B→A} (H:∀ b,Monotone (fun a=>f a b)) (l:List B) :
    Monotone (fun a=>l.foldl f a) := by
  refine finiteList (fun l=>Monotone (fun a=>l.foldl f a)) ?_ ?_ l
  · exact fun _ _ h=>h
  · intro x t ih a b h
    exact ih (H x h)
theorem foldrMono [Preorder B] {f:A→B→B} (H:∀ a,Monotone (f a)) (l:List A) :
    Monotone (fun b=>l.foldr f b) := by
  refine finiteList (fun l=>Monotone (fun b=>l.foldr f b)) ?_ ?_ l
  · exact fun _ _ h=>h
  · intro x t ih a b h
    exact H x (ih h)
theorem foldlStrict [Preorder A] {f:A→B→A} (H:∀ b,StrictMono (fun a=>f a b)) (l:List B) :
    StrictMono (fun a=>l.foldl f a) := by
  refine finiteList (fun l=>StrictMono (fun a=>l.foldl f a)) ?_ ?_ l
  · exact fun _ _ h=>h
  · intro x t ih a b h
    exact ih (H x h)
theorem foldrStrict [Preorder B] {f:A→B→B} (H:∀ a,StrictMono (f a)) (l:List A) :
    StrictMono (fun b=>l.foldr f b) := by
  refine finiteList (fun l=>StrictMono (fun b=>l.foldr f b)) ?_ ?_ l
  · exact fun _ _ h=>h
  · intro x t ih a b h
    exact H x (ih h)
theorem iterateMono [Preorder A] {f:A→A} (hf:Monotone f) (n:Nat) : Monotone f^[n] :=
  propagate (fun j=>Monotone f^[j]) (fun _ _ h=>h) (fun _ ih _ _ h=>ih (hf h)) n
theorem iterateStrict [Preorder A] {f:A→A} (hf:StrictMono f) (n:Nat) : StrictMono f^[n] :=
  propagate (fun j=>StrictMono f^[j]) (fun _ _ h=>h) (fun _ ih _ _ h=>ih (hf h)) n
end Peanlib.CloudFoldMonotone
