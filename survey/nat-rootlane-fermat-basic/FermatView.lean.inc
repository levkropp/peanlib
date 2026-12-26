namespace Peanlib.FermatView
open Peanlib.Compare

def fermatVal (n : Nat) : Nat := Nat.pow 2 (Nat.pow 2 n)+1

abbrev FermatGraph (n f : Nat) :=
  nEx fun a => nEx fun p => nPair (nTrace (fun _ x=>x*2) n a)
    (nPair (nTrace (fun _ x=>x*2) a p) (f=p+1))

abbrev TotalPower : Prop := ∀ a n, nEx (nTrace (fun _ x=>x*a) n)

theorem powerTotal : TotalPower := by
  intro a n deny
  apply Replay.exportedNegative
  intro total remaining
  exact total a n deny

theorem fermatGraph (n : Nat) : FermatGraph n (fermatVal n) := by
  intro no
  apply no (Nat.pow 2 n)
  intro no'
  apply no' (Nat.pow 2 (Nat.pow 2 n))
  intro deny
  apply deny ((nPowerIff powerTotal 2 n _).mpr rfl)
  intro deny'
  exact deny' ((nPowerIff powerTotal 2 (Nat.pow 2 n) _).mpr rfl) rfl

theorem squareView (u : Nat) : Nat.pow u 2=u*u :=
  congrArg (fun x=>x*u) (Nat.one_mul u)

end Peanlib.FermatView
