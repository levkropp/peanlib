namespace Peanlib.PartrecConst
open Peanlib.ScopeListSum
open Nat.Partrec.Code
abbrev R (x y:Nat) := NPair (NLt 1 x→y=4*(x*x)+10) (NLe x 1→y=4*x+14)
abbrev Rule (a b n:Nat) := ∀ i x y,NLt i n→Cell a b i x→R x y→Cell a b (i+1) y
abbrev G (n z:Nat) := NEx fun a=>NEx fun b=>NPair (Cell a b 0 0) (NPair (Rule a b n) (Cell a b n z))
abbrev Cert := type_of% Replay.exportedNegative
def enc (n:Nat) := encodeCode (Nat.Partrec.Code.const n)
theorem stepNative (n:Nat) : R (enc n) (enc (n+1)) := by
  intro reject
  apply reject
  · intro h
    change 2*(2*Nat.pair 1 (enc n)+1)+4=4*(enc n*enc n)+10
    unfold Nat.pair
    rw [if_pos ((nLtIff _ _).mp h)]
    rw [Nat.mul_add 2 (enc n*enc n) 1, Nat.mul_add 2 (2*(enc n*enc n)+2*1) 1,
        Nat.mul_add 2 (2*(enc n*enc n)) (2*1), ←mulAssoc 2 2 (enc n*enc n), Nat.add_assoc,Nat.add_assoc]
  · intro h
    change 2*(2*Nat.pair 1 (enc n)+1)+4=4*enc n+14
    unfold Nat.pair
    rw [if_neg (Nat.not_lt_of_ge ((nLeIff _ _).mp h))]
    change 2*(2*(2+enc n)+1)+4=4*enc n+14
    rw [Nat.mul_add 2 2 (enc n), Nat.mul_add 2 (2*2+2*enc n) 1,
        Nat.mul_add 2 (2*2) (2*enc n), ←mulAssoc 2 2 (enc n)]
    change 8+4*enc n+2+4=4*enc n+14
    rw [Nat.add_comm 8 (4*enc n),Nat.add_assoc,Nat.add_assoc]

theorem graphRead {n z:Nat} (h:G n z) : z=enc n := by
  apply Decidable.byContradiction
  intro bad
  apply h
  intro a ha
  apply ha
  intro b hb
  apply hb
  intro zero rest
  apply rest
  intro step last
  have reach (i:Nat) (hi:i≤n) : Cell a b i (enc i) := by
    induction i with
    | zero => exact zero
    | succ i ih =>
      exact step i _ _ ((nLtIff _ _).mpr hi) (ih (Nat.le_of_lt hi)) (stepNative i)
  exact bad (cellUnique last (reach n (Nat.le_refl _)))

theorem nativeGraph (total:∀ n,NEx (G n)) (n:Nat) : G n (enc n) :=
  fun no=> total n fun z p=> (graphRead p ▸ p : G n (enc n)) no

theorem injPA (c:Cert) {n m:Nat} (h:Nat.Partrec.Code.const n=Nat.Partrec.Code.const m) : n=m := by
  apply Decidable.byContradiction
  intro bad
  apply c
  intro total inj
  have he:enc n=enc m := congrArg encodeCode h
  exact bad (inj n m (enc n) (nativeGraph total n) (he.symm ▸ nativeGraph total m))
def firstComp (c:Nat.Partrec.Code) : Nat.Partrec.Code :=
  Nat.Partrec.Code.casesOn c .zero .zero .zero .zero (fun _ _=>.zero) (fun a _=>a) (fun _ _=>.zero) (fun _=>.zero)
def secondComp (c:Nat.Partrec.Code) : Nat.Partrec.Code :=
  Nat.Partrec.Code.casesOn c .zero .zero .zero .zero (fun _ _=>.zero) (fun _ b=>b) (fun _ _=>.zero) (fun _=>.zero)
def firstPair (c:Nat.Partrec.Code) : Nat.Partrec.Code :=
  Nat.Partrec.Code.casesOn c .zero .zero .zero .zero (fun a _=>a) (fun _ _=>.zero) (fun _ _=>.zero) (fun _=>.zero)

theorem curryInjPA (cert:Cert) {a b:Nat.Partrec.Code} {n m:Nat}
    (h:Nat.Partrec.Code.curry a n=Nat.Partrec.Code.curry b m) : a=b ∧ n=m :=
  ⟨congrArg firstComp h,injPA cert (congrArg (fun c=>firstPair (secondComp c)) h)⟩
end Peanlib.PartrecConst
