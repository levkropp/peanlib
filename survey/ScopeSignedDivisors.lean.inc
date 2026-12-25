namespace Peanlib.ScopeListSum

def signedDivisors (z : Int) : List Int :=
  let l := divisorNatList z.natAbs
  l.map Int.ofNat ++ l.map (fun n=> -Int.ofNat n)

theorem signedAbsNegCast (n : Nat) : (-Int.ofNat n).natAbs=n := by cases n <;> rfl

theorem signedAbsMul (a b : Int) : (a*b).natAbs=a.natAbs*b.natAbs := by
  cases a with
  | ofNat a =>
    cases b with
    | ofNat b => rfl
    | negSucc b => exact signedAbsNegCast (a*(b+1))
  | negSucc a =>
    cases b with
    | ofNat b => exact signedAbsNegCast ((a+1)*b)
    | negSucc b => rfl

theorem signedAbsZero (z : Int) : z.natAbs=0 ↔ z=0 := by
  cases z with
  | ofNat a => exact ⟨congrArg Int.ofNat,Int.ofNat.inj⟩
  | negSucc a => exact ⟨fun h=>False.elim (Nat.noConfusion h),fun h=>False.elim (Int.noConfusion h)⟩

theorem signedNatAbsDvd (a b : Int) : a∣b ↔ a.natAbs∣b.natAbs := by
  constructor
  · rintro ⟨q,e⟩
    exact ⟨q.natAbs,(congrArg Int.natAbs e).trans (signedAbsMul a q)⟩
  · rintro ⟨q,e⟩
    cases a with
    | ofNat a =>
      cases b with
      | ofNat b => exact ⟨Int.ofNat q,congrArg Int.ofNat e⟩
      | negSucc b =>
        cases q with
        | zero => exact False.elim (Nat.noConfusion (e.trans (Nat.mul_zero a)))
        | succ q => exact ⟨Int.negSucc q,congrArg (fun n=>-Int.ofNat n) e⟩
    | negSucc a =>
      cases b with
      | ofNat b =>
        cases q with
        | zero =>
          have eq : b=0 := e.trans (Nat.mul_zero (a+1))
          subst b
          exact ⟨0, by change 0=(-Int.ofNat ((a+1)*0)); rw [Nat.mul_zero]; rfl⟩
        | succ q => exact ⟨Int.negSucc q,congrArg Int.ofNat e⟩
      | negSucc b => exact ⟨Int.ofNat q,congrArg (fun n=>-Int.ofNat n) e⟩

theorem signedMemAbs (bounds : DivScalarBoundsLaw) (z x : Int) :
    x∈signedDivisors z ↔ x.natAbs∈divisorNatList z.natAbs := by
  unfold signedDivisors
  constructor
  · intro h
    cases genericAppendCases h with
    | inl hm =>
      obtain ⟨d,hd,e⟩ := genericMapOrigin Int.ofNat _ x hm
      exact Eq.mpr (congrArg (fun a=>a∈divisorNatList z.natAbs) (congrArg Int.natAbs e)) hd
    | inr hm =>
      obtain ⟨d,hd,e⟩ := genericMapOrigin (fun n=> -Int.ofNat n) _ x hm
      exact Eq.mpr (congrArg (fun a=>a∈divisorNatList z.natAbs) ((congrArg Int.natAbs e).trans (signedAbsNegCast d))) hd
  · intro h
    have hb := divNatPosBound h
    have nz : z.natAbs≠0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le hb.1 hb.2.1)
    have hm := divScalarBackward bounds z.natAbs x.natAbs hb.2.2 nz
    cases x with
    | ofNat x => exact genericAppendLeft _ (genericMapMember Int.ofNat hm)
    | negSucc x => exact genericAppendRight _ (genericMapMember (fun n=>-Int.ofNat n) hm)

theorem signedDivMemIff (bounds : DivScalarBoundsLaw) (z x : Int) :
    x∈signedDivisors z ↔ x∣z ∧ z≠0 := by
  constructor
  · intro h
    have hm := (signedMemAbs bounds z x).mp h
    have b := divNatPosBound hm
    exact ⟨(signedNatAbsDvd x z).mpr b.2.2,fun e=>Nat.ne_of_gt (Nat.lt_of_lt_of_le b.1 b.2.1) ((signedAbsZero z).mpr e)⟩
  · intro ⟨h,nz⟩
    apply (signedMemAbs bounds z x).mpr
    exact divScalarBackward bounds z.natAbs x.natAbs ((signedNatAbsDvd x z).mp h) (fun e=>nz ((signedAbsZero z).mp e))

def signedMemDec (x : Int) (l : List Int) : Decidable (x∈l) := by
  induction l with
  | nil => exact isFalse (fun h=>by cases h)
  | cons a l ih =>
    cases Int.decEq x a with
    | isTrue e => exact isTrue (Eq.mpr (congrArg (fun t=>t∈a::l) e) (List.Mem.head _))
    | isFalse e =>
      cases ih with
      | isTrue h => exact isTrue (List.Mem.tail _ h)
      | isFalse h => exact isFalse (fun hm=>(genericConsCases hm).elim e h)

def signedDvdDec (a b : Int) : Decidable (a∣b) := by
  cases cleanDvdDec a.natAbs b.natAbs with
  | isTrue h => exact isTrue ((signedNatAbsDvd a b).mpr h)
  | isFalse h => exact isFalse (fun hd=>h ((signedNatAbsDvd a b).mp hd))

theorem signedOneMem (bounds : DivScalarBoundsLaw) (one : OneDvdLaw) (z : Int) (h:z≠0) :
    1∈signedDivisors z :=
  (signedMemAbs bounds z 1).mpr (divScalarOneMem bounds one z.natAbs (fun e=>h ((signedAbsZero z).mp e)))

theorem signedNegOneMem (bounds : DivScalarBoundsLaw) (one : OneDvdLaw) (z : Int) (h:z≠0) :
    -1∈signedDivisors z :=
  (signedMemAbs bounds z (-1)).mpr (divScalarOneMem bounds one z.natAbs (fun e=>h ((signedAbsZero z).mp e)))

theorem signedSelfMem (bounds : DivScalarBoundsLaw) (self : SelfDvdLaw) (z : Int) (h:z≠0) :
    z∈signedDivisors z :=
  (signedMemAbs bounds z z).mpr (divScalarSelfMem bounds self z.natAbs (fun e=>h ((signedAbsZero z).mp e)))

def signedNonemptyDec (l : List Int) : Decidable (∃ x : Int,x∈l) := by
  cases l with
  | nil => exact isFalse (fun ⟨x,h⟩=>by cases h)
  | cons a l => exact isTrue ⟨a,List.Mem.head _⟩

end Peanlib.ScopeListSum
