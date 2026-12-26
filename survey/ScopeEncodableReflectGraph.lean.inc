namespace Peanlib.EncodeReflect
open Peanlib.SumBasicExact Peanlib.ScopeOptionResidual Peanlib.ScopeBoolDecision
universe u v
def reflectDecodeCF (α:Type u) [Encodable α] (n:Nat) : Option α := (Encodable.decode n).bind (Option.guard fun a=>decide (Encodable.encode a=n))
theorem reflectGuardEqPA (c:Cert) {α:Type u} [Encodable α] (n:Nat) (b a:α) :
    Option.guard (fun a:α=>decide (Encodable.encode a=n)) b=some a ↔ b=a ∧ Encodable.encode a=n := by
  constructor
  · intro h
    by_cases hb:Encodable.encode b=n
    · unfold Option.guard at h
      rw [if_pos ((decTruePA c (Encodable.encode b=n)).mpr hb)] at h
      have e:=oSomeInj c h
      exact ⟨e,e ▸ hb⟩
    · unfold Option.guard at h
      rw [if_neg (fun e=>hb ((decTruePA c (Encodable.encode b=n)).mp e))] at h
      exact False.elim (distinct c (congrArg oTag h))
  · rintro ⟨e,ha⟩;subst b
    unfold Option.guard
    rw [if_pos ((decTruePA c (Encodable.encode a=n)).mpr ha)]
theorem reflectMemPrimePA (c:Cert) {α:Type u} [Encodable α] (n:Nat) (a:α) : reflectDecodeCF α n=some a ↔ Encodable.decode n=some a ∧ Encodable.encode a=n := by
  constructor
  · intro h
    rcases oCases c (Encodable.decode (α:=α) n) with he|⟨b,he⟩
    · unfold reflectDecodeCF at h;rw [he] at h
      exact False.elim (distinct c (congrArg oTag h))
    · unfold reflectDecodeCF at h;rw [he] at h
      obtain ⟨e,ea⟩:=(reflectGuardEqPA c n b a).mp h
      exact ⟨he.trans (congrArg some e),ea⟩
  · rintro ⟨h,e⟩;unfold reflectDecodeCF;rw [h]
    exact (reflectGuardEqPA c n a a).mpr ⟨rfl,e⟩
theorem reflectMemPA (c:Cert) {α:Type u} [Encodable α] (n:Nat) (a:α) : reflectDecodeCF α n=some a ↔ Encodable.encode a=n :=
  (reflectMemPrimePA c n a).trans ⟨fun h=>h.2,fun h=>⟨h ▸ Encodable.encodek a,h⟩⟩
theorem reflectSomePA (c:Cert) {α:Type u} [Encodable α] (n:Nat) : reflectDecodeCF α n≠none ↔ ∃ a:α,Encodable.encode a=n := by
  constructor
  · intro h;rcases oCases c (reflectDecodeCF α n) with e|⟨a,e⟩
    · exact False.elim (h e)
    · exact ⟨a,(reflectMemPA c n a).mp e⟩
  · intro h e;obtain ⟨a,h⟩:=h
    exact distinct c (congrArg oTag (e.symm.trans ((reflectMemPA c n a).mpr h)))
theorem reflectEncodeInjPA (c:Cert) {α:Type u} [Encodable α] {a b:α} (h:Encodable.encode a=Encodable.encode b) : a=b :=
  oSomeInj c ((Encodable.encodek a).symm.trans ((congrArg (Encodable.decode (α:=α)) h).trans (Encodable.encodek b)))
theorem reflectGetDTagPA (c:Cert) {α:Type u} (d:α) (o:Option α) : o.getD d=oRead c d o := by
  rcases oCases c o with h|⟨a,h⟩
  · subst o;rfl
  · subst o;rfl
theorem reflectSurjPA (c:Cert) {α:Type u} [Encodable α] (d:α) : Function.Surjective (fun n=>(Encodable.decode n).getD d) := by
  intro a
  exact ⟨Encodable.encode a,(reflectGetDTagPA c d _).trans ((congrArg (oRead c d) (Encodable.encodek a)).trans (oReadSome c d a))⟩
theorem reflectDenSomePA (c:Cert) {α:Type u} [Denumerable α] (n:Nat) : (Encodable.decode (α:=α) n).isSome := by
  obtain ⟨a,h,_⟩:=Denumerable.decode_inv (α:=α) n
  exact oIsSomePA c _ (congrArg oTag h)
def reflectOfNatCF (c:Cert) {α:Type u} [Denumerable α] (n:Nat) : α := (Encodable.decode n).get (reflectDenSomePA c n)
theorem reflectDenDecodePA (c:Cert) {α:Type u} [Denumerable α] (n:Nat) : Encodable.decode n=some (reflectOfNatCF c (α:=α) n) :=
  (Peanlib.ScopeOptionEquiv.someGetPA c _ (reflectDenSomePA c n)).symm
theorem reflectOfNatEqPA (c:Cert) {α:Type u} [Denumerable α] (n:Nat) (a:α) (h:Encodable.decode n=some a) : reflectOfNatCF c n=a :=
  oSomeInj c ((reflectDenDecodePA c n).symm.trans h)
theorem reflectEncodeOfNatPA (c:Cert) {α:Type u} [Denumerable α] (n:Nat) : Encodable.encode (reflectOfNatCF c (α:=α) n)=n := by
  obtain ⟨a,h,e⟩:=Denumerable.decode_inv (α:=α) n
  exact (congrArg Encodable.encode (reflectOfNatEqPA c n a h)).trans e
end Peanlib.EncodeReflect
