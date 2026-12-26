namespace Peanlib.QuiverPath
open Quiver
universe u v
variable {V:Type u} [Quiver.{v} V]

theorem lenComp (c:Cert) {a b d:V} (p:Path a b) (q:Path b d) :
    (p.comp q).length=p.length+q.length := by
  induction q with
  | nil=>rfl
  | cons q e ih=>
    change (p.comp q).length+1=p.length+(q.length+1)
    exact (congrArg Nat.succ ih).trans (addStep c _ _).symm

theorem nilNeCons (c:Cert) {a b:V} (p:Path a b) (e:b ⟶ a) : Path.nil≠p.cons e :=
  fun h=>succNZ c _ (congrArg Path.length h).symm

theorem zeroEndpoint (c:Cert) {a b:V} (p:Path a b) (h:p.length=0) : a=b := by
  cases p with
  | nil=>rfl
  | cons p e=>exact False.elim (succNZ c _ h)

theorem zeroNil (c:Cert) {a:V} (p:Path a a) (h:p.length=0) : p=Path.nil := by
  cases p with
  | nil=>rfl
  | cons p e=>exact False.elim (succNZ c _ h)

theorem nilIff (c:Cert) {a:V} (p:Path a a) : p.length=0↔p=Path.nil :=
  ⟨zeroNil c p,fun h=>congrArg Path.length h⟩

theorem compInj (c:Cert) {a b d:V} {p1 p2:Path a b} {q1 q2:Path b d}
    (hq:q1.length=q2.length) : p1.comp q1=p2.comp q2↔p1=p2∧q1=q2 := by
  constructor
  · intro h
    induction q1 with
    | nil=>
      cases q2 with
      | nil=>exact ⟨h,rfl⟩
      | cons q2 e=>exact False.elim (succNZ c _ hq.symm)
    | cons q1 e ih=>
      cases q2 with
      | nil=>exact False.elim (succNZ c _ hq)
      | cons q2 f=>
        change ((p1.comp q1).cons e)=((p2.comp q2).cons f) at h
        obtain ⟨he,hp,hf⟩:=Path.cons.inj h
        subst he
        have hs:e=f:=eq_of_heq hf
        have hp':p1.comp q1=p2.comp q2:=eq_of_heq hp
        obtain ⟨h1,h2⟩:=ih (Nat.succ.inj hq) hp'
        exact ⟨h1,by rw [h2,hs]⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem compInjLeftLen (c:Cert) {a b d:V} {p1 p2:Path a b} {q1 q2:Path b d}
    (hp:p1.length=p2.length) : p1.comp q1=p2.comp q2↔p1=p2∧q1=q2 := by
  constructor
  · intro h
    have hl: p1.length+q1.length=p2.length+q2.length:=(lenComp c p1 q1).symm.trans ((congrArg Path.length h).trans (lenComp c p2 q2))
    rw [hp] at hl
    exact (compInj c (addCancel c hl)).mp h
  · rintro ⟨rfl,rfl⟩
    rfl

theorem compInjLeft (c:Cert) {a b d:V} (q:Path b d) : Function.Injective (fun p:Path a b=>p.comp q) :=
  fun _ _ h=>((compInj c rfl).mp h).1

theorem compInjRight (c:Cert) {a b d:V} (p:Path a b) : Function.Injective (p.comp : Path b d → Path a d) :=
  fun _ _ h=>((compInjLeftLen c rfl).mp h).2

theorem compInjLeftIff (c:Cert) {a b d:V} {p1 p2:Path a b} {q:Path b d} :
    p1.comp q=p2.comp q↔p1=p2 :=
  ⟨fun h=>compInjLeft c q h,fun h=>congrArg (fun p:Path a b=>p.comp q) h⟩

theorem compInjRightIff (c:Cert) {a b d:V} {p:Path a b} {q1 q2:Path b d} :
    p.comp q1=p.comp q2↔q1=q2 :=
  ⟨fun h=>compInjRight c p h,fun h=>congrArg (p.comp : Path b d→Path a d) h⟩

theorem decomposeFirst (c:Cert) {a b:V} (p:Path a b) {n:Nat} (h:p.length=n+1) :
    ∃ (v:V) (e:a ⟶ v) (q:Path v b) (_:q.length=n),p=e.toPath.comp q := by
  induction p generalizing n with
  | nil=>exact False.elim (succNZ c n h.symm)
  | @cons d b p e ih=>
    cases n with
    | zero=>
      have hp:p.length=0:=Nat.succ.inj h
      have ed:a=d:=zeroEndpoint c p hp
      subst d
      have eq:p=Path.nil:=zeroNil c p hp
      subst p
      exact ⟨b,e,Path.nil,rfl,rfl⟩
    | succ n=>
      obtain ⟨v,f,q,hq,hp⟩:=ih (Nat.succ.inj h)
      exact ⟨v,f,q.cons e,congrArg Nat.succ hq,congrArg (fun p=>p.cons e) hp⟩

theorem nonzeroFirst (c:Cert) {a b:V} (p:Path a b) : p.length≠0↔
    ∃ (v:V) (e:a ⟶ v) (q:Path v b),p=e.toPath.comp q∧p.length=q.length+1 := by
  constructor
  · intro h
    obtain ⟨v,e,q,hq,hp⟩:=decomposeFirst c p (predPA c h)
    exact ⟨v,e,q,hp,(predPA c h).trans (congrArg Nat.succ hq).symm⟩
  · rintro ⟨v,e,q,hp,hs⟩
    exact hs ▸ succNZ c _

theorem nonzeroLast (c:Cert) {a b:V} (p:Path a b) : p.length≠0↔∃ (v:V) (q:Path a v) (e:v ⟶ b),p=q.cons e := by
  constructor
  · intro h
    cases p with
    | nil=>exact False.elim (h rfl)
    | @cons v b q e=>exact ⟨v,q,e,rfl⟩
  · rintro ⟨v,q,e,rfl⟩
    exact succNZ c _

theorem splitPath (c:Cert) {a b:V} (p:Path a b) {n:Nat} (h:n≤p.length) :
    ∃ (v:V) (p1:Path a v) (p2:Path v b),p=p1.comp p2∧p1.length=n := by
  induction p generalizing n with
  | nil=>exact ⟨a,Path.nil,Path.nil,rfl,(leZero c h).symm⟩
  | @cons v b p e ih=>
    cases cutStep c h with
    | inl h' =>
      obtain ⟨d,p1,p2,hp,hl⟩:=ih h'
      exact ⟨d,p1,p2.cons e,congrArg (fun p=>p.cons e) hp,hl⟩
    | inr h' =>exact ⟨b,p.cons e,Path.nil,rfl,h'.symm⟩

theorem compNilZero (c:Cert) {a b:V} {p:Path a b} {q:Path b a} (h:p.comp q=Path.nil) : p.length=0∧q.length=0 :=
  zeroSum c ((lenComp c p q).symm.trans (congrArg Path.length h))

theorem compNilIff (c:Cert) {a b:V} {p:Path a b} {q:Path b a} : p.comp q=Path.nil↔p.length=0∧q.length=0 :=
  ⟨compNilZero c,fun h=>zeroNil c _ ((lenComp c p q).trans ((congrArg₂ Nat.add h.1 h.2).trans rfl))⟩
end Peanlib.QuiverPath
