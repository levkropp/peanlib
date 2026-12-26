namespace Peanlib.ListEncodeGraph
open Peanlib.PairView Peanlib.Compare
universe u
theorem lePairUniquePA (c:LECert) (a b n:Nat) (h:PairPA a b n) : n=cleanPair a b := by
  let p:=cleanUnpair n
  have hc:nPair (p.1=a) (p.2=b):=fun no=>c (fun law _=>law a b n p.1 p.2 (Nat.sqrt n) (n-Nat.sqrt n*Nat.sqrt n) h (unpairCode n) no)
  have ha:p.1=a:=Decidable.byContradiction (fun no=>hc (fun e _=>no e))
  have hb:p.2=b:=Decidable.byContradiction (fun no=>hc (fun _ e=>no e))
  exact (lePairUnpairPA c n).symm.trans ((congrArg (fun x=>cleanPair x p.2) ha).trans (congrArg (cleanPair a) hb))
theorem leEncodeConsPA (c:LECert) {α:Type u} [Encodable α] (a:α) (l:List α) : Encodable.encodeList (a::l)=(cleanPair (Encodable.encode a) (Encodable.encodeList l)).succ := by
  change (Nat.pair (Encodable.encode a) (Encodable.encodeList l)).succ=_
  exact congrArg Nat.succ (lePairUniquePA c _ _ _ (pairGraph _ _))
theorem leDecodeZeroPA (c:LECert) {α:Type u} [Encodable α] : leDecodeCF c (α:=α) 0=some [] := by
  let F:=leDecodeStepCF c (α:=α)
  have h:0<2:=Nat.zero_lt_succ _
  have he:leDecodeCF c (α:=α) 0=WellFounded.Nat.fix.go (fun x:Nat=>x) F 1 0 (Nat.zero_lt_succ 0):=leGoFuelEqCF (fun x:Nat=>x) F _ _ 0 (by rw [leEagerCF];exact Nat.zero_lt_succ 0) (Nat.zero_lt_succ 0) (leEagerCF 1)
  exact he.trans (leDecodeFuelStable c 1 0 (Nat.zero_lt_succ 0) 2 h)
theorem leSomeGetCF {α:Type u} (o:Option α) (h:o.isSome) : some (o.get h)=o := by
  cases o with
  | none=>exact False.elim (Bool.noConfusion h)
  | some _=>rfl
theorem leElemSomePA {α:Type u} [Denumerable α] (n:Nat) : (Encodable.decode (α:=α) n).isSome := by
  obtain ⟨a,h,_⟩:=Denumerable.decode_inv (α:=α) n
  change Encodable.decode n=some a at h
  exact h.symm ▸ rfl
def leElemOfNatCF {α:Type u} [Denumerable α] (n:Nat) : α := (Encodable.decode n).get (leElemSomePA n)
theorem leListSomePA (c:LECert) {α:Type u} [Denumerable α] (n:Nat) : (leDecodeCF c (α:=α) n).isSome := by
  obtain ⟨l,h,_⟩:=leDenumerableInvPA c (α:=α) n
  change leDecodeCF c n=some l at h
  exact h.symm ▸ rfl
noncomputable def leListOfNatCF (c:LECert) {α:Type u} [Denumerable α] (n:Nat) : List α := (leDecodeCF c n).get (leListSomePA c n)
theorem leListOfNatZeroPA (c:LECert) {α:Type u} [Denumerable α] : leListOfNatCF c (α:=α) 0=[] := Option.some.inj ((leSomeGetCF _ _).trans (leDecodeZeroPA c))
theorem leListOfNatSuccPA (c:LECert) {α:Type u} [Denumerable α] (v:Nat) : leListOfNatCF c (α:=α) v.succ=leElemOfNatCF (cleanUnpair v).1::leListOfNatCF c (cleanUnpair v).2 := by
  apply Option.some.inj
  calc
    some (leListOfNatCF c v.succ)=leDecodeCF c v.succ:=leSomeGetCF _ _
    _=(fun a l=>a::l) <$> Encodable.decode (cleanUnpair v).1 <*> leDecodeCF c (cleanUnpair v).2:=leDecodeSuccPA c v
    _=(fun a l=>a::l) <$> some (leElemOfNatCF (cleanUnpair v).1) <*> some (leListOfNatCF c (cleanUnpair v).2):=by
      have e1:some (leElemOfNatCF (α:=α) (cleanUnpair v).1)=Encodable.decode (cleanUnpair v).1:=leSomeGetCF _ _
      have e2:some (leListOfNatCF c (α:=α) (cleanUnpair v).2)=leDecodeCF c (cleanUnpair v).2:=leSomeGetCF _ _
      rw [e1,e2]
    _=some (leElemOfNatCF (cleanUnpair v).1::leListOfNatCF c (cleanUnpair v).2):=rfl
end Peanlib.ListEncodeGraph
