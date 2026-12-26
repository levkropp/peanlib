namespace Peanlib.ListEncodeGraph
open Peanlib.PairView Peanlib.Compare
universe u v
abbrev LEInv := ∀ a b n c d s r:Nat, PairPA a b n → UnpairCodePA n c d s r → nPair (c=a) (d=b)
abbrev LERecode := ∀ n a b s r k:Nat, UnpairCodePA n a b s r → PairPA a b k → k=n
abbrev LEUnpairBounds := ∀ n a b s r:Nat, UnpairCodePA n a b s r → nPair (nle a n) (nPair (nle b n) (nPair (nle (a+b) n) (nPair (¬n=0 → nle a.succ n) (n=0 → nPair (a=0) (b=0)))))
abbrev LEPairBounds := ∀ a b n:Nat, PairPA a b n → nPair (nle a n) (nPair (nle b n) (nle (a+b) n))
abbrev LECert := nPair LEInv (nPair LERecode (nPair LEUnpairBounds LEPairBounds))
theorem leUnpairPairPA (c:LECert) (a b:Nat) : cleanUnpair (cleanPair a b)=(a,b) := by
  let n:=cleanPair a b
  let p:=cleanUnpair n
  have h:nPair (p.1=a) (p.2=b):=fun no=>c (fun law _=>law a b n p.1 p.2 (Nat.sqrt n) (n-Nat.sqrt n*Nat.sqrt n) (pairGraph a b) (unpairCode n) no)
  exact Prod.ext (Decidable.byContradiction (fun no=>h (fun e _=>no e))) (Decidable.byContradiction (fun no=>h (fun _ e=>no e)))
theorem lePairUnpairPA (c:LECert) (n:Nat) : cleanPair (cleanUnpair n).1 (cleanUnpair n).2=n := by
  apply Decidable.byContradiction
  intro no
  exact c (fun _ rest=>rest (fun law _=>no (law n (cleanUnpair n).1 (cleanUnpair n).2 (Nat.sqrt n) (n-Nat.sqrt n*Nat.sqrt n) (cleanPair (cleanUnpair n).1 (cleanUnpair n).2) (unpairCode n) (pairGraph _ _))))
theorem leUnpairRightPA (c:LECert) (n:Nat) : (cleanUnpair n).2≤n := (nleIff _ _).mp (fun no=>c (fun _ rest=>rest (fun _ rest=>rest (fun law _=>law n (cleanUnpair n).1 (cleanUnpair n).2 (Nat.sqrt n) (n-Nat.sqrt n*Nat.sqrt n) (unpairCode n) (fun _ re=>re (fun r _=>r no))))))
theorem lePairRightPA (c:LECert) (a b:Nat) : b≤cleanPair a b := (nleIff _ _).mp (fun no=>c (fun _ rest=>rest (fun _ rest=>rest (fun _ law=>law a b (cleanPair a b) (pairGraph a b) (fun _ re=>re (fun r _=>r no))))))
def leDecodeStepCF (c:LECert) {α:Type u} [Encodable α] (v:Nat) (rec:∀ k:Nat,InvImage (fun x y=>x<y) (fun x:Nat=>x) k v → Option (List α)) : Option (List α) :=
  Nat.casesOn (motive:=fun v:Nat=>(∀ k:Nat,InvImage (fun x y=>x<y) (fun x:Nat=>x) k v → Option (List α)) → Option (List α)) v
    (fun _=>some [])
    (fun v rec=>Prod.casesOn (motive:=fun p:Nat×Nat=>p.2≤v → Option (List α)) (cleanUnpair v)
      (fun a b h=>(fun a l=>a::l) <$> Encodable.decode a <*> rec b (Nat.lt_succ_of_le h)) (leUnpairRightPA c v)) rec
noncomputable def leDecodeCF (c:LECert) {α:Type u} [Encodable α] (v:Nat) : Option (List α) :=
  WellFounded.Nat.fix (fun x:Nat=>x) (leDecodeStepCF c) v
theorem leDecodeFuelStable (c:LECert) {α:Type u} [Encodable α] (fuel:Nat) : ∀ (k:Nat) (hk:k<fuel) (g:Nat) (hg:k<g),
    WellFounded.Nat.fix.go (fun x:Nat=>x) (leDecodeStepCF c (α:=α)) fuel k hk=WellFounded.Nat.fix.go (fun x:Nat=>x) (leDecodeStepCF c) g k hg := by
  induction fuel with
  | zero=>intro k hk;exact False.elim (Nat.not_lt_zero _ hk)
  | succ f ih=>
    intro k hk g hg
    cases g with
    | zero=>exact False.elim (Nat.not_lt_zero _ hg)
    | succ g=>
      cases k with
      | zero=>rfl
      | succ k=>
        let p:=cleanUnpair k
        have h1:p.2<f:=Nat.lt_of_le_of_lt (leUnpairRightPA c k) (Nat.lt_of_succ_lt_succ hk)
        have h2:p.2<g:=Nat.lt_of_le_of_lt (leUnpairRightPA c k) (Nat.lt_of_succ_lt_succ hg)
        exact congrArg (fun q=>(fun a l=>a::l) <$> Encodable.decode p.1 <*> q) (ih p.2 h1 g h2)
theorem leEagerCF (n:Nat) : WellFounded.Nat.eager n=n := by unfold WellFounded.Nat.eager;split <;> rfl
theorem leGoFuelEqCF {α:Type u} {motive:α→Sort v} (h:α→Nat) (F:∀ x,(∀ y,InvImage (fun x y=>x<y) h y x → motive y) → motive x) (a b:Nat) (x:α) (ha:h x<a) (hb:h x<b) (e:a=b) :
    WellFounded.Nat.fix.go h F a x ha=WellFounded.Nat.fix.go h F b x hb := by cases e;rfl
theorem leDecodeSuccPA (c:LECert) {α:Type u} [Encodable α] (v:Nat) : leDecodeCF c (α:=α) v.succ=(fun a l=>a::l) <$> Encodable.decode (α:=α) (cleanUnpair v).1 <*> leDecodeCF c (α:=α) (cleanUnpair v).2 := by
  let p:=cleanUnpair v
  let F:=leDecodeStepCF c (α:=α)
  let h:=fun x:Nat=>x
  have h1:v.succ<v+2:=Nat.lt_succ_self _
  have hb:p.2<v+1:=Nat.lt_succ_of_le (leUnpairRightPA c v)
  have h2:p.2<p.2+1:=Nat.lt_succ_self _
  have e1:leDecodeCF c v.succ=WellFounded.Nat.fix.go h F (v+2) v.succ h1:=leGoFuelEqCF h F _ _ _ _ _ (leEagerCF _)
  have e2:leDecodeCF c p.2=WellFounded.Nat.fix.go h F (p.2+1) p.2 h2:=leGoFuelEqCF h F _ _ _ _ _ (leEagerCF _)
  change leDecodeCF c v.succ=(fun a l=>a::l) <$> Encodable.decode p.1 <*> leDecodeCF c p.2
  rw [e1,e2]
  exact congrArg (fun q=>(fun a l=>a::l) <$> Encodable.decode p.1 <*> q) (leDecodeFuelStable c (v+1) p.2 hb (p.2+1) h2)
theorem leDecodeEncodePA (c:LECert) {α:Type u} [Encodable α] (l:List α) : leDecodeCF c (Encodable.encodeList l)=some l := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    change leDecodeCF c ((cleanPair (Encodable.encode a) (Encodable.encodeList l)).succ)=some (a::l)
    rw [leDecodeSuccPA c,leUnpairPairPA c (Encodable.encode a) (Encodable.encodeList l),Encodable.encodek,ih]
    rfl
@[instance_reducible] noncomputable def leEncodableCF (c:LECert) (α:Type u) [Encodable α] : Encodable (List α) := ⟨Encodable.encodeList,leDecodeCF c,leDecodeEncodePA c⟩
theorem leLengthBoundPA (c:LECert) {α:Type u} [Encodable α] (l:List α) : l.length≤Encodable.encodeList l := by
  induction l with
  | nil=>exact Nat.zero_le _
  | cons a l ih=>exact Nat.succ_le_succ (Nat.le_trans ih (lePairRightPA c (Encodable.encode a) (Encodable.encodeList l)))
theorem leDenumerableInvPA (c:LECert) {α:Type u} [Denumerable α] (n:Nat) : ∃ l:List α,l∈leDecodeCF c n ∧ Encodable.encodeList l=n := by
  induction n using Nat.strongRecOn with
  | ind n ih=>
    cases n with
    | zero=>exact ⟨[],rfl,rfl⟩
    | succ v=>
      let p:=cleanUnpair v
      have hb:p.2<v+1:=Nat.lt_succ_of_le (leUnpairRightPA c v)
      obtain ⟨a,ha,ea⟩:=Denumerable.decode_inv (α:=α) p.1
      obtain ⟨l,hl,el⟩:=ih p.2 hb
      refine ⟨a::l,?_,?_⟩
      · change leDecodeCF c v.succ=some (a::l)
        rw [leDecodeSuccPA c]
        change (fun a l=>a::l) <$> Encodable.decode p.1 <*> leDecodeCF c p.2=some (a::l)
        change Encodable.decode p.1=some a at ha
        change leDecodeCF c p.2=some l at hl
        rw [ha,hl]
        rfl
      · change (cleanPair (Encodable.encode a) (Encodable.encodeList l)).succ=v.succ
        rw [ea,el]
        exact congrArg Nat.succ (lePairUnpairPA c v)
end Peanlib.ListEncodeGraph
