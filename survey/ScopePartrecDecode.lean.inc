namespace Peanlib.PartrecDecode
open Peanlib.Compare Peanlib.PairView Peanlib.BitView Peanlib.ListEncodeGraph
open Nat.Partrec.Code
abbrev Cert := type_of% Replay.exportedNegative
abbrev nlt (a b:Nat) := nle a.succ b
abbrev D2 (n q r:Nat) := nPair (nlt r 2) (2*q+r=n)
abbrev node (n:Nat) := n+4
abbrev tagA (m:Nat) := 2*(2*m)+4
abbrev tagB (m:Nat) := 2*(2*m+1)+4
abbrev tagC (m:Nat) := 2*(2*m)+1+4
abbrev tagD (m:Nat) := 2*(2*m+1)+1+4
abbrev Flds (n m a b r s:Nat) :=
  nPair (nlt m (node n)) (nPair (nlt a (node n)) (nPair (nlt b (node n))
    (nPair (r=0→s=0→node n=tagA m) (nPair (r=0→s=1→node n=tagB m)
      (nPair (r=1→s=0→node n=tagC m) (r=1→s=1→node n=tagD m))))))
abbrev FieldsLaw := ∀ n q m r s a b:Nat,D2 n q r→D2 q m s→PairPA a b m→Flds n m a b r s

theorem splitTwo (n:Nat) : D2 n (n/2) (n%2) := by
  intro f
  exact f ((nltIff _ _).mpr (Nat.mod_lt n (by decide))) (splitNat (by decide) n)

def payload (n:Nat) := n.div2.div2
def child1 (n:Nat) := (Nat.unpair (payload n)).1
def child2 (n:Nat) := (Nat.unpair (payload n)).2

theorem pairReceipt (c:Cert) : LECert := fun no=>c (fun pair _=> pair no)

theorem pairExact (c:Cert) (n:Nat) : Nat.pair (child1 n) (child2 n)=payload n :=
  lePairUnpairPA (pairReceipt c) (payload n)

theorem fieldsPA (c:Cert) (n:Nat) : Flds n (payload n) (child1 n) (child2 n) (n%2) ((n/2)%2) := by
  intro reject
  apply c
  intro pair rest
  apply rest
  intro fields other
  have pg:PairPA (child1 n) (child2 n) (payload n) :=
    (pairExact c n) ▸ pairGraph (child1 n) (child2 n)
  exact fields n (n/2) (payload n) (n%2) ((n/2)%2) (child1 n) (child2 n)
    (splitTwo n) (splitTwo (n/2)) pg reject

theorem payloadBound (c:Cert) (n:Nat) : payload n<node n :=
  (nltIff _ _).mp (fun no=>fieldsPA c n (fun h _=>h no))
theorem firstBound (c:Cert) (n:Nat) : child1 n<node n :=
  (nltIff _ _).mp (fun no=>fieldsPA c n (fun _ rest=>rest (fun h _=>h no)))
theorem secondBound (c:Cert) (n:Nat) : child2 n<node n :=
  (nltIff _ _).mp (fun no=>fieldsPA c n (fun _ rest=>rest (fun _ rem=>rem (fun h _=>h no))))

theorem modFalse (n:Nat) (h:cleanBodd n=false) : n%2=0 :=
  (codeBodd n).symm.trans (congrArg Bool.toNat h)
theorem modTrue (n:Nat) (h:cleanBodd n=true) : n%2=1 :=
  (codeBodd n).symm.trans (congrArg Bool.toNat h)
theorem tagAP (c:Cert) (n:Nat) (h:cleanBodd n=false) (g:cleanBodd n.div2=false) : tagA (payload n)=node n := by
  apply Decidable.byContradiction
  intro no
  apply fieldsPA c n
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro law other
  exact no (law (modFalse n h) (modFalse n.div2 g)).symm
theorem tagBP (c:Cert) (n:Nat) (h:cleanBodd n=false) (g:cleanBodd n.div2=true) : tagB (payload n)=node n := by
  apply Decidable.byContradiction
  intro no
  apply fieldsPA c n
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro law other
  exact no (law (modFalse n h) (modTrue n.div2 g)).symm
theorem tagCP (c:Cert) (n:Nat) (h:cleanBodd n=true) (g:cleanBodd n.div2=false) : tagC (payload n)=node n := by
  apply Decidable.byContradiction
  intro no
  apply fieldsPA c n
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro law other
  exact no (law (modTrue n h) (modFalse n.div2 g)).symm
theorem tagDP (c:Cert) (n:Nat) (h:cleanBodd n=true) (g:cleanBodd n.div2=true) : tagD (payload n)=node n := by
  apply Decidable.byContradiction
  intro no
  apply fieldsPA c n
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro _ law
  exact no (law (modTrue n h) (modTrue n.div2 g)).symm

abbrev Rec (n:Nat) := ∀ k:Nat, InvImage (fun x y=>x<y) (fun x:Nat=>x) k n→Nat.Partrec.Code

def decodeStepCF (c:Cert) (n:Nat) (rec:Rec n) : Nat.Partrec.Code :=
  (match (motive:=(n:Nat)→Rec n→Nat.Partrec.Code) n with
   | 0=>fun _=>.zero
   | 1=>fun _=>.succ
   | 2=>fun _=>.left
   | 3=>fun _=>.right
   | n+4=>fun r=>
     match cleanBodd n, cleanBodd n.div2 with
     | false,false=>.pair (r (child1 n) (firstBound c n)) (r (child2 n) (secondBound c n))
     | false,true=>.comp (r (child1 n) (firstBound c n)) (r (child2 n) (secondBound c n))
     | true,false=>.prec (r (child1 n) (firstBound c n)) (r (child2 n) (secondBound c n))
     | true,true=>.rfind' (r (payload n) (payloadBound c n))) rec

noncomputable def decodeCF (c:Cert) (n:Nat) : Nat.Partrec.Code :=
  WellFounded.Nat.fix (fun x:Nat=>x) (decodeStepCF c) n

theorem encodeFuelPA (c:Cert) (fuel:Nat) : ∀ n (hn:n<fuel),
    encodeCode (WellFounded.Nat.fix.go (fun x:Nat=>x) (decodeStepCF c) fuel n hn)=n := by
  induction fuel with
  | zero=>intro n hn; exact False.elim (Nat.not_lt_zero _ hn)
  | succ f ih=>
    intro n hn
    cases n with
    | zero=>rfl
    | succ n=>
      cases n with
      | zero=>rfl
      | succ n=>
        cases n with
        | zero=>rfl
        | succ n=>
          cases n with
          | zero=>rfl
          | succ n=>
            have h1:child1 n<f:=Nat.lt_of_lt_of_le (firstBound c n) (Nat.le_of_lt_succ hn)
            have h2:child2 n<f:=Nat.lt_of_lt_of_le (secondBound c n) (Nat.le_of_lt_succ hn)
            have hm:payload n<f:=Nat.lt_of_lt_of_le (payloadBound c n) (Nat.le_of_lt_succ hn)
            let v1:=WellFounded.Nat.fix.go (fun x:Nat=>x) (decodeStepCF c) f (child1 n) h1
            let v2:=WellFounded.Nat.fix.go (fun x:Nat=>x) (decodeStepCF c) f (child2 n) h2
            let vm:=WellFounded.Nat.fix.go (fun x:Nat=>x) (decodeStepCF c) f (payload n) hm
            change encodeCode (match cleanBodd n,cleanBodd n.div2 with
              | false,false=>.pair v1 v2
              | false,true=>.comp v1 v2
              | true,false=>.prec v1 v2
              | true,true=>.rfind' vm)=node n
            cases e:cleanBodd n <;> cases g:cleanBodd n.div2
            · change 2*(2*Nat.pair (encodeCode v1) (encodeCode v2))+4=node n
              rw [show encodeCode v1=child1 n from ih _ _,show encodeCode v2=child2 n from ih _ _,pairExact c n]
              exact tagAP c n e g
            · change 2*(2*Nat.pair (encodeCode v1) (encodeCode v2)+1)+4=node n
              rw [show encodeCode v1=child1 n from ih _ _,show encodeCode v2=child2 n from ih _ _,pairExact c n]
              exact tagBP c n e g
            · change 2*(2*Nat.pair (encodeCode v1) (encodeCode v2))+1+4=node n
              rw [show encodeCode v1=child1 n from ih _ _,show encodeCode v2=child2 n from ih _ _,pairExact c n]
              exact tagCP c n e g
            · change 2*(2*encodeCode vm+1)+1+4=node n
              rw [show encodeCode vm=payload n from ih _ _]
              exact tagDP c n e g

theorem encodeDecodePA (c:Cert) (n:Nat) : encodeCode (decodeCF c n)=n :=
  encodeFuelPA c _ n _
end Peanlib.PartrecDecode
