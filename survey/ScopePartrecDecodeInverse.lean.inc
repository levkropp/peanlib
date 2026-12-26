namespace Peanlib.PartrecDecode
open Peanlib.Compare Peanlib.PairView Peanlib.BitView Peanlib.ListEncodeGraph
open Nat.Partrec.Code
def tagOffset (p:Nat) (r s:Bool) := 2*(2*p+s.toNat)+r.toNat

theorem tagParts (p:Nat) (r s:Bool) :
    payload (tagOffset p r s)=p ∧ cleanBodd (tagOffset p r s)=r ∧ cleanBodd (tagOffset p r s).div2=s := by
  let n:=tagOffset p r s
  let m:=2*p+s.toNat
  have e1 := splitUnique (Nat.lt_succ_of_le (codeBound r)) (Nat.mod_lt n (by decide:0<2)) (splitNat (by decide) n).symm
  have e2 := splitUnique (Nat.lt_succ_of_le (codeBound s)) (Nat.mod_lt m (by decide:0<2)) (splitNat (by decide) m).symm
  have q1:n.div2=m := e1.1.symm
  have q2:m.div2=p := e2.1.symm
  exact ⟨(congrArg Nat.div2 q1).trans q2,
    (codeEq _ _).mpr ((codeBodd n).trans e1.2.symm),
    (codeEq _ _).mpr ((codeBodd n.div2).trans ((congrArg (·%2) q1).trans e2.2.symm))⟩

theorem tagChildren (c:Cert) (a b:Nat) (r s:Bool) :
    child1 (tagOffset (Nat.pair a b) r s)=a ∧ child2 (tagOffset (Nat.pair a b) r s)=b := by
  have ep:payload (tagOffset (Nat.pair a b) r s)=Nat.pair a b := (tagParts (Nat.pair a b) r s).1
  have eq : Nat.unpair (Nat.pair a b)=(a,b) := leUnpairPairPA (pairReceipt c) a b
  exact ⟨(congrArg (fun t=>(Nat.unpair t).1) ep).trans (congrArg Prod.fst eq),
    (congrArg (fun t=>(Nat.unpair t).2) ep).trans (congrArg Prod.snd eq)⟩

abbrev Go (c:Cert) (fuel n:Nat) (h:n<fuel) :=
  WellFounded.Nat.fix.go (fun x:Nat=>x) (decodeStepCF c) fuel n h

theorem goInput (c:Cert) {f a b:Nat} (e:a=b) (ha:a<f) (hb:b<f) :
    Go c f a ha=Go c f b hb := by cases e; rfl

theorem goTag (c:Cert) (f n:Nat) (h:n+4<f+1) :
    Go c (f+1) (n+4) h =
      (match cleanBodd n,cleanBodd n.div2 with
      | false,false=>.pair (Go c f (child1 n) (Nat.lt_of_lt_of_le (firstBound c n) (Nat.le_of_lt_succ h)))
          (Go c f (child2 n) (Nat.lt_of_lt_of_le (secondBound c n) (Nat.le_of_lt_succ h)))
      | false,true=>.comp (Go c f (child1 n) (Nat.lt_of_lt_of_le (firstBound c n) (Nat.le_of_lt_succ h)))
          (Go c f (child2 n) (Nat.lt_of_lt_of_le (secondBound c n) (Nat.le_of_lt_succ h)))
      | true,false=>.prec (Go c f (child1 n) (Nat.lt_of_lt_of_le (firstBound c n) (Nat.le_of_lt_succ h)))
          (Go c f (child2 n) (Nat.lt_of_lt_of_le (secondBound c n) (Nat.le_of_lt_succ h)))
      | true,true=>.rfind' (Go c f (payload n) (Nat.lt_of_lt_of_le (payloadBound c n) (Nat.le_of_lt_succ h)))) := rfl

theorem childrenGo (c:Cert) (a b:Nat.Partrec.Code) (r s:Bool) (f:Nat)
    (h:tagOffset (Nat.pair (encodeCode a) (encodeCode b)) r s+4<f+1)
    (ia:∀ f ha,Go c f (encodeCode a) ha=a) (ib:∀ f hb,Go c f (encodeCode b) hb=b) :
    Go c f (child1 (tagOffset (Nat.pair (encodeCode a) (encodeCode b)) r s))
        (Nat.lt_of_lt_of_le (firstBound c _) (Nat.le_of_lt_succ h))=a ∧
    Go c f (child2 (tagOffset (Nat.pair (encodeCode a) (encodeCode b)) r s))
        (Nat.lt_of_lt_of_le (secondBound c _) (Nat.le_of_lt_succ h))=b := by
  let n:=tagOffset (Nat.pair (encodeCode a) (encodeCode b)) r s
  have h1:child1 n<f := Nat.lt_of_lt_of_le (firstBound c n) (Nat.le_of_lt_succ h)
  have h2:child2 n<f := Nat.lt_of_lt_of_le (secondBound c n) (Nat.le_of_lt_succ h)
  have ce:=tagChildren c (encodeCode a) (encodeCode b) r s
  exact ⟨(goInput c ce.1 h1 (ce.1 ▸ h1)).trans (ia _ _),
    (goInput c ce.2 h2 (ce.2 ▸ h2)).trans (ib _ _)⟩

theorem decodeFuelEncode (c:Cert) (a:Nat.Partrec.Code) : ∀ f h,Go c f (encodeCode a) h=a := by
  induction a with
  | zero=>intro f h;cases f with | zero=>exact False.elim (Nat.not_lt_zero _ h) | succ f=>rfl
  | succ=>intro f h;cases f with | zero=>exact False.elim (Nat.not_lt_zero _ h) | succ f=>rfl
  | left=>intro f h;cases f with | zero=>exact False.elim (Nat.not_lt_zero _ h) | succ f=>rfl
  | right=>intro f h;cases f with | zero=>exact False.elim (Nat.not_lt_zero _ h) | succ f=>rfl
  | pair a b ia ib=>
    intro f h
    cases f with
    | zero=>exact False.elim (Nat.not_lt_zero _ h)
    | succ f=>
      let p:=Nat.pair (encodeCode a) (encodeCode b)
      let n:=tagOffset p false false
      change Go c (f+1) (n+4) h=.pair a b
      have bits:=tagParts p false false
      have ec:=childrenGo c a b false false f h ia ib
      rw [goTag c f n h,bits.2.1,bits.2.2]
      exact congrArg₂ Nat.Partrec.Code.pair ec.1 ec.2
  | comp a b ia ib=>
    intro f h
    cases f with
    | zero=>exact False.elim (Nat.not_lt_zero _ h)
    | succ f=>
      let p:=Nat.pair (encodeCode a) (encodeCode b)
      let n:=tagOffset p false true
      change Go c (f+1) (n+4) h=.comp a b
      have bits:=tagParts p false true
      have ec:=childrenGo c a b false true f h ia ib
      rw [goTag c f n h,bits.2.1,bits.2.2]
      exact congrArg₂ Nat.Partrec.Code.comp ec.1 ec.2
  | prec a b ia ib=>
    intro f h
    cases f with
    | zero=>exact False.elim (Nat.not_lt_zero _ h)
    | succ f=>
      let p:=Nat.pair (encodeCode a) (encodeCode b)
      let n:=tagOffset p true false
      change Go c (f+1) (n+4) h=.prec a b
      have bits:=tagParts p true false
      have ec:=childrenGo c a b true false f h ia ib
      rw [goTag c f n h,bits.2.1,bits.2.2]
      exact congrArg₂ Nat.Partrec.Code.prec ec.1 ec.2
  | rfind' a ia=>
    intro f h
    cases f with
    | zero=>exact False.elim (Nat.not_lt_zero _ h)
    | succ f=>
      let p:=encodeCode a
      let n:=tagOffset p true true
      change Go c (f+1) (n+4) h=.rfind' a
      have bits:=tagParts p true true
      have hm:payload n<f:=Nat.lt_of_lt_of_le (payloadBound c n) (Nat.le_of_lt_succ h)
      rw [goTag c f n h,bits.2.1,bits.2.2]
      exact congrArg Nat.Partrec.Code.rfind' ((goInput c bits.1 hm (bits.1 ▸ hm)).trans (ia _ _))

theorem decodeEncodePA (c:Cert) (a:Nat.Partrec.Code) : decodeCF c (encodeCode a)=a :=
  decodeFuelEncode c a _ _

theorem encodeInjPA (c:Cert) : Function.Injective encodeCode :=
  fun a b h=>(decodeEncodePA c a).symm.trans ((congrArg (decodeCF c) h).trans (decodeEncodePA c b))
end Peanlib.PartrecDecode
