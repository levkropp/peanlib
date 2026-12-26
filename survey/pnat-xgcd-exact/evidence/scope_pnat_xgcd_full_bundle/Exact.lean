import Native
namespace Peanlib.PNatXgcdExact
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.PNatXgcdTraceView Peanlib.PNatXgcdSupport
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
abbrev C := Peanlib.PNatXgcdNative.certificate

theorem reduceA {u:U} (hr:u.r=0) : u.reduce=u.finish := by
  let a := ofU u
  let b := ofU u.reduce
  have h := C.terminalLaw a.w a.x a.y a.z a.a a.b b.w b.x b.y b.z b.a b.b u.qp (divFinish u hr) (reduceWitness C u)
  exact codeUInj C _ _ (h.trans (congrArg code (finishOf u).symm))

theorem reduceB {u:U} (hr:u.r≠0) : u.reduce=u.step.reduce.flip := by
  let a := ofU u
  let b := ofU u.reduce
  let child := ofU u.step
  let out1 := ofU u.reduce.flip
  let out2 := ofU u.step.reduce
  have tr := C.nonterminalLaw a.w a.x a.y a.z a.a a.b b.w b.x b.y b.z b.a b.b u.q u.r (divU u) ((nLtIff _ _).mpr (remPositive u hr)) (reduceWitness C u)
  have tr' : ReducePA child out1 := by
    change ReducePA (ofU u.step) (ofU u.reduce.flip)
    rw [stepOf u hr,flipOf]; exact tr
  have h := C.functional child.w child.x child.y child.z child.a child.b out1.w out1.x out1.y out1.z out1.a out1.b out2.w out2.x out2.y out2.z out2.a out2.b (goodU u.step) tr' (reduceWitness C u.step)
  exact (flipInvU u.reduce).symm.trans (congrArg PNat.XgcdType.flip (codeUInj C _ _ h))

theorem result (u:U) : Reduced (ofU u.reduce) ∧ (Det (ofU u)→Det (ofU u.reduce)) ∧ v1 (ofU u.reduce)=v1 (ofU u) ∧ v2 (ofU u.reduce)=v2 (ofU u) := by
  let a:=ofU u
  let b:=ofU u.reduce
  apply Stable.take; intro deny
  have h := C.invariant a.w a.x a.y a.z a.a a.b b.w b.x b.y b.z b.a b.b (reduceWitness C u)
  apply h; intro _ rest; apply rest; intro red rest; apply rest; intro det rest; apply rest; intro v1 v2
  exact deny ⟨red,det,v1,v2⟩

theorem reduced (u:U) : u.reduce.IsReduced := Nat.succ.inj (result u).1

theorem reducedPrime (u:U) : u.reduce.IsReduced' := Subtype.eq (result u).1

theorem specialIff (u:U) : u.IsSpecial ↔ Det (ofU u) := by
  unfold PNat.XgcdType.IsSpecial
  exact (nBiIff (Iff.rfl) (Iff.rfl)).mp (C.special u.wp u.x u.y u.zp)
theorem special (u:U) (h:u.IsSpecial) : u.reduce.IsSpecial := (specialIff u.reduce).mpr ((result u).2.1 ((specialIff u).mp h))

def pmul (a b:PNat) : PNat := ⟨a.val*b.val,Nat.mul_pos a.property b.property⟩
theorem specialPrime (u:U) (h:u.IsSpecial) : pmul u.reduce.w u.reduce.z=Nat.succPNat (u.reduce.x*u.reduce.y) :=
  Subtype.eq ((result u).2.1 ((specialIff u).mp h))

theorem vector (u:U) : u.reduce.v=u.v := by
  change (v1 (ofU u.reduce),v2 (ofU u.reduce))=(v1 (ofU u),v2 (ofU u))
  exact congrArg₂ Prod.mk (result u).2.2.1 (result u).2.2.2

theorem aCoe (a b:PNat) : (a.gcdA' b : Nat)=(a.gcdW b : Nat)+a.gcdX b := C.coeA (a.xgcd b).wp (a.xgcd b).x

theorem bCoe (a b:PNat) : (a.gcdB' b : Nat)=a.gcdY b+(a.gcdZ b : Nat) := C.coeB (a.xgcd b).y (a.xgcd b).zp

theorem startTrace (a b:PNat) : ReducePA (startS a.val b.val) (ofU (a.xgcd b)) := by
  rw [←startOf]; exact reduceWitness C (PNat.XgcdType.start a b)

theorem arithmeticProps (a b:PNat) :
    let d := (a.gcdD b).val
    let w := (a.gcdW b).val
    let x := a.gcdX b
    let y := a.gcdY b
    let z := (a.gcdZ b).val
    let aa := w+x
    let bb := y+z
    w*z=x*y+1 ∧ a.val=aa*d ∧ b.val=bb*d ∧ z*aa=x*bb+1 ∧ w*bb=y*aa+1 ∧ z*a.val=x*b.val+d ∧ w*b.val=y*a.val+d := by
  let r:=ofU (a.xgcd b)
  apply Stable.take; intro deny
  have h:=C.props a.val b.val r.w r.x r.y r.z r.a r.b (startTrace a b)
  apply h; intro d rest; apply rest; intro ha rest; apply rest; intro hb rest; apply rest; intro ra rest; apply rest; intro rb rest; apply rest; intro wa wb
  exact deny ⟨d,ha,hb,ra,rb,wa,wb⟩

theorem gcdProps (a b:PNat) :
    (let d := a.gcdD b
    let w := a.gcdW b
    let x := a.gcdX b
    let y := a.gcdY b
    let z := a.gcdZ b
    let a' := a.gcdA' b
    let b' := a.gcdB' b
    pmul w z = Nat.succPNat (x*y) ∧ a = pmul a' d ∧ b = pmul b' d ∧ pmul z a' = Nat.succPNat (x*b'.val) ∧ pmul w b' = Nat.succPNat (y*a'.val) ∧ z.val*a.val=x*b.val+d.val ∧ w.val*b.val=y*a.val+d.val) := by
  obtain ⟨det,ha,hb,ra,rb,wa,wb⟩ := arithmeticProps a b
  refine ⟨Subtype.eq det,?_,?_,?_,?_,wa,wb⟩
  · apply Subtype.eq
    change a.val=(a.gcdA' b).val*(a.gcdD b).val
    rw [aCoe a b]; exact ha
  · apply Subtype.eq
    change b.val=(a.gcdB' b).val*(a.gcdD b).val
    rw [bCoe a b]; exact hb
  · apply Subtype.eq
    change (a.gcdZ b).val*(a.gcdA' b).val=a.gcdX b*(a.gcdB' b).val+1
    rw [aCoe a b,bCoe a b]; exact ra
  · apply Subtype.eq
    change (a.gcdW b).val*(a.gcdB' b).val=a.gcdY b*(a.gcdA' b).val+1
    rw [aCoe a b,bCoe a b]; exact rb

theorem gcdPositive (a b:PNat) : 0<Nat.gcd a.val b.val := by
  apply Nat.zero_lt_of_ne_zero
  intro h
  have hd := (gcdGreatest a.val b.val).1
  obtain ⟨k,eq⟩ := hd
  rw [h,Nat.zero_mul] at eq
  exact (Nat.ne_of_gt a.property) eq

def pgcd (a b:PNat) : PNat := ⟨Nat.gcd a.val b.val,gcdPositive a b⟩

theorem gcdEq (a b:PNat) : a.gcdD b=pgcd a b := by
  let r:=ofU (a.xgcd b)
  apply Subtype.eq
  exact (nGcdIff _ _ _).mp (C.gcdGraph a.val b.val r.w r.x r.y r.z r.a r.b (startTrace a b))

theorem gcdDet (a b:PNat) : pmul (a.gcdW b) (a.gcdZ b)=Nat.succPNat (a.gcdX b*a.gcdY b) := (gcdProps a b).1

theorem gcdAEq (a b:PNat) : a=pmul (a.gcdA' b) (pgcd a b) := by rw [←gcdEq a b]; exact (gcdProps a b).2.1

theorem gcdBEq (a b:PNat) : b=pmul (a.gcdB' b) (pgcd a b) := by rw [←gcdEq a b]; exact (gcdProps a b).2.2.1

theorem gcdRelLeftPrime (a b:PNat) : pmul (a.gcdZ b) (a.gcdA' b)=Nat.succPNat (a.gcdX b*(a.gcdB' b).val) := (gcdProps a b).2.2.2.1

theorem gcdRelRightPrime (a b:PNat) : pmul (a.gcdW b) (a.gcdB' b)=Nat.succPNat (a.gcdY b*(a.gcdA' b).val) := (gcdProps a b).2.2.2.2.1

theorem gcdRelLeft (a b:PNat) : (a.gcdZ b).val*a.val=a.gcdX b*b.val+(pgcd a b).val := by rw [←gcdEq a b]; exact (gcdProps a b).2.2.2.2.2.1

theorem gcdRelRight (a b:PNat) : (a.gcdW b).val*b.val=a.gcdY b*a.val+(pgcd a b).val := by rw [←gcdEq a b]; exact (gcdProps a b).2.2.2.2.2.2
end Peanlib.PNatXgcdExact
#print axioms Peanlib.PNatXgcdExact.reduceA
#print axioms Peanlib.PNatXgcdExact.reduceB
#print axioms Peanlib.PNatXgcdExact.reduced
#print axioms Peanlib.PNatXgcdExact.reducedPrime
#print axioms Peanlib.PNatXgcdExact.special
#print axioms Peanlib.PNatXgcdExact.specialPrime
#print axioms Peanlib.PNatXgcdExact.vector
#print axioms Peanlib.PNatXgcdExact.aCoe
#print axioms Peanlib.PNatXgcdExact.bCoe
#print axioms Peanlib.PNatXgcdExact.gcdProps
#print axioms Peanlib.PNatXgcdExact.gcdEq
#print axioms Peanlib.PNatXgcdExact.gcdDet
#print axioms Peanlib.PNatXgcdExact.gcdAEq
#print axioms Peanlib.PNatXgcdExact.gcdBEq
#print axioms Peanlib.PNatXgcdExact.gcdRelLeftPrime
#print axioms Peanlib.PNatXgcdExact.gcdRelRightPrime
#print axioms Peanlib.PNatXgcdExact.gcdRelLeft
#print axioms Peanlib.PNatXgcdExact.gcdRelRight
