import ValMulExact
namespace Peanlib.PadicNormProduct
open Peanlib.Compare Peanlib.RatValuation Peanlib.PadicNormExact
open Peanis.Analysis.Difference
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384

theorem mulZeroRight (a:Rat):mul a rzero=rzero := by
  have h:=Peanlib.RatProductBridge.productNorm cert a Peanlib.RatCoreBridge.rzero
  change mul a rzero=Peanlib.RatSignedNormalizeBridge.normSigned (Int.mul a.num 0) (a.den*1) at h
  rw [show Int.mul a.num 0=0 from Int.mul_zero _,Nat.mul_one] at h
  exact h.trans (Peanlib.RatDivisionBridge.normZeroNum a.den a.den_nz)
theorem mulZeroLeft (a:Rat):mul rzero a=rzero := by
  have h:=Peanlib.RatProductBridge.productNorm cert Peanlib.RatCoreBridge.rzero a
  change mul rzero a=Peanlib.RatSignedNormalizeBridge.normSigned (Int.mul 0 a.num) (1*a.den) at h
  rw [Peanlib.RatSignedNormalizeBridge.intZeroMul,Nat.one_mul] at h
  exact h.trans (Peanlib.RatDivisionBridge.normZeroNum a.den a.den_nz)
theorem mulNonzero {a b:Rat} (ha:a≠rzero) (hb:b≠rzero):mul a b≠rzero := by
  intro h
  have hz : (mul a b).num=0 := congrArg Rat.num h
  have scale:=Peanlib.RatProductBridge.productNumScale cert a b
  change Int.mul a.num b.num=Int.mul (mul a b).num (Int.ofNat (Nat.gcd (Int.mul a.num b.num).natAbs (a.den*b.den))) at scale
  rw [hz,Peanlib.RatSignedNormalizeBridge.intZeroMul] at scale
  have e : a.num.natAbs*b.num.natAbs=0 := (absMul a.num b.num).symm.trans (congrArg Int.natAbs scale)
  exact Nat.not_lt_zero _ (e ▸ Nat.mul_pos (Nat.pos_of_ne_zero (numeratorNonzero a ha)) (Nat.pos_of_ne_zero (numeratorNonzero b hb)))

theorem mulNumPositive {a b:Rat} (ha:a.num=Int.ofNat a.num.natAbs) (hb:b.num=Int.ofNat b.num.natAbs) : (mul a b).num=Int.ofNat (mul a b).num.natAbs := by
  change Int.mul (Int.ediv a.num (Int.ofNat (Nat.gcd a.num.natAbs b.den))) (Int.ediv b.num (Int.ofNat (Nat.gcd b.num.natAbs a.den))) = Int.ofNat (Int.mul (Int.ediv a.num (Int.ofNat (Nat.gcd a.num.natAbs b.den))) (Int.ediv b.num (Int.ofNat (Nat.gcd b.num.natAbs a.den)))).natAbs
  rw [ha,hb]
  rfl

theorem mulCrossNat (a b:Rat) : (mul a b).num.natAbs*(a.den*b.den)=a.num.natAbs*b.num.natAbs*(mul a b).den := by
  have h:=congrArg Int.natAbs (Peanlib.RatProductBridge.productCross cert a b)
  change (Int.mul (Int.mul (mul a b).num (Int.ofNat a.den)) (Int.ofNat b.den)).natAbs=(Int.mul (Int.mul a.num b.num) (Int.ofNat (mul a b).den)).natAbs at h
  have l : (Int.mul (Int.mul (mul a b).num (Int.ofNat a.den)) (Int.ofNat b.den)).natAbs=(mul a b).num.natAbs*a.den*b.den :=
    (absMul _ _).trans (congrArg (·*b.den) (absMul _ _))
  have r : (Int.mul (Int.mul a.num b.num) (Int.ofNat (mul a b).den)).natAbs=a.num.natAbs*b.num.natAbs*(mul a b).den :=
    (absMul _ _).trans (congrArg (·*(mul a b).den) (absMul _ _))
  exact (Peanlib.Compare.mulAssoc _ _ _).symm.trans (l.symm.trans (h.trans r))

abbrev diff (a b:Nat) := Int.ofNat a-Int.ofNat b
abbrev rp (p n:Nat) := Nat.pow p n
abbrev Ratio (p a b:Nat) (q:Rat) := q.num=Int.ofNat q.num.natAbs ∧ q.num.natAbs*rp p b=q.den*rp p a

theorem ratioDiff (p:Nat) (hp:0<p) (a b:Nat):Ratio p a b (rzpow (rnat p) (diff a b)) := by
  cases Nat.le_total b a with
  | inl h=>
    obtain ⟨n,eq⟩:=Nat.le.dest h
    subst a
    unfold diff;rw [subNatAdd]
    change Ratio p (b+n) b (rpow (rnat p) n)
    rw [powNatFields]
    constructor
    · rfl
    · change Nat.pow p n*Nat.pow p b=1*Nat.pow p (b+n)
      rw [Nat.one_mul,powerAdd,Nat.mul_comm]
  | inr h=>
    obtain ⟨n,eq⟩:=Nat.le.dest h
    subst b
    unfold diff;rw [subNatAddRev]
    change Ratio p a (a+n) (rzpow (rnat p) (Int.neg (Int.ofNat n)))
    rw [zpowNatNeg]
    have fields := invNatFields (powPosPA hp n)
    constructor
    · rw [fields.1];rfl
    · change (rinv (rnat (Nat.pow p n))).num.natAbs*Nat.pow p (a+n)=(rinv (rnat (Nat.pow p n))).den*Nat.pow p a
      rw [fields.1,fields.2]
      change 1*Nat.pow p (a+n)=Nat.pow p n*Nat.pow p a
      rw [Nat.one_mul,powerAdd,Nat.mul_comm]

theorem rotateMul (a b c:Nat):(a*b)*c=(a*c)*b :=
  (Peanlib.Compare.mulAssoc a b c).trans ((congrArg (a*·) (Nat.mul_comm b c)).trans (Peanlib.Compare.mulAssoc a c b).symm)
theorem shuffleMul (a b c d:Nat):(a*b)*(c*d)=(a*c)*(b*d) :=
  (Peanlib.Compare.mulAssoc (a*b) c d).symm.trans ((congrArg (·*d) (rotateMul a b c)).trans (Peanlib.Compare.mulAssoc (a*c) b d))
theorem fiveMul (a b c d e:Nat):(a*b*c)*(d*e)=(a*d)*(b*e)*c :=
  (rotateMul (a*b) c (d*e)).trans (congrArg (·*c) (shuffleMul a b d e))
theorem ratioMul (p:Nat) (hp:0<p) (a b c d:Nat) :
    rzpow (rnat p) (diff (a+c) (b+d))=mul (rzpow (rnat p) (diff a b)) (rzpow (rnat p) (diff c d)) := by
  let u:=rzpow (rnat p) (diff a b)
  let v:=rzpow (rnat p) (diff c d)
  let w:=rzpow (rnat p) (diff (a+c) (b+d))
  let t:=mul u v
  have hu:Ratio p a b u := ratioDiff p hp a b
  have hv:Ratio p c d v := ratioDiff p hp c d
  have hw:Ratio p (a+c) (b+d) w := ratioDiff p hp (a+c) (b+d)
  have hm : t.num.natAbs*(u.den*v.den)=u.num.natAbs*v.num.natAbs*t.den := mulCrossNat u v
  have ht : t.num.natAbs*rp p (b+d)=t.den*rp p (a+c) := by
    apply mulCancel (Nat.mul_pos (Nat.pos_of_ne_zero u.den_nz) (Nat.pos_of_ne_zero v.den_nz))
    calc
      (u.den*v.den)*(t.num.natAbs*rp p (b+d)) = (t.num.natAbs*(u.den*v.den))*rp p (b+d) := (Peanlib.Compare.mulAssoc _ _ _).symm.trans (congrArg (·*rp p (b+d)) (Nat.mul_comm _ _))
      _ = (u.num.natAbs*v.num.natAbs*t.den)*rp p (b+d) := congrArg (·*rp p (b+d)) hm
      _ = (u.num.natAbs*rp p b)*(v.num.natAbs*rp p d)*t.den := by rw [show rp p (b+d)=rp p b*rp p d from powerAdd p b d];exact fiveMul _ _ _ _ _
      _ = (u.den*rp p a)*(v.den*rp p c)*t.den := congrArg (·*t.den) (congrArg₂ Nat.mul hu.2 hv.2)
      _ = (u.den*v.den)*(t.den*rp p (a+c)) := by
        rw [show rp p (a+c)=rp p a*rp p c from powerAdd p a c]
        exact (congrArg (·*t.den) (shuffleMul _ _ _ _)).trans ((Peanlib.Compare.mulAssoc _ _ _).trans (congrArg ((u.den*v.den)*·) (Nat.mul_comm _ _)))
  apply ratEqPosCross hw.1 (mulNumPositive hu.1 hv.1)
  apply mulCancel (powPosPA hp (b+d))
  calc
    rp p (b+d)*(w.num.natAbs*t.den) = (w.num.natAbs*rp p (b+d))*t.den := (Peanlib.Compare.mulAssoc _ _ _).symm.trans (congrArg (·*t.den) (Nat.mul_comm _ _))
    _ = (w.den*rp p (a+c))*t.den := congrArg (·*t.den) hw.2
    _ = (t.den*rp p (a+c))*w.den := (Nat.mul_comm _ _).trans ((Peanlib.Compare.mulAssoc _ _ _).symm.trans (rotateMul _ _ _))
    _ = (t.num.natAbs*rp p (b+d))*w.den := congrArg (·*w.den) ht.symm
    _ = rp p (b+d)*(t.num.natAbs*w.den) := (congrArg (·*w.den) (Nat.mul_comm _ _)).trans (Peanlib.Compare.mulAssoc _ _ _)

def ip (z:Int):Nat := match z with | .ofNat n=>n | .negSucc _=>0
def ineg (z:Int):Nat := match z with | .ofNat _=>0 | .negSucc n=>n+1

theorem decomp (z:Int):diff (ip z) (ineg z)=z := by
  cases z with
  | ofNat n=>exact intOfNatSubZero n
  | negSucc n=>rfl

theorem diffAdd (a b c d:Nat): diff (a+c) (b+d)=diff a b+diff c d :=
  (as_sub _ _).symm.trans ((Peanis.Analysis.Difference.add _ _ _ _).trans (congrArg₂ Int.add (as_sub _ _) (as_sub _ _)))

theorem zpowAdd (p:Nat) (hp:0<p) (x y:Int) : rzpow (rnat p) (x+y)=mul (rzpow (rnat p) x) (rzpow (rnat p) y) := by
  have e : diff (ip x+ip y) (ineg x+ineg y)=x+y := (diffAdd _ _ _ _).trans (congrArg₂ Int.add (decomp x) (decomp y))
  calc
    _ = rzpow (rnat p) (diff (ip x+ip y) (ineg x+ineg y)) := congrArg (rzpow (rnat p)) e.symm
    _ = mul (rzpow (rnat p) (diff (ip x) (ineg x))) (rzpow (rnat p) (diff (ip y) (ineg y))) := ratioMul p hp _ _ _ _
    _ = _ := congrArg₂ mul (congrArg (rzpow (rnat p)) (decomp x)) (congrArg (rzpow (rnat p)) (decomp y))

theorem negAddCF (x y:Int): Int.neg (x+y)=Int.neg x+Int.neg y := by
  have e : diff (ip x+ip y) (ineg x+ineg y)=x+y := (diffAdd _ _ _ _).trans (congrArg₂ Int.add (decomp x) (decomp y))
  calc
    Int.neg (x+y) = Int.neg (diff (ip x+ip y) (ineg x+ineg y)) := congrArg Int.neg e.symm
    _ = diff (ineg x+ineg y) (ip x+ip y) := negSubSwap _ _
    _ = diff (ineg x) (ip x)+diff (ineg y) (ip y) := diffAdd _ _ _ _
    _ = _ := congrArg₂ Int.add ((negSubSwap _ _).symm.trans (congrArg Int.neg (decomp x))) ((negSubSwap _ _).symm.trans (congrArg Int.neg (decomp y)))

theorem valMulR {p:Nat} [_hp:Fact (Peanlib.PadicNormExact.Prime p)] {a b:Rat} (ha:a≠rzero) (hb:b≠rzero) : R p (mul a b)=R p a+R p b := by
  exact Peanlib.RatValuation.mulExact ha hb

theorem exactMul : ∀ {p:Nat} [_hp:Fact (Peanlib.PadicNormExact.Prime p)] (q r:Rat),norm p (mul q r)=mul (norm p q) (norm p r) := by
  intro p hp q r
  by_cases hq:q=rzero
  · subst q;rw [mulZeroLeft,zeroNorm,mulZeroLeft]
  · by_cases hr:r=rzero
    · subst r;rw [mulZeroRight,zeroNorm,mulZeroRight]
    · unfold norm
      rw [if_neg (mulNonzero hq hr),if_neg hq,if_neg hr,valMulR hq hr,negAddCF]
      exact zpowAdd p (Nat.lt_trans (Nat.succ_pos 0) (primeLower p hp.out)) _ _

-- The actual rational inverse maps zero to zero, and is reciprocal on positive natural powers.
theorem invInvNat {a:Nat} (ha:0<a) : rinv (rinv (rnat a))=rnat a := by
  let b:=rinv (rnat a)
  have fields:=invNatFields ha
  have hn : ¬b.num<0 := fields.1.symm ▸ intNatNotNeg 1
  have hp : 0<b.num := fields.1.symm ▸ intNatPos 0
  change rinv b=rnat a
  unfold rinv
  rw [dif_neg hn,dif_pos hp]
  apply ratFields
  · exact congrArg Int.ofNat fields.2
  · exact congrArg Int.natAbs fields.1
theorem zpowInv (p:Nat) (hp:0<p) (k:Int) : rinv (rzpow (rnat p) k)=rzpow (rnat p) (Int.neg k) := by
  cases k with
  | ofNat n=>
    change rinv (rpow (rnat p) n)=rzpow (rnat p) (Int.neg (Int.ofNat n))
    rw [powNatFields,zpowNatNeg]
  | negSucc n=>
    change rinv (rinv (rpow (rnat p) (n+1)))=rpow (rnat p) (n+1)
    rw [powNatFields];exact invInvNat (powPosPA hp _)

theorem invNonzero {q:Rat} (hq:q≠rzero) : rinv q≠rzero := by
  have n := numeratorNonzero q hq
  unfold rinv
  split
  · intro eq
    have he : (Int.neg (Int.ofNat q.den)).natAbs=0 := congrArg Int.natAbs (congrArg Rat.num eq)
    exact q.den_nz ((absNeg (Int.ofNat q.den)).symm.trans he)
  · rename_i hn;split
    · intro eq;exact q.den_nz (Int.ofNat.inj (congrArg Rat.num eq))
    · exact hq

theorem normInv : ∀ {p:Nat} [_hp:Fact (Peanlib.PadicNormExact.Prime p)] (q:Rat),norm p (rinv q)=rinv (norm p q) := by
  intro p hp q
  by_cases hq:q=rzero
  · subst q;change norm p rzero=rinv (norm p rzero);rw [zeroNorm];rfl
  · unfold norm
    rw [if_neg (invNonzero hq),if_neg hq,invPrime p ((Peanlib.MathlibView.primeIff _).mpr hp.out)]
    exact (zpowInv p (Nat.lt_trans (Nat.succ_pos 0) (primeLower p hp.out)) _).symm

theorem exactDiv : ∀ {p:Nat} [_hp:Fact (Peanlib.PadicNormExact.Prime p)] (q r:Rat),norm p (div q r)=div (norm p q) (norm p r) := by
  intro p hp q r
  change norm p (mul q (rinv r))=mul (norm p q) (rinv (norm p r))
  rw [exactMul,normInv]

abbrev rneg := Peanlib.RatCoreBridge.rneg

theorem negNonzero {q:Rat} (hq:q≠rzero):rneg q≠rzero := by
  intro he
  have h : (rneg q).num.natAbs=0 := congrArg (fun r:Rat=>r.num.natAbs) he
  exact numeratorNonzero q hq ((absNeg q.num).symm.trans h)

theorem exactNeg : ∀ {p:Nat} (q:Rat),norm p (rneg q)=norm p q := by
  intro p q
  by_cases hq:q=rzero
  · subst q;rfl
  · unfold norm;rw [if_neg (negNonzero hq),if_neg hq]
    have hn : (rneg q).num.natAbs=q.num.natAbs := absNeg q.num
    have va : VGraph p q.num.natAbs (V p (rneg q).num.natAbs) := hn ▸ valGraph p (rneg q).num.natAbs
    have v := valUnique va (valGraph p q.num.natAbs)
    have eq : R p (rneg q)=R p q := by
      unfold R I
      exact congrArg (fun w=>Int.ofNat w-Int.ofNat (V p q.den)) v
    exact congrArg (fun z=>rzpow (rnat p) (Int.neg z)) eq
end Peanlib.PadicNormProduct
#print axioms Peanlib.PadicNormProduct.ratioMul
#print axioms Peanlib.PadicNormProduct.exactMul
#print axioms Peanlib.PadicNormProduct.normInv
#print axioms Peanlib.PadicNormProduct.exactDiv
#print axioms Peanlib.PadicNormProduct.ratioDiff
#print axioms Peanlib.PadicNormProduct.mulCrossNat
#print axioms Peanlib.PadicNormProduct.ratEqPosCross
#print axioms Peanlib.PadicNormProduct.zpowAdd
#print axioms Peanlib.PadicNormProduct.negAddCF

#print axioms Peanlib.RatProductBridge.productCross
#print axioms Peanlib.RatValuation.absMul
#print axioms Peanlib.RatProductBridge.productNumScale
#print axioms Peanlib.PadicNormProduct.mulZeroLeft
#print axioms Peanlib.PadicNormProduct.mulZeroRight
#print axioms Peanlib.PadicNormProduct.mulNonzero

#print axioms Peanlib.PadicNormProduct.exactNeg
