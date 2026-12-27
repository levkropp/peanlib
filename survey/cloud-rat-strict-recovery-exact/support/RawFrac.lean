import NNRatAdditionSupport
namespace Peanlib.CloudRawFrac
open Peanlib.RatCoreBridge Peanlib.RatOrderBridge Peanlib.RatProductBridge Peanlib.RatAdditionBridge Peanlib.RatSignedNormalizeBridge
open Peanis.Analysis.Difference
set_option linter.unusedSimpArgs false
theorem natAddMul (a b c:Nat) : (a+b)*c=a*c+b*c :=
 (Nat.mul_comm _ _).trans ((Nat.mul_add c a b).trans (congrArg₂ Nat.add (Nat.mul_comm c a) (Nat.mul_comm c b)))
theorem rAddComm (a b:Int) : Int.add a b=Int.add b a := by
 have ha := (Peanis.Analysis.Difference.add (ipos a) (ineg a) (ipos b) (ineg b)).trans (congrArg₂ Int.add (decode a) (decode b))
 have hb := (Peanis.Analysis.Difference.add (ipos b) (ineg b) (ipos a) (ineg a)).trans (congrArg₂ Int.add (decode b) (decode a))
 exact ha.symm.trans ((congrArg₂ value (Nat.add_comm _ _) (Nat.add_comm _ _)).trans hb)
theorem rAddAssoc (a b c:Int) : Int.add (Int.add a b) c=Int.add a (Int.add b c) := by
 have ha := (Peanis.Analysis.Difference.add _ _ _ _).trans (congrArg₂ Int.add (decode a) (decode b))
 have hb := (Peanis.Analysis.Difference.add _ _ _ _).trans (congrArg₂ Int.add (decode b) (decode c))
 have h1 := (Peanis.Analysis.Difference.add (ipos a+ipos b) (ineg a+ineg b) (ipos c) (ineg c)).trans (congrArg₂ Int.add ha (decode c))
 have h2 := (Peanis.Analysis.Difference.add (ipos a) (ineg a) (ipos b+ipos c) (ineg b+ineg c)).trans (congrArg₂ Int.add (decode a) hb)
 exact h1.symm.trans ((congrArg₂ value (Nat.add_assoc _ _ _) (Nat.add_assoc _ _ _)).trans h2)
theorem rZeroAdd (a:Int) : Int.add 0 a=a := (rAddComm 0 a).trans (Int.add_zero a)
theorem rAddMul (a b c:Int) : Int.mul (Int.add a b) c=Int.add (Int.mul a c) (Int.mul b c) := by
 let ap:=ipos a; let an:=ineg a
 let bp:=ipos b; let bn:=ineg b
 let cp:=ipos c; let cn:=ineg c
 have ha := (Peanis.Analysis.Difference.add ap an bp bn).trans (congrArg₂ Int.add (decode a) (decode b))
 have hL := (Peanis.Analysis.Difference.mul (ap+bp) (an+bn) cp cn).trans (congrArg₂ Int.mul ha (decode c))
 have haC := (Peanis.Analysis.Difference.mul ap an cp cn).trans (congrArg₂ Int.mul (decode a) (decode c))
 have hbC := (Peanis.Analysis.Difference.mul bp bn cp cn).trans (congrArg₂ Int.mul (decode b) (decode c))
 have hR := (Peanis.Analysis.Difference.add (ap*cp+an*cn) (an*cp+ap*cn) (bp*cp+bn*cn) (bn*cp+bp*cn)).trans (congrArg₂ Int.add haC hbC)
 have ep:(ap+bp)*cp+(an+bn)*cn=(ap*cp+an*cn)+(bp*cp+bn*cn) := by
  conv_lhs=>simp only [natAddMul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  conv_rhs=>simp only [natAddMul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
 have en:(an+bn)*cp+(ap+bp)*cn=(an*cp+ap*cn)+(bn*cp+bp*cn) := by
  conv_lhs=>simp only [natAddMul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  conv_rhs=>simp only [natAddMul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
 exact hL.symm.trans ((congrArg₂ value ep en).trans hR)
theorem rMulAdd (a b c:Int) : Int.mul a (Int.add b c)=Int.add (Int.mul a b) (Int.mul a c) :=
 (intMulComm a _).trans ((rAddMul b c a).trans (congrArg₂ Int.add (intMulComm b a) (intMulComm c a)))
theorem rZeroMul (a:Int) : Int.mul 0 a=0 := (intMulComm 0 a).trans (Int.mul_zero a)
theorem rMulLeftComm (a b c:Int) : Int.mul a (Int.mul b c)=Int.mul b (Int.mul a c) :=
 (intMulAssoc a b c).symm.trans ((congrArg (fun z=>Int.mul z c) (intMulComm a b)).trans (intMulAssoc b a c))
theorem rAddLeftComm (a b c:Int) : Int.add a (Int.add b c)=Int.add b (Int.add a c) :=
 (rAddAssoc a b c).symm.trans ((congrArg (fun z=>Int.add z c) (rAddComm a b)).trans (rAddAssoc b a c))
structure Frac where
 num : Int
 den : Nat
 pos : 0<den
def ofRat (a:Rat) : Frac := ⟨a.num,a.den,denPos a⟩
def ofInt (a:Int) : Frac := ⟨a,1,Nat.succ_pos 0⟩
def addF (a b:Frac) : Frac := ⟨Int.add (Int.mul a.num (Int.ofNat b.den)) (Int.mul b.num (Int.ofNat a.den)),a.den*b.den,Nat.mul_pos a.pos b.pos⟩
def mulF (a b:Frac) : Frac := ⟨Int.mul a.num b.num,a.den*b.den,Nat.mul_pos a.pos b.pos⟩
def EqF (a b:Frac) : Prop := Int.mul a.num (Int.ofNat b.den)=Int.mul b.num (Int.ofNat a.den)
theorem fields {a b:Frac} (hn:a.num=b.num) (hd:a.den=b.den) : a=b := by cases a; cases b; cases hn; cases hd; rfl
theorem FRefl (a:Frac) : EqF a a := rfl
theorem FSymm {a b:Frac} (h:EqF a b) : EqF b a := h.symm
theorem swapLast (a b c:Int) : Int.mul (Int.mul a b) c=Int.mul (Int.mul a c) b :=
 (intMulAssoc a b c).trans ((congrArg (Int.mul a) (intMulComm b c)).trans (intMulAssoc a c b).symm)
theorem FTrans {a b c:Frac} (h:EqF a b) (j:EqF b c) : EqF a c := by
 apply intCancelPos _ _ b.den b.pos
 exact (swapLast a.num (Int.ofNat c.den) (Int.ofNat b.den)).trans
  ((congrArg (fun z=>Int.mul z (Int.ofNat c.den)) h).trans
   ((swapLast b.num (Int.ofNat a.den) (Int.ofNat c.den)).trans
    ((congrArg (fun z=>Int.mul z (Int.ofNat a.den)) j).trans
      (swapLast c.num (Int.ofNat b.den) (Int.ofNat a.den)))))
theorem addFComm (a b:Frac) : addF a b=addF b a := fields (rAddComm _ _) (Nat.mul_comm _ _)
theorem mulFComm (a b:Frac) : mulF a b=mulF b a := fields (intMulComm _ _) (Nat.mul_comm _ _)
theorem addFAssoc (a b c:Frac) : addF (addF a b) c=addF a (addF b c) := by
 apply fields
 · change Int.add (Int.mul (Int.add (Int.mul a.num (Int.ofNat b.den)) (Int.mul b.num (Int.ofNat a.den))) (Int.ofNat c.den)) (Int.mul c.num (Int.mul (Int.ofNat a.den) (Int.ofNat b.den))) =
     Int.add (Int.mul a.num (Int.mul (Int.ofNat b.den) (Int.ofNat c.den))) (Int.mul (Int.add (Int.mul b.num (Int.ofNat c.den)) (Int.mul c.num (Int.ofNat b.den))) (Int.ofNat a.den))
   conv_lhs=>simp only [rAddMul,rMulAdd,intMulAssoc,intMulComm,rMulLeftComm,rAddAssoc,rAddComm,rAddLeftComm]
   conv_rhs=>simp only [rAddMul,rMulAdd,intMulAssoc,intMulComm,rMulLeftComm,rAddAssoc,rAddComm,rAddLeftComm]
 · exact Peanlib.Compare.mulAssoc _ _ _
theorem addFZero (a:Frac) : addF (ofInt 0) a=a := by
 apply fields
 · change Int.add (Int.mul 0 (Int.ofNat a.den)) (Int.mul a.num 1)=a.num
   rw [rZeroMul,intMulOne,rZeroAdd]
 · exact Nat.one_mul _
theorem mulFOne (a:Frac) : mulF (ofInt 1) a=a := by
 apply fields
 · exact Int.one_mul _
 · exact Nat.one_mul _
theorem mulFZero (a:Frac) : EqF (mulF (ofInt 0) a) (ofInt 0) := by
 change Int.mul (Int.mul 0 a.num) 1=Int.mul 0 (Int.ofNat (1*a.den))
 rw [rZeroMul,intMulOne,rZeroMul]
theorem addFCongLeft {a a':Frac} (b:Frac) (h:EqF a a') : EqF (addF a b) (addF a' b) := by
 change Int.mul (Int.add (Int.mul a.num (Int.ofNat b.den)) (Int.mul b.num (Int.ofNat a.den))) (Int.mul (Int.ofNat a'.den) (Int.ofNat b.den)) =
     Int.mul (Int.add (Int.mul a'.num (Int.ofNat b.den)) (Int.mul b.num (Int.ofNat a'.den))) (Int.mul (Int.ofNat a.den) (Int.ofNat b.den))
 rw [rAddMul,rAddMul]
 have e1 := congrArg (fun z=>Int.mul z (Int.mul (Int.ofNat b.den) (Int.ofNat b.den))) h
 have e2 : Int.mul (Int.mul b.num (Int.ofNat a.den)) (Int.mul (Int.ofNat a'.den) (Int.ofNat b.den)) =
           Int.mul (Int.mul b.num (Int.ofNat a'.den)) (Int.mul (Int.ofNat a.den) (Int.ofNat b.den)) := by
   conv_lhs=>simp only [intMulAssoc,intMulComm,rMulLeftComm]
   conv_rhs=>simp only [intMulAssoc,intMulComm,rMulLeftComm]
 calc
  _ = Int.add (Int.mul (Int.mul a.num (Int.ofNat a'.den)) (Int.mul (Int.ofNat b.den) (Int.ofNat b.den))) (Int.mul (Int.mul b.num (Int.ofNat a.den)) (Int.mul (Int.ofNat a'.den) (Int.ofNat b.den))) := congrArg₂ Int.add (intMulInterchange _ _ _ _) rfl
  _ = Int.add (Int.mul (Int.mul a'.num (Int.ofNat a.den)) (Int.mul (Int.ofNat b.den) (Int.ofNat b.den))) (Int.mul (Int.mul b.num (Int.ofNat a'.den)) (Int.mul (Int.ofNat a.den) (Int.ofNat b.den))) := congrArg₂ Int.add e1 e2
  _ = _ := congrArg₂ Int.add (intMulInterchange _ _ _ _).symm rfl
theorem addFCongRight (a:Frac) {b b':Frac} (h:EqF b b') : EqF (addF a b) (addF a b') := by rw [addFComm a b,addFComm a b']; exact addFCongLeft a h
theorem mulFCongLeft {a a':Frac} (b:Frac) (h:EqF a a') : EqF (mulF a b) (mulF a' b) :=
 (intMulInterchange _ _ _ _).trans ((congrArg (fun z=>Int.mul z (Int.mul b.num (Int.ofNat b.den))) h).trans (intMulInterchange _ _ _ _).symm)
theorem mulFCongRight (a:Frac) {b b':Frac} (h:EqF b b') : EqF (mulF a b) (mulF a b') := by rw [mulFComm a b,mulFComm a b']; exact mulFCongLeft a h
theorem addRatRaw (cert:AddCert) (a b:Rat) : EqF (ofRat (radd cert a b)) (addF (ofRat a) (ofRat b)) :=
 (intMulAssoc _ _ _).symm.trans (addCross cert a b)
theorem mulRatRaw (cert:ProductCert) (a b:Rat) : EqF (ofRat (rmul cert a b)) (mulF (ofRat a) (ofRat b)) :=
 (intMulAssoc _ _ _).symm.trans (productCross cert a b)
#print axioms rAddMul
#print axioms FTrans
#print axioms addFAssoc
#print axioms addFCongLeft
#print axioms mulFCongLeft
#print axioms addRatRaw
#print axioms mulRatRaw
end Peanlib.CloudRawFrac
