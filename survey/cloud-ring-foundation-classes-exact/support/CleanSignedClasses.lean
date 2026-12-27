import SignedClassHost
import Mathlib.Algebra.Order.Group.Int
namespace Peanlib.CleanSignedClasses
open Peanlib.SignedEncoding Peanlib.SignedClassHost
set_option warn.classDefReducibility false
set_option linter.unusedSimpArgs false
theorem codeCongr {a b:Code} (hp:a.pos=b.pos) (hn:a.neg=b.neg) : a=b :=
  match a,b with
  | ⟨_p,n⟩,⟨q,_m⟩ => (congrArg (fun x=>Code.mk x n) hp).trans (congrArg (fun x=>Code.mk q x) hn)
theorem addAssocCF (a b c:Int) : (a+b)+c=a+(b+c) := by
 let x:=encode a; let y:=encode b; let z:=encode c
 have e : rawAdd (rawAdd x y) z = rawAdd x (rawAdd y z) := codeCongr (Nat.add_assoc x.pos y.pos z.pos) (Nat.add_assoc x.neg y.neg z.neg)
 have h:=congrArg decode e
 rw [rawAdd_correct,rawAdd_correct,rawAdd_correct,rawAdd_correct,show decode x=a from decode_encode a,show decode y=b from decode_encode b,show decode z=c from decode_encode c] at h
 exact h
theorem zeroAddCF (a:Int) : 0+a=a := by
 let x:=encode a
 have e : rawAdd (natCode 0) x=x := codeCongr (Nat.zero_add x.pos) (Nat.zero_add x.neg)
 have h:=congrArg decode e
 rw [rawAdd_correct,natCode_correct,show decode x=a from decode_encode a] at h
 exact h
theorem zeroMulCF (a:Int) : 0*a=0 := by
 let x:=encode a
 have e : rawMul (natCode 0) x=natCode 0 := codeCongr (by change 0*x.pos+0*x.neg=0; rw [Nat.zero_mul,Nat.zero_mul]) (by change 0*x.pos+0*x.neg=0; rw [Nat.zero_mul,Nat.zero_mul])
 have h:=congrArg decode e
 rw [rawMul_correct,natCode_correct,show decode x=a from decode_encode a] at h
 exact h
theorem nsmulSuccCF (n:Nat)(a:Int) : (Int.ofNat n.succ)*a=(Int.ofNat n)*a+a := by
 let x:=encode a
 have e : rawMul (natCode n.succ) x=rawAdd (rawMul (natCode n) x) x := by
  apply codeCongr
  · change n.succ*x.pos+0*x.neg=(n*x.pos+0*x.neg)+x.pos
    rw [Nat.succ_mul,Nat.zero_mul,Nat.add_zero,Nat.add_zero]
  · change 0*x.pos+n.succ*x.neg=(0*x.pos+n*x.neg)+x.neg
    rw [Nat.succ_mul,Nat.zero_mul,Nat.zero_add,Nat.zero_add]
 have h:=congrArg decode e
 rw [rawMul_correct,rawAdd_correct,rawMul_correct,natCode_correct,natCode_correct,show decode x=a from decode_encode a] at h
 exact h
def addComm : AddCommMonoid Int where
 add := Int.add
 add_assoc := addAssocCF
 zero := Int.ofNat 0
 zero_add := zeroAddCF
 add_zero := Int.add_zero
 add_comm := addCommCF
 nsmul n a := Int.mul (Int.ofNat n) a
 nsmul_zero := zeroMulCF
 nsmul_succ := nsmulSuccCF
def addMonoid := addComm.toAddMonoid
theorem leReflCF (a:Int) : a≤a := by
 let x:=encode a
 have h:decode x≤decode x := (le_iff x x).mp (by change x.pos+x.neg≤x.neg+x.pos; exact (Nat.add_comm x.pos x.neg) ▸ Nat.le_refl (x.pos+x.neg))
 exact (decode_encode a) ▸ h
theorem addCancelCF (a b c:Nat) (h:a+b=a+c) : b=c := by
 induction a with
 | zero => simpa only [Nat.zero_add] using h
 | succ a ih => rw [Nat.succ_add,Nat.succ_add] at h; exact ih (Nat.succ.inj h)
theorem shuffle6 (a b c d e f:Nat) : (a+b)+((c+d)+(e+f))=((c+b)+e)+((a+d)+f) := by
 calc
  _ = a+(b+(c+(d+(e+f)))) := (Nat.add_assoc a b _).trans (congrArg (fun q=>a+(b+q)) (Nat.add_assoc c d (e+f)))
  _ = c+(b+(e+(a+(d+f)))) := by
   rw [Nat.add_left_comm a b,Nat.add_left_comm a c,Nat.add_left_comm b c,Nat.add_left_comm d e,Nat.add_left_comm a e]
  _ = _ := ((Nat.add_assoc (c+b) e ((a+d)+f)).trans ((Nat.add_assoc c b (e+((a+d)+f))).trans (congrArg (fun q=>c+(b+(e+q))) (Nat.add_assoc a d f)))).symm
theorem shuffle4 (a b c d:Nat) : (a+b)+(c+d)=(b+c)+(a+d) := by
 calc
  _ = a+(b+(c+d)) := Nat.add_assoc a b _
  _ = b+(c+(a+d)) := by rw [Nat.add_left_comm a b,Nat.add_left_comm a c]
  _ = _ := (Nat.add_assoc b c _).symm
#print axioms shuffle6
#print axioms shuffle4
theorem leTransCF (a b c:Int) (h:a≤b) (j:b≤c) : a≤c := by
 let x:=encode a; let y:=encode b; let z:=encode c
 have hx: decode x=a := decode_encode a
 have hy: decode y=b := decode_encode b
 have hz: decode z=c := decode_encode c
 have h1:Le x y := (le_iff _ _).mpr (hx.symm ▸ hy.symm ▸ h)
 have h2:Le y z := (le_iff _ _).mpr (hy.symm ▸ hz.symm ▸ j)
 obtain ⟨d,hd⟩:=Nat.le.dest h1
 obtain ⟨e,he⟩:=Nat.le.dest h2
 change (x.pos+y.neg)+d=x.neg+y.pos at hd
 change (y.pos+z.neg)+e=y.neg+z.pos at he
 have hs : (y.pos+y.neg)+((x.pos+z.neg)+(d+e))=(y.pos+y.neg)+(x.neg+z.pos) :=
  calc
   _ = ((x.pos+y.neg)+d)+((y.pos+z.neg)+e) := shuffle6 y.pos y.neg x.pos z.neg d e
   _ = (x.neg+y.pos)+(y.neg+z.pos) := by rw [hd,he]
   _ = _ := shuffle4 x.neg y.pos y.neg z.pos
 have h3:Le x z := Nat.le.intro (addCancelCF _ _ _ hs)
 have h4 := (le_iff _ _).mp h3
 exact hx ▸ hz ▸ h4
theorem ltIffCF (a b:Int) : a<b ↔ a≤b ∧ ¬ b≤a := by
 let x:=encode a; let y:=encode b
 have hx:decode x=a := decode_encode a
 have hy:decode y=b := decode_encode b
 have h1 := rawLtIff x y
 have h2 := le_iff x y
 have h3 := le_iff y x
 rw [hx,hy] at h1 h2
 rw [hy,hx] at h3
 have hsym : (y.pos+x.neg≤y.neg+x.pos) ↔ (x.neg+y.pos≤x.pos+y.neg) := by rw [Nat.add_comm y.pos x.neg,Nat.add_comm y.neg x.pos]
 exact h1.symm.trans ((Nat.lt_iff_le_and_not_ge).trans (and_congr h2 (not_congr (hsym.symm.trans h3))))
def preorder : Preorder Int where
 le := Int.le
 lt := Int.lt
 le_refl := leReflCF
 le_trans := leTransCF
 lt_iff_le_not_ge := ltIffCF
open Lean Elab Command in
run_cmd liftTermElabM do
 let env←getEnv
 let pairs:List (Expr×Expr):=[
 (mkConst `Peanlib.CleanSignedClasses.addComm,mkConst `Int.instAddCommMonoid),
 (mkConst `Peanlib.CleanSignedClasses.addMonoid,mkApp2 (mkConst ``SubNegMonoid.toAddMonoid [Level.zero]) (mkConst ``Int) (mkApp2 (mkConst ``AddGroup.toSubNegMonoid [Level.zero]) (mkConst ``Int) (mkApp2 (mkConst ``AddCommGroup.toAddGroup [Level.zero]) (mkConst ``Int) (mkConst `Int.instAddCommGroup)))),
 (mkConst `Peanlib.CleanSignedClasses.preorder,mkApp2 (mkConst ``PartialOrder.toPreorder [Level.zero]) (mkConst ``Int) (mkApp2 (mkConst ``SemilatticeInf.toPartialOrder [Level.zero]) (mkConst ``Int) (mkApp2 (mkConst ``Lattice.toSemilatticeInf [Level.zero]) (mkConst ``Int) (mkConst `instLatticeInt))))]
 for (x,y) in pairs do
  let .ok true:=Kernel.isDefEq env {} x y | throwError "actual signed instance mismatch {x} {y}"
  IO.println "actual signed instance kernel defeq"
#print axioms addAssocCF
#print axioms zeroAddCF
#print axioms zeroMulCF
#print axioms nsmulSuccCF
#print axioms addComm
#print axioms addMonoid
#print axioms leReflCF
#print axioms leTransCF
#print axioms ltIffCF
#print axioms preorder
end Peanlib.CleanSignedClasses
