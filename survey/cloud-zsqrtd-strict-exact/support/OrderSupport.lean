import OrderClassReplay
import ZsqrtdMulSupport
namespace Peanlib.QuadOrderRecovered
open Peanlib.Compare Peanlib.SignedEncoding Peanlib.ZsqrtdMulSupport
abbrev Arch := ∀ d a b c:Nat,NG d 1 (pc (a+d*b)) ⟨c,b⟩
abbrev Total := ∀ c d ap an bp bn:Nat,Normal ⟨ap,an⟩→Normal ⟨bp,bn⟩→
 (¬NG c d ⟨ap,an⟩ ⟨bp,bn⟩)→NG c d ⟨an,ap⟩ ⟨bn,bp⟩
abbrev Coord := ∀ d ap an bp bn cp cn ep en rp rn ip iN:Nat,
 nle (ap+cn) (an+cp)→nle (bp+en) (bn+ep)→Normal ⟨rp,rn⟩→Normal ⟨ip,iN⟩→
 Eqv (rawAdd ⟨cp,cn⟩ (rawNeg ⟨ap,an⟩)) ⟨rp,rn⟩→
 Eqv (rawAdd ⟨ep,en⟩ (rawNeg ⟨bp,bn⟩)) ⟨ip,iN⟩→NG d 1 ⟨rp,rn⟩ ⟨ip,iN⟩
abbrev Cert := nPair Arch (nPair Total Coord)
theorem checked : Cert := OrderClassReplay.exportedNegative
theorem lft {P Q:Prop}[Stable P](h:nPair P Q):P:=Stable.take (fun no=>h (fun p _=>no p))
theorem rgt {P Q:Prop}[Stable Q](h:nPair P Q):Q:=Stable.take (fun no=>h (fun _ q=>no q))
theorem archCF : Arch := lft checked
theorem totalCF : Total := lft (rgt checked)
theorem coordCF : Coord := rgt (rgt checked)
def qNat {d:Int}(n:Nat):Zsqrtd d := ⟨Int.ofNat n,0⟩
def qSub {d:Int}(a b:Zsqrtd d):Zsqrtd d := ⟨a.re-b.re,a.im-b.im⟩
def qLe {d:Nat}(a b:Zsqrtd (Int.ofNat d)):Prop := Zsqrtd.Nonneg (qSub b a)
theorem encNeg (a:Int):encode (-a)=rawNeg (encode a) := by
 cases a with
 | ofNat n=>cases n <;> rfl
 | negSucc n=>rfl
theorem intZeroAdd (a:Int):0+a=a := by
 cases a with
 | ofNat n=>exact congrArg Int.ofNat (Nat.zero_add n)
 | negSucc n=>rfl
theorem intZeroSub (a:Int):0-a= -a := by rw [Int.sub_eq_add_neg]; exact intZeroAdd _
theorem subDecode (a b:Int):decode (rawAdd (encode a) (rawNeg (encode b)))=a-b := by
 calc
  _ = decode (encode a)+decode (rawNeg (encode b)) := rawAdd_correct _ _
  _ = a+ -b := congrArg₂ Int.add (decode_encode _) ((rawNeg_correct _).trans (congrArg Int.neg (decode_encode _)))
  _ = _ := Int.sub_eq_add_neg.symm
theorem subGraph (a b:Int):Eqv (rawAdd (encode a) (rawNeg (encode b))) (encode (a-b)) :=
 (eqv_iff _ _).mpr ((subDecode a b).trans (decode_encode (a-b)).symm)
theorem subNegSwap (a b:Int):a-b= -(b-a) := by
 let A:=encode a; let B:=encode b
 have h:rawAdd A (rawNeg B)=rawNeg (rawAdd B (rawNeg A)) := congrArg₂ Code.mk (Nat.add_comm A.pos B.neg) (Nat.add_comm A.neg B.pos)
 exact (subDecode a b).symm.trans ((congrArg decode h).trans ((rawNeg_correct _).trans (congrArg Int.neg (subDecode b a))))
theorem nonnegTotal {d:Nat}(a:Zsqrtd (Int.ofNat d)):Zsqrtd.Nonneg a∨Zsqrtd.Nonneg (-a) := by
 rcases a with ⟨r,i⟩
 have E:=graphIff d 1 r i
 have F:=graphIff d 1 (-r) (-i)
 rw [encNeg,encNeg] at F
 match Zsqrtd.decidableNonnegg d 1 r i with
 | .isTrue h=>exact Or.inl h
 | .isFalse h=>exact Or.inr (F.mp (totalCF d 1 _ _ _ _ (encode_normal _) (encode_normal _) (fun g=>h (E.mp g))))
theorem exactTotal {d:Nat}(a b:Zsqrtd (Int.ofNat d)):qLe a b∨qLe b a := by
 let z:=qSub b a
 have e:qSub a b= -z := ext (subNegSwap _ _) (subNegSwap _ _)
 cases nonnegTotal z with
 | inl h=>exact Or.inl h
 | inr h=>
   apply Or.inr
   change Zsqrtd.Nonneg (qSub a b)
   rw [e]
   exact h
theorem exactCoord {d:Nat}{x y z w:Int}(h:x≤z)(k:y≤w):qLe (⟨x,y⟩:Zsqrtd (Int.ofNat d)) ⟨z,w⟩ := by
 let A:=encode x;let B:=encode y;let C:=encode z;let D:=encode w
 let R:=encode (z-x);let I:=encode (w-y)
 have hx:Le A C := (le_iff _ _).mpr (show decode (encode x)≤decode (encode z) from by rw [decode_encode,decode_encode]; exact h)
 have hy:Le B D := (le_iff _ _).mpr (show decode (encode y)≤decode (encode w) from by rw [decode_encode,decode_encode]; exact k)
 exact (graphIff d 1 (z-x) (w-y)).mp (coordCF d A.pos A.neg B.pos B.neg C.pos C.neg D.pos D.neg R.pos R.neg I.pos I.neg ((nleIff _ _).mpr hx) ((nleIff _ _).mpr hy) (encode_normal _) (encode_normal _) (subGraph z x) (subGraph w y))
theorem exactArch {d:Nat}(a:Zsqrtd (Int.ofNat d)):∃ n:Nat,qLe a (qNat n) := by
 let A:=encode a.re;let B:=encode a.im
 let n:=A.pos+d*B.pos
 let R:=pc (A.neg+d*B.pos)
 have h:Eqv (rawAdd (pc n) (rawNeg A)) R := by
  change ((A.pos+d*B.pos)+A.neg)+0=(0+A.pos)+(A.neg+d*B.pos)
  rw [Nat.add_zero,Nat.zero_add,Nat.add_assoc,Nat.add_comm (d*B.pos) A.neg]
 have realEq:Int.ofNat n-a.re=Int.ofNat (A.neg+d*B.pos) := by
  exact (subDecode _ _).symm.trans (((eqv_iff _ _).mp h).trans (Peanis.Analysis.Difference.pos _))
 have imagEq:0-a.im= -a.im:=intZeroSub _
 refine ⟨n,?_⟩
 change Zsqrtd.Nonnegg d 1 (Int.ofNat n-a.re) (0-a.im)
 rw [realEq,imagEq]
 apply (graphIff d 1 (Int.ofNat (A.neg+d*B.pos)) (-a.im)).mp
 rw [encNeg]
 exact archCF d A.neg B.pos B.neg
end Peanlib.QuadOrderRecovered
#print axioms Peanlib.QuadOrderRecovered.checked
#print axioms Peanlib.QuadOrderRecovered.exactArch
#print axioms Peanlib.QuadOrderRecovered.exactTotal
#print axioms Peanlib.QuadOrderRecovered.exactCoord
