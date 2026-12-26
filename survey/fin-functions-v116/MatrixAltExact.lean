import FinTupleCons
import ModListScalar
import Mathlib.Data.Fin.VecNotation
namespace Peanlib.MatrixAltExact
open Peanlib.FinTableBase Peanlib.FinTupleIndex Peanlib.FinTupleCons
set_option linter.unusedVariables false
abbrev RG (n m r:Nat):=NPair (m = 0 → r = n) (NLt 0 m → NPair (NLt r m) (NEx fun q=>m*q+r=n))
abbrev MG (n a b:Nat):=NEx (fun u=>NEx fun v=>a+n*u=b+n*v)
abbrev EvenBound:=∀ n i:Nat,NLt i n → NLt (i+i) (n+n)
abbrev OddBound:=∀ n i:Nat,NLt i n → NLt (i+i+1) (n+n)
abbrev CutBound:=∀ n z d:Nat,n+d=z → NLt z (n+n) → NLt d n
abbrev SmallLaw:=∀ n k r:Nat,RG k n r → NLt k n → r = k
abbrev RightLaw:=∀ n k r d:Nat,RG k n r → n+d = k → NLt d n → r = d
abbrev AddOddLaw:=∀ n x y u z:Nat,RG x n y → RG 1 n u → RG (y+u) n z → MG n z (x+1)
abbrev AltCert:=NPair EvenBound (NPair OddBound (NPair CutBound (NPair SmallLaw (NPair RightLaw AddOddLaw))))
theorem evenBound (c:AltCert):EvenBound:=fun n i h no=>c (fun law _=>law n i h no)
theorem oddBound (c:AltCert):OddBound:=fun n i h no=>c (fun _ q=>q (fun law _=>law n i h no))
theorem cutBound (c:AltCert):CutBound:=fun n z d h g no=>c (fun _ q=>q (fun _ q=>q (fun law _=>law n z d h g no)))
theorem remGraph (a m:Nat):RG a m (a%m) := by
 intro h
 apply h
 · intro e;cases e;exact Peanlib.Compare.modZero a
 · intro hp no
   have hm:0<m:=(nLtIff _ _).mp hp
   exact no ((nLtIff _ _).mpr (Nat.mod_lt a hm)) (fun f=>f (a/m) (Peanlib.Compare.splitNat hm a))
theorem smallMod (c:AltCert) {n k:Nat} (h:k<n):k%n=k:=Decidable.byContradiction (fun no=>c (fun _ q=>q (fun _ q=>q (fun _ q=>q (fun law _=>no (law n k _ (remGraph k n) ((nLtIff _ _).mpr h)))))))
theorem rightMod (c:AltCert) {n k d:Nat} (h:n+d=k) (g:d<n):k%n=d:=Decidable.byContradiction (fun no=>c (fun _ q=>q (fun _ q=>q (fun _ q=>q (fun _ q=>q (fun law _=>no (law n k _ d (remGraph k n) h ((nLtIff _ _).mpr g))))))))
theorem oddMod (c:AltCert) (n x:Nat):MG n ((x%n+1%n)%n) (x+1):=fun no=>c (fun _ q=>q (fun _ q=>q (fun _ q=>q (fun _ q=>q (fun _ law=>law n x _ _ _ (remGraph x n) (remGraph 1 n) (remGraph (x%n+1%n) n) no)))))

theorem oddBoundNative {n i:Nat} (h:i<n):i+i+1<n+n:=by
 have e:(i+i+1)+1=(i+1)+(i+1):=((Nat.succ_add i i.succ).trans (congrArg Nat.succ (Nat.add_succ i i))).symm
 exact Eq.mp (congrArg (fun z=>z≤n+n) e.symm) (Nat.add_le_add h h)
theorem evenBoundNative {n i:Nat} (h:i<n):i+i<n+n:=Nat.lt_trans (Nat.lt_succ_self _) (oddBoundNative h)

def alt0CF {α:Type u} {m n:Nat} (h:m=n+n) (v:Fin m → α) (i:Fin n):α:=v ⟨i.val+i.val,h.symm ▸ evenBoundNative i.isLt⟩
def alt1CF {α:Type u} {m n:Nat} (h:m=n+n) (v:Fin m → α) (i:Fin n):α:=v ⟨i.val+i.val+1,h.symm ▸ oddBoundNative i.isLt⟩
def vecAppendCF {α:Type u} {m n o:Nat} (h:o=m+n) (f:Fin m → α) (g:Fin n → α) (i:Fin o):α:=appendCF f g (Fin.cast h i)
def oneCF (n:Nat):Fin (n+1):=⟨1%(n+1),Nat.mod_lt _ (Nat.succ_pos _)⟩
def residueIndex {n:Nat} (hn:0<n) (x:Nat):Fin n:=⟨x%n,Nat.mod_lt _ hn⟩

theorem appendDup (c:AltCert) {α:Type u} {n:Nat} (hn:0<n) (f:Fin n → α) (i:Fin (n+n)):
 appendCF f f i=f (residueIndex hn i.val) := by
 by_cases h:i.val<n
 · unfold appendCF addCasesCF
   rw [dif_pos h]
   exact (transportConst (leftEq i h) (f (i.castLT h))).trans (congrArg f (show i.castLT h = residueIndex hn i.val from Fin.eq_of_val_eq (smallMod c h).symm))
 · have hge:n≤i.val:=Nat.le_of_not_gt h
   have e:n+(i.val-n)=i.val:=addSub hge
   have hb:i.val-n<n:=(nLtIff _ _).mp (cutBound c n i.val (i.val-n) e ((nLtIff _ _).mpr i.isLt))
   unfold appendCF addCasesCF
   rw [dif_neg h]
   exact (transportConst (rightEq i hge) (f (rightIndex i hge))).trans (congrArg f (show rightIndex i hge = residueIndex hn i.val from Fin.eq_of_val_eq (rightMod c e hb).symm))

theorem evenNative (c:AltCert) {α:Type u} {n:Nat} (f:Fin (n+1) → α) (i:Fin (n+1)):
 f (Fin.add i i)=alt0CF rfl (vecAppendCF rfl f f) i := by
 let q:Fin ((n+1)+(n+1)):=⟨i.val+i.val,(nLtIff _ _).mp (evenBound c (n+1) i.val ((nLtIff _ _).mpr i.isLt))⟩
 change f (Fin.add i i)=appendCF f f q
 exact (appendDup c (Nat.succ_pos _) f q).symm

theorem oddNative (c:AltCert) {α:Type u} {n:Nat} (f:Fin (n+1) → α) (i:Fin (n+1)):
 f (Fin.add (Fin.add i i) (oneCF n))=alt1CF rfl (vecAppendCF rfl f f) i := by
 let q:Fin ((n+1)+(n+1)):=⟨i.val+i.val+1,(nLtIff _ _).mp (oddBound c (n+1) i.val ((nLtIff _ _).mpr i.isLt))⟩
 let j:=Fin.add (Fin.add i i) (oneCF n)
 have he: j.val % (n+1)=q.val%(n+1):=(Peanlib.Compare.nModEqIff _ _ _).mp (oddMod c (n+1) (i.val+i.val))
 have ej:j=residueIndex (Nat.succ_pos n) q.val:=Fin.eq_of_val_eq ((smallMod c j.isLt).symm.trans he)
 change f j=appendCF f f q
 exact (congrArg f ej).trans (appendDup c (Nat.succ_pos _) f q).symm

theorem consBit0 (c:AltCert) {α:Type u} {n:Nat} (x:α) (u:Fin n → α) (i:Fin (n+1)):
 consCF (α:=fun _=>α) x u (Fin.add i i)=alt0CF rfl (vecAppendCF rfl (consCF (α:=fun _=>α) x u) (consCF (α:=fun _=>α) x u)) i := evenNative c _ i

theorem consBit1 (c:AltCert) {α:Type u} {n:Nat} (x:α) (u:Fin n → α) (i:Fin (n+1)):
 consCF (α:=fun _=>α) x u (Fin.add (Fin.add i i) (oneCF n))=alt1CF rfl (vecAppendCF rfl (consCF (α:=fun _=>α) x u) (consCF (α:=fun _=>α) x u)) i := oddNative c _ i
end Peanlib.MatrixAltExact
#print axioms Peanlib.MatrixAltExact.evenBound
#print axioms Peanlib.MatrixAltExact.oddBound
#print axioms Peanlib.MatrixAltExact.cutBound
#print axioms Peanlib.MatrixAltExact.remGraph
#print axioms Peanlib.MatrixAltExact.smallMod
#print axioms Peanlib.MatrixAltExact.rightMod
#print axioms Peanlib.MatrixAltExact.oddMod
#print axioms Peanlib.MatrixAltExact.oddBoundNative
#print axioms Peanlib.MatrixAltExact.evenBoundNative
#print axioms Peanlib.MatrixAltExact.alt0CF
#print axioms Peanlib.MatrixAltExact.alt1CF
#print axioms Peanlib.MatrixAltExact.vecAppendCF
#print axioms Peanlib.MatrixAltExact.oneCF
#print axioms Peanlib.MatrixAltExact.residueIndex
#print axioms Peanlib.MatrixAltExact.appendDup
#print axioms Peanlib.MatrixAltExact.evenNative
#print axioms Peanlib.MatrixAltExact.oddNative
#print axioms Peanlib.MatrixAltExact.consBit0
#print axioms Peanlib.MatrixAltExact.consBit1