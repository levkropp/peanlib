import HalfEnumNative
import HalfGraphDecomp
namespace Peanlib.HalfMaskNative
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.RoughReciprocalFullGraph
open Peanlib.HalfReciprocalFullGraph Peanlib.HalfEnumNative
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
noncomputable section

def bitValue (k d i:Nat) : Nat := if readNat (primeNative k) i∣d then 1 else 0
def maskValue (k d:Nat) : Nat→Nat
  | 0=>0
  | i+1=>maskValue k d i*2+bitValue k d i

theorem bitBound (k d i:Nat) : bitValue k d i<2 := by
  unfold bitValue
  by_cases h:readNat (primeNative k) i∣d
  · rw [if_pos h]; exact Nat.lt_succ_self _
  · rw [if_neg h]; exact Nat.zero_lt_succ _
theorem bitMeaning (k d i:Nat) : bitValue k d i=1 ↔ readNat (primeNative k) i∣d := by
  unfold bitValue
  by_cases h:readNat (primeNative k) i∣d
  · rw [if_pos h]; exact ⟨fun _=>h,fun _=>rfl⟩
  · rw [if_neg h]; exact ⟨fun e=>False.elim (Nat.noConfusion e),fun e=>(h e).elim⟩

theorem maskLocalRealize (k d i:Nat) :
    MaskLocal d (readNat (primeNative k) i) (bitValue k d i) (maskValue k d i) (maskValue k d (i+1)) := by
  apply pBoth ((nLtIff _ _).mpr (bitBound k d i))
  apply pBoth
  · exact pBoth (fun eq=>(nDvdIff _ _).mpr ((bitMeaning k d i).mp eq))
      (fun dv=>(bitMeaning k d i).mpr ((nDvdIff _ _).mp dv))
  · rfl

theorem maskGraphTable (k d pa pb ma mb ba bb:Nat)
    (tp:Table pa pb (primeNative k).length (readNat (primeNative k)))
    (tm:Table ma mb ((primeNative k).length+1) (maskValue k d))
    (tb:Table ba bb (primeNative k).length (bitValue k d)) :
    MaskGraph pa pb (primeNative k).length d ma mb ba bb (maskValue k d (primeNative k).length) := by
  apply pBoth (firstCell tm); apply pBoth (lastCell tm)
  intro i p bit x y hi hp hb hx hy
  have hi' := (nLtIff _ _).mp hi
  have ep := cellUnique hp (tp i hi)
  have eb := cellUnique hb (tb i hi)
  have ex := cellUnique hx (tm i ((nLtIff _ _).mpr (Nat.lt_trans hi' (Nat.lt_succ_self _))))
  have ey := cellUnique hy (tm (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ hi')))
  subst p; subst bit; subst x; subst y
  exact maskLocalRealize k d i

def rankVal (k N n:Nat) : Nat :=
  if h:0<n then
    let ab := Peanlib.HalfGraphDecomp.DecompChoice certDecomp n h
    maskValue k ab.val.1 (primeNative k).length * N.sqrt + ab.val.2.pred
  else 0

theorem rankExistsRealize (k N n pa pb:Nat) (hn:0<n)
    (tp:Table pa pb (primeNative k).length (readNat (primeNative k))) :
    RankExists pa pb (primeNative k).length n N.sqrt (rankVal k N n) := by
  let ab := Peanlib.HalfGraphDecomp.DecompChoice certDecomp n hn
  let d:=ab.val.1
  let r:=ab.val.2.pred
  let M:=maskValue k d (primeNative k).length
  have dpos : 0<d := ab.property.1
  have bp : 0<ab.val.2 := ab.property.2.1
  have predEq : r+1=ab.val.2 := Nat.succ_pred_eq_of_pos bp
  have split : (r+1)*(r+1)*d=n := by rw [predEq]; exact ab.property.2.2.1
  have sf : SquareFreePA d := fun q h=>ab.property.2.2.2 q ((nDvdIff _ _).mp h)
  have codeEq : rankVal k N n=M*N.sqrt+r := dif_pos hn
  intro noD; apply noD d; intro noR; apply noR r
  intro noMA
  apply tableExists certAppend (maskValue k d) ((primeNative k).length+1)
  intro ma ta; apply ta; intro mb tm
  apply noMA ma; intro noMB; apply noMB mb; intro noBA
  apply tableExists certAppend (bitValue k d) (primeNative k).length
  intro ba tba; apply tba; intro bb tb
  apply noBA ba; intro noBB; apply noBB bb; intro noM; apply noM M
  exact pBoth ((nLtIff _ _).mpr dpos) (pBoth split (pBoth sf
    (pBoth (maskGraphTable k d pa pb ma mb ba bb tp tm tb) codeEq)))

def rankTrace (k N:Nat) (i:Nat) : Nat := rankVal k N (readNat (smoothNative N k) i)

theorem rankGraphTable (k N pa pb ea eb ra rb:Nat)
    (tp:Table pa pb (primeNative k).length (readNat (primeNative k)))
    (te:Table ea eb (smoothNative N k).length (readNat (smoothNative N k)))
    (tr:Table ra rb (smoothNative N k).length (rankTrace k N)) :
    RankGraph pa pb (primeNative k).length ea eb (smoothNative N k).length ra rb N.sqrt := by
  intro i n x hi hn hx
  have en := cellUnique hn (te i hi)
  have er := cellUnique hx (tr i hi)
  subst n; subst x
  have mem := (smoothNativeMem N k _).mp (readNatMem _ _ ((nLtIff _ _).mp hi))
  have pos := Nat.zero_lt_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers (Nat.mem_smoothNumbersUpTo.mp mem).2)
  exact rankExistsRealize k N _ pa pb pos tp

end
end Peanlib.HalfMaskNative
#print axioms Peanlib.HalfMaskNative.maskGraphTable
#print axioms Peanlib.HalfMaskNative.rankGraphTable
