import KummerGraphBridgeBase
namespace Peanlib.KummerDigitGraphExact
open Peanlib.ScopeListSum Peanlib.DigitTelescopeExact Peanlib.LegendreExact Peanlib.KummerExact Peanlib.KummerGraphExact
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
abbrev DigitTraceStep (p l ac astr bc bs:Nat) := ∀ i q t:Nat,
    NLt i l → Cell ac astr i q → Cell bc bs i t →
    NEx fun u => NEx fun r => NPair (DGraph q p u r)
      (NPair (Cell ac astr (i+1) u) (Cell bc bs (i+1) (t+r)))
abbrev DigitTrace (p n S:Nat) := NEx fun l => NEx fun ac => NEx fun astr => NEx fun bc => NEx fun bs =>
  NPair (Cell ac astr 0 n) (NPair (Cell bc bs 0 0)
    (NPair (Cell ac astr l 0) (NPair (Cell bc bs l S) (DigitTraceStep p l ac astr bc bs))))
abbrev DigitLaw := ∀ p pred n k S1 S2 S3 coeff e:Nat,
  NPr p → p=pred.succ → CGraph (n+k) k coeff → NFac coeff p e →
  DigitTrace p n S1 → DigitTrace p k S2 → DigitTrace p (n+k) S3 →
  pred*e+S3=S1+S2

theorem digitStepLaw (p n ac astr bc bs:Nat) (hp:2≤p)
    (ta:Table ac astr ((cleanDigits p n).length+1) (quotientScan p n))
    (tb:Table bc bs ((cleanDigits p n).length+1) (scan (cleanDigits p n) 0)) :
    DigitTraceStep p (cleanDigits p n).length ac astr bc bs := by
  let l:=cleanDigits p n
  let Q:=quotientScan p n
  let B:=scan l 0
  intro i q t hi hq ht reject
  have live:i<l.length := (nLtIff _ _).mp hi
  have old := (nLtIff _ _).mpr (Nat.lt_trans live (Nat.lt_succ_self _))
  have next := (nLtIff _ _).mpr (Nat.succ_lt_succ live)
  have eq1:q=Q i := cellUnique hq (ta i old)
  have eq2:t=B i := cellUnique ht (tb i old)
  cases eq1;cases eq2
  have hpos:0<p:=Nat.lt_of_lt_of_le (Nat.succ_pos 1) hp
  apply reject (Q (i+1)); intro r1
  apply r1 (readNat l i); intro r2
  have read:=quotientDigit p n hp i live
  have dq:DGraph (Q i) p (Q (i+1)) (readNat l i):=by
    intro reject
    have bound:readNat l i<p:=Eq.mp (congrArg (fun z=>z<p) read.symm) (Nat.mod_lt (Q i) hpos)
    apply reject ((nLtIff _ _).mpr bound)
    exact (congrArg (p*Q (i+1)+·) read).trans (splitNat hpos (Q i))
  apply r2 dq; intro r3
  exact r3 (ta (i+1) next) (tb (i+1) next)

theorem nativeDigitTrace (p n:Nat) (hp:2≤p) : DigitTrace p n (sumNat (cleanDigits p n)) := by
  let l:=cleanDigits p n
  let Q:=quotientScan p n
  let T:=scan l 0
  intro reject
  apply withTwoTables appendLaw l.length Q T
  intro ac astr bc bs ta tb
  apply reject l.length; intro r1
  apply r1 ac; intro r2
  apply r2 astr; intro r3
  apply r3 bc; intro r4
  apply r4 bs; intro r5
  apply r5 (firstCell ta); intro r6
  apply r6 (firstCell tb); intro r7
  have qend:Q l.length=0:=quotientEnd p n hp
  have qlast := Eq.mp (congrArg (Cell ac astr l.length) qend) (lastCell ta)
  apply r7 qlast; intro r8
  have tlast:T l.length=sumNat l:=(scanEnd l 0).trans (Nat.zero_add _)
  apply r8 (Eq.mp (congrArg (Cell bc bs l.length) tlast) (lastCell tb))
  exact digitStepLaw p n ac astr bc bs hp ta tb

theorem digitChooseGraph (claim:DigitLaw) (p n k:Nat) (hp:cleanPrime p) :
    (p-1)*cleanVal p (chooseNat (n+k) k) =
      sumNat (cleanDigits p k)+sumNat (cleanDigits p n)-sumNat (cleanDigits p (n+k)) := by
  have hp1:=ValMulPA.MathlibView.lower p hp
  have pEq:p=(p-1).succ:=by
    cases p with
    | zero=>exact False.elim (Nat.not_lt_zero _ hp1)
    | succ p=>rfl
  have h:=claim p (p-1) n k (sumNat (cleanDigits p n)) (sumNat (cleanDigits p k)) (sumNat (cleanDigits p (n+k)))
    (chooseNat (n+k) k) (cleanVal p (chooseNat (n+k) k)) (primeGraph p hp) pEq (chooseGraph (n+k) k) (facGraph p _ hp)
    (nativeDigitTrace p n hp1) (nativeDigitTrace p k hp1) (nativeDigitTrace p (n+k) hp1)
  exact ValMulPA.Compare.readSub ((Nat.add_comm (sumNat (cleanDigits p (n+k))) _).trans (h.trans (Nat.add_comm _ _)))
end Peanlib.KummerDigitGraphExact
#print axioms Peanlib.KummerDigitGraphExact.digitStepLaw
#print axioms Peanlib.KummerDigitGraphExact.nativeDigitTrace
#print axioms Peanlib.KummerDigitGraphExact.digitChooseGraph
