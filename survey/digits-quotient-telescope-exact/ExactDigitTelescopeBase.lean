import TelescopeSupport
namespace Peanlib.DigitTelescopeExact
open Peanlib.ScopeListSum
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

def qsum (b n:Nat) : Nat→Nat
  | 0=>0
  | i+1=>qsum b n i+quotientScan b n (i+1)

abbrev TelescopeStep (a b c d e f l k:Nat) :=
  ∀ i q x y, NLt i l → Cell a b i q → Cell c d i x → Cell e f i y →
    NEx fun u=>NEx fun r=>NPair (q=(k+1)*u+r)
      (NPair (Cell a b (i+1) u) (NPair (Cell c d (i+1) (x+u)) (Cell e f (i+1) (y+r))))

theorem stepLaw (k n:Nat) (h:1≤k) (a b c d e f:Nat)
    (tq:Table a b ((cleanDigits (k+1) n).length+1) (quotientScan (k+1) n))
    (ta:Table c d ((cleanDigits (k+1) n).length+1) (qsum (k+1) n))
    (tb:Table e f ((cleanDigits (k+1) n).length+1) (scan (cleanDigits (k+1) n) 0)) :
    TelescopeStep a b c d e f (cleanDigits (k+1) n).length k := by
  let p:=k+1
  let l:=cleanDigits p n
  let Q:=quotientScan p n
  let A:=qsum p n
  let B:=scan l 0
  intro i q x y hi hq hx hy reject
  have live: i<l.length := (nLtIff _ _).mp hi
  have old := (nLtIff _ _).mpr (Nat.lt_trans live (Nat.lt_succ_self _))
  have next := (nLtIff _ _).mpr (Nat.succ_lt_succ live)
  have eq1:q=Q i:=cellUnique hq (tq i old)
  have eq2:x=A i:=cellUnique hx (ta i old)
  have eq3:y=B i:=cellUnique hy (tb i old)
  cases eq1;cases eq2;cases eq3
  apply reject (Q (i+1))
  intro reject'
  apply reject' (readNat l i)
  intro pair
  have hp:2≤p:=Nat.succ_le_succ h
  have hpos:0<p:=Nat.lt_of_lt_of_le (Nat.succ_pos 1) hp
  -- split uses the actual PA quotient digit source representation.
  have split':Q i=p*Q (i+1)+readNat l i :=
    (splitNat hpos (Q i)).symm.trans (congrArg (p*Q (i+1)+·) (quotientDigit p n hp i live).symm)
  apply pair split'
  intro rest
  apply rest (tq (i+1) next)
  intro rest'
  exact rest' (ta (i+1) next) (tb (i+1) next)

theorem telescope (k n:Nat) (hk:1≤k) :
    k*qsum (k+1) n (cleanDigits (k+1) n).length+sumNat (cleanDigits (k+1) n)=n := by
  apply Decidable.byContradiction
  intro bad
  let p:=k+1
  let l:=cleanDigits p n
  let Q:=quotientScan p n
  let A:=qsum p n
  let B:=scan l 0
  apply Replay.exportedNegative
  intro app claim
  apply withThreeTables app l.length Q A B
  intro a b c d e f tq ta tb
  have qend:Q l.length=0:=quotientEnd p n (Nat.succ_le_succ hk)
  have hq : Cell a b l.length 0 := Eq.mp (congrArg (Cell a b l.length) qend) (lastCell tq)
  have result:=claim a b c d e f l.length k n (A l.length) (B l.length) (firstCell tq) hq
    (firstCell ta) (lastCell ta) (firstCell tb) (lastCell tb) (stepLaw k n hk a b c d e f tq ta tb)
  have sumEq:B l.length=sumNat l:=(scanEnd l 0).trans (Nat.zero_add _)
  exact bad ((congrArg (fun y=>k*A l.length+y) sumEq).symm.trans result)
end Peanlib.DigitTelescopeExact
#print axioms Peanlib.DigitTelescopeExact.stepLaw
#print axioms Peanlib.DigitTelescopeExact.telescope
