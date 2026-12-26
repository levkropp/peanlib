import LLClosedPower
import LLAlphaReplay
namespace Peanlib.LLAlphaExact
open LLClosedBase.ScopeListSum Peanlib.LLClosedPower
open Peanlib.ZModInt Peanlib.SignedEncoding
set_option maxHeartbeats 32000000
def pairLin (base:Nat×Nat) : Nat→Nat×Nat
  | 0 => (1,0)
  | i+1 => pmul (pairLin base i) base
abbrev AQ (A B C D n:Nat) := ∀ i a b x y, NLt i n → Cell A B i a → Cell C D i b → Cell A B (i+1) x → Cell C D (i+1) y → NPair (x=3*b) (y=a)
abbrev Pow3 (n z:Nat) := NEx fun A=>NEx fun B=> NPair (Cell A B 0 1) (NPair (∀ i x,NLt i n→Cell A B i x→Cell A B (i+1) (x*3)) (Cell A B n z))
abbrev AlphaLaw := ∀ A B C D, Cell A B 0 1→Cell C D 0 0→∀ k z a b x y, Pow3 k z→ AQ A B C D (2*k+1)→Cell A B (2*k) a→Cell C D (2*k) b→Cell A B (2*k+1) x→Cell C D (2*k+1) y→NPair (a=z) (NPair (b=0) (NPair (x=0) (y=z)))
open Lean Elab Command
run_cmd liftTermElabM do
 let env ← getEnv
 let some (.thmInfo prior) := env.find? `LLAlphaReplay.exportedNegative | throwError "missing PA natural alpha graph"
 let ty := mkConst `Peanlib.LLAlphaExact.AlphaLaw
 let .ok true := Kernel.isDefEq env {} prior.type ty | throwError "full PA alpha graph target mismatch"
 addDecl (.thmDecl {name := `Peanlib.LLAlphaExact.certified,levelParams := [],type := ty,value := mkConst `LLAlphaReplay.exportedNegative})
theorem alphaStep (i:Nat) : (pairLin (0,1) (i+1)).1=3*(pairLin (0,1) i).2 ∧ (pairLin (0,1) (i+1)).2=(pairLin (0,1) i).1 := by
 constructor
 · change (pairLin (0,1) i).1*0+3*((pairLin (0,1) i).2*1)=_
   rw [Nat.mul_zero,Nat.mul_one,Nat.zero_add]
 · change (pairLin (0,1) i).1*1+(pairLin (0,1) i).2*0=_
   rw [Nat.mul_one,Nat.mul_zero,Nat.add_zero]
theorem power3Witness (app:AppendLaw) (k:Nat) : Pow3 k (Nat.pow 3 k) := by
 intro deny
 apply tableExists app (Nat.pow 3) (k+1)
 intro A nA; apply nA; intro B tb
 apply deny A;intro no;apply no B;intro go
 refine go (tb 0 ((nLtIff _ _).mpr (Nat.zero_lt_succ _))) (fun f=>f ?_ (tb k ((nLtIff _ _).mpr (Nat.lt_succ_self _))))
 intro i x hi hx
 have ilt:i<k := (nLtIff _ _).mp hi
 have e:= cellUnique hx (tb i ((nLtIff _ _).mpr (Nat.lt_trans ilt (Nat.lt_succ_self _))))
 rw [e]
 exact tb (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ ilt))
theorem alphaCoord (app:AppendLaw) (k:Nat) : pairLin (0,1) (2*k+1)=(0,Nat.pow 3 k) := by
 let f:=fun i=>(pairLin (0,1) i).1
 let g:=fun i=>(pairLin (0,1) i).2
 let n:=2*k+1
 apply Decidable.byContradiction;intro bad
 apply tableExists app f (n+1)
 intro A nA;apply nA;intro B ta
 apply tableExists app g (n+1)
 intro C nC;apply nC;intro D tb
 have rule:AQ A B C D n := by
   intro i a b x y hi ha hb hx hy
   have ilt:i<n := (nLtIff _ _).mp hi
   have i0:NLt i (n+1) := (nLtIff _ _).mpr (Nat.lt_trans ilt (Nat.lt_succ_self _))
   have i1:NLt (i+1) (n+1) := (nLtIff _ _).mpr (Nat.succ_lt_succ ilt)
   have ea:=cellUnique ha (ta i i0)
   have eb:=cellUnique hb (tb i i0)
   have ex:=cellUnique hx (ta (i+1) i1)
   have ey:=cellUnique hy (tb (i+1) i1)
   subst a;subst b;subst x;subst y
   exact fun no=>no (alphaStep i).1 (alphaStep i).2
 have mid:NLt (2*k) (n+1) := (nLtIff _ _).mpr (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _))
 have last:NLt n (n+1) := (nLtIff _ _).mpr (Nat.lt_succ_self _)
 apply certified A B C D (ta 0 ((nLtIff _ _).mpr (Nat.zero_lt_succ _))) (tb 0 ((nLtIff _ _).mpr (Nat.zero_lt_succ _))) k (Nat.pow 3 k) _ _ _ _ (power3Witness app k) rule (ta _ mid) (tb _ mid) (ta _ last) (tb _ last)
 intro _ r;apply r;intro _ s;apply s;intro h j
 exact bad (pairEq _ _ h j)
theorem alphaCoordFull (k:Nat) : pairLin (0,1) (2*k+1)=(0,Nat.pow 3 k) := by
 apply Decidable.byContradiction;intro bad
 exact LLClosedBaseLLStrictNativeResidueLinked.exportedNegative (fun app _=>bad (alphaCoord app k))
def powG (q:Nat) (base:LucasLehmer.X q) (k:Nat) : LucasLehmer.X q := @npowRec (LucasLehmer.X q) ⟨llXOne q⟩ ⟨llXMul q⟩ k base
theorem generalLift (q:Nat) (b:Nat×Nat) (k:Nat) : powG q (lift q false b) k=lift q false (pairLin b k) := by
 induction k with
 | zero=>
   apply llXProdEq
   · change llZOne q=zint q (decode (pcode 1))
     rw [pcodeValue,castN];exact oneCast q
   · change llZZero q=zint q (decode (scode false 0))
     rw [scodeZero,castZero]
 | succ k ih=>change llXMul q (powG q (lift q false b) k) (lift q false b)=_;rw [ih];exact liftMul q false _ _
def alpha (q:Nat) : LucasLehmer.X q := (llZZero q,llZOne q)
theorem alphaBase (q:Nat) : alpha q=lift q false (0,1) := by
 apply llXProdEq
 · change llZZero q=zint q (decode (pcode 0))
   rw [pcodeValue];exact (castZero q).symm
 · change llZOne q=zint q (decode (scode false 1))
   rw [scodeOne];exact (oneCast q).trans (castN q 1).symm
theorem threeBase (q:Nat) : llXNatCast q 3=lift q false (3,0) := by
 apply llXProdEq
 · change llZCast q 3=zint q (decode (pcode 3));rw [pcodeValue,castN]
 · change llZZero q=zint q (decode (scode false 0));rw [scodeZero,castZero]
theorem threeValue (k:Nat) : pairLin (3,0) k=(Nat.pow 3 k,0) := by
 induction k with
 | zero=>rfl
 | succ k ih=>
   change pmul (pairLin (3,0) k) (3,0)=_
   rw [ih]
   apply pairEq
   · change Nat.pow 3 k*3+3*(0*0)=Nat.pow 3 k*3
     rw [Nat.mul_zero,Nat.add_zero]
   · change Nat.pow 3 k*0+0*3=0
     rw [Nat.mul_zero,Nat.zero_mul]
theorem exact : ∀ {q:Nat} (k:Nat),powG q (alpha q) (2*k+1)=llXMul q (powG q (llXNatCast q 3) k) (alpha q) := by
 intro q k
 rw [alphaBase,threeBase,generalLift,generalLift,alphaCoordFull,threeValue,liftMul]
 apply congrArg (lift q false)
 apply pairEq
 · change 0=Nat.pow 3 k*0+3*(0*1)
   rw [Nat.mul_zero,Nat.zero_mul,Nat.mul_zero,Nat.zero_add]
 · change Nat.pow 3 k=Nat.pow 3 k*1+0*0
   rw [Nat.mul_one,Nat.mul_zero,Nat.add_zero]
#print axioms certified
#print axioms alphaStep
#print axioms power3Witness
#print axioms alphaCoord
#print axioms alphaCoordFull
#print axioms generalLift
#print axioms exact
end Peanlib.LLAlphaExact
