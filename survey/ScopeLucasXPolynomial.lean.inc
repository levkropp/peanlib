namespace Peanlib.ScopeListSum
open Peanis.Analysis.Difference

inductive LLRingExpr where
 | atom : Nat→LLRingExpr
 | lit : Nat→LLRingExpr
 | plus : LLRingExpr→LLRingExpr→LLRingExpr
 | times : LLRingExpr→LLRingExpr→LLRingExpr
abbrev LLPairExpr := LLRingExpr×LLRingExpr
abbrev LLRawCode := Nat×Nat
abbrev llCodeEq (a b:LLRawCode) := a.1+b.2=a.2+b.1
abbrev llRawAdd (a b:LLRawCode) : LLRawCode := (a.1+b.1,a.2+b.2)
abbrev llRawMul (a b:LLRawCode) : LLRawCode := (a.1*b.1+a.2*b.2,a.1*b.2+a.2*b.1)

def llEncodeInt : Int→LLRawCode | .ofNat n=>(n,0) | .negSucc n=>(0,n+1)
abbrev llDecodeInt (a:LLRawCode) : Int := Peanis.Analysis.Difference.value a.1 a.2

theorem llDecodeEncode (x:Int) : llDecodeInt (llEncodeInt x)=x := by cases x with | ofNat n=>exact Peanis.Analysis.Difference.pos n | negSucc n=>exact Peanis.Analysis.Difference.neg n

def llEvalNat (env:Nat→Nat) : LLRingExpr→Nat
 | .atom i=>env i
 | .lit n=>n
 | .plus a b=>llEvalNat env a+llEvalNat env b
 | .times a b=>llEvalNat env a*llEvalNat env b

def llEvalCode (env:Nat→LLRawCode) : LLRingExpr→LLRawCode
 | .atom i=>env i
 | .lit n=>(n,0)
 | .plus a b=>llRawAdd (llEvalCode env a) (llEvalCode env b)
 | .times a b=>llRawMul (llEvalCode env a) (llEvalCode env b)

def llEvalZ (q:Nat) (env:Nat→ZMod q) : LLRingExpr→ZMod q
 | .atom i=>env i
 | .lit n=>llZCast q n
 | .plus a b=>llZAdd q (llEvalZ q env a) (llEvalZ q env b)
 | .times a b=>llZMul q (llEvalZ q env a) (llEvalZ q env b)

theorem llEvalCodeNat (env:Nat→Nat) (e:LLRingExpr) : llEvalCode (fun i=>(env i,0)) e=(llEvalNat env e,0) := by
  induction e with
  | atom i=>rfl
  | lit n=>rfl
  | plus a b ia ib=>change llRawAdd (llEvalCode _ a) (llEvalCode _ b)=_; rw [ia,ib]; rfl
  | times a b ia ib=>
    change llRawMul (llEvalCode _ a) (llEvalCode _ b)=_
    rw [ia,ib]
    change (llEvalNat env a*llEvalNat env b+0*0,llEvalNat env a*0+0*llEvalNat env b)=(llEvalNat env a*llEvalNat env b,0)
    rw [Nat.mul_zero,Nat.mul_zero,Nat.zero_mul,Nat.add_zero]

theorem llEvalCodeInt (env:Nat→Int) (e:LLRingExpr) : llDecodeInt (llEvalCode (fun i=>llEncodeInt (env i)) e)=llEvalZ 0 env e := by
  induction e with
  | atom i=>exact llDecodeEncode (env i)
  | lit n=>exact Peanis.Analysis.Difference.pos n
  | plus a b ia ib=>
    change llDecodeInt (llRawAdd (llEvalCode _ a) (llEvalCode _ b))=Int.add (llEvalZ 0 env a) (llEvalZ 0 env b)
    exact (Peanis.Analysis.Difference.add _ _ _ _).trans (congrArg (fun x=>Int.add x (llDecodeInt (llEvalCode (fun i=>llEncodeInt (env i)) b))) ia |>.trans (congrArg (Int.add (llEvalZ 0 env a)) ib))
  | times a b ia ib=>
    change llDecodeInt (llRawMul (llEvalCode _ a) (llEvalCode _ b))=Int.mul (llEvalZ 0 env a) (llEvalZ 0 env b)
    let l:=llEvalCode (fun i=>llEncodeInt (env i)) a
    let r:=llEvalCode (fun i=>llEncodeInt (env i)) b
    change Peanis.Analysis.Difference.value (l.1*r.1+l.2*r.2) (l.1*r.2+l.2*r.1)=_
    rw [Nat.add_comm (l.1*r.2) (l.2*r.1)]
    exact (Peanis.Analysis.Difference.mul _ _ _ _).trans (congrArg (fun x=>Int.mul x (llDecodeInt r)) ia |>.trans (congrArg (Int.mul (llEvalZ 0 env a)) ib))

abbrev LLXModAdd := ∀ m a b x y u v,RGraphPA a m x→RGraphPA b m y→RGraphPA (a+b) m u→RGraphPA (x+y) m v→u=v
abbrev LLXModMul := ∀ m a b x y u v,RGraphPA a m x→RGraphPA b m y→RGraphPA (a*b) m u→RGraphPA (x*y) m v→u=v

theorem llEvalNatMod (ad:LLXModAdd) (mu:LLXModMul) (small:LLSmallRem) (m:Nat) (env:Nat→ZMod (m+1)) (e:LLRingExpr) : (llEvalZ (m+1) env e).val=(llEvalNat (fun i=>(env i).val) e)%(m+1) := by
  let f:=fun i=>(env i).val
  induction e with
  | atom i=>exact (llSmallRemValue small _ _ (env i).isLt).symm
  | lit n=>rfl
  | plus a b ia ib=>
    change ((llEvalZ (m+1) env a).val+(llEvalZ (m+1) env b).val)%(m+1)=(llEvalNat f a+llEvalNat f b)%(m+1)
    rw [ia,ib]
    exact (ad (m+1) (llEvalNat f a) (llEvalNat f b) _ _ _ _ (remGraphPA _ _) (remGraphPA _ _) (remGraphPA _ _) (remGraphPA _ _)).symm
  | times a b ia ib=>
    change ((llEvalZ (m+1) env a).val*(llEvalZ (m+1) env b).val)%(m+1)=(llEvalNat f a*llEvalNat f b)%(m+1)
    rw [ia,ib]
    exact (mu (m+1) (llEvalNat f a) (llEvalNat f b) _ _ _ _ (remGraphPA _ _) (remGraphPA _ _) (remGraphPA _ _) (remGraphPA _ _)).symm

theorem llExprEqValue (ad:LLXModAdd) (mu:LLXModMul) (small:LLSmallRem) (q:Nat) (env:Nat→ZMod q) (a b:LLRingExpr) (h:∀ f:Nat→LLRawCode,llCodeEq (llEvalCode f a) (llEvalCode f b)) : llEvalZ q env a=llEvalZ q env b := by
  cases q with
  | zero=>
    let f:=fun i=>llEncodeInt (env i)
    have he:llDecodeInt (llEvalCode f a)=llDecodeInt (llEvalCode f b) := (Peanis.Analysis.Difference.eq _ _ _ _).mpr (h f)
    exact (llEvalCodeInt env a).symm.trans (he.trans (llEvalCodeInt env b))
  | succ m=>
    let f:=fun i=>(env i).val
    have hc:=h (fun i=>(f i,0))
    rw [llEvalCodeNat f a,llEvalCodeNat f b] at hc
    change llEvalNat f a+0=0+llEvalNat f b at hc
    rw [Nat.add_zero,Nat.zero_add] at hc
    apply llFinExt
    exact (llEvalNatMod ad mu small m env a).trans ((congrArg (fun z=>z%(m+1)) hc).trans (llEvalNatMod ad mu small m env b).symm)

abbrev llXExprAdd (a b:LLPairExpr) : LLPairExpr := (LLRingExpr.plus a.1 b.1,LLRingExpr.plus a.2 b.2)
abbrev llXExprMul (a b:LLPairExpr) : LLPairExpr := (LLRingExpr.plus (LLRingExpr.times a.1 b.1) (LLRingExpr.times (LLRingExpr.times (.lit 3) a.2) b.2),LLRingExpr.plus (LLRingExpr.times a.1 b.2) (LLRingExpr.times a.2 b.1))
abbrev llXExprOne : LLPairExpr := (.lit 1,.lit 0)
abbrev llXExprAlpha : LLPairExpr := (.lit 0,.lit 1)
abbrev llXExprOmega : LLPairExpr := (.lit 2,.lit 1)
abbrev llXExprX : LLPairExpr := (.atom 0,.atom 1)
abbrev llXExprY : LLPairExpr := (.atom 2,.atom 3)
abbrev llXExprZ : LLPairExpr := (.atom 4,.atom 5)
abbrev llXExprSq (a:LLPairExpr) := llXExprMul (llXExprMul llXExprOne a) a
abbrev llXExprEval (q:Nat) (env:Nat→ZMod q) (a:LLPairExpr) : LucasLehmer.X q := (llEvalZ q env a.1,llEvalZ q env a.2)
abbrev llXExprEqCode (f:Nat→LLRawCode) (a b:LLPairExpr) := NPair (llCodeEq (llEvalCode f a.1) (llEvalCode f b.1)) (llCodeEq (llEvalCode f a.2) (llEvalCode f b.2))

theorem llXExprEqValue (ad:LLXModAdd) (mu:LLXModMul) (small:LLSmallRem) (q:Nat) (env:Nat→ZMod q) (a b:LLPairExpr) (h:∀ f:Nat→LLRawCode,llXExprEqCode f a b) : llXExprEval q env a=llXExprEval q env b := by
  have h1:∀ f:Nat→LLRawCode,llCodeEq (llEvalCode f a.1) (llEvalCode f b.1) := by
    intro f; apply Decidable.byContradiction; intro bad; exact (h f) (fun e _=>bad e)
  have h2:∀ f:Nat→LLRawCode,llCodeEq (llEvalCode f a.2) (llEvalCode f b.2) := by
    intro f; apply Decidable.byContradiction; intro bad; exact (h f) (fun _ e=>bad e)
  exact llXProdEq _ _ (llExprEqValue ad mu small q env a.1 b.1 h1) (llExprEqValue ad mu small q env a.2 b.2 h2)

def llCodeEnv (p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 n5:Nat) : Nat→LLRawCode
 | 0=>(p0,n0) | 1=>(p1,n1) | 2=>(p2,n2) | 3=>(p3,n3) | 4=>(p4,n4) | _=>(p5,n5)

def llZEnv (q:Nat) (x y z:LucasLehmer.X q) : Nat→ZMod q
 | 0=>x.1 | 1=>x.2 | 2=>y.1 | 3=>y.2 | 4=>z.1 | _=>z.2

abbrev LLXLeftLaw := ∀ p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 n5,llXExprEqCode (llCodeEnv p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 n5) (llXExprMul llXExprX (llXExprAdd llXExprY llXExprZ)) (llXExprAdd (llXExprMul llXExprX llXExprY) (llXExprMul llXExprX llXExprZ))
abbrev LLXRightLaw := ∀ p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 n5,llXExprEqCode (llCodeEnv p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 n5) (llXExprMul (llXExprAdd llXExprX llXExprY) llXExprZ) (llXExprAdd (llXExprMul llXExprX llXExprZ) (llXExprMul llXExprY llXExprZ))
abbrev LLXAlphaLaw := llXExprEqCode (fun _=>(0,0)) (llXExprSq llXExprAlpha) (.lit 3,.lit 0)
abbrev LLXOneAlphaLaw := llXExprEqCode (fun _=>(0,0)) (llXExprSq (llXExprAdd llXExprOne llXExprAlpha)) (llXExprMul (.lit 2,.lit 0) llXExprOmega)

def llXAlpha (q:Nat) : LucasLehmer.X q := (llZCast q 0,llZCast q 1)
def llXOmega (q:Nat) : LucasLehmer.X q := (llZCast q 2,llZCast q 1)
def llXPow (q:Nat) : Nat→LucasLehmer.X q→LucasLehmer.X q := @npowRec (LucasLehmer.X q) ⟨llXOne q⟩ ⟨llXMul q⟩

theorem llXLeftValue (ad:LLXModAdd) (mu:LLXModMul) (small:LLSmallRem) (law:LLXLeftLaw) (q:Nat) (x y z:LucasLehmer.X q) : llXMul q x (llXAdd q y z)=llXAdd q (llXMul q x y) (llXMul q x z) :=
  llXExprEqValue ad mu small q (llZEnv q x y z) (llXExprMul llXExprX (llXExprAdd llXExprY llXExprZ)) (llXExprAdd (llXExprMul llXExprX llXExprY) (llXExprMul llXExprX llXExprZ)) (fun f=>law (f 0).1 (f 0).2 (f 1).1 (f 1).2 (f 2).1 (f 2).2 (f 3).1 (f 3).2 (f 4).1 (f 4).2 (f 5).1 (f 5).2)

theorem llXRightValue (ad:LLXModAdd) (mu:LLXModMul) (small:LLSmallRem) (law:LLXRightLaw) (q:Nat) (x y z:LucasLehmer.X q) : llXMul q (llXAdd q x y) z=llXAdd q (llXMul q x z) (llXMul q y z) :=
  llXExprEqValue ad mu small q (llZEnv q x y z) (llXExprMul (llXExprAdd llXExprX llXExprY) llXExprZ) (llXExprAdd (llXExprMul llXExprX llXExprZ) (llXExprMul llXExprY llXExprZ)) (fun f=>law (f 0).1 (f 0).2 (f 1).1 (f 1).2 (f 2).1 (f 2).2 (f 3).1 (f 3).2 (f 4).1 (f 4).2 (f 5).1 (f 5).2)

theorem llZCastZero (q:Nat) : llZCast q 0=llZZero q := by cases q <;> rfl

theorem llZCastOne (q:Nat) : llZCast q 1=llZOne q := by cases q <;> rfl

def llXExprConst (q n:Nat) : LucasLehmer.X q := (llZCast q n,llZCast q 0)
theorem llXExprConstEq (q n:Nat) : llXExprConst q n=llXNatCast q n := llXProdEq _ _ rfl (llZCastZero q)
theorem llXExprOneEq (q:Nat) : llXExprConst q 1=llXOne q := llXProdEq _ _ (llZCastOne q) (llZCastZero q)

theorem llXAlphaValue (ad:LLXModAdd) (mu:LLXModMul) (small:LLSmallRem) (law:LLXAlphaLaw) (q:Nat) : llXPow q 2 (llXAlpha q)=llXNatCast q 3 := by
  have e:=llXExprEqValue ad mu small q (fun _=>llZZero q) (llXExprSq llXExprAlpha) (.lit 3,.lit 0) (fun _=>law)
  change llXMul q (llXMul q (llXExprConst q 1) (llXAlpha q)) (llXAlpha q)=llXExprConst q 3 at e
  rw [llXExprOneEq,llXExprConstEq] at e
  exact e

theorem llXOneAlphaValue (ad:LLXModAdd) (mu:LLXModMul) (small:LLSmallRem) (law:LLXOneAlphaLaw) (q:Nat) : llXPow q 2 (llXAdd q (llXOne q) (llXAlpha q))=llXMul q (llXNatCast q 2) (llXOmega q) := by
  have e:=llXExprEqValue ad mu small q (fun _=>llZZero q) (llXExprSq (llXExprAdd llXExprOne llXExprAlpha)) (llXExprMul (.lit 2,.lit 0) llXExprOmega) (fun _=>law)
  change llXMul q (llXMul q (llXExprConst q 1) (llXAdd q (llXExprConst q 1) (llXAlpha q))) (llXAdd q (llXExprConst q 1) (llXAlpha q))=llXMul q (llXExprConst q 2) (llXOmega q) at e
  rw [llXExprOneEq,llXExprConstEq] at e
  exact e
def llXAlphaRaw (q:Nat) : LucasLehmer.X q := (llZZero q,llZOne q)
def llXOmegaRaw (q:Nat) : LucasLehmer.X q := (llZCast q 2,llZOne q)
theorem llXAlphaRawEq (q:Nat) : llXAlphaRaw q=llXAlpha q := llXProdEq _ _ (llZCastZero q).symm (llZCastOne q).symm
theorem llXOmegaRawEq (q:Nat) : llXOmegaRaw q=llXOmega q := llXProdEq _ _ rfl (llZCastOne q).symm
end Peanlib.ScopeListSum
