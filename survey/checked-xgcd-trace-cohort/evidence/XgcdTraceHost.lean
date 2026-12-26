import FactorView
import XgcdDifference
import Mathlib.Data.Int.GCD
namespace Peanlib.XgcdTrace
open Peanlib.ScopeListSum
set_option genInjectivity false
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
abbrev diff := Peanis.Analysis.Difference.value
structure State where
  r : Nat
  sp : Nat
  sn : Nat
  tp : Nat
  tn : Nat
  b : Nat
  up : Nat
  un : Nat
  vp : Nat
  vn : Nat

def pairNat (a b:Nat) : Nat := (a+b)*(a+b)+a

def code (a:State) : Nat := pairNat (pairNat (pairNat (a.r) (a.sp)) (pairNat (a.sn) (pairNat (a.tp) (a.tn)))) (pairNat (pairNat (a.b) (a.up)) (pairNat (a.un) (pairNat (a.vp) (a.vn))))
def updateQ (a:State) (q R:Nat) : State :=
  ⟨R,a.up+q*a.sn,a.un+q*a.sp,a.vp+q*a.tn,a.vn+q*a.tp,a.r,a.sp,a.sn,a.tp,a.tn⟩
def next (a:State) : State := updateQ a (a.b/a.r) (a.b%a.r)

def out (a:State) : Nat×Int×Int := ⟨a.b,diff a.up a.un,diff a.vp a.vn⟩
def encode (z:Int) : Nat×Nat := match z with | .ofNat n=>⟨n,0⟩ | .negSucc n=>⟨0,n+1⟩
theorem decodeEncode (z:Int) : diff (encode z).1 (encode z).2=z := by
  cases z with
  | ofNat n => exact Peanis.Analysis.Difference.pos n
  | negSucc n => exact Peanis.Analysis.Difference.neg n

def initial (r:Nat) (s t:Int) (b:Nat) (u v:Int) : State :=
  ⟨r,(encode s).1,(encode s).2,(encode t).1,(encode t).2,b,(encode u).1,(encode u).2,(encode v).1,(encode v).2⟩

theorem updateCorrect (q sp sn up un:Nat) : diff (up+q*sn) (un+q*sp)=diff up un-(q:Int)*diff sp sn := by
  have mulLeft : diff (q*sp) (q*sn)=Int.ofNat q*diff sp sn := by
    have E:=Peanis.Analysis.Difference.mul q 0 sp sn
    rw [Nat.zero_mul,Nat.zero_mul,Nat.add_zero,Nat.zero_add,Peanis.Analysis.Difference.pos] at E
    exact E
  calc
    diff (up+q*sn) (un+q*sp) = diff up un + diff (q*sn) (q*sp) := Peanis.Analysis.Difference.add _ _ _ _
    _ = diff up un + -diff (q*sp) (q*sn) := congrArg (diff up un + ·) (Peanis.Analysis.Difference.flip (q*sp) (q*sn))
    _ = diff up un + -(Int.ofNat q*diff sp sn) := congrArg (fun z=>diff up un + -z) mulLeft
    _ = diff up un - (q:Int)*diff sp sn := Int.sub_eq_add_neg.symm


abbrev PState := Nat→Nat→Nat→Nat→Nat→Nat→Nat→Nat→Nat→State
abbrev pstep (r:Nat) (rec:(m:Nat)→m<r→PState) : PState :=
  fun sp sn tp tn b up un vp vn => match r with
  | 0=>⟨0,sp,sn,tp,tn,b,up,un,vp,vn⟩
  | Nat.succ k=>
    let q:=b/k.succ
    rec (b%k.succ) (Nat.mod_lt _ (Nat.succ_pos _)) (up+q*sn) (un+q*sp) (vp+q*tn) (vn+q*tp) k.succ sp sn tp tn
abbrev prun (fuel r:Nat) (h:r<fuel) : PState :=
  WellFounded.Nat.fix.go (motive:=fun _=>PState) (fun x=>x) (fun r rec=>pstep r rec) fuel r h

def runState (a:State) : State :=
  prun (WellFounded.Nat.eager (a.r+1)) a.r (by rw [WellFounded.Nat.eager_eq];exact Nat.lt_succ_self _) a.sp a.sn a.tp a.tn a.b a.up a.un a.vp a.vn

abbrev XState := Int→Int→Nat→Int→Int→Nat×Int×Int
abbrev xstep (r:Nat) (rec:(m:Nat)→m<r→XState) : XState :=
  fun s t b u v=>match r with
  | 0=>(b,u,v)
  | Nat.succ k=>
    let q:=b/k.succ
    rec (b%k.succ) (Nat.mod_lt _ (Nat.succ_pos _)) (u-(q:Int)*s) (v-(q:Int)*t) k.succ s t
abbrev xrun (fuel r:Nat) (h:r<fuel) : XState :=
  WellFounded.Nat.fix.go (motive:=fun _=>XState) (fun x=>x) (fun r rec=>xstep r rec) fuel r h

theorem xgcdRunEq (r:Nat) (s t:Int) (b:Nat) (u v:Int) :
  Nat.xgcdAux r s t b u v=xrun (WellFounded.Nat.eager (r+1)) r (by rw [WellFounded.Nat.eager_eq];exact Nat.lt_succ_self _) s t b u v := by
  delta Nat.xgcdAux Nat.strongRec
  rfl

theorem pairRunAgree (fuel r:Nat) (h:r<fuel) (sp sn tp tn b up un vp vn:Nat) :
  out (prun fuel r h sp sn tp tn b up un vp vn)=xrun fuel r h (diff sp sn) (diff tp tn) b (diff up un) (diff vp vn) := by
  induction fuel generalizing r sp sn tp tn b up un vp vn with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ fuel ih =>
    cases r with
    | zero => rfl
    | succ r =>
      have hp:=Nat.succ_pos r
      have lt:=Nat.lt_of_lt_of_le (Nat.mod_lt b hp) (Nat.le_of_lt_succ h)
      let q:=b/r.succ
      change out (prun fuel (b%r.succ) lt (up+q*sn) (un+q*sp) (vp+q*tn) (vn+q*tp) r.succ sp sn tp tn)=xrun fuel (b%r.succ) lt (diff up un-(q:Int)*diff sp sn) (diff vp vn-(q:Int)*diff tp tn) r.succ (diff sp sn) (diff tp tn)
      rw [←updateCorrect q sp sn up un,←updateCorrect q tp tn vp vn]
      exact ih _ _ _ _ _ _ _ _ _ _ _

theorem runAgree (a:State) : out (runState a)=Nat.xgcdAux a.r (diff a.sp a.sn) (diff a.tp a.tn) a.b (diff a.up a.un) (diff a.vp a.vn) := by
  rw [xgcdRunEq]
  exact pairRunAgree _ _ _ _ _ _ _ _ _ _ _ _

theorem initialAgree (r:Nat) (s t:Int) (b:Nat) (u v:Int) : out (runState (initial r s t b u v))=Nat.xgcdAux r s t b u v := by
  have E:=runAgree (initial r s t b u v)
  dsimp [initial] at E
  rw [decodeEncode s,decodeEncode t,decodeEncode u,decodeEncode v] at E
  exact E

def DivPA (n m q r:Nat) : Prop := NPair (NLt r m) (m*q+r=n)
abbrev TerminalPA (X:Nat) := NEx fun sp => NEx fun sn => NEx fun tp => NEx fun tn => NEx fun b => NEx fun up => NEx fun un => NEx fun vp => NEx fun vn => X=(code ⟨0,sp,sn,tp,tn,b,up,un,vp,vn⟩)
abbrev StepPA (X Y:Nat) := NEx fun r => NEx fun sp => NEx fun sn => NEx fun tp => NEx fun tn => NEx fun b => NEx fun up => NEx fun un => NEx fun vp => NEx fun vn => NEx fun q => NEx fun R => NPair (X=code ⟨r,sp,sn,tp,tn,b,up,un,vp,vn⟩) (NPair (Y=code (updateQ ⟨r,sp,sn,tp,tn,b,up,un,vp,vn⟩ q R)) (NPair (NLt 0 r) (DivPA b r q R)))
abbrev RulePA (a b n:Nat) := ∀ i x y, NLt i n→Cell a b (i+1) x→Cell a b i y→StepPA x y
abbrev TraceNPA (X Y n:Nat) := NEx fun a=>NEx fun b=>NPair (TerminalPA Y) (NPair (Cell a b 0 Y) (NPair (Cell a b n X) (RulePA a b n)))
abbrev TracePA (X Y:Nat) := NEx fun n=>TraceNPA X Y n
abbrev StateInjLaw := ∀ ar asp asn atp atn ab aup aun avp avn br bsp bsn btp btn bb bup bun bvp bvn : Nat, code ⟨ar,asp,asn,atp,atn,ab,aup,aun,avp,avn⟩=code ⟨br,bsp,bsn,btp,btn,bb,bup,bun,bvp,bvn⟩→NPair (ar=br) (NPair (asp=bsp) (NPair (asn=bsn) (NPair (atp=btp) (NPair (atn=btn) (NPair (ab=bb) (NPair (aup=bup) (NPair (aun=bun) (NPair (avp=bvp) (avn=bvn)))))))))
abbrev TerminalBuildLaw := ∀ sp sn tp tn b up un vp vn : Nat, TerminalPA (code ⟨0,sp,sn,tp,tn,b,up,un,vp,vn⟩)
abbrev StepBuildLaw := ∀ r sp sn tp tn b up un vp vn q R : Nat, NLt 0 r→DivPA b r q R→StepPA (code ⟨r,sp,sn,tp,tn,b,up,un,vp,vn⟩) (code (updateQ ⟨r,sp,sn,tp,tn,b,up,un,vp,vn⟩ q R))
abbrev TraceBaseLaw := ∀ X, TerminalPA X→TracePA X X
abbrev TerminalTraceLaw := ∀ X Y, TerminalPA X→TracePA X Y→X=Y
abbrev TraceExtendLaw := ∀ X Z Y, StepPA X Z→TracePA Z Y→TracePA X Y
abbrev TraceForwardLaw := ∀ X Z Y, StepPA X Z→TracePA X Y→TracePA Z Y
abbrev TraceFunctionLaw := ∀ X Y Z, TracePA X Y→TracePA X Z→Y=Z
abbrev TraceBundle := NPair (AppendLaw) (NPair (StateInjLaw) (NPair (TerminalBuildLaw) (NPair (StepBuildLaw) (NPair (TraceBaseLaw) (NPair (TerminalTraceLaw) (NPair (TraceExtendLaw) (NPair (TraceForwardLaw) (TraceFunctionLaw))))))))

theorem actualStep (L:StepBuildLaw) (a:State) (h:0<a.r) : StepPA (code a) (code (next a)) :=
  L a.r a.sp a.sn a.tp a.tn a.b a.up a.un a.vp a.vn (a.b/a.r) (a.b%a.r) ((nLtIff _ _).mpr h)
    (fun no=>no ((nLtIff _ _).mpr (Nat.mod_lt _ h)) (Peanlib.Compare.splitNat h a.b))

theorem pairRunTrace (T:TerminalBuildLaw) (B:TraceBaseLaw) (S:StepBuildLaw) (E:TraceExtendLaw)
    (fuel r:Nat) (h:r<fuel) (sp sn tp tn b up un vp vn:Nat) :
    TracePA (code ⟨r,sp,sn,tp,tn,b,up,un,vp,vn⟩) (code (prun fuel r h sp sn tp tn b up un vp vn)) := by
  induction fuel generalizing r sp sn tp tn b up un vp vn with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ fuel ih =>
    cases r with
    | zero => exact B _ (T sp sn tp tn b up un vp vn)
    | succ r =>
      have hp:=Nat.succ_pos r
      have lt:=Nat.lt_of_lt_of_le (Nat.mod_lt b hp) (Nat.le_of_lt_succ h)
      let q:=b/r.succ
      exact E _ _ _ (actualStep S ⟨r.succ,sp,sn,tp,tn,b,up,un,vp,vn⟩ hp)
        (ih (b%r.succ) lt (up+q*sn) (un+q*sp) (vp+q*tn) (vn+q*tp) r.succ sp sn tp tn)

theorem traceRun (T:TerminalBuildLaw) (B:TraceBaseLaw) (S:StepBuildLaw) (E:TraceExtendLaw) (a:State) : TracePA (code a) (code (runState a)) :=
  pairRunTrace T B S E _ _ _ a.sp a.sn a.tp a.tn a.b a.up a.un a.vp a.vn

theorem outputEq (I:StateInjLaw) (a b:State) (h:code a=code b) : out a=out b := by
  apply Decidable.byContradiction
  intro deny
  apply I a.r a.sp a.sn a.tp a.tn a.b a.up a.un a.vp a.vn b.r b.sp b.sn b.tp b.tn b.b b.up b.un b.vp b.vn h
  intro hr rest
  apply rest
  intro hsp rest
  apply rest
  intro hsn rest
  apply rest
  intro htp rest
  apply rest
  intro htn rest
  apply rest
  intro hb rest
  apply rest
  intro hup rest
  apply rest
  intro hun rest
  apply rest
  intro hvp hvn
  exact deny (by unfold out;rw [hb,hup,hun,hvp,hvn])
end Peanlib.XgcdTrace
#print axioms Peanlib.XgcdTrace.updateCorrect
#print axioms Peanlib.XgcdTrace.xgcdRunEq
#print axioms Peanlib.XgcdTrace.pairRunAgree
#print axioms Peanlib.XgcdTrace.runAgree
#print axioms Peanlib.XgcdTrace.initialAgree
#print axioms Peanlib.XgcdTrace.actualStep
#print axioms Peanlib.XgcdTrace.pairRunTrace
#print axioms Peanlib.XgcdTrace.traceRun
#print axioms Peanlib.XgcdTrace.outputEq
