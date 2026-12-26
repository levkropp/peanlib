import FactorView
import Mathlib.Data.PNat.Xgcd
namespace Peanlib.PNatXgcdTraceView
open Peanlib.Compare Peanlib.ScopeListSum
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
structure S where
  w : Nat
  x : Nat
  y : Nat
  z : Nat
  a : Nat
  b : Nat
abbrev U := PNat.XgcdType
def pairNat (a b:Nat) : Nat := (a+b)*(a+b)+a
def code (A:S) : Nat := pairNat (pairNat A.w (pairNat A.x A.y)) (pairNat A.z (pairNat A.a A.b))
def record (A B:S) : Nat := pairNat (code A) (code B)
def ofU (u:U) : S := ⟨u.wp+1,u.x,u.y,u.zp+1,u.ap+1,u.bp+1⟩
def flipS (A:S) : S := ⟨A.z,A.y,A.x,A.w,A.b,A.a⟩
def stepS (A:S) (q r:Nat) : S := ⟨A.y*q+A.z,A.y,A.w*q+A.x,A.w,A.b,r⟩
def finishS (A:S) (t:Nat) : S := ⟨A.w,A.w*t+A.x,A.y,A.y*t+A.z,A.b,A.b⟩
def startS (a b:Nat) : S := ⟨1,0,0,1,a,b⟩
abbrev Good (A:S) := NPair (NLt 0 A.w) (NPair (NLt 0 A.z) (NPair (NLt 0 A.a) (NLt 0 A.b)))
abbrev Det (A:S) := A.w*A.z=A.x*A.y+1
abbrev Reduced (A:S) := A.a=A.b
def v1 (A:S) : Nat := A.w*A.a+A.x*A.b
def v2 (A:S) : Nat := A.y*A.a+A.z*A.b
abbrev DivPA (a b q r:Nat) := NPair (NLt r b) (b*q+r=a)
abbrev EdgePA (u v:Nat) := NEx fun w=>NEx fun x=>NEx fun y=>NEx fun z=>NEx fun a=>NEx fun b=>NEx fun W=>NEx fun X=>NEx fun Y=>NEx fun Z=>NEx fun A=>NEx fun B=>NEx fun q=>NEx fun r=>NPair (u=record ⟨w,x,y,z,a,b⟩ ⟨W,X,Y,Z,A,B⟩) (NPair (v=record (stepS ⟨w,x,y,z,a,b⟩ q r) (flipS ⟨W,X,Y,Z,A,B⟩)) (NPair (Good ⟨w,x,y,z,a,b⟩) (NPair (DivPA a b q r) (NLt 0 r))))
abbrev TerminalPA (u:Nat) := NEx fun w=>NEx fun x=>NEx fun y=>NEx fun z=>NEx fun a=>NEx fun b=>NEx fun t=>NPair (u=record ⟨w,x,y,z,a,b⟩ (finishS ⟨w,x,y,z,a,b⟩ t)) (NPair (Good ⟨w,x,y,z,a,b⟩) (DivPA a b (t+1) 0))
abbrev RulePA (c d n:Nat) := ∀ i x y:Nat, NLt i n→Cell c d (i+1) x→Cell c d i y→EdgePA x y
abbrev TraceNPA (u v n:Nat) := NEx fun c=>NEx fun d=>NPair (TerminalPA v) (NPair (Cell c d 0 v) (NPair (Cell c d n u) (RulePA c d n)))
abbrev TracePA (u v:Nat) := NEx fun n=>TraceNPA u v n
abbrev ReducePA (A B:S) := NEx fun v=>TracePA (record A B) v
abbrev Inv (A B:S) := NPair (Good B) (NPair (Reduced B) (NPair (Det A→Det B) (NPair (v1 B=v1 A) (v2 B=v2 A))))
abbrev TupleInjLaw := ∀ w x y z a b W X Y Z A B:Nat,code ⟨w,x,y,z,a,b⟩=code ⟨W,X,Y,Z,A,B⟩→NPair (w=W) (NPair (x=X) (NPair (y=Y) (NPair (z=Z) (NPair (a=A) (b=B)))))
abbrev TerminalBuild := ∀ w x y z a b t:Nat,Good ⟨w,x,y,z,a,b⟩→DivPA a b (t+1) 0→TerminalPA (record ⟨w,x,y,z,a,b⟩ (finishS ⟨w,x,y,z,a,b⟩ t))
abbrev EdgeBuild := ∀ w x y z a b W X Y Z A B q r:Nat,Good ⟨w,x,y,z,a,b⟩→DivPA a b q r→NLt 0 r→EdgePA (record ⟨w,x,y,z,a,b⟩ ⟨W,X,Y,Z,A,B⟩) (record (stepS ⟨w,x,y,z,a,b⟩ q r) (flipS ⟨W,X,Y,Z,A,B⟩))
abbrev TraceBaseLaw := ∀ X:Nat,TerminalPA X→TracePA X X
abbrev TraceExtendLaw := ∀ X Z Y:Nat,EdgePA X Z→TracePA Z Y→TracePA X Y
abbrev TerminalLaw := ∀ w x y z a b W X Y Z A B t:Nat,DivPA a b (t+1) 0→ReducePA ⟨w,x,y,z,a,b⟩ ⟨W,X,Y,Z,A,B⟩→code ⟨W,X,Y,Z,A,B⟩=code (finishS ⟨w,x,y,z,a,b⟩ t)
abbrev NonterminalLaw := ∀ w x y z a b W X Y Z A B q r:Nat,DivPA a b q r→NLt 0 r→ReducePA ⟨w,x,y,z,a,b⟩ ⟨W,X,Y,Z,A,B⟩→ReducePA (stepS ⟨w,x,y,z,a,b⟩ q r) (flipS ⟨W,X,Y,Z,A,B⟩)
abbrev InvariantLaw := ∀ w x y z a b W X Y Z A B:Nat,ReducePA ⟨w,x,y,z,a,b⟩ ⟨W,X,Y,Z,A,B⟩→Inv ⟨w,x,y,z,a,b⟩ ⟨W,X,Y,Z,A,B⟩
abbrev TotalLaw := ∀ w x y z a b:Nat,Good ⟨w,x,y,z,a,b⟩→NEx fun W=>NEx fun X=>NEx fun Y=>NEx fun Z=>NEx fun A=>NEx fun B=>ReducePA ⟨w,x,y,z,a,b⟩ ⟨W,X,Y,Z,A,B⟩
abbrev FunctionalLaw := ∀ w x y z a b W X Y Z A B W2 X2 Y2 Z2 A2 B2:Nat,Good ⟨w,x,y,z,a,b⟩→ReducePA ⟨w,x,y,z,a,b⟩ ⟨W,X,Y,Z,A,B⟩→ReducePA ⟨w,x,y,z,a,b⟩ ⟨W2,X2,Y2,Z2,A2,B2⟩→code ⟨W,X,Y,Z,A,B⟩=code ⟨W2,X2,Y2,Z2,A2,B2⟩
abbrev GcdPropsLaw := ∀ a b W X Y Z A B:Nat,ReducePA (startS a b) ⟨W,X,Y,Z,A,B⟩→NPair (Det ⟨W,X,Y,Z,A,B⟩) (NPair (a=(W+X)*A) (NPair (b=(Y+Z)*A) (NPair (Z*(W+X)=X*(Y+Z)+1) (NPair (W*(Y+Z)=Y*(W+X)+1) (NPair (Z*a=X*b+A) (W*b=Y*a+A))))))
abbrev NGcd (a b d:Nat) := NPair (DvdGraphPA d a) (NPair (DvdGraphPA d b) (∀ k:Nat,DvdGraphPA k a→DvdGraphPA k b→DvdGraphPA k d))
abbrev GcdGraphLaw := ∀ a b W X Y Z A B:Nat,ReducePA (startS a b) ⟨W,X,Y,Z,A,B⟩→NGcd a b A
abbrev CoeALaw := ∀ p x:Nat,p+x+1=(p+1)+x
abbrev CoeBLaw := ∀ y p:Nat,y+p+1=y+(p+1)
abbrev SpecialLaw := ∀ wp x y zp:Nat,NPair (wp+zp+wp*zp=x*y→(wp+1)*(zp+1)=x*y+1) ((wp+1)*(zp+1)=x*y+1→wp+zp+wp*zp=x*y)
abbrev Bundle := NPair (TupleInjLaw) (NPair (TerminalBuild) (NPair (EdgeBuild) (NPair (TraceBaseLaw) (NPair (TraceExtendLaw) (NPair (TerminalLaw) (NPair (NonterminalLaw) (NPair (InvariantLaw) (NPair (TotalLaw) (NPair (FunctionalLaw) (NPair (GcdPropsLaw) (NPair (GcdGraphLaw) (NPair (CoeALaw) (NPair (CoeBLaw) (SpecialLaw))))))))))))))
end Peanlib.PNatXgcdTraceView

