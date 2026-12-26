namespace Peanlib.ScopeListSum
universe u v
open Lean in
macro "realScanGo" f:term:max l:term:max b:term:max a:term:max : term => do
  let id := mkIdent (((Name.num `_private.Init.Data.List.Scan.Basic 0).str "List").str "scanAuxM" |>.str "go")
  `(@$id Id _ _ Id.instMonad $f $l $b $a)
def rotScanList {α:Type u} {β:Type v} (f:β→α→β) (b:β) : List α→List β
  | []=>[b]
  | a::l=>b::rotScanList f (f b a) l
theorem rotScanAux {α:Type u} {β:Type v} (f:β→α→β) (l:List α) (b:β) (acc:List β) :
    realScanGo f l b acc=(rotScanList f b l).reverseAux acc := by
  induction l generalizing b acc with
  | nil=>rfl
  | cons a l ih=>exact ih (f b a) (b::acc)
theorem rotScanNative {α:Type u} {β:Type v} (f:β→α→β) (b:β) (l:List α) : List.scanl f b l=rotScanList f b l := by
  have e:List.scanl f b l=(realScanGo f l b []).reverse:=by rfl
  rw [e]
  rw [rotScanAux]
  exact rotRevAuxInv _ []
theorem rotScanLen {α:Type u} {β:Type v} (f:β→α→β) (b:β) (l:List α) : (rotScanList f b l).length=l.length+1 := by
  induction l generalizing b with
  | nil=>rfl
  | cons a l ih=>exact congrArg Nat.succ (ih (f b a))
def vecScanl {α:Type u} {β:Type v} {n:Nat} (f:β→α→β) (b:β) (v:Vect α n) : Vect β (n+1) :=
  ⟨List.scanl f b v.val,(congrArg List.length (rotScanNative f b v.val)).trans ((rotScanLen f b _).trans (congrArg Nat.succ v.property))⟩
theorem rotScanHeadOpt {α:Type u} {β:Type v} (f:β→α→β) (b:β) (l:List α) :
    (rotScanList f b l).rotGetOpt 0=some b := by cases l <;> rfl
theorem rotScanStep {α:Type u} {β:Type v} (f:β→α→β) (b:β) (l:List α) (i:Nat) (a:α) (s:β)
    (ha:l.rotGetOpt i=some a) (hs:(rotScanList f b l).rotGetOpt i=some s) :
    (rotScanList f b l).rotGetOpt (i+1)=some (f s a) := by
  induction l generalizing b i with
  | nil=>cases i <;> contradiction
  | cons x l ih=>cases i with
    | zero=>
      have e:x=a:=Option.some.inj ha
      have e':b=s:=Option.some.inj hs
      subst a;subst s
      exact rotScanHeadOpt f (f b x) l
    | succ i=>exact ih (f b x) i ha hs
theorem vecScanNil {α:Type u} {β:Type v} (outside:VecOutside) (f:β→α→β) (b:β) :
    vecScanl f b List.Vector.nil=List.Vector.cons b List.Vector.nil :=
  vecToListInjective outside _ _ (rotScanNative f b [])
theorem vecScanCons {α:Type u} {β:Type v} {n:Nat} (outside:VecOutside) (f:β→α→β) (b:β) (v:Vect α n) (x:α) :
    vecScanl f b (List.Vector.cons x v)=List.Vector.cons b (vecScanl f (f b x) v) := by
  apply vecToListInjective outside
  change List.scanl f b (x::v.val)=b::List.scanl f (f b x) v.val
  rw [rotScanNative,rotScanNative]
  rfl
theorem vecScanHead {α:Type u} {β:Type v} {n:Nat} (len:VecLenUnique) (zero:VecZero) (f:β→α→β) (b:β) (v:Vect α n) :
    (vecScanl f b v).head=b := by
  rw [←vecHeadValue zero]
  apply Option.some.inj
  rw [←vecOptChecked len]
  change (List.scanl f b v.val).rotGetOpt 0=some b
  rw [rotScanNative]
  exact rotScanHeadOpt f b v.val
theorem vecScanGet {α:Type u} {β:Type v} {n:Nat} (len:VecLenUnique) (shift:VecShift) (left:VecAppendLeft)
    (f:β→α→β) (b:β) (v:Vect α n) (i:Fin n) :
    (vecScanl f b v).get i.succ=f ((vecScanl f b v).get i.castSucc) (v.get i) := by
  have hs:i.val+1<n+1:=(nLtIff _ _).mp (shift n i.val ((nLtIff _ _).mpr i.isLt))
  have hc:i.val<n+1:=(nLtIff _ _).mp (left n 1 i.val ((nLtIff _ _).mpr i.isLt))
  have ha:v.val.rotGetOpt i.val=some (v.get i):=vecOptChecked len v i.val i.isLt
  have hb:(rotScanList f b v.val).rotGetOpt i.val=some ((vecScanl f b v).get i.castSucc):=by
    rw [←rotScanNative]
    exact vecOptChecked len (vecScanl f b v) i.val hc
  apply Option.some.inj
  change some ((vecScanl f b v).get ⟨i.val+1,hs⟩)=_
  rw [←vecOptChecked len (vecScanl f b v) (i.val+1) hs]
  change (List.scanl f b v.val).rotGetOpt (i.val+1)=some (f ((vecScanl f b v).get i.castSucc) (v.get i))
  rw [rotScanNative]
  exact rotScanStep f b v.val _ _ _ ha hb
theorem vecScanListPA {α:Type u} {β:Type v} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (f:β→α→β) (b:β) (v:Vect α n) :
    (vecScanl f b v).toList=List.scanl f b v.toList := by
  apply rotExtOpt
  intro i
  by_cases hi:i<n+1
  · exact (vecOptChecked len _ i hi).trans (rotGetSome _ _ ((vecLenValue len (vecScanl f b v)).symm ▸ hi)).symm
  · have h:n+1≤i:=(nLeIff _ _).mp (outside _ _ (fun e=>hi ((nLtIff _ _).mp e)))
    have he:(vecScanl f b v).val.length≤i:=(vecLenValue len _).symm ▸ h
    exact (rotOptNone _ _ he).trans (rotOptNone _ _ he).symm
theorem vecScanSingleton {α:Type u} {β:Type v} (outside:VecOutside) (zero:VecZero) (f:β→α→β) (b:β) (v:Vect α 1) :
    vecScanl f b v=List.Vector.cons b (List.Vector.cons (f b v.head) List.Vector.nil) := by
  have e:v.tail=List.Vector.nil:=vecExt outside _ _ (fun i=>False.elim (Nat.not_lt_zero _ i.isLt))
  have ev:v=List.Vector.cons v.head List.Vector.nil:=(vecDecomp zero v).symm.trans (congrArg (List.Vector.cons v.head) e)
  calc
    _=vecScanl f b (List.Vector.cons v.head List.Vector.nil):=congrArg (vecScanl f b) ev
    _=List.Vector.cons b (vecScanl f (f b v.head) List.Vector.nil):=vecScanCons outside f b _ _
    _=List.Vector.cons b (List.Vector.cons (f b v.head) List.Vector.nil):=congrArg (List.Vector.cons b) (vecScanNil outside f _)
end Peanlib.ScopeListSum
