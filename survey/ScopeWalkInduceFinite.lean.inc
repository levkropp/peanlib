set_option linter.auxLemma false
namespace Peanlib.WalkInduceFinite
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkSupport Peanlib.WalkSupportTake Peanlib.WalkDecompose Peanlib.WalkBasicFinite Peanlib.WalkMapFinite Peanlib.FunctionIterate
universe u
abbrev Cert := Peanlib.WalkIndex.Cert
def induceGraphCF {V:Type u} (G:SimpleGraph V) (s:Set V) : SimpleGraph {x // x∈s} :=
  { Adj := fun a b=>G.Adj a.val b.val
    symm := ⟨by intro a b h;exact G.symm.symm _ _ h⟩
    loopless := ⟨by intro a;exact G.loopless.irrefl a.val⟩ }
def induceInclusionCF {V:Type u} (G:SimpleGraph V) (s:Set V) : induceGraphCF G s→g G :=
  ⟨Subtype.val,fun h=>h⟩
def induceSubsetCF {V:Type u} (G:SimpleGraph V) {s t:Set V} (h:s⊆t) :
    induceGraphCF G s→g induceGraphCF G t :=
  ⟨fun x=>⟨x.val,h x.property⟩,fun h=>h⟩
def induceM (c:Cert) {V:Type u} {G:SimpleGraph V} (s:Set V) {a b:V} (p:G.Walk a b) :=
  ∀ (hw:∀ x∈p.support,x∈s),(induceGraphCF G s).Walk ⟨a,hw _ (walkStartMemPA c p)⟩ ⟨b,hw _ (walkEndMemPA c p)⟩
def induceStep (c:Cert) {V:Type u} {G:SimpleGraph V} (s:Set V) {a b:V} (p:G.Walk a b) :
    Walk.below (motive:=fun {a b} p=>induceM c s p) p→induceM c s p :=
  fun f hw=>
    SimpleGraph.Walk.induce.match_1 s
      (motive:=fun b p hw=>Walk.below (motive:=fun {a b} p=>induceM c s p) p→(induceGraphCF G s).Walk ⟨a,hw _ (walkStartMemPA c p)⟩ ⟨b,hw _ (walkEndMemPA c p)⟩)
      b p hw
      (fun _ _=>Walk.nil)
      (fun b d h p hw f=>
        let hh:∀ x∈p.support,x∈s := fun x hx=>hw x (List.Mem.tail _ hx)
        let x:{v // v∈s}:=⟨a,hw _ (walkStartMemPA c (Walk.cons h p))⟩
        let y:{v // v∈s}:=⟨d,hh _ (walkStartMemPA c p)⟩
        let z:{v // v∈s}:=⟨b,hh _ (walkEndMemPA c p)⟩
        @Walk.cons _ (induceGraphCF G s) x y z h (f.1 hh)) f
noncomputable def induceCF (c:Cert) {V:Type u} {G:SimpleGraph V} (s:Set V) {a b:V} (p:G.Walk a b) (hw:∀ x∈p.support,x∈s) :
    (induceGraphCF G s).Walk ⟨a,hw _ (walkStartMemPA c p)⟩ ⟨b,hw _ (walkEndMemPA c p)⟩ :=
  Walk.brecOn (motive:=fun {a b} p=>induceM c s p) p (@induceStep c V G s) hw
theorem induceLengthPA (c:Cert) {V:Type u} {G:SimpleGraph V} (s:Set V) {a b:V} (p:G.Walk a b) (hw:∀ x∈p.support,x∈s) :
    (induceCF c s p hw).length=p.length := by
  induction p with
  | nil=>rfl
  | cons h p ih=>
    let w:=induceCF c s p (fun x hx=>hw x (List.Mem.tail _ hx))
    exact (addSucc (arithC c) w.length 0).symm.trans ((congrArg (fun z=>z+1) (ih (fun x hx=>hw x (List.Mem.tail _ hx)))).trans (addSucc (arithC c) p.length 0))
theorem attachLenCF {V:Type u} (l:List V) (s:Set V) (h:∀ x∈l,x∈s) :
    (l.attachWith (Membership.mem s) h).length=l.length := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg Nat.succ (ih (fun x hx=>h x (List.Mem.tail _ hx)))
theorem induceSupportReadCF (c:Cert) {V:Type u} {G:SimpleGraph V} (s:Set V) {a b:V} (p:G.Walk a b) (hw:∀ x∈p.support,x∈s)
    (i:Nat) (h:i<(induceCF c s p hw).support.length) (h':i<(p.support.attachWith (Membership.mem s) hw).length) :
    (induceCF c s p hw).support.get ⟨i,h⟩=(p.support.attachWith (Membership.mem s) hw).get ⟨i,h'⟩ := by
  induction p generalizing i with
  | nil=>cases i with | zero=>rfl | succ i=>exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ h'))
  | cons h p ih=>
    cases i with
    | zero=>rfl
    | succ i=>exact ih (fun x hx=>hw x (List.Mem.tail _ hx)) i (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ h')
theorem induceSupportPA (c:Cert) {V:Type u} {G:SimpleGraph V} (s:Set V) {a b:V} (p:G.Walk a b) (hw:∀ x∈p.support,x∈s) :
    (induceCF c s p hw).support=p.support.attachWith (Membership.mem s) hw :=
  listExtGetCF _ _ ((walkSupportLengthPA (arithC c) _).trans ((congrArg (fun n=>n+1) (induceLengthPA c s p hw)).trans ((walkSupportLengthPA (arithC c) p).symm.trans (attachLenCF p.support s hw).symm))) (induceSupportReadCF c s p hw)
theorem attachForgetCF {V:Type u} (s:Set V) (l:List V) (h:∀ x∈l,x∈s) :
    (l.attachWith (Membership.mem s) h).map Subtype.val=l := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg (List.cons a) (ih (fun x hx=>h x (List.Mem.tail _ hx)))
theorem mapInducePA (c:Cert) {V:Type u} {G:SimpleGraph V} (s:Set V) {a b:V} (p:G.Walk a b) (hw:∀ x∈p.support,x∈s) :
    (induceCF c s p hw).map (induceInclusionCF G s)=p := by
  apply walkExtSupportPA c
  exact (supportMapPA c (induceInclusionCF G s) _).trans ((congrArg (List.map Subtype.val) (induceSupportPA c s p hw)).trans (attachForgetCF s p.support hw))
theorem attachSubsetCF {V:Type u} (G:SimpleGraph V) {s t:Set V} (h:s⊆t) (l:List V) (hs:∀ x∈l,x∈s) :
    (l.attachWith (Membership.mem s) hs).map (induceSubsetCF G h)=l.attachWith (Membership.mem t) (fun x hx=>h (hs x hx)) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg (List.cons ⟨a,h (hs a (List.Mem.head _))⟩) (ih (fun x hx=>hs x (List.Mem.tail _ hx)))
theorem mapInduceSubsetPA (c:Cert) {V:Type u} {G:SimpleGraph V} {s t:Set V} (h:s⊆t) {a b:V} (p:G.Walk a b) (hw:∀ x∈p.support,x∈s) :
    (induceCF c s p hw).map (induceSubsetCF G h)=induceCF c t p (fun x hx=>h (hw x hx)) := by
  apply walkExtSupportPA c
  exact (supportMapPA c (induceSubsetCF G h) _).trans ((congrArg (List.map (induceSubsetCF G h)) (induceSupportPA c s p hw)).trans ((attachSubsetCF G h p.support hw).trans (induceSupportPA c t p (fun x hx=>h (hw x hx))).symm))
end Peanlib.WalkInduceFinite
