import Lean
namespace M12Binding
open Lean
abbrev RootId := Nat

/-- Model of the actual restricted Frozen theorem-type view, with all fields
outside exact const/app grammar represented as rejected. -/
inductive ULevel where
  | zero | succ (a : ULevel) | other (i : Nat)
  deriving DecidableEq

inductive Expr where
  | constant (n : Name) (us : List ULevel)
  | app (f a : Expr)
  | unsupported
  deriving DecidableEq

def n (ss : List String) : Name := ss.foldl Name.str .anonymous
def eqName := n ["Eq"]
def boolName := n ["Bool"]
def trueName := n ["Bool","true"]
def acceptName := n ["Peanis","accept"]
def paName := n ["Peanis","Theory","pa"]
def formName := n ["Peanis","Form"]
def proofName := n ["Peanis","Proof"]
def targetName := n ["Replay","target"]
def certificateName := n ["Replay","certificate"]
def verifiedName := n ["Replay","verified"]

def call (head : Expr) (args : List Expr) : Expr := args.foldl Expr.app head
def const0 (a : Name) : Expr := .constant a []
def expectedStatement : Expr :=
  call (.constant eqName [.succ .zero])
    [const0 boolName,call (const0 acceptName) [const0 paName,const0 targetName,const0 certificateName],const0 trueName]

def spine : Expr → Option (Name × List ULevel × List Expr)
  | .constant n us => some (n,us,[])
  | .app f a => do
      let (n,us,args) ← spine f
      some (n,us,args++[a])
  | .unsupported => none

theorem spine_reconstruct {e : Expr} {head : Name} {us : List ULevel} {args : List Expr}
    (h : spine e = some (head,us,args)) :
    e = call (.constant head us) args := by
  induction e generalizing head us args with
  | constant n ls =>
    simp [spine] at h
    rcases h with ⟨rfl,rfl,rfl⟩
    rfl
  | app f a ihf iha =>
    cases hf : spine f with
    | none => simp [spine,hf] at h
    | some x =>
      obtain ⟨n,ls,as⟩ := x
      simp [spine,hf] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      rw [ihf hf]
      simp [call,List.foldl_append]
  | unsupported => simp [spine] at h

def checkStatement (e : Expr) : Bool :=
  match spine e with
  | some (head,us,[carrier,body,truth]) =>
    head == eqName && us == [ULevel.succ .zero] &&
      carrier == const0 boolName && truth == const0 trueName &&
      (match spine body with
        | some (a,ls,[theory,p,d]) =>
          a == acceptName && ls == [] && theory == const0 paName &&
            p == const0 targetName && d == const0 certificateName
        | _ => false)
  | _ => false

theorem statement_exact {e : Expr} (h : checkStatement e=true) :
    e=expectedStatement := by
  unfold checkStatement at h
  split at h
  next head us carrier body truth hs =>
    simp at h
    obtain ⟨⟨⟨⟨eh,eu⟩,ec⟩,et⟩,hb⟩ := h
    split at hb
    next a ls theory p d ha =>
      simp at hb
      rcases hb with ⟨⟨⟨⟨ea,el⟩,ep⟩,eg⟩,ed⟩
      subst head; subst us; subst carrier; subst truth
      subst a; subst ls; subst theory; subst p; subst d
      rw [spine_reconstruct ha] at hs
      exact spine_reconstruct hs
    next => contradiction
  next => contradiction

inductive DeclKind where | theoremK | definitionK | other
  deriving DecidableEq

structure Decl where
  name : Name
  kind : DeclKind
  universes : List Name
  all : List Name
  safe : Bool
  ty : Expr
  valueRoot : RootId
  deriving DecidableEq

def find (ds : List Decl) (a : Name) : Option Decl :=
  ds.find? (fun d => d.name==a)

theorem find_exact {ds a d} (h : find ds a=some d) : d∈ds ∧ d.name=a := by
  induction ds with
  | nil => simp [find] at h
  | cons x xs ih =>
    by_cases e : x.name=a
    · simp [find,e] at h
      subst d
      exact ⟨by simp,e⟩
    · simp [find,e] at h
      have q := ih h
      exact ⟨List.mem_cons_of_mem _ q.1,q.2⟩

def singleMono (d : Decl) : Bool :=
  d.universes.isEmpty && d.all == [d.name]

def safeDataDef (new : List Name) (d : Decl) (ty : Name) : Bool :=
  d.kind == .definitionK && new.contains d.name && singleMono d && d.safe && d.ty == const0 ty

/-- No caller root parameters: look up the two fixed structured global names
only after checking the internally fixed selected theorem. The Frozen store
M6/M11 assumptions guarantee no duplicate declaration names and exact roots. -/
def bindRoots (ds : List Decl) (selected : Name) (new : List Name) : Option (RootId × RootId) :=
  match find ds verifiedName,find ds targetName,find ds certificateName with
  | some theoremDecl,some goal,some proof =>
    if selected != theoremDecl.name || theoremDecl.kind != .theoremK ||
        !(new.contains theoremDecl.name) || !singleMono theoremDecl ||
        !checkStatement theoremDecl.ty then none else
      if safeDataDef new goal formName && safeDataDef new proof proofName then
        some (goal.valueRoot,proof.valueRoot)
      else none
  | _,_,_ => none

theorem bound_roots_exact {ds selected new g p}
    (h : bindRoots ds selected new=some (g,p)) :
    selected=verifiedName ∧
    ∃ vd∈ds, vd.name=verifiedName ∧ vd.ty=expectedStatement ∧
    ∃ gd∈ds, gd.name=targetName ∧ gd.ty=const0 formName ∧ gd.valueRoot=g ∧
    ∃ pd∈ds, pd.name=certificateName ∧ pd.ty=const0 proofName ∧ pd.valueRoot=p := by
  unfold bindRoots at h
  cases hv : find ds verifiedName with
  | none => simp [hv] at h
  | some vd =>
    cases hg : find ds targetName with
    | none => simp [hv,hg] at h
    | some gd =>
      cases hp : find ds certificateName with
      | none => simp [hv,hg,hp] at h
      | some pd =>
        simp only [hv,hg,hp] at h
        split at h
        next => contradiction
        next check =>
          split at h
          next good =>
            simp at h
            have hv' := find_exact hv
            have hg' := find_exact hg
            have hp' := find_exact hp
            simp [safeDataDef] at good
            simp at check
            refine ⟨by rw [check.1.1.1.1,hv'.2],vd,hv'.1,hv'.2,statement_exact check.2,gd,hg'.1,hg'.2,good.1.2,h.1,pd,hp'.1,hp'.2,good.2.2,h.2⟩
          next => contradiction

#print axioms spine_reconstruct
#print axioms statement_exact
#print axioms bound_roots_exact
end M12Binding

