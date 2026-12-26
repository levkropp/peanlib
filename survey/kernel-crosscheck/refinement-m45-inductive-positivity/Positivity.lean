import Lean
namespace SleanInd
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

/-- All expression shape families with semantic name and universe-list identity.
The conservative name-occurrence test intentionally examines only Const names,
just as native names_one_of, not projection annotation names. -/
inductive Term where
  | bvar (i : Nat)
  | fvar (i : Nat)
  | mvar (i : Nat)
  | sort (level : Nat)
  | const (name : Nat) (levels : List Nat)
  | app (f a : Term)
  | lam (type body : Term)
  | pi (type body : Term)
  | letE (type val body : Term)
  | natLit (n : Nat)
  | strLit (s : String)
  | mdata (id : Nat) (e : Term)
  | proj (name field : Nat) (e : Term)
deriving DecidableEq, Repr

def constNames : Term→List Nat
  | .const n _ => [n]
  | .app a b | .lam a b | .pi a b => constNames a ++ constNames b
  | .letE a b c => constNames a ++ constNames b ++ constNames c
  | .mdata _ a | .proj _ _ a => constNames a
  | _ => []

def namesOneOf (names : List Nat) : Term→Bool
  | .const n _ => names.contains n
  | .app a b | .lam a b | .pi a b => namesOneOf names a || namesOneOf names b
  | .letE a b c => namesOneOf names a || namesOneOf names b || namesOneOf names c
  | .mdata _ a | .proj _ _ a => namesOneOf names a
  | _ => false

def NoInd (names : List Nat) (t : Term) : Prop := ∀ n∈constNames t, n∉names

theorem name_occurs_exact (names : List Nat) (t : Term) :
    namesOneOf names t=true ↔ ∃ n, n∈constNames t ∧ n∈names := by
  induction t <;> simp [namesOneOf,constNames, *]
  all_goals grind

theorem no_ind_exact (names : List Nat) (t : Term) :
    namesOneOf names t=false ↔ NoInd names t := by
  unfold NoInd
  rw [← Bool.not_eq_true, name_occurs_exact]
  simp

/-- instantiate1 with a fresh free variable, at binder depth d. A free
variable contains no loose de Bruijn variables, so lifting it is identity.
Projection/metadata wrappers keep their payload, including projection names. -/
def openLocal (localId : Nat) (d : Nat) : Term→Term
  | .bvar i => if i=d then .fvar localId else if d<i then .bvar (i-1) else .bvar i
  | .app a b => .app (openLocal localId d a) (openLocal localId d b)
  | .lam a b => .lam (openLocal localId d a) (openLocal localId (d+1) b)
  | .pi a b => .pi (openLocal localId d a) (openLocal localId (d+1) b)
  | .letE a b c => .letE (openLocal localId d a) (openLocal localId d b) (openLocal localId (d+1) c)
  | .mdata id a => .mdata id (openLocal localId d a)
  | .proj n i a => .proj n i (openLocal localId d a)
  | x => x

theorem open_preserves_names (localId d : Nat) (t : Term) :
    constNames (openLocal localId d t)=constNames t := by
  induction t generalizing d <;> simp [openLocal,constNames, *]
  split <;> try simp [constNames]
  all_goals split <;> rfl

theorem open_preserves_ind_occurrence (names : List Nat) (localId d : Nat) (t : Term) :
    namesOneOf names (openLocal localId d t)=namesOneOf names t := by
  apply Bool.eq_iff_iff.mpr
  rw [name_occurs_exact,name_occurs_exact,open_preserves_names]

def mkApps (head : Term) (args : List Term) : Term := args.foldl Term.app head

def spineAux : Term→List Term→Term×List Term
  | .app a b, rest => spineAux a (b::rest)
  | t, rest => (t,rest)

def spine (t : Term) : Term×List Term := spineAux t []

theorem spineAux_reconstruct (t : Term) (rest : List Term) :
    mkApps (spineAux t rest).1 (spineAux t rest).2 = mkApps t rest := by
  induction t generalizing rest <;> simp [spineAux,mkApps, *]
  case app f a hf ha => exact hf (a::rest)

theorem spine_reconstruct (t : Term) : mkApps (spine t).1 (spine t).2=t := by
  exact spineAux_reconstruct t []

theorem spineAux_mkApps (head : Term) (args rest : List Term) :
    spineAux (mkApps head args) rest = spineAux head (args++rest) := by
  induction args generalizing head rest with
  | nil => rfl
  | cons a args ih =>
    change spineAux (mkApps (.app head a) args) rest = spineAux head (a::(args++rest))
    rw [ih]; rfl

theorem spine_const_app (name : Nat) (levels : List Nat) (args : List Term) :
    spine (mkApps (.const name levels) args)=(.const name levels,args) := by
  unfold spine
  rw [spineAux_mkApps]; simp [spineAux]

structure Target where
  name : Nat
  levels : List Nat
  indices : Nat
deriving DecidableEq

def Target.head (t : Target) : Term := .const t.name t.levels

/-- Exact source rule: f equals stored constant ID (universe vector included),
full arity, parameter identity, and every index does not contain mutual names. -/
def validAppGuard (names : List Nat) (params : List Term) (target : Target) (t : Term) : Bool :=
  let (f,args) := spine t
  (f==target.head) && decide (args.length=params.length+target.indices) &&
  (args.take params.length==params) &&
  (args.drop params.length).all (fun a => !namesOneOf names a)

def ValidIndApp (names : List Nat) (params : List Term) (target : Target) (t : Term) : Prop :=
  ∃ indices : List Term, indices.length=target.indices ∧
    t=mkApps target.head (params++indices) ∧ ∀ i∈indices, NoInd names i

theorem valid_app_sound (names : List Nat) (params : List Term) (target : Target) (t : Term)
    (h : validAppGuard names params target t=true) : ValidIndApp names params target t := by
  unfold validAppGuard at h
  generalize hs : spine t = s at h
  rcases s with ⟨hd,args⟩
  simp [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hh,hlen⟩,hp⟩,hi⟩
  have htake : args.take params.length ++ args.drop params.length=args := List.take_append_drop _ _
  rw [hp] at htake
  refine ⟨args.drop params.length,?_,?_,?_⟩
  · simp [hlen]
  · have recProof := spine_reconstruct t
    rw [hs] at recProof
    rw [htake,← hh]
    exact recProof.symm
  · intro i hmem
    exact (no_ind_exact names i).mp (hi i hmem)

theorem valid_app_complete (names : List Nat) (params : List Term) (target : Target) (t : Term)
    (h : ValidIndApp names params target t) : validAppGuard names params target t=true := by
  rcases h with ⟨indices,hlen,ht,hi⟩
  subst t
  simp [validAppGuard,Target.head,spine_const_app,hlen]
  intro i hm
  exact (no_ind_exact names i).mpr (hi i hm)

def mutualAppGuard (names : List Nat) (params : List Term) (targets : List Target) (t : Term) : Bool :=
  targets.any (fun target => validAppGuard names params target t)

def ValidMutualApp (names : List Nat) (params : List Term) (targets : List Target) (t : Term) : Prop :=
  ∃ target∈targets, ValidIndApp names params target t

theorem mutual_app_exact (names : List Nat) (params : List Term) (targets : List Target) (t : Term) :
    mutualAppGuard names params targets t=true ↔ ValidMutualApp names params targets t := by
  simp [mutualAppGuard,ValidMutualApp]
  constructor
  · rintro ⟨tr,ht,hg⟩; exact ⟨tr,ht,valid_app_sound _ _ _ _ hg⟩
  · rintro ⟨tr,ht,hg⟩; exact ⟨tr,ht,valid_app_complete _ _ _ _ hg⟩

#print axioms name_occurs_exact
#print axioms open_preserves_ind_occurrence
#print axioms spine_reconstruct
#print axioms valid_app_sound
#print axioms valid_app_complete
#print axioms mutual_app_exact


/-- Source-modeled successful weak-head-normalization and local creation
contracts. The theorem below does not assert any native implementation
satisfies them; they must be discharged by the separate typed kernel proof. -/
structure PosOracle where
  whnf : Nat→Term→Option Term
  mkLocal : Nat→Term→Option Nat

/-- Declarative normalized strict positivity for the direct mutual occurrence
rule. Normalization and local/context validity are explicit semantic relations.
No arbitrary nested inductive transform is admitted in these constructors. -/
inductive Positive (names : List Nat) (params : List Term) (targets : List Target)
    (Norm : Nat→Term→Term→Prop) (Fresh : Nat→Term→Nat→Prop) : Nat→Term→Prop where
  | absent {k t u} : Norm k t u → NoInd names u → Positive names params targets Norm Fresh k t
  | recursive {k t u} : Norm k t u → ValidMutualApp names params targets u → Positive names params targets Norm Fresh k t
  | pi {k t d b x} : Norm k t (.pi d b) → NoInd names d → Fresh k (.pi d b) x →
      Positive names params targets Norm Fresh (k+1) (openLocal x 0 b) →
      Positive names params targets Norm Fresh k t

/-- Logical projection of check_positivity. Fuel is not a native fallback:
fuel exhaustion is rejected here; finite native successful control path
would supply an adequate fuel, once actual operational correspondence is proved. -/
def checkPos (names : List Nat) (params : List Term) (targets : List Target) (oracle : PosOracle) :
    Nat→Nat→Term→Bool
  | 0,_,_ => false
  | fuel+1,k,t =>
    match oracle.whnf k t with
    | none => false
    | some u =>
      if !namesOneOf names u then true
      else match u with
        | .pi d b =>
          if namesOneOf names d then false
          else match oracle.mkLocal k u with
            | none => false
            | some x => checkPos names params targets oracle fuel (k+1) (openLocal x 0 b)
        | u => mutualAppGuard names params targets u

theorem check_positivity_sound (names : List Nat) (params : List Term) (targets : List Target)
    (oracle : PosOracle) (Norm : Nat→Term→Term→Prop) (Fresh : Nat→Term→Nat→Prop)
    (hn : ∀ k t u, oracle.whnf k t=some u → Norm k t u)
    (hf : ∀ k t x, oracle.mkLocal k t=some x → Fresh k t x)
    (fuel k : Nat) (t : Term) (h : checkPos names params targets oracle fuel k t=true) :
    Positive names params targets Norm Fresh k t := by
  induction fuel generalizing k t with
  | zero => simp [checkPos] at h
  | succ fuel ih =>
    cases hn' : oracle.whnf k t with
    | none => simp [checkPos,hn'] at h
    | some u =>
      have nr := hn k t u hn'
      by_cases ho : namesOneOf names u=false
      · exact .absent nr ((no_ind_exact _ _).mp ho)
      · have htrue : namesOneOf names u=true := by cases he : namesOneOf names u <;> simp_all
        simp [checkPos,hn',htrue] at h
        cases u
        all_goals try exact .recursive nr ((mutual_app_exact _ _ _ _).mp h)
        case pi d b =>
          by_cases hd : namesOneOf names d=true
          · simp [hd] at h
          · have hd' : namesOneOf names d=false := by cases hz : namesOneOf names d <;> simp_all
            rcases hx : oracle.mkLocal k (.pi d b) with _|x
            · simp [hd',hx] at h
            · simp [hd',hx] at h
              exact .pi nr ((no_ind_exact _ _).mp hd') (hf _ _ _ hx) (ih (k+1) (openLocal x 0 b) h)

/-- A purely syntactic native branch, with no reductions beyond already exposed
WHNF and with a fresh-local counter. This is not an acceptance theorem for
actual well-typedness; it is a closed certificate for this local grammar. -/
def identityOracle : PosOracle :=
  ⟨fun _ t => some t,fun k _ => some k⟩

theorem syntactic_positivity_sound (names : List Nat) (params : List Term) (targets : List Target)
    (fuel k : Nat) (t : Term) (h : checkPos names params targets identityOracle fuel k t=true) :
    Positive names params targets (fun _ t u => t=u) (fun k _ x => k=x) k t := by
  apply check_positivity_sound names params targets identityOracle _ _ _ _ fuel k t h
  · intro k t u h; exact Option.some.inj h
  · intro k t x h; exact Option.some.inj h

theorem negative_domain_rejected (names : List Nat) (params : List Term) (targets : List Target)
    (oracle : PosOracle) (fuel k : Nat) (t d b : Term)
    (hn : oracle.whnf k t=some (.pi d b)) (hd : namesOneOf names d=true) :
    checkPos names params targets oracle (fuel+1) k t=false := by
  have hh : namesOneOf names (.pi d b)=true := by simp [namesOneOf,hd]
  simp [checkPos,hn,hh,hd]

theorem invalid_terminal_rejected (names : List Nat) (params : List Term) (targets : List Target)
    (oracle : PosOracle) (fuel k : Nat) (t u : Term)
    (hn : oracle.whnf k t=some u) (ho : namesOneOf names u=true)
    (hpi : ∀ d b, u≠.pi d b) (invalid : ¬ValidMutualApp names params targets u) :
    checkPos names params targets oracle (fuel+1) k t=false := by
  have hf : mutualAppGuard names params targets u=false := by
    cases h : mutualAppGuard names params targets u
    · rfl
    · exact False.elim (invalid ((mutual_app_exact _ _ _ _).mp h))
  cases u <;> simp [checkPos,hn,ho,hf] at *

#print axioms check_positivity_sound
#print axioms syntactic_positivity_sound
#print axioms negative_domain_rejected
#print axioms invalid_terminal_rejected


/-- The same structural child family as walk.rs, including let body and proj. -/
def children : Term→List Term
  | .app a b | .lam a b | .pi a b => [a,b]
  | .letE a b c => [a,b,c]
  | .mdata _ a | .proj _ _ a => [a]
  | _ => []

def nameHit (names : List Nat) : Term→Bool
  | .const n _ => names.contains n
  | _ => false

theorem child_names_subset (t child : Term) (h : child∈children t) :
    ∀ n∈constNames child, n∈constNames t := by
  cases t <;> simp [children] at h
  all_goals simp [constNames]
  all_goals grind

theorem hit_names (names : List Nat) (t : Term) (h : nameHit names t=true) :
    ∃ n, n∈constNames t ∧ n∈names := by
  cases t <;> simp [nameHit,constNames] at h ⊢
  exact h

theorem no_hit_closed (names : List Nat) (seen : List Term)
    (hseen : ∀ e∈seen, nameHit names e=false ∧ ∀ c∈children e, c∈seen)
    (t : Term) (ht : t∈seen) : NoInd names t := by
  induction t with
  | const n ls =>
    have h := (hseen _ ht).1
    simp [nameHit] at h
    simp [NoInd,constNames,h]
  | app a b ha hb =>
    have hc := (hseen _ ht).2
    have h1 := ha (hc _ (by simp [children]))
    have h2 := hb (hc _ (by simp [children]))
    intro n hn
    simp [constNames] at hn
    rcases hn with hn|hn
    · exact h1 _ hn
    · exact h2 _ hn
  | lam a b ha hb =>
    have hc := (hseen _ ht).2
    have h1 := ha (hc _ (by simp [children]))
    have h2 := hb (hc _ (by simp [children]))
    intro n hn
    simp [constNames] at hn
    rcases hn with hn|hn
    · exact h1 _ hn
    · exact h2 _ hn
  | pi a b ha hb =>
    have hc := (hseen _ ht).2
    have h1 := ha (hc _ (by simp [children]))
    have h2 := hb (hc _ (by simp [children]))
    intro n hn
    simp [constNames] at hn
    rcases hn with hn|hn
    · exact h1 _ hn
    · exact h2 _ hn
  | letE a b c ha hb hc =>
    have hd := (hseen _ ht).2
    have h1 := ha (hd _ (by simp [children]))
    have h2 := hb (hd _ (by simp [children]))
    have h3 := hc (hd _ (by simp [children]))
    intro n hn
    simp [constNames] at hn
    rcases hn with hn|hn|hn
    · exact h1 _ hn
    · exact h2 _ hn
    · exact h3 _ hn
  | mdata id a ha => exact ha ((hseen _ ht).2 a (by simp [children]))
  | proj id i a ha => exact ha ((hseen _ ht).2 a (by simp [children]))
  | _ => simp [NoInd,constNames]

def Covered (todo seen : List Term) (t : Term) : Prop := t∈todo ∨ t∈seen
def Subnames (root t : Term) : Prop := ∀ n∈constNames t, n∈constNames root

def WalkInvariant (names : List Nat) (root : Term) (todo seen : List Term) : Prop :=
  Covered todo seen root ∧
  (∀ e∈seen, nameHit names e=false ∧ ∀ c∈children e, Covered todo seen c) ∧
  ∀ e, Covered todo seen e → Subnames root e

/-- Worklist projection of walk::find with seen structural identity. Actual
ExprId equality is the native interner/readback boundary. None is insufficient
fuel, not a negative answer. The source's stack pushes children reversed;
here todo's head is the next popped node, so children are in visit order. -/
def walk (names : List Nat) : Nat→List Term→List Term→Option Bool
  | 0,_,_ => none
  | _+1,[],_ => some false
  | fuel+1,e::todo,seen =>
    if e∈seen then walk names fuel todo seen
    else if nameHit names e then some true
    else walk names fuel (children e++todo) (e::seen)

theorem skip_inv (names : List Nat) (root e : Term) (todo seen : List Term)
    (h : WalkInvariant names root (e::todo) seen) (he : e∈seen) :
    WalkInvariant names root todo seen := by
  have cv : ∀ t, Covered (e::todo) seen t → Covered todo seen t := by
    intro t tmem
    rcases tmem with tmem|tmem
    · simp at tmem
      rcases tmem with ht|ht
      · subst t; exact Or.inr he
      · exact Or.inl ht
    · exact Or.inr tmem
  refine ⟨cv root h.1,?_,?_⟩
  · intro t ht
    have hh := h.2.1 t ht
    exact ⟨hh.1,fun c hc => cv c (hh.2 c hc)⟩
  · intro t ht
    apply h.2.2 t
    rcases ht with ht|ht
    · exact Or.inl (List.mem_cons_of_mem _ ht)
    · exact Or.inr ht

theorem expand_inv (names : List Nat) (root e : Term) (todo seen : List Term)
    (h : WalkInvariant names root (e::todo) seen) (he : nameHit names e=false) :
    WalkInvariant names root (children e++todo) (e::seen) := by
  have cv : ∀ t, Covered (e::todo) seen t → Covered (children e++todo) (e::seen) t := by
    intro t ht
    rcases ht with ht|ht
    · simp at ht
      rcases ht with h|h
      · subst t; exact Or.inr (by simp)
      · exact Or.inl (List.mem_append_right _ h)
    · exact Or.inr (List.mem_cons_of_mem _ ht)
  have sub := h.2.2 e (Or.inl (by simp))
  refine ⟨cv root h.1,?_,?_⟩
  · intro t ht
    simp at ht
    rcases ht with ht|ht
    · subst t; exact ⟨he,fun c hc => Or.inl (List.mem_append_left _ hc)⟩
    · have hh := h.2.1 t ht
      exact ⟨hh.1,fun c hc => cv c (hh.2 c hc)⟩
  · intro t ht
    rcases ht with ht|ht
    · simp at ht
      rcases ht with ht|ht
      · exact fun n hn => sub _ (child_names_subset e t ht n hn)
      · exact h.2.2 t (Or.inl (List.mem_cons_of_mem _ ht))
    · simp at ht
      rcases ht with ht|ht
      · subst t; exact sub
      · exact h.2.2 t (Or.inr ht)

theorem walk_sound (names : List Nat) (root : Term) (fuel : Nat) (todo seen : List Term)
    (inv : WalkInvariant names root todo seen) (b : Bool)
    (h : walk names fuel todo seen=some b) : namesOneOf names root=b := by
  induction fuel generalizing todo seen with
  | zero => simp [walk] at h
  | succ fuel ih =>
    cases todo with
    | nil =>
      simp [walk] at h
      subst b
      apply (no_ind_exact _ _).mpr
      apply no_hit_closed names seen
      · intro t ht
        have hh := inv.2.1 t ht
        exact ⟨hh.1,fun c hc => by simpa [Covered] using hh.2 c hc⟩
      · simpa [Covered] using inv.1
    | cons e todo =>
      by_cases he : e∈seen
      · simp [walk,he] at h
        exact ih todo seen (skip_inv names root e todo seen inv he) h
      · by_cases hm : nameHit names e=true
        · simp [walk,he,hm] at h
          subst b
          apply (name_occurs_exact _ _).mpr
          obtain ⟨n,hn,hm⟩ := hit_names names e hm
          exact ⟨n,inv.2.2 e (Or.inl (by simp)) n hn,hm⟩
        · have hm' : nameHit names e=false := by cases hv : nameHit names e <;> simp_all
          simp [walk,he,hm'] at h
          exact ih (children e++todo) (e::seen) (expand_inv names root e todo seen inv hm') h

theorem walk_initial (names : List Nat) (root : Term) (fuel : Nat) (b : Bool)
    (h : walk names fuel [root] []=some b) : namesOneOf names root=b := by
  apply walk_sound names root fuel [root] [] _ b h
  refine ⟨Or.inl (by simp),?_,?_⟩
  · simp
  · intro e he
    have eq : e=root := by simpa [Covered] using he
    subst e; exact fun _ h => h

#print axioms child_names_subset
#print axioms walk_sound
#print axioms walk_initial


/-- Rust app_spine's 16-entry initial buffer, in traversal order: outer
arguments first. This models the exact fixed/wide segmentation, not Rust
stack allocation. -/
def scanBuffer : Nat→Term→List Term→Term×List Term
  | 0,t,buf => (t,buf)
  | n+1,.app f a,buf => scanBuffer n f (buf++[a])
  | _+1,t,buf => (t,buf)

def collectOuter : Term→List Term→Term×List Term
  | .app f a,buf => collectOuter f (buf++[a])
  | t,buf => (t,buf)

theorem scan_buffer_refines (n : Nat) (t : Term) (buf rest : List Term) :
    spineAux (scanBuffer n t buf).1 ((scanBuffer n t buf).2.reverse++rest) =
    spineAux t (buf.reverse++rest) := by
  induction n generalizing t buf rest with
  | zero => rfl
  | succ n ih =>
    cases t <;> simp only [scanBuffer,spineAux]
    case app f a =>
      rw [ih]
      simp

theorem collect_outer_refines (t : Term) (buf rest : List Term) :
    ((collectOuter t buf).1,(collectOuter t buf).2.reverse++rest) =
    spineAux t (buf.reverse++rest) := by
  induction t generalizing buf rest <;> simp only [collectOuter,spineAux]
  case app f a hf ha =>
    rw [hf]
    simp

def sourceSpine (t : Term) : Term×List Term :=
  let (head,buf) := scanBuffer 16 t []
  let (h,wide) := collectOuter head []
  (h,wide.reverse++buf.reverse)

theorem source_spine_exact (t : Term) : sourceSpine t = spine t := by
  unfold sourceSpine spine
  generalize h : scanBuffer 16 t []=s
  rcases s with ⟨hd,buf⟩
  simp only
  have hw := collect_outer_refines hd [] buf.reverse
  simp only [List.reverse_nil,List.nil_append] at hw
  rw [hw]
  have hs := scan_buffer_refines 16 t [] []
  rw [h] at hs
  simpa using hs

/-- Replace the abstract spine in the application guard by the real fixed
16-entry plus wide path. The accepted recursive-app result is unchanged. -/
def sourceAppGuard (names : List Nat) (params : List Term) (target : Target) (t : Term) : Bool :=
  let (f,args) := sourceSpine t
  (f==target.head) && decide (args.length=params.length+target.indices) &&
  (args.take params.length==params) &&
  (args.drop params.length).all (fun a => !namesOneOf names a)

theorem source_app_guard_exact (names : List Nat) (params : List Term) (target : Target) (t : Term) :
    sourceAppGuard names params target t=true ↔ ValidIndApp names params target t := by
  unfold sourceAppGuard
  rw [source_spine_exact]
  change validAppGuard names params target t=true ↔ _
  exact ⟨valid_app_sound _ _ _ _, valid_app_complete _ _ _ _⟩

#print axioms scan_buffer_refines
#print axioms collect_outer_refines
#print axioms source_spine_exact
#print axioms source_app_guard_exact


def duplicateGuard : List Nat→Bool
  | [] => true
  | p::ps => !ps.contains p && duplicateGuard ps

theorem duplicate_universe_exact (ls : List Nat) : duplicateGuard ls=true ↔ ls.Nodup := by
  induction ls <;> simp [duplicateGuard, *]

def paramOrder (offset i : Nat) : List Term→Bool
  | [] => true
  | a::tail => (a==.bvar (offset-1-i)) && paramOrder offset (i+1) tail

theorem param_order_exact (offset i : Nat) (args : List Term) :
    paramOrder offset i args=true ↔ ∀ (j : Nat) (a : Term), args[j]?=some a → a=Term.bvar (offset-1-(i+j)) := by
  induction args generalizing i with
  | nil => simp [paramOrder]
  | cons a tail ih =>
    simp only [paramOrder,Bool.and_eq_true,beq_iff_eq,ih]
    constructor
    · rintro ⟨ha,hr⟩ j t ht
      cases j with
      | zero => simp at ht; subst t; simpa using ha
      | succ j =>
        have h := hr j t ht
        have he : i+1+j=i+(j+1) := by omega
        rw [he] at h
        exact h
    · intro h
      refine ⟨?_,?_⟩
      · simpa using h 0 a rfl
      · intro j a ha
        have hh := h (j+1) a ha
        have he : i+(j+1)=i+1+j := by omega
        rw [he] at hh
        exact hh

/-- Source uniform-ind-occ prefix check (the branch already determined that
the head is a mutual datatype and its supplied prefix has ≤ nparams args).
The full walk.past traversal/prefix-selection algorithm remains separate. -/
def uniformPrefixGuard (offset nparams : Nat) (declLevels actualLevels : List Nat) (args : List Term) : Bool :=
  decide (args.length=nparams) && decide (offset≥nparams) &&
    (actualLevels==declLevels) && paramOrder offset 0 args

def UniformPrefix (offset nparams : Nat) (declLevels actualLevels : List Nat) (args : List Term) : Prop :=
  args.length=nparams ∧ offset≥nparams ∧ actualLevels=declLevels ∧
    ∀ (i : Nat) (a : Term), args[i]?=some a → a=Term.bvar (offset-1-i)

theorem uniform_prefix_exact (offset nparams : Nat) (declLevels actualLevels : List Nat) (args : List Term) :
    uniformPrefixGuard offset nparams declLevels actualLevels args=true ↔ UniformPrefix offset nparams declLevels actualLevels args := by
  simp [uniformPrefixGuard,UniformPrefix,param_order_exact,and_assoc]

theorem uniform_prefix_no_underflow {offset nparams : Nat} {declLevels actualLevels : List Nat} {args : List Term}
    (h : uniformPrefixGuard offset nparams declLevels actualLevels args=true) (i : Nat) (hi : i<args.length) :
    0<offset ∧ i≤offset-1 := by
  rcases (uniform_prefix_exact _ _ _ _ _).mp h with ⟨hlen,hoff,_,_⟩
  omega

#print axioms duplicate_universe_exact
#print axioms uniform_prefix_exact
#print axioms uniform_prefix_no_underflow


-- Small adversarial checks are regression fixtures, not the universal proofs.
def witnessTarget : Target := ⟨10,[4],1⟩
def goodApp := mkApps witnessTarget.head [.fvar 7,.natLit 0]
def badLevels := mkApps (.const 10 [5]) [.fvar 7,.natLit 0]
def badParam := mkApps witnessTarget.head [.fvar 8,.natLit 0]
def badIndex := mkApps witnessTarget.head [.fvar 7,.const 10 [4]]
example : sourceAppGuard [10] [.fvar 7] witnessTarget goodApp=true := by decide
example : sourceAppGuard [10] [.fvar 7] witnessTarget badLevels=false := by decide
example : sourceAppGuard [10] [.fvar 7] witnessTarget badParam=false := by decide
example : sourceAppGuard [10] [.fvar 7] witnessTarget badIndex=false := by decide
example : sourceAppGuard [10] [.fvar 7] witnessTarget witnessTarget.head=false := by decide
example : checkPos [10] [.fvar 7] [witnessTarget] identityOracle 10 100 (.pi goodApp (.sort 0))=false := by decide
example : checkPos [10] [.fvar 7] [witnessTarget] identityOracle 10 100 (.pi (.sort 0) goodApp)=true := by decide
example : walk [10] 100 [badIndex] []=some true := by decide
example : walk [10] 100 [.app (.const 7 []) (.const 7 [])] []=some false := by decide
example : sourceSpine (mkApps (.const 5 []) (List.range 25 |>.map Term.natLit)) =
    (.const 5 [],List.range 25 |>.map Term.natLit) := by decide
example : duplicateGuard [7,3,7]=false := by decide
example : uniformPrefixGuard 4 2 [3,7] [3,7] [.bvar 3,.bvar 2]=true := by decide
example : uniformPrefixGuard 4 2 [3,7] [3,7] [.bvar 3,.bvar 1]=false := by decide
end SleanInd
