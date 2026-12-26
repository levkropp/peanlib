-- Self-contained RatCFPriorPeanis certificate. Use Lean 4.33.1. See exported at the end.
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace RatCFPriorPeanis
-- The default constructor .injEq helpers use propositional extensionality.
set_option genInjectivity false

inductive Term where
  | var (i : Nat)
  | zero
  | succ (a : Term)
  | add (a b : Term)
  | mul (a b : Term)
  deriving DecidableEq, Repr

inductive Form where
  | bot
  | eq (a b : Term)
  | mem (a : Term) (i : Nat)
  | imp (a b : Form)
  | allN (body : Form)
  | allS (body : Form)
  deriving DecidableEq, Repr

def push {α : Type} (x : α) (xs : Nat → α) : Nat → α
  | 0 => x
  | n+1 => xs n

def Term.sub (σ : Nat → Term) : Term → Term
  | .var i => σ i
  | .zero => .zero
  | .succ t => .succ (t.sub σ)
  | .add t u => .add (t.sub σ) (u.sub σ)
  | .mul t u => .mul (t.sub σ) (u.sub σ)

def Term.up (t : Term) := t.sub (fun i => .var (i+1))

structure Sub where
  num : Nat → Term := Term.var
  set : Nat → Nat := id

def Sub.liftN (σ : Sub) : Sub :=
  { σ with num := push (.var 0) (fun i => (σ.num i).up) }

def Sub.liftS (σ : Sub) : Sub :=
  { σ with set := push 0 (fun i => σ.set i + 1) }

def Form.sub (σ : Sub) : Form → Form
  | .bot => .bot
  | .eq a b => .eq (a.sub σ.num) (b.sub σ.num)
  | .mem a i => .mem (a.sub σ.num) (σ.set i)
  | .imp a b => .imp (a.sub σ) (b.sub σ)
  | .allN p => .allN (p.sub σ.liftN)
  | .allS p => .allS (p.sub σ.liftS)

namespace Form
def upN (p : Form) := p.sub { num := fun i => .var (i+1) }
def upS (p : Form) := p.sub { set := Nat.succ }
def atN (p : Form) (t : Term) := p.sub { num := push t Term.var }
def atS (p : Form) (i : Nat) := p.sub { set := push i id }
def step (p : Form) := p.sub { num := push (.succ (.var 0)) (fun i => .var (i+1)) }

def neg (a : Form) := imp a bot
def conj (a b : Form) := (imp a b.neg).neg
def iff (a b : Form) := conj (imp a b) (imp b a)
def exN (p : Form) := (allN p.neg).neg
def exS (p : Form) := (allS p.neg).neg

/-- Set parameters are legal. Bound set variables are not. -/
def arith : Form → Bool
  | .imp a b => a.arith && b.arith
  | .allN p => p.arith
  | .allS _ => false
  | .eq .. | .bot | .mem .. => true

/-- The smaller signature of first-order PA also excludes membership. -/
def firstOrder : Form → Bool
  | .imp a b => a.firstOrder && b.firstOrder
  | .allN p => p.firstOrder
  | .allS _ | .mem .. => false
  | .eq .. | .bot => true

def inductionAx (p : Form) :=
  imp (p.atN .zero) (imp (allN (imp p p.step)) (allN p))

/-- The new set cannot occur in its defining formula. -/
def comprehension (p : Form) :=
  exS (allN (iff (mem (.var 0) 0) p.upS))
end Form

def Term.scoped (n : Nat) : Term → Bool
  | .var i => decide (i < n)
  | .zero => true
  | .succ a => a.scoped n
  | .add a b | .mul a b => a.scoped n && b.scoped n

def Form.scoped (n s : Nat) : Form → Bool
  | .bot => true
  | .eq a b => a.scoped n && b.scoped n
  | .mem a i => a.scoped n && decide (i < s)
  | .imp a b => a.scoped n s && b.scoped n s
  | .allN p => p.scoped (n+1) s
  | .allS p => p.scoped n (s+1)

end RatCFPriorPeanis



namespace RatCFPriorPeanis
set_option genInjectivity false

inductive Theory where
  | pa
  | aca0
  deriving DecidableEq, Repr

def Theory.permits (m : Theory) (p : Form) : Bool :=
  match m with
  | .pa => p.firstOrder
  | .aca0 => true

inductive Law where
  | refl (t : Term)
  | injective (a b : Term)
  | nonzero (a : Term)
  | addZero (a : Term)
  | addSucc (a b : Term)
  | mulZero (a : Term)
  | mulSucc (a b : Term)
  deriving Repr

def Law.claim : Law → Form
  | .refl a => .eq a a
  | .injective a b => .imp (.eq a.succ b.succ) (.eq a b)
  | .nonzero a => .neg (.eq a.succ .zero)
  | .addZero a => .eq (.add a .zero) a
  | .addSucc a b => .eq (.add a b.succ) (.succ (.add a b))
  | .mulZero a => .eq (.mul a .zero) .zero
  | .mulSucc a b => .eq (.mul a b.succ) (.add (.mul a b) a)

/-- Declarative calculus. A fresh variable is introduced by shifting all
    hypotheses. The extra slot in a rewrite motive is a number variable. -/
inductive Derives (m : Theory) : List Form → Form → Prop where
  | hyp : p ∈ Γ → Derives m Γ p
  | law (l : Law) : Derives m Γ l.claim
  | intro : m.permits a → Derives m (a :: Γ) b → Derives m Γ (.imp a b)
  | app : m.permits a → Derives m Γ (.imp a b) → Derives m Γ a → Derives m Γ b
  | dne : Derives m Γ p.neg.neg → Derives m Γ p
  | genN : Derives m (Γ.map Form.upN) p → Derives m Γ (.allN p)
  | genS : m = .aca0 → Derives m (Γ.map Form.upS) p → Derives m Γ (.allS p)
  | specN (t : Term) : m.permits p → Derives m Γ (.allN p) → Derives m Γ (p.atN t)
  | specS (i : Nat) : m = .aca0 → Derives m Γ (.allS p) → Derives m Γ (p.atS i)
  | subst (p : Form) : m.permits p → Derives m Γ (.eq a b) →
      Derives m Γ (p.atN a) → Derives m Γ (p.atN b)
  | ind (p : Form) : m.permits p → p.arith → Derives m Γ p.inductionAx
  | comp (p : Form) : m = .aca0 → p.arith → Derives m Γ p.comprehension

/-- Finite certificates with no embedded Lean proofs, functions or oracles. -/
inductive Proof where
  | hole
  | hyp
  | law (l : Law)
  | intro (body : Proof)
  | app (a : Form) (f x : Proof)
  | dne (d : Proof)
  | genN (d : Proof)
  | genS (d : Proof)
  | specN (p : Form) (t : Term) (d : Proof)
  | specS (p : Form) (i : Nat) (d : Proof)
  | subst (p : Form) (a b : Term) (e d : Proof)
  | ind (p : Form)
  | comp (p : Form)
  deriving Repr

/-- Keep membership computational without the axioms of the generic instance. -/
def decHyp (p : Form) : (l : List Form) → Decidable (p ∈ l)
  | [] => isFalse (fun h => nomatch h)
  | q :: qs =>
    if e : p = q then isTrue (e.symm ▸ List.Mem.head _)
    else match decHyp p qs with
      | isTrue h => isTrue (.tail _ h)
      | isFalse h => isFalse (fun mem => by
          cases mem with
          | head => exact e rfl
          | tail _ ht => exact h ht)

def check (m : Theory) (Γ : List Form) (goal : Form) : Proof → Bool
  | .hole => false
  | .hyp => @decide _ (decHyp goal Γ)
  | .law l => decide (goal = l.claim)
  | .intro d => match goal with
    | .imp a b => m.permits a && check m (a :: Γ) b d
    | .bot | .eq .. | .mem .. | .allN .. | .allS .. => false
  | .app a f x => m.permits a && check m Γ (.imp a goal) f && check m Γ a x
  | .dne d => check m Γ goal.neg.neg d
  | .genN d => match goal with
    | .allN p => check m (Γ.map Form.upN) p d
    | .bot | .eq .. | .mem .. | .imp .. | .allS .. => false
  | .genS d => match goal with
    | .allS p => decide (m = .aca0) && check m (Γ.map Form.upS) p d
    | .bot | .eq .. | .mem .. | .imp .. | .allN .. => false
  | .specN p t d => m.permits p && decide (goal = p.atN t) && check m Γ (.allN p) d
  | .specS p i d => decide (m = .aca0) && decide (goal = p.atS i) && check m Γ (.allS p) d
  | .subst p a b e d => m.permits p && decide (goal = p.atN b) &&
      check m Γ (.eq a b) e && check m Γ (p.atN a) d
  | .ind p => m.permits p && p.arith && decide (goal = p.inductionAx)
  | .comp p => decide (m = .aca0) && p.arith && decide (goal = p.comprehension)

/-- Only closed sentences with no outstanding hypotheses are theorems. -/
def accept (m : Theory) (goal : Form) (d : Proof) : Bool :=
  goal.scoped 0 0 && m.permits goal && check m [] goal d

end RatCFPriorPeanis



namespace RatCFPriorPeanis
set_option genInjectivity false

structure Env where
  num : Nat → Nat
  set : Nat → Nat → Prop

def Env.withN (ρ : Env) (n : Nat) : Env := { ρ with num := push n ρ.num }
def Env.withS (ρ : Env) (X : Nat → Prop) : Env := { ρ with set := push X ρ.set }

def Term.eval (ρ : Env) : Term → Nat
  | .var i => ρ.num i
  | .zero => 0
  | .succ a => (a.eval ρ).succ
  | .add a b => a.eval ρ + b.eval ρ
  | .mul a b => a.eval ρ * b.eval ρ

/-- Negative interpretation of classical logic. Equality on naturals is
    decidable. Membership in an arbitrary Lean predicate need not be. -/
def Holds (ρ : Env) : Form → Prop
  | .bot => False
  | .eq a b => a.eval ρ = b.eval ρ
  | .mem a i => ¬¬ρ.set i (a.eval ρ)
  | .imp a b => Holds ρ a → Holds ρ b
  | .allN p => ∀ n, Holds (ρ.withN n) p
  | .allS p => ∀ X, Holds (ρ.withS X) p

theorem stable (ρ : Env) (p : Form) : (¬¬Holds ρ p) → Holds ρ p := by
  induction p generalizing ρ with
  | bot => exact fun h => h id
  | eq a b => unfold Holds; exact fun h => Decidable.byContradiction h
  | mem a i => exact fun h k => h (fun m => m k)
  | imp a b _ ih => exact fun h x => ih ρ (fun k => h (fun f => k (f x)))
  | allN a ih => exact fun h n => ih _ (fun k => h (fun f => k (f n)))
  | allS a ih => exact fun h X => ih _ (fun k => h (fun f => k (f X)))

theorem Term.eval_sub (t : Term) (σ : Nat → Term) (ρ δ : Env)
    (h : ∀ i, (σ i).eval ρ = δ.num i) : (t.sub σ).eval ρ = t.eval δ := by
  induction t with
  | var i => exact h i
  | zero => rfl
  | succ a ih => exact congrArg Nat.succ ih
  | add a b ih ik => exact (congr (congrArg Nat.add ih) ik : Nat.add _ _ = Nat.add _ _)
  | mul a b ih ik => exact (congr (congrArg Nat.mul ih) ik : Nat.mul _ _ = Nat.mul _ _)

theorem Term.eval_withS (t : Term) (ρ : Env) (X : Nat → Prop) :
    t.eval (ρ.withS X) = t.eval ρ := by
  induction t with
  | var | zero => rfl
  | succ a ih => exact congrArg Nat.succ ih
  | add a b ih ik => exact (congr (congrArg Nat.add ih) ik : Nat.add _ _ = Nat.add _ _)
  | mul a b ih ik => exact (congr (congrArg Nat.mul ih) ik : Nat.mul _ _ = Nat.mul _ _)

/-- Pointwise agreement avoids any need to identify environments as functions. -/
theorem holds_sub (p : Form) (σ : Sub) (ρ δ : Env)
    (hn : ∀ i, (σ.num i).eval ρ = δ.num i)
    (hs : ∀ i, ρ.set (σ.set i) = δ.set i) :
    Holds ρ (p.sub σ) ↔ Holds δ p := by
  induction p generalizing σ ρ δ with
  | bot => exact Iff.rfl
  | eq a b =>
    change ((a.sub _).eval _ = (b.sub _).eval _) ↔ (a.eval _ = b.eval _)
    rw [a.eval_sub σ.num ρ δ hn, b.eval_sub σ.num ρ δ hn]
  | mem a i =>
    change (¬¬ρ.set _ ((a.sub _).eval _)) ↔ (¬¬δ.set _ (a.eval _))
    rw [a.eval_sub σ.num ρ δ hn, hs i]
  | imp a b ia ib =>
    exact imp_congr (ia σ ρ δ hn hs) (ib σ ρ δ hn hs)
  | allN p ih =>
    apply forall_congr'
    intro n
    apply ih σ.liftN (ρ.withN n) (δ.withN n) _ hs
    intro i
    cases i with
    | zero => rfl
    | succ j =>
      exact ((σ.num j).eval_sub (fun k => .var (k+1)) (ρ.withN n) ρ
        (fun _ => rfl)).trans (hn j)
  | allS p ih =>
    apply forall_congr'
    intro X
    apply ih σ.liftS (ρ.withS X) (δ.withS X)
    · exact fun i => ((σ.num i).eval_withS ρ X).trans (hn i)
    · intro i
      cases i with
      | zero => rfl
      | succ j => exact hs j

theorem holds_upN (ρ : Env) (n : Nat) (p : Form) :
    Holds (ρ.withN n) p.upN ↔ Holds ρ p :=
  holds_sub p { num := fun i => .var (i+1) } _ _ (fun _ => rfl) (fun _ => rfl)

theorem holds_upS (ρ : Env) (X : Nat → Prop) (p : Form) :
    Holds (ρ.withS X) p.upS ↔ Holds ρ p :=
  holds_sub p { set := Nat.succ } _ _ (fun _ => rfl) (fun _ => rfl)

theorem holds_atN (ρ : Env) (t : Term) (p : Form) :
    Holds ρ (p.atN t) ↔ Holds (ρ.withN (t.eval ρ)) p := by
  apply holds_sub p { num := push t Term.var } ρ (ρ.withN (t.eval ρ)) _ (fun _ => rfl)
  intro i
  cases i <;> rfl

theorem holds_atS (ρ : Env) (j : Nat) (p : Form) :
    Holds ρ (p.atS j) ↔ Holds (ρ.withS (ρ.set j)) p := by
  apply holds_sub p { set := push j id } ρ (ρ.withS (ρ.set j)) (fun _ => rfl)
  intro i
  cases i <;> rfl

theorem holds_step (ρ : Env) (n : Nat) (p : Form) :
    Holds (ρ.withN n) p.step ↔ Holds (ρ.withN (n+1)) p := by
  apply holds_sub p { num := push (.succ (.var 0)) (fun i => .var (i+1)) }
    (ρ.withN n) (ρ.withN (n+1)) _ (fun _ => rfl)
  intro i
  cases i <;> rfl

theorem induction_valid (ρ : Env) (p : Form) : Holds ρ p.inductionAx := by
  intro base step n
  induction n with
  | zero => exact (holds_atN ρ .zero p).mp base
  | succ n ih => exact (holds_step ρ n p).mp (step n ih)

theorem comprehension_valid (ρ : Env) (p : Form) : Holds ρ p.comprehension := by
  let X := fun n => Holds (ρ.withN n) p
  intro reject
  apply reject X
  intro n k
  have h := holds_upS (ρ.withN n) X p
  exact k (fun m => h.mpr (stable _ _ m)) (fun b c => c (h.mp b))

end RatCFPriorPeanis



namespace RatCFPriorPeanis

variable {m : Theory} {Γ : List Form} {p : Form} {d : Proof}

private theorem splitAnd {a b : Bool} (h : (a && b) = true) : a ∧ b := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | contradiction

private theorem joinAnd {a b : Bool} (ha : a) (hb : b) : (a && b) = true :=
  ha.symm ▸ hb.symm ▸ (show (true && true) = true from rfl)

theorem check_correct (h : check m Γ p d) : Derives m Γ p := by
  induction d generalizing Γ p with
  | hole => exact nomatch h
  | hyp => exact .hyp (@of_decide_eq_true _ (decHyp p Γ) h)
  | law l =>
    have e : p = l.claim := of_decide_eq_true h
    exact e.symm ▸ Derives.law l
  | intro d ih =>
    cases p <;> try (change false = true at h; contradiction)
    obtain ⟨ha, hb⟩ := splitAnd h
    exact .intro ha (ih hb)
  | app a f x ih ik =>
    obtain ⟨hfx, hx⟩ := splitAnd h
    obtain ⟨ha, hf⟩ := splitAnd hfx
    exact .app ha (ih hf) (ik hx)
  | dne d ih => exact .dne (ih h)
  | genN d ih =>
    cases p <;> try (change false = true at h; contradiction)
    exact .genN (ih h)
  | genS d ih =>
    cases p <;> try (change false = true at h; contradiction)
    obtain ⟨ok, hd⟩ := splitAnd h
    exact .genS (of_decide_eq_true ok) (ih hd)
  | specN a t d ih =>
    obtain ⟨guard, hd⟩ := splitAnd h
    obtain ⟨ok, eq⟩ := splitAnd guard
    rw [of_decide_eq_true eq]
    exact .specN t ok (ih hd)
  | specS a i d ih =>
    obtain ⟨guard, hd⟩ := splitAnd h
    obtain ⟨ok, eq⟩ := splitAnd guard
    rw [of_decide_eq_true eq]
    exact .specS i (of_decide_eq_true ok) (ih hd)
  | subst a t u e d ih ik =>
    obtain ⟨guard, hd⟩ := splitAnd h
    obtain ⟨okEq, he⟩ := splitAnd guard
    obtain ⟨ok, eq⟩ := splitAnd okEq
    rw [of_decide_eq_true eq]
    exact .subst a ok (ih he) (ik hd)
  | ind a =>
    obtain ⟨guard, eq⟩ := splitAnd h
    obtain ⟨ok, ar⟩ := splitAnd guard
    rw [of_decide_eq_true eq]
    exact .ind a ok ar
  | comp a =>
    obtain ⟨guard, eq⟩ := splitAnd h
    obtain ⟨ok, ar⟩ := splitAnd guard
    rw [of_decide_eq_true eq]
    exact .comp a (of_decide_eq_true ok) ar

theorem check_complete (h : Derives m Γ p) : ∃ d, check m Γ p d := by
  induction h with
  | hyp h => exact ⟨.hyp, @decide_eq_true _ (decHyp _ _) h⟩
  | law l => exact ⟨.law l, decide_eq_true rfl⟩
  | intro ok _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.intro d, joinAnd ok h⟩
  | @app a b Γ ok _ _ ih ik =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨x, hx⟩ := ik
    exact ⟨.app a f x, joinAnd (joinAnd ok hf) hx⟩
  | dne _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.dne d, h⟩
  | genN _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.genN d, h⟩
  | genS ok _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.genS d, joinAnd (decide_eq_true ok) h⟩
  | @specN a Γ t ok _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.specN a t d, joinAnd (joinAnd ok (decide_eq_true rfl)) h⟩
  | @specS Γ a i ok _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.specS a i d, joinAnd (joinAnd (decide_eq_true ok) (decide_eq_true rfl)) h⟩
  | @subst Γ t u a ok _ _ ih ik =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨d, hd⟩ := ik
    exact ⟨.subst a t u e d, joinAnd (joinAnd (joinAnd ok (decide_eq_true rfl)) he) hd⟩
  | ind a ok ar => exact ⟨.ind a, joinAnd (joinAnd ok ar) (decide_eq_true rfl)⟩
  | comp a ok ar => exact ⟨.comp a, joinAnd (joinAnd (decide_eq_true ok) ar) (decide_eq_true rfl)⟩

theorem accept_iff :
    (∃ d, accept m p d) ↔ p.scoped 0 0 ∧ m.permits p ∧ Derives m [] p := by
  constructor
  · rintro ⟨d, h⟩
    obtain ⟨guard, hd⟩ := splitAnd h
    obtain ⟨sc, ok⟩ := splitAnd guard
    exact ⟨sc, ok, check_correct hd⟩
  · rintro ⟨sc, ok, der⟩
    obtain ⟨d, h⟩ := check_complete der
    exact ⟨d, joinAnd (joinAnd sc ok) h⟩

theorem Law.valid (ρ : Env) (l : Law) : Holds ρ l.claim := by
  cases l with
  | injective a b => exact fun e => Nat.succ.inj e
  | nonzero a => exact fun e => nomatch e
  | _ => rfl

private theorem mapOrigin {a : Form} {f : Form → Form} (h : a ∈ Γ.map f) :
    ∃ b ∈ Γ, f b = a := by
  induction Γ with
  | nil => exact nomatch h
  | cons x xs ih =>
    change a ∈ f x :: xs.map f at h
    cases h with
    | head => exact ⟨x, .head _, rfl⟩
    | tail _ ht =>
      obtain ⟨b, hb, eq⟩ := ih ht
      exact ⟨b, .tail _ hb, eq⟩

theorem sound (h : Derives m Γ p) (ρ : Env)
    (ctx : ∀ a ∈ Γ, Holds ρ a) : Holds ρ p := by
  induction h generalizing ρ with
  | hyp h => exact ctx _ h
  | law l => exact l.valid ρ
  | intro _ _ ih =>
    intro ha
    apply ih
    intro c hc
    cases hc with
    | head => exact ha
    | tail _ mem => exact ctx _ mem
  | app _ _ _ ih ik => exact ih ρ ctx (ik ρ ctx)
  | dne _ ih => exact stable _ _ (ih ρ ctx)
  | genN _ ih =>
    intro n
    apply ih
    intro c hc
    obtain ⟨a, ha, rfl⟩ := mapOrigin hc
    exact (holds_upN ρ n a).mpr (ctx _ ha)
  | genS _ _ ih =>
    intro X
    apply ih
    intro c hc
    obtain ⟨a, ha, rfl⟩ := mapOrigin hc
    exact (holds_upS ρ X a).mpr (ctx _ ha)
  | specN t _ _ ih => exact (holds_atN ρ t _).mpr (ih ρ ctx (t.eval ρ))
  | specS i _ _ ih => exact (holds_atS ρ i _).mpr (ih ρ ctx (ρ.set i))
  | @subst Γ a b q _ _ _ ih ik =>
    have eq : a.eval ρ = b.eval ρ := ih ρ ctx
    apply (holds_atN ρ b q).mpr
    rw [← eq]
    exact (holds_atN ρ a q).mp (ik ρ ctx)
  | ind a _ _ => exact induction_valid ρ a
  | comp a _ _ => exact comprehension_valid ρ a

theorem accept_sound (h : accept m p d) (ρ : Env) : Holds ρ p :=
  sound (accept_iff.mp ⟨d, h⟩).2.2 ρ (fun _ mem => nomatch mem)

def emptyEnv : Env := ⟨fun _ => 0, fun _ _ => False⟩

theorem consistent (m : Theory) : ¬ Derives m [] .bot :=
  fun h => sound h emptyEnv (fun _ mem => nomatch mem)

theorem rejectsFalse (m : Theory) (d : Proof) : ¬ accept m .bot d :=
  fun h => accept_sound h emptyEnv

end RatCFPriorPeanis



namespace RatCFPriorPeanis
set_option genInjectivity false

-- Avoid axiom dependencies introduced by optimized sparse matchers.
set_option backward.match.sparseCases false

/-- Readable connectives for Lean. The core stores conjunction and existence
    via negation, so a proof of the recovered statement uses classical logic. -/
inductive Surface where
  | bot
  | eq (a b : Term)
  | mem (a : Term) (i : Nat)
  | imp (a b : Surface)
  | allN (p : Surface)
  | allS (p : Surface)
  | conj (a b : Surface)
  | exN (p : Surface)
  | exS (p : Surface)

def Surface.lower : Surface → Form
  | .bot => .bot
  | .eq a b => .eq a b
  | .mem t i => .mem t i
  | .imp a b => .imp a.lower b.lower
  | .allN p => .allN p.lower
  | .allS p => .allS p.lower
  | .conj a b => .conj a.lower b.lower
  | .exN p => .exN p.lower
  | .exS p => .exS p.lower

/-- Recover connectives only when they encode exactly the same core syntax. -/
def Surface.arrow : Surface → Surface → Surface
  | .allN (.imp a .bot), .bot => .exN a
  | .allS (.imp a .bot), .bot => .exS a
  | .imp a (.imp b .bot), .bot => .conj a b
  | a, b => .imp a b

def translate : Form → Surface
  | .bot => .bot
  | .eq a b => .eq a b
  | .mem t i => .mem t i
  | .imp a b => .arrow (translate a) (translate b)
  | .allN p => .allN (translate p)
  | .allS p => .allS (translate p)

theorem roundtrip (p : Form) : (translate p).lower = p := by
  induction p with
  | bot | eq | mem => rfl
  | imp a b ha hb =>
    have arrow (x y : Surface) : (x.arrow y).lower = .imp x.lower y.lower := by
      unfold Surface.arrow
      split <;> rfl
    exact (arrow (translate a) (translate b)).trans
      (congr (congrArg Form.imp ha) hb)
  | allN p h => exact congrArg Form.allN h
  | allS p h => exact congrArg Form.allS h

def Surface.denote (ρ : Env) : Surface → Prop
  | .bot => False
  | .eq a b => a.eval ρ = b.eval ρ
  | .mem t i => ρ.set i (t.eval ρ)
  | .imp a b => a.denote ρ → b.denote ρ
  | .allN p => ∀ n, p.denote (ρ.withN n)
  | .allS p => ∀ X, p.denote (ρ.withS X)
  | .conj a b => a.denote ρ ∧ b.denote ρ
  | .exN p => ∃ n, p.denote (ρ.withN n)
  | .exS p => ∃ X, p.denote (ρ.withS X)

/-- The unconditional export preserves the negative interpretation of
    membership. This translation is also used by the standalone printer. -/
def negative : Form → Surface
  | .bot => .bot
  | .eq a b => .eq a b
  | .mem t i => .imp (.imp (.mem t i) .bot) .bot
  | .imp a b => .imp (negative a) (negative b)
  | .allN p => .allN (negative p)
  | .allS p => .allS (negative p)

theorem negative_iff (p : Form) (ρ : Env) :
    Holds ρ p ↔ (negative p).denote ρ := by
  induction p generalizing ρ with
  | bot | eq | mem => exact Iff.rfl
  | imp a b ha hb => exact imp_congr (ha ρ) (hb ρ)
  | allN p h => exact forall_congr' (fun n => h (ρ.withN n))
  | allS p h => exact forall_congr' (fun X => h (ρ.withS X))

theorem export_negative {m : Theory} {p : Form} {d : Proof}
    (accepted : accept m p d) (ρ : Env) : (negative p).denote ρ :=
  (negative_iff p ρ).mp (accept_sound accepted ρ)

private theorem recover {P : Prop} (em : ∀ Q : Prop, Q ∨ ¬Q) (h : ¬¬P) : P :=
  (em P).elim id (fun no => False.elim (h no))

theorem Surface.equivalent (em : ∀ Q : Prop, Q ∨ ¬Q) (p : Surface) (ρ : Env) :
    Holds ρ p.lower ↔ p.denote ρ := by
  induction p generalizing ρ with
  | bot | eq => exact Iff.rfl
  | mem t i => exact ⟨recover em, fun h k => k h⟩
  | imp a b ha hb => exact imp_congr (ha ρ) (hb ρ)
  | allN p h => exact forall_congr' (fun n => h (ρ.withN n))
  | allS p h => exact forall_congr' (fun X => h (ρ.withS X))
  | conj a b ha hb =>
    constructor
    · intro hyp
      exact recover em (fun k => hyp (fun x y => k ⟨(ha ρ).mp x, (hb ρ).mp y⟩))
    · intro h k
      exact k ((ha ρ).mpr h.1) ((hb ρ).mpr h.2)
  | exN p h =>
    constructor
    · intro hyp
      exact recover em (fun k => hyp (fun n hn => k ⟨n, (h _).mp hn⟩))
    · rintro ⟨n, hn⟩ k
      exact k n ((h _).mpr hn)
  | exS p h =>
    constructor
    · intro hyp
      exact recover em (fun k => hyp (fun X hx => k ⟨X, (h _).mp hx⟩))
    · rintro ⟨X, hx⟩ k
      exact k X ((h _).mpr hx)

theorem translation_iff (em : ∀ Q : Prop, Q ∨ ¬Q) (p : Form) (ρ : Env) :
    Holds ρ p ↔ (translate p).denote ρ := by
  have h := (translate p).equivalent em ρ
  rw [roundtrip] at h
  exact h

theorem export_correct {m : Theory} {p : Form} {d : Proof}
    (accepted : accept m p d) (ρ : Env) (em : ∀ Q : Prop, Q ∨ ¬Q) :
    (translate p).denote ρ :=
  (translation_iff em p ρ).mp (accept_sound accepted ρ)

end RatCFPriorPeanis



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace RatCFPriorPeanis.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``RatCFPriorPeanis.Term.var
  | "z" => some ``RatCFPriorPeanis.Term.zero
  | "s" => some ``RatCFPriorPeanis.Term.succ
  | "+" => some ``RatCFPriorPeanis.Term.add
  | "*" => some ``RatCFPriorPeanis.Term.mul
  | "bot" => some ``RatCFPriorPeanis.Form.bot
  | "=" => some ``RatCFPriorPeanis.Form.eq
  | "in" => some ``RatCFPriorPeanis.Form.mem
  | "imp" => some ``RatCFPriorPeanis.Form.imp
  | "all" => some ``RatCFPriorPeanis.Form.allN
  | "allS" => some ``RatCFPriorPeanis.Form.allS
  | "refl" => some ``RatCFPriorPeanis.Law.refl
  | "inj" => some ``RatCFPriorPeanis.Law.injective
  | "nz" => some ``RatCFPriorPeanis.Law.nonzero
  | "add0" => some ``RatCFPriorPeanis.Law.addZero
  | "addS" => some ``RatCFPriorPeanis.Law.addSucc
  | "mul0" => some ``RatCFPriorPeanis.Law.mulZero
  | "mulS" => some ``RatCFPriorPeanis.Law.mulSucc
  | "?" => some ``RatCFPriorPeanis.Proof.hole
  | "hyp" => some ``RatCFPriorPeanis.Proof.hyp
  | "law" => some ``RatCFPriorPeanis.Proof.law
  | "intro" => some ``RatCFPriorPeanis.Proof.intro
  | "mp" => some ``RatCFPriorPeanis.Proof.app
  | "dne" => some ``RatCFPriorPeanis.Proof.dne
  | "gen" => some ``RatCFPriorPeanis.Proof.genN
  | "genS" => some ``RatCFPriorPeanis.Proof.genS
  | "spec" => some ``RatCFPriorPeanis.Proof.specN
  | "specS" => some ``RatCFPriorPeanis.Proof.specS
  | "subst" => some ``RatCFPriorPeanis.Proof.subst
  | "ind" => some ``RatCFPriorPeanis.Proof.ind
  | "comp" => some ``RatCFPriorPeanis.Proof.comp
  | _ => none

def readTable (resolve : String → Option Name) (table : String) : Elab.Term.TermElabM Expr := do
  let mut nodes : Array Expr := #[]
  for line in table.splitOn "\n" do
    let op :: args := line.splitOn " " | throwError "missing constructor"
    let some name := resolve op | throwError "unknown constructor {op}"
    let mut e := mkConst name
    for arg in args do
      if arg.startsWith "n" then
        let some n := (arg.drop 1).toString.toNat? | throwError "bad index literal"
        e := mkApp e (mkRawNatLit n)
      else
        let some i := arg.toNat? | throwError "bad reference"
        let some a := nodes[i]? | throwError "forward reference"
        e := mkApp e a
    nodes := nodes.push e
  let some result := nodes.back? | throwError "empty table"
  return result

elab "peanis_table% " table:str : term => readTable constructorName table.getString

end RatCFPriorPeanis.Export



/- Reduce memory during independent replay. Each block discharges only
   ordinary cuts in the given proof, in order. A non-cut leaves the whole
   remaining proof for the original checker. -/
namespace RatCFPriorPeanis.ReplayBlock
set_option genInjectivity false
set_option backward.match.sparseCases false

structure State where
  ctx : List Form
  cert : Proof

structure Block where
  rest : State
  passed : Bool

def start (d : Proof) : State := ⟨[],d⟩
def done (m : Theory) (p : Form) (s : State) : Bool := check m s.ctx p s.cert
def allowed (m : Theory) (p : Form) : Bool := p.scoped 0 0 && m.permits p

def take (m : Theory) (s : State) : Nat → Block
  | 0 => ⟨s,true⟩
  | k+1 => match s.cert with
    | .app q (.intro body) arg =>
      let next := take m ⟨q :: s.ctx,body⟩ k
      ⟨next.rest, m.permits q && check m s.ctx q arg && next.passed⟩
    | _ => ⟨s,true⟩

private theorem both {a b : Bool} (h : a) (g : b) : (a && b) = true :=
  h.symm ▸ g.symm ▸ (show (true && true) = true from rfl)

private theorem parts {a b : Bool} (e : (a && b) = true) : a ∧ b := by
  cases a <;> cases b <;> first | exact ⟨rfl,rfl⟩ | contradiction

/-- Exact for every theory, context, proof, target and block length. -/
theorem exactness (m : Theory) (p : Form) (s : State) (k : Nat) :
    done m p s ↔ (take m s k).passed ∧ done m p (take m s k).rest := by
  induction k generalizing s with
  | zero => exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
  | succ k ih =>
    obtain ⟨Γ,d⟩ := s
    cases d <;> try exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
    case app q f arg =>
      cases f <;> try exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
      case intro body =>
        let next : State := ⟨q :: Γ,body⟩
        constructor
        · intro h
          have h₁ := parts (parts h).1
          have h₂ := (ih next).mp (parts h₁.2).2
          exact ⟨both (both h₁.1 (parts h).2) h₂.1,h₂.2⟩
        · intro h
          have hs := parts h.1
          obtain ⟨permitted,argOk⟩ := parts hs.1
          have bodyOk := (ih next).mpr ⟨hs.2,h.2⟩
          exact both (both permitted (both permitted bodyOk)) argOk

theorem link (m : Theory) (p : Form) (s : State) (k : Nat)
    (h : (take m s k).passed) (tail : done m p (take m s k).rest) : done m p s :=
  (exactness m p s k).mpr ⟨h,tail⟩

theorem finish (m : Theory) (p : Form) (d : Proof)
    (goal : allowed m p) (last : done m p (start d)) : accept m p d :=
  both goal last

end RatCFPriorPeanis.ReplayBlock


namespace RatCFPriorReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : RatCFPriorPeanis.Form :=
  peanis_table% "v n11
v n10
* 0 1
z
= 2 3
v n9
v n8
* 5 6
= 7 3
v n7
v n6
* 9 10
= 11 3
v n1
* 0 13
v n2
* 5 15
+ 14 16
+ 17 10
* 1 13
* 6 15
+ 19 20
+ 21 9
= 18 22
v n0
* 13 24
v n13
v n12
+ 26 27
= 25 28
bot
imp 29 30
all 31
imp 32 30
= 25 9
imp 34 30
all 35
imp 36 30
s 3
= 24 38
imp 37 39
imp 33 40
all 41
+ 0 1
= 25 43
imp 44 30
all 45
imp 46 30
= 25 10
imp 48 30
all 49
imp 50 30
imp 51 39
imp 47 52
all 53
v n4
* 55 24
= 56 10
imp 57 30
all 58
imp 59 30
v n5
= 56 61
imp 62 30
all 63
imp 64 30
= 25 61
imp 66 30
all 67
imp 68 30
imp 51 69
imp 37 70
all 71
imp 72 30
imp 65 73
imp 74 30
imp 75 30
imp 60 76
imp 77 30
+ 38 24
= 79 55
imp 80 30
all 81
imp 82 30
v n3
* 84 15
= 85 61
* 84 13
= 87 55
+ 6 9
= 25 89
imp 90 30
all 91
imp 92 30
= 25 55
imp 94 30
all 95
imp 96 30
+ 5 6
= 25 98
imp 99 30
all 100
imp 101 30
= 25 15
imp 103 30
all 104
imp 105 30
imp 69 106
imp 102 107
all 108
imp 109 30
imp 97 110
imp 111 30
imp 112 30
imp 93 113
imp 114 30
* 84 61
= 25 116
imp 117 30
all 118
imp 119 30
* 55 10
= 25 121
imp 122 30
all 123
imp 124 30
imp 125 106
imp 102 126
all 127
imp 128 30
imp 120 129
imp 130 30
imp 131 30
imp 93 132
imp 133 30
* 55 13
* 135 24
* 55 89
= 136 137
imp 138 30
all 139
imp 140 30
* 55 116
= 136 142
imp 143 30
all 144
imp 145 30
* 61 98
= 25 147
imp 148 30
all 149
imp 150 30
* 61 121
= 25 152
imp 153 30
all 154
imp 155 30
* 61 15
= 25 157
imp 158 30
all 159
imp 160 30
imp 156 161
imp 151 162
all 163
imp 164 30
imp 146 165
imp 166 30
imp 167 30
imp 141 168
imp 169 30
imp 170 30
imp 134 171
imp 172 30
imp 115 173
imp 88 174
imp 86 175
imp 83 176
imp 78 177
imp 54 178
imp 42 179
imp 23 180
imp 12 181
imp 8 182
imp 4 183
all 184
all 185
all 186
all 187
all 188
all 189
all 190
all 191
all 192
all 193
all 194
all 195
= 25 0
imp 197 30
all 198
imp 199 30
= 25 5
imp 201 30
all 202
imp 203 30
imp 204 39
imp 200 205
all 206
= 25 1
imp 208 30
all 209
imp 210 30
= 25 6
imp 212 30
all 213
imp 214 30
imp 215 39
imp 211 216
all 217
* 10 24
= 219 1
imp 220 30
all 221
imp 222 30
= 219 9
imp 224 30
all 225
imp 226 30
imp 215 37
imp 200 228
all 229
imp 230 30
imp 227 231
imp 232 30
imp 233 30
imp 223 234
imp 235 30
* 61 24
= 237 5
imp 238 30
all 239
imp 240 30
= 237 6
imp 242 30
all 243
imp 244 30
imp 204 51
imp 211 246
all 247
imp 248 30
imp 245 249
imp 250 30
imp 251 30
imp 241 252
imp 253 30
= 79 10
imp 255 30
all 256
imp 257 30
= 79 61
imp 259 30
all 260
imp 261 30
* 61 84
= 263 5
* 55 15
= 265 6
= 135 9
= 237 10
* 61 55
= 25 269
imp 270 30
all 271
imp 272 30
= 25 85
imp 274 30
all 275
imp 276 30
imp 277 39
imp 273 278
all 279
* 10 61
* 281 24
* 1 5
= 282 283
imp 284 30
all 285
imp 286 30
* 6 9
= 282 288
imp 289 30
all 290
imp 291 30
= 25 2
imp 293 30
all 294
imp 295 30
= 25 7
imp 297 30
all 298
imp 299 30
= 25 11
imp 301 30
all 302
imp 303 30
imp 300 304
imp 296 305
all 306
imp 307 30
imp 292 308
imp 309 30
imp 310 30
imp 287 311
imp 312 30
imp 313 30
imp 280 314
imp 315 30
imp 268 316
imp 267 317
imp 266 318
imp 264 319
imp 262 320
imp 258 321
imp 254 322
imp 236 323
imp 218 324
imp 207 325
all 326
all 327
all 328
all 329
all 330
all 331
all 332
all 333
all 334
all 335
= 13 3
= 24 3
imp 337 338
= 79 15
imp 340 30
all 341
imp 342 30
s 13
+ 344 24
= 345 84
imp 346 30
all 347
imp 348 30
* 15 13
+ 350 24
= 351 84
imp 352 30
imp 349 353
imp 354 30
imp 355 30
all 356
imp 357 30
imp 343 358
imp 359 30
imp 339 360
imp 361 30
= 13 38
= 24 15
imp 363 364
imp 362 365
all 366
all 367
all 368
s 84
+ 370 24
= 371 15
imp 372 30
all 373
imp 374 30
= 79 13
imp 376 30
all 377
imp 378 30
s 87
+ 380 24
= 381 350
imp 382 30
all 383
imp 384 30
imp 379 385
imp 375 386
all 387
all 388
all 389
s 15
+ 391 24
= 392 13
imp 393 30
all 394
imp 395 30
+ 15 55
+ 84 3
+ 397 398
s 399
+ 400 24
+ 3 84
+ 55 13
+ 402 403
= 401 404
imp 405 30
all 406
imp 407 30
imp 396 408
all 409
all 410
all 411
all 412
imp 413 30
imp 390 414
imp 415 30
imp 416 30
imp 369 417
imp 418 30
imp 419 30
imp 336 420
imp 421 30
+ 61 55
+ 15 423
+ 10 84
+ 13 425
= 424 426
+ 9 55
s 428
+ 429 24
+ 61 13
+ 10 431
= 430 432
imp 433 30
all 434
imp 435 30
s 398
+ 437 24
+ 15 13
= 438 439
imp 440 30
all 441
imp 442 30
imp 436 443
imp 427 444
all 445
all 446
all 447
all 448
all 449
all 450
all 451
imp 452 30
imp 422 453
imp 454 30
imp 455 30
imp 196 456
imp 457 30"
noncomputable def certificate : RatCFPriorPeanis.Proof :=
  peanis_table% "v n0
z
+ 0 1
= 2 0
all 3
+ 1 0
= 5 0
all 6
v n1
s 8
+ 9 0
+ 8 0
s 11
= 10 12
all 13
all 14
+ 0 8
= 11 16
all 17
all 18
v n2
+ 20 8
+ 21 0
+ 20 11
= 22 23
all 24
all 25
all 26
+ 20 0
+ 28 8
= 22 29
all 30
all 31
all 32
+ 8 28
= 23 34
all 35
all 36
all 37
= 28 11
= 20 8
imp 39 40
all 41
all 42
all 43
+ 0 20
= 45 16
imp 46 40
all 47
all 48
all 49
* 1 0
= 51 1
all 52
s 1
* 0 54
= 55 0
all 56
* 54 0
= 58 0
all 59
* 9 0
* 8 0
+ 62 0
= 61 63
all 64
all 65
* 0 8
= 62 67
all 68
all 69
* 20 11
* 20 8
* 20 0
+ 72 73
= 71 74
all 75
all 76
all 77
* 21 0
+ 73 62
= 79 80
all 81
all 82
all 83
* 72 0
* 20 62
= 85 86
all 87
all 88
all 89
= 62 8
bot
imp 91 92
all 93
imp 94 92
all 95
= 58 8
imp 97 92
all 98
imp 99 92
all 100
= 62 1
imp 102 92
all 103
imp 104 92
all 105
= 11 8
imp 107 92
all 108
imp 109 92
all 110
= 5 8
imp 112 92
all 113
imp 114 92
all 115
= 8 0
= 28 8
imp 118 92
all 119
imp 120 92
imp 117 121
all 122
all 123
v n3
+ 125 0
= 126 20
imp 127 92
all 128
imp 129 92
= 126 8
imp 131 92
all 132
imp 133 92
imp 121 134
imp 130 135
all 136
all 137
all 138
v n4
+ 140 0
= 141 125
imp 142 92
all 143
imp 144 92
+ 140 20
+ 146 0
+ 125 8
= 147 148
imp 149 92
all 150
imp 151 92
imp 121 152
imp 145 153
all 154
all 155
all 156
all 157
* 140 20
+ 159 0
* 125 8
= 160 161
imp 162 92
all 163
imp 164 92
imp 121 165
imp 145 166
all 167
all 168
all 169
all 170
+ 148 0
= 172 21
imp 173 92
all 174
imp 175 92
imp 176 130
all 177
all 178
all 179
s 20
+ 181 0
= 182 9
imp 183 92
all 184
imp 185 92
imp 121 186
all 187
all 188
= 10 8
imp 190 92
all 191
imp 192 92
imp 193 92
all 194
= 182 8
imp 196 92
all 197
imp 198 92
imp 117 92
imp 199 200
all 201
all 202
= 0 1
imp 204 92
s 0
= 8 206
imp 207 92
all 208
imp 209 92
imp 205 210
all 211
imp 121 92
= 11 20
imp 214 92
all 215
imp 216 92
imp 213 217
all 218
all 219
imp 200 199
imp 121 221
all 222
all 223
imp 217 117
imp 121 225
all 226
all 227
= 11 1
imp 229 204
all 230
all 231
* 20 206
* 8 206
= 233 234
imp 235 40
imp 130 236
all 237
all 238
all 239
all 236
all 241
all 242
imp 229 92
all 244
imp 245 92
imp 246 204
all 247
= 62 20
imp 249 92
all 250
imp 251 92
imp 252 252
imp 105 253
all 254
imp 255 92
imp 95 256
imp 257 92
imp 258 92
imp 105 259
imp 260 92
all 261
+ 54 0
= 263 8
imp 264 92
all 265
imp 266 92
imp 267 210
all 268
= 263 9
imp 270 92
all 271
imp 272 92
all 273
s 125
= 10 275
imp 276 92
all 277
imp 278 92
* 275 0
+ 280 8
= 281 20
imp 282 92
all 283
imp 284 92
imp 285 92
imp 279 286
imp 287 92
imp 288 92
all 289
imp 290 92
all 291
all 292
= 10 125
imp 294 92
all 295
imp 296 92
+ 72 0
= 298 125
imp 299 92
imp 297 300
imp 301 92
imp 302 92
all 303
imp 304 92
imp 305 92
all 306
imp 307 92
imp 267 308
all 309
all 310
= 20 1
= 0 125
imp 312 313
= 263 125
imp 315 92
all 316
imp 317 92
* 125 0
+ 319 8
= 320 140
imp 321 92
all 322
imp 323 92
imp 324 92
imp 297 325
imp 326 92
imp 318 327
imp 328 92
imp 314 329
imp 330 92
imp 302 331
all 332
all 333
all 334
all 335
= 8 1
= 0 20
imp 337 338
= 263 20
imp 340 92
all 341
imp 342 92
= 10 20
imp 344 92
all 345
imp 346 92
+ 73 8
= 348 125
imp 349 92
all 350
imp 351 92
imp 352 92
imp 347 353
imp 354 92
imp 343 355
imp 356 92
imp 339 357
imp 358 92
imp 359 92
all 360
imp 361 92
all 362
all 363
imp 186 121
all 365
all 366
= 62 125
imp 368 92
all 369
imp 370 92
= 62 140
imp 372 92
all 373
imp 374 92
imp 371 252
imp 375 376
all 377
imp 378 92
imp 252 379
imp 380 92
imp 381 92
imp 371 382
imp 383 92
imp 375 252
imp 371 385
all 386
imp 387 92
imp 371 388
imp 389 92
imp 390 92
imp 252 391
imp 392 92
imp 384 393
all 394
all 395
all 396
= 319 20
imp 398 92
all 399
imp 400 92
= 319 21
imp 402 92
all 403
imp 404 92
= 319 8
imp 406 92
all 407
imp 408 92
imp 405 409
imp 401 410
all 411
all 412
all 413
imp 405 401
imp 409 415
all 416
all 417
all 418
+ 20 161
+ 1 319
= 420 421
imp 422 92
all 423
imp 424 92
imp 425 92
all 426
imp 427 92
= 73 8
imp 429 92
all 430
imp 431 92
imp 428 432
all 433
all 434
v n5
* 436 8
+ 140 437
* 436 0
+ 125 439
= 438 440
imp 441 92
all 442
imp 443 92
imp 444 92
all 445
imp 446 92
+ 125 437
+ 20 439
= 448 449
imp 450 92
all 451
imp 452 92
imp 453 92
all 454
imp 455 92
= 438 449
imp 457 92
all 458
imp 459 92
imp 460 92
all 461
imp 462 92
imp 456 463
imp 447 464
all 465
all 466
all 467
all 468
* 140 8
+ 125 470
* 140 0
+ 20 472
= 471 473
imp 474 92
all 475
imp 476 92
imp 477 92
all 478
imp 479 92
+ 20 470
+ 125 472
= 481 482
imp 483 92
all 484
imp 485 92
imp 486 92
all 487
imp 488 92
imp 480 489
all 490
all 491
all 492
= 472 125
imp 494 92
all 495
imp 496 92
imp 480 456
imp 497 498
all 499
all 500
all 501
all 502
imp 432 428
all 504
all 505
= 62 436
imp 507 92
all 508
imp 509 92
imp 510 252
imp 375 511
all 512
imp 513 92
imp 375 514
imp 515 92
imp 516 92
imp 371 517
imp 518 92
imp 371 511
all 520
imp 521 92
imp 375 522
imp 523 92
imp 524 92
imp 252 525
imp 526 92
imp 519 527
imp 447 528
all 529
all 530
all 531
all 532
imp 312 337
= 10 140
imp 535 92
all 536
imp 537 92
* 125 20
+ 539 0
= 540 140
imp 541 92
imp 538 542
imp 543 92
imp 544 92
all 545
imp 546 92
imp 318 547
imp 548 92
imp 534 549
imp 550 92
imp 302 551
all 552
all 553
all 554
all 555
imp 337 204
imp 343 305
imp 558 92
imp 557 559
imp 560 92
imp 561 92
all 562
imp 563 92
all 564
all 565
imp 213 347
all 567
all 568
s 140
+ 570 0
s 436
= 571 572
imp 573 92
all 574
imp 575 92
* 570 8
+ 577 125
= 578 436
* 570 0
+ 580 20
= 581 436
imp 582 217
imp 579 583
imp 576 584
all 585
all 586
all 587
all 588
all 589
all 590
+ 275 0
= 592 436
imp 593 92
all 594
imp 595 92
* 140 125
+ 597 20
= 598 436
imp 599 92
imp 596 600
imp 601 92
= 10 436
imp 603 92
all 604
imp 605 92
+ 470 0
= 607 436
imp 608 92
imp 606 609
imp 610 92
= 125 8
= 20 0
imp 613 92
imp 612 614
imp 615 92
imp 611 616
imp 602 617
all 618
all 619
all 620
all 621
all 622
all 623
imp 331 302
imp 551 625
imp 318 626
all 627
all 628
all 629
all 630
imp 331 299
imp 551 632
all 633
all 634
all 635
all 636
+ 140 319
= 420 638
imp 639 92
all 640
imp 641 92
imp 642 92
all 643
imp 644 92
imp 359 645
all 646
all 647
all 648
= 125 1
= 8 20
imp 650 651
= 263 140
imp 653 92
all 654
imp 655 92
= 182 140
imp 657 92
all 658
imp 659 92
+ 472 20
= 661 125
imp 662 92
all 663
imp 664 92
imp 665 92
imp 660 666
imp 667 92
imp 656 668
imp 669 92
imp 652 670
imp 671 92
imp 510 385
all 673
imp 674 92
imp 371 675
imp 676 92
imp 677 92
imp 375 678
imp 679 92
imp 527 680
imp 672 681
all 682
all 683
all 684
all 685
= 28 125
imp 687 92
all 688
imp 689 92
imp 384 92
all 691
imp 692 92
imp 690 693
all 694
all 695
all 696
all 693
all 698
imp 432 409
imp 401 700
all 701
all 702
all 703
* 539 0
= 705 161
imp 706 92
all 707
imp 708 92
imp 432 709
all 710
all 711
all 712
imp 312 92
imp 709 432
imp 714 715
all 716
all 717
all 718
= 319 436
imp 720 92
all 721
imp 722 92
= 319 140
imp 724 92
all 725
imp 726 92
v n6
= 62 728
imp 729 92
all 730
imp 731 92
imp 510 375
imp 732 733
all 734
imp 735 92
imp 727 736
imp 737 92
imp 738 92
imp 723 739
imp 740 92
* 20 436
= 62 742
imp 743 92
all 744
imp 745 92
* 20 140
= 62 747
imp 748 92
all 749
imp 750 92
* 20 125
= 62 752
imp 753 92
all 754
imp 755 92
imp 751 756
imp 746 757
imp 741 758
all 759
all 760
all 761
all 762
all 763
imp 117 432
all 765
all 766
= 0 54
imp 252 768
imp 371 769
all 770
= 58 20
imp 772 92
all 773
imp 774 92
= 62 54
imp 776 92
all 777
imp 778 92
imp 252 779
imp 371 780
all 781
imp 782 92
imp 100 783
imp 784 92
imp 785 92
imp 775 786
imp 787 92
imp 771 788
all 789
all 790
= 319 72
imp 792 92
all 793
imp 794 92
imp 401 795
all 796
all 797
all 798
imp 371 768
imp 252 800
all 801
= 62 539
imp 803 92
all 804
imp 805 92
imp 806 371
imp 371 806
imp 808 92
imp 807 809
imp 810 92
imp 802 811
all 812
all 813
all 814
imp 375 768
imp 252 816
all 817
imp 806 252
imp 252 806
imp 820 92
imp 819 821
imp 822 92
imp 818 823
all 824
all 825
all 826
imp 375 769
all 828
imp 771 829
imp 401 830
all 831
all 832
all 833
imp 771 802
all 835
all 836
= 28 72
imp 838 92
all 839
imp 840 92
imp 267 841
all 842
all 843
imp 205 121
imp 432 845
all 846
all 847
= 51 8
imp 849 92
all 850
imp 851 92
imp 852 204
all 853
imp 252 117
imp 432 855
all 856
all 857
imp 779 768
all 859
= 263 72
imp 861 92
all 862
imp 863 92
imp 267 864
imp 343 865
all 866
all 867
imp 409 405
imp 401 869
all 870
all 871
all 872
= 73 140
imp 874 92
all 875
imp 876 92
= 73 125
imp 878 92
all 879
imp 880 92
imp 375 371
imp 510 882
all 883
imp 884 92
imp 881 885
imp 886 92
imp 887 92
imp 877 888
imp 889 92
* 8 20
* 891 0
* 8 140
= 892 893
imp 894 92
all 895
imp 896 92
* 8 125
= 892 898
imp 899 92
all 900
imp 901 92
all 758
imp 903 92
imp 902 904
imp 905 92
imp 906 92
imp 897 907
imp 908 92
imp 890 909
all 910
all 911
all 912
all 913
imp 510 800
all 915
imp 829 916
imp 432 917
imp 497 918
all 919
all 920
all 921
all 922
+ 125 20
= 924 11
imp 613 925
imp 612 926
all 927
all 928
all 929
all 930
= 206 263
all 932
* 1 20
+ 934 0
= 8 935
imp 117 936
all 937
all 938
all 939
+ 728 436
= 941 20
+ 140 125
= 943 8
* 728 0
+ 945 140
+ 439 125
+ 946 947
= 948 348
imp 944 949
imp 942 950
all 951
all 952
all 953
all 954
all 955
all 956
all 957
all 300
imp 959 92
imp 561 960
all 961
all 962
all 963
= 571 125
imp 965 92
all 966
imp 967 92
s 146
+ 969 0
= 970 148
imp 971 92
all 972
imp 973 92
imp 121 974
imp 968 975
all 976
all 977
all 978
all 979
* 20 9
= 592 981
imp 982 92
all 983
imp 984 92
imp 561 985
imp 343 986
all 987
all 988
all 989
imp 199 92
imp 991 217
all 992
all 993
s 159
+ 995 0
= 996 161
imp 997 92
all 998
imp 999 92
imp 121 1000
imp 343 1001
imp 968 1002
all 1003
all 1004
all 1005
all 1006
= 62 597
imp 1008 92
all 1009
imp 1010 92
imp 1011 769
all 1012
imp 771 1013
imp 829 1014
all 1015
all 1016
all 1017
= 72 140
imp 878 771
imp 1019 1020
imp 318 1021
imp 741 1022
all 1023
all 1024
all 1025
all 1026
all 1027
imp 337 92
imp 1029 204
imp 102 1030
all 1031
all 1032
= 72 1
= 62 924
imp 1035 92
all 1036
imp 1037 92
imp 252 92
imp 371 1039
imp 1040 92
imp 1038 1041
imp 1034 1042
all 1043
all 1044
all 1045
* 728 436
= 1047 1
= 597 1
+ 728 140
+ 1050 8
+ 436 125
+ 1052 20
= 1051 1053
+ 436 140
= 62 1055
imp 1056 92
all 1057
imp 1058 92
v n7
+ 1060 728
= 62 1061
imp 1062 92
all 1063
imp 1064 92
imp 1038 1065
imp 1059 1066
imp 1054 1067
imp 1034 1068
imp 1049 1069
imp 1048 1070
all 1071
all 1072
all 1073
all 1074
all 1075
all 1076
all 1077
v n8
* 1079 1060
= 1080 1
* 1079 8
* 728 20
+ 1082 1083
+ 1084 125
* 1060 8
* 436 20
+ 1086 1087
+ 1088 140
= 1085 1089
* 1061 125
= 62 1091
imp 1092 92
all 1093
imp 1094 92
v n9
+ 1096 1079
* 1097 20
= 62 1098
imp 1099 92
all 1100
imp 1101 92
imp 1059 1102
imp 1095 1103
imp 1090 1104
imp 1049 1105
imp 1048 1106
imp 1081 1107
all 1108
all 1109
all 1110
all 1111
all 1112
all 1113
all 1114
all 1115
all 1116
v n10
* 1118 1096
= 1119 1
* 1118 0
+ 1121 1082
+ 1122 436
* 1096 0
+ 1124 1086
+ 1125 728
= 1123 1126
v n12
v n11
+ 1128 1129
= 62 1130
imp 1131 92
all 1132
imp 1133 92
imp 732 768
imp 1134 1135
all 1136
+ 1118 1096
= 62 1138
imp 1139 92
all 1140
imp 1141 92
imp 510 768
imp 1142 1143
all 1144
+ 1079 1060
= 62 1146
imp 1147 92
all 1148
imp 1149 92
imp 1150 800
all 1151
imp 878 1152
imp 1019 1153
imp 318 1154
imp 741 1155
imp 1145 1156
imp 1137 1157
imp 1127 1158
imp 1048 1159
imp 1081 1160
imp 1120 1161
all 1162
all 1163
all 1164
all 1165
all 1166
all 1167
all 1168
all 1169
all 1170
all 1171
all 1172
imp 1059 1095
imp 1102 1174
imp 1090 1175
imp 1049 1176
imp 1048 1177
imp 1081 1178
all 1179
all 1180
all 1181
all 1182
all 1183
all 1184
all 1185
all 1186
all 1187
imp 1150 769
all 1189
imp 878 1190
imp 1019 1191
imp 318 1192
imp 741 1193
imp 1145 1194
imp 1137 1195
imp 1127 1196
imp 1048 1197
imp 1081 1198
imp 1120 1199
all 1200
all 1201
all 1202
all 1203
all 1204
all 1205
all 1206
all 1207
all 1208
all 1209
all 1210
imp 375 800
all 1212
imp 510 769
all 1214
* 436 140
= 62 1216
imp 1217 92
all 1218
imp 1219 92
imp 806 768
imp 1220 1221
all 1222
imp 829 1223
imp 1215 1224
imp 1213 1225
imp 916 1226
all 1227
all 1228
all 1229
all 1230
= 62 1129
imp 1232 92
all 1233
imp 1234 92
= 62 1096
imp 1236 92
all 1237
imp 1238 92
imp 1239 768
imp 1235 1240
all 1241
= 62 1118
imp 1243 92
all 1244
imp 1245 92
= 62 1079
imp 1247 92
all 1248
imp 1249 92
imp 1250 768
imp 1246 1251
all 1252
= 945 1118
imp 1254 92
all 1255
imp 1256 92
= 945 1060
imp 1258 92
all 1259
imp 1260 92
= 62 1060
imp 1262 92
all 1263
imp 1264 92
imp 1250 1265
imp 1235 1266
all 1267
imp 1268 92
imp 1261 1269
imp 1270 92
imp 1271 92
imp 1257 1272
imp 1273 92
= 439 1096
imp 1275 92
all 1276
imp 1277 92
= 439 1079
imp 1279 92
all 1280
imp 1281 92
imp 1239 732
imp 1246 1283
all 1284
imp 1285 92
imp 1282 1286
imp 1287 92
imp 1288 92
imp 1278 1289
imp 1290 92
= 263 728
imp 1292 92
all 1293
imp 1294 92
= 263 436
imp 1296 92
all 1297
imp 1298 92
* 436 125
= 1300 1096
= 159 1079
= 470 1060
= 439 728
* 1047 0
= 1305 1119
imp 1306 92
all 1307
imp 1308 92
= 1305 1080
imp 1310 92
all 1311
imp 1312 92
* 1129 1118
= 62 1314
imp 1315 92
all 1316
imp 1317 92
* 1096 1079
= 62 1319
imp 1320 92
all 1321
imp 1322 92
* 1060 728
= 62 1324
imp 1325 92
all 1326
imp 1327 92
imp 1323 1328
imp 1318 1329
all 1330
imp 1331 92
imp 1313 1332
imp 1333 92
imp 1334 92
imp 1309 1335
imp 1336 92
imp 1337 92
imp 1223 1338
imp 1339 92
imp 1304 1340
imp 1303 1341
imp 1302 1342
imp 1301 1343
imp 1299 1344
imp 1295 1345
imp 1291 1346
imp 1274 1347
imp 1253 1348
imp 1242 1349
all 1350
all 1351
all 1352
all 1353
all 1354
all 1355
all 1356
all 1357
all 1358
all 1359
= 8 54
imp 1361 338
imp 561 1362
all 1363
all 1364
all 1365
= 592 20
imp 1367 92
all 1368
imp 1369 92
s 161
+ 1371 0
= 1372 72
imp 1373 92
all 1374
imp 1375 92
imp 267 1376
imp 1370 1377
all 1378
all 1379
all 1380
+ 20 140
+ 125 1
+ 1382 1383
s 1384
+ 1385 0
+ 1 125
+ 140 8
+ 1387 1388
= 1386 1389
imp 1390 92
all 1391
imp 1392 92
imp 199 1393
all 1394
all 1395
all 1396
all 1397
imp 1398 92
imp 1381 1399
imp 1400 92
imp 1401 92
imp 1366 1402
imp 1403 92
imp 1404 92
imp 1360 1405
imp 1406 92
+ 20 1055
+ 728 125
+ 8 1409
= 1408 1410
+ 1060 140
s 1412
+ 1413 0
+ 436 8
+ 728 1415
= 1414 1416
imp 1417 92
all 1418
imp 1419 92
s 1383
+ 1421 0
= 1422 21
imp 1423 92
all 1424
imp 1425 92
imp 1420 1426
imp 1411 1427
all 1428
all 1429
all 1430
all 1431
all 1432
all 1433
all 1434
imp 1435 92
imp 1407 1436
imp 1437 92
= 1314 1
= 1319 1
= 1324 1
* 1129 8
* 1096 20
+ 1442 1443
+ 1444 728
* 1118 8
* 1079 20
+ 1446 1447
+ 1448 1060
= 1445 1449
v n13
+ 1451 1128
= 62 1452
imp 1453 92
all 1454
imp 1455 92
imp 1265 768
imp 1456 1457
all 1458
+ 1129 1118
= 62 1460
imp 1461 92
all 1462
imp 1463 92
imp 1464 1135
all 1465
= 472 728
imp 1467 92
all 1468
imp 1469 92
= 472 436
imp 1471 92
all 1472
imp 1473 92
imp 732 510
imp 1265 1475
all 1476
imp 1477 92
imp 1474 1478
imp 1479 92
imp 1480 92
imp 1470 1481
imp 1482 92
= 539 436
= 161 140
= 62 1097
imp 1486 92
all 1487
imp 1488 92
imp 1489 511
all 1490
imp 1491 92
imp 375 1492
imp 1493 92
imp 1494 92
imp 1150 1495
imp 1496 92
* 125 436
= 62 1498
imp 1499 92
all 1500
imp 1501 92
* 140 728
= 62 1503
imp 1504 92
all 1505
imp 1506 92
imp 1507 252
imp 1489 1508
all 1509
imp 1510 92
imp 1502 1511
imp 1512 92
imp 1513 92
imp 1150 1514
imp 1515 92
* 470 0
* 140 1146
= 1517 1518
imp 1519 92
all 1520
imp 1521 92
* 140 1498
= 1517 1523
imp 1524 92
all 1525
imp 1526 92
* 436 1097
= 62 1528
imp 1529 92
all 1530
imp 1531 92
* 436 1503
= 62 1533
imp 1534 92
all 1535
imp 1536 92
= 62 1087
imp 1538 92
all 1539
imp 1540 92
imp 1537 1541
imp 1532 1542
all 1543
imp 1544 92
imp 1527 1545
imp 1546 92
imp 1547 92
imp 1522 1548
imp 1549 92
imp 1550 92
imp 1516 1551
imp 1552 92
imp 1497 1553
imp 1485 1554
imp 1484 1555
imp 656 1556
imp 1483 1557
imp 1466 1558
imp 1459 1559
imp 1450 1560
imp 1441 1561
imp 1440 1562
imp 1439 1563
all 1564
all 1565
all 1566
all 1567
all 1568
all 1569
all 1570
all 1571
all 1572
all 1573
all 1574
all 1575
hyp
mp 1150 1577 1577
intro 1578
intro 1579
mp 1496 1577 1580
intro 1581
dne 1582
mp 1150 1577 1583
* 125 72
* 140 539
= 1586 0
* 20 161
* 125 159
= 1589 319
refl 1588
law 1591
subst 1590 161 140 1577 1592
* 8 752
= 0 1589
= 1589 0
* 20 898
* 125 747
= 1598 0
* 891 125
* 752 0
* 20 319
= 1601 1602
* 161 0
* 125 62
= 1604 1605
all 1606
spec 89 8 1577
spec 1607 20 1608
spec 1603 125 1609
* 72 125
* 539 140
* 0 140
= 1612 1613
* 0 125
= 319 1615
spec 69 20 1577
spec 1616 8 1617
refl 1611
law 1619
subst 1614 72 891 1618 1620
= 0 1612
* 125 73
= 705 1623
* 140 62
= 1517 1625
all 1626
spec 89 20 1577
spec 1627 8 1628
spec 1624 125 1629
subst 1622 1611 1597 1630 1620
subst 1599 1611 1600 1621 1631
subst 1599 1600 1594 1610 1632
= 472 1613
spec 69 125 1577
spec 1634 8 1635
subst 1590 161 898 1636 1592
subst 1596 1597 1594 1633 1637
subst 1595 1588 1594 1638 1592
* 125 891
* 140 752
= 1641 0
* 8 539
* 20 597
= 1644 73
spec 1634 20 1635
refl 1643
law 1647
subst 1645 539 752 1646 1648
* 898 20
* 747 0
* 20 472
= 1651 1652
spec 1607 125 1608
spec 1653 20 1654
* 161 20
* 159 125
= 1657 1615
refl 1656
law 1659
subst 1658 161 898 1636 1660
= 0 1657
* 159 0
* 140 73
= 1663 1664
* 437 0
* 436 62
= 1666 1667
all 1668
spec 89 125 1577
spec 1669 8 1670
spec 1665 20 1671
subst 1662 1656 1640 1672 1660
subst 1642 1656 1650 1661 1673
subst 1642 1650 1643 1655 1674
subst 1642 1643 1594 1649 1675
= 1586 472
refl 1585
law 1678
subst 1677 72 891 1618 1679
subst 1587 1640 1594 1676 1680
subst 1587 1594 1588 1639 1681
subst 1587 1588 747 1593 1682
= 73 436
imp 1684 92
all 1685
imp 1686 92
= 73 437
imp 1688 92
all 1689
imp 1690 92
imp 1687 1691
spec 798 0 1577
spec 797 125 1693
spec 1692 72 1694
mp 1494 1577 1577
intro 1696
intro 1697
mp 1496 1577 1698
intro 1699
dne 1700
mp 375 1577 1577
intro 1702
intro 1703
mp 1493 1701 1704
intro 1705
dne 1706
mp 375 1695 1707
subst 432 1585 747 1683 1708
mp 1502 1577 1709
imp 732 371
imp 1142 1711
all 1712
imp 1713 92
imp 1687 1714
= 73 1097
imp 1716 92
all 1717
imp 1718 92
imp 1715 92
imp 1720 92
imp 1719 1721
mp 1720 1577 1577
intro 1723
intro 1724
mp 1722 1577 1725
intro 1726
dne 1727
mp 1713 1577 1577
intro 1729
intro 1730
mp 1715 1728 1731
intro 1732
dne 1733
spec 1712 0 1734
mp 1489 1735 1577
* 436 597
= 62 1737
imp 1738 92
all 1739
imp 1740 92
imp 1741 510
imp 510 1741
imp 1743 92
imp 1742 1744
imp 1220 768
imp 252 1746
all 1747
= 62 1047
imp 1749 92
all 1750
imp 1751 92
imp 1752 768
imp 252 1753
all 1754
* 728 1216
= 62 1756
imp 1757 92
all 1758
imp 1759 92
imp 1760 732
imp 732 1760
imp 1762 92
imp 1761 1763
imp 1764 92
imp 1755 1765
* 1060 20
= 62 1767
imp 1768 92
all 1769
imp 1770 92
imp 1771 1265
imp 1265 1771
imp 1773 92
imp 1772 1774
imp 1775 92
imp 802 1776
all 1777
spec 814 140 1577
spec 1778 539 1779
spec 1766 0 1780
imp 1142 1746
all 1782
= 73 1138
imp 1784 92
all 1785
imp 1786 92
imp 1464 769
all 1788
imp 1789 771
imp 1787 1790
spec 833 0 1577
spec 832 1146 1792
spec 1791 539 1793
mp 1489 1794 1577
imp 1142 768
imp 1220 1796
all 1797
imp 1752 769
all 1799
imp 1800 1755
spec 836 539 1577
spec 1801 1146 1802
imp 375 1796
all 1804
imp 510 1796
all 1806
imp 732 769
all 1808
imp 1215 1800
imp 1809 1810
imp 1265 769
all 1812
* 1060 125
= 62 1814
imp 1815 92
all 1816
imp 1817 92
imp 1818 769
all 1819
imp 771 1820
imp 1813 1821
all 1822
spec 1017 125 1577
spec 1823 20 1824
spec 1811 1146 1825
imp 1464 768
imp 252 1827
all 1828
imp 1789 1829
spec 836 1146 1577
spec 1830 125 1831
= 159 436
= 597 728
= 439 1060
imp 1835 92
all 1836
imp 1837 92
imp 1304 92
all 1839
imp 1840 92
imp 1265 732
imp 1250 1842
all 1843
imp 1844 92
imp 1841 1845
imp 1846 92
imp 1847 92
imp 1838 1848
imp 1849 92
imp 1134 1457
all 1851
v n14
+ 1853 1451
= 62 1854
imp 1855 92
all 1856
imp 1857 92
imp 1858 1251
all 1859
* 1128 20
* 1118 125
+ 1861 1862
+ 1863 1060
* 1129 20
* 1096 125
+ 1865 1866
+ 1867 1079
= 1864 1868
* 1128 1129
= 1870 1
* 1451 1128
= 1872 1
* 1451 0
* 1129 140
+ 1874 1875
+ 1876 1079
* 1128 0
* 1118 140
+ 1878 1879
+ 1880 1096
= 1877 1881
v n15
+ 1883 1853
= 62 1884
imp 1885 92
all 1886
imp 1887 92
imp 1888 1240
all 1889
imp 1456 1251
all 1891
= 945 1079
imp 1893 92
all 1894
imp 1895 92
imp 1239 1266
all 1897
imp 1898 92
imp 1261 1899
imp 1900 92
imp 1901 92
imp 1896 1902
imp 1903 92
= 1216 1060
imp 1304 1466
imp 1905 1906
imp 1295 1907
imp 1904 1908
imp 1892 1909
imp 1890 1910
imp 1882 1911
imp 1440 1912
imp 1439 1913
imp 1873 1914
* 1853 1451
= 1916 1
* 1853 0
* 1128 8
+ 1918 1919
+ 1920 1096
+ 1874 1442
+ 1922 1118
= 1921 1923
v n16
+ 1925 1883
= 62 1926
imp 1927 92
all 1928
imp 1929 92
imp 1246 768
imp 1930 1931
all 1932
imp 1858 1240
all 1934
* 1060 0
= 1936 1096
imp 1937 92
all 1938
imp 1939 92
= 1936 1079
imp 1941 92
all 1942
imp 1943 92
imp 1239 1250
imp 1246 1945
all 1946
imp 1947 92
imp 1944 1948
imp 1949 92
imp 1950 92
imp 1940 1951
imp 1952 92
= 263 1060
imp 1954 92
all 1955
imp 1956 92
* 728 8
= 1958 1079
imp 1134 800
all 1960
imp 1258 1961
imp 1959 1962
imp 1957 1963
imp 1953 1964
imp 1935 1965
imp 1933 1966
imp 1924 1967
imp 1120 1968
imp 1871 1969
imp 1917 1970
all 1971
* 1883 1853
= 1973 1
* 1883 0
* 1451 8
+ 1975 1976
+ 1977 1118
+ 1920 1129
= 1978 1979
v n17
+ 1981 1925
= 62 1982
imp 1983 92
all 1984
imp 1985 92
imp 1235 768
imp 1986 1987
all 1988
imp 1888 1931
all 1990
= 319 1118
imp 1992 92
all 1993
imp 1994 92
= 319 1096
imp 1996 92
all 1997
imp 1998 92
imp 1246 375
imp 1235 2000
all 2001
imp 2002 92
imp 1999 2003
imp 2004 92
imp 2005 92
imp 1995 2006
imp 2007 92
= 72 1096
= 73 1079
imp 1456 800
all 2011
imp 2010 2012
imp 2009 2013
imp 318 2014
imp 2008 2015
imp 1991 2016
imp 1989 2017
imp 1980 2018
imp 1439 2019
imp 1873 2020
imp 1974 2021
all 2022
all 2023
* 1925 1883
= 2025 1
* 1925 0
* 1853 8
+ 2027 2028
+ 2029 1129
+ 1977 1128
= 2030 2031
v n18
+ 2033 1981
= 62 2034
imp 2035 92
all 2036
imp 2037 92
= 62 1128
imp 2039 92
all 2040
imp 2041 92
imp 2042 768
imp 2038 2043
all 2044
imp 1930 1143
all 2046
= 319 1129
imp 2048 92
all 2049
imp 2050 92
imp 2042 733
all 2052
imp 2053 92
imp 727 2054
imp 2055 92
imp 2056 92
imp 2051 2057
imp 2058 92
= 72 1118
imp 1858 800
all 2061
imp 878 2062
imp 2060 2063
imp 318 2064
imp 2059 2065
imp 2047 2066
imp 2045 2067
imp 2032 2068
imp 1871 2069
imp 1917 2070
imp 2026 2071
all 2072
all 2073
all 2074
* 1981 1925
= 2076 1
* 1981 0
* 1883 8
+ 2078 2079
+ 2080 1128
+ 2029 1451
= 2081 2082
v n19
+ 2084 2033
= 62 2085
imp 2086 92
all 2087
imp 2088 92
imp 2089 1135
all 2090
imp 1986 1143
all 2092
imp 1888 800
all 2094
imp 878 2095
imp 1019 2096
imp 318 2097
imp 741 2098
imp 2093 2099
imp 2091 2100
imp 2083 2101
imp 1873 2102
imp 1974 2103
imp 2077 2104
all 2105
all 2106
all 2107
all 2108
* 2033 1981
= 2110 1
* 1853 436
= 2112 1
* 2033 0
* 1925 8
+ 2114 2115
+ 2116 436
+ 2080 1853
= 2117 2118
v n20
+ 2120 2084
= 62 2121
imp 2122 92
all 2123
imp 2124 92
imp 2125 1135
all 2126
imp 2038 1143
all 2128
+ 1925 1060
= 62 2130
imp 2131 92
all 2132
imp 2133 92
imp 2134 800
all 2135
imp 878 2136
imp 1019 2137
imp 318 2138
imp 741 2139
imp 2129 2140
imp 2127 2141
imp 2119 2142
imp 2113 2143
imp 2026 2144
imp 2111 2145
all 2146
all 2147
all 2148
all 2149
all 2150
* 2084 2033
= 2152 1
* 2084 0
* 1981 8
+ 2154 2155
+ 2156 436
+ 2116 728
= 2157 2158
v n21
+ 2160 2120
= 62 2161
imp 2162 92
all 2163
imp 2164 92
imp 2165 1135
all 2166
imp 2089 1143
all 2168
imp 2169 1156
imp 2167 2170
imp 2159 2171
imp 1048 2172
imp 2077 2173
imp 2153 2174
all 2175
all 2176
all 2177
all 2178
all 2179
all 2180
* 2120 2084
= 2182 1
* 2033 1060
= 2184 1
* 2120 0
* 2033 8
+ 2186 2187
+ 2188 436
+ 2154 1086
+ 2190 728
= 2189 2191
v n22
+ 2193 2160
= 62 2194
imp 2195 92
all 2196
imp 2197 92
imp 2198 1135
all 2199
+ 2120 1096
= 62 2201
imp 2202 92
all 2203
imp 2204 92
imp 2205 1143
all 2206
imp 2207 1156
imp 2200 2208
imp 2192 2209
imp 1048 2210
imp 2185 2211
imp 2183 2212
all 2213
all 2214
all 2215
all 2216
all 2217
all 2218
all 2219
* 2160 2120
= 2221 1
* 2160 0
+ 2223 1082
+ 2224 436
+ 2186 1086
+ 2226 728
= 2225 2227
v n23
+ 2229 2193
= 62 2230
imp 2231 92
all 2232
imp 2233 92
imp 2234 1135
all 2235
imp 2236 1157
imp 2228 2237
imp 1048 2238
imp 1081 2239
imp 2222 2240
all 2241
all 2242
all 2243
all 2244
all 2245
all 2246
all 2247
all 2248
* 2193 1096
= 2250 1
* 2193 0
+ 2252 1082
+ 2253 436
= 2254 1126
v n24
+ 2256 1129
= 62 2257
imp 2258 92
all 2259
imp 2260 92
imp 2261 1135
all 2262
imp 2263 1157
imp 2255 2264
imp 1048 2265
imp 1081 2266
imp 2251 2267
all 2268
all 2269
all 2270
all 2271
all 2272
all 2273
all 2274
all 2275
all 2276
spec 1172 1128 1577
spec 2277 1129 2278
spec 2249 1118 2279
spec 2220 1096 2280
spec 2181 1079 2281
spec 2151 1060 2282
spec 2109 728 2283
spec 2075 436 2284
spec 2024 140 2285
spec 1972 125 2286
spec 1915 20 2287
mp 1871 2288 1577
mp 1120 2289 1577
mp 1081 2290 1577
mp 1869 2291 1577
mp 1860 2292 1577
mp 1852 2293 1577
mp 1850 2294 1577
mp 1299 2295 1577
mp 1834 2296 1577
mp 1833 2297 1577
mp 1145 1832 2298
mp 1807 1826 2299
imp 1142 816
all 2301
spec 1830 20 1831
imp 1304 1789
imp 1905 2304
imp 1295 2305
imp 1904 2306
imp 1892 2307
imp 1890 2308
imp 1882 2309
imp 1440 2310
imp 1439 2311
imp 1873 2312
imp 1134 769
all 2314
imp 1258 2315
imp 1959 2316
imp 1957 2317
imp 1953 2318
imp 1935 2319
imp 1933 2320
imp 1924 2321
imp 1120 2322
imp 1871 2323
imp 1917 2324
all 2325
imp 1456 769
all 2327
imp 2010 2328
imp 2009 2329
imp 318 2330
imp 2008 2331
imp 1991 2332
imp 1989 2333
imp 1980 2334
imp 1439 2335
imp 1873 2336
imp 1974 2337
all 2338
all 2339
imp 1858 769
all 2341
imp 878 2342
imp 2060 2343
imp 318 2344
imp 2059 2345
imp 2047 2346
imp 2045 2347
imp 2032 2348
imp 1871 2349
imp 1917 2350
imp 2026 2351
all 2352
all 2353
all 2354
imp 1888 769
all 2356
imp 878 2357
imp 1019 2358
imp 318 2359
imp 741 2360
imp 2093 2361
imp 2091 2362
imp 2083 2363
imp 1873 2364
imp 1974 2365
imp 2077 2366
all 2367
all 2368
all 2369
all 2370
imp 2134 769
all 2372
imp 878 2373
imp 1019 2374
imp 318 2375
imp 741 2376
imp 2129 2377
imp 2127 2378
imp 2119 2379
imp 2113 2380
imp 2026 2381
imp 2111 2382
all 2383
all 2384
all 2385
all 2386
all 2387
imp 2169 1194
imp 2167 2389
imp 2159 2390
imp 1048 2391
imp 2077 2392
imp 2153 2393
all 2394
all 2395
all 2396
all 2397
all 2398
all 2399
imp 2207 1194
imp 2200 2401
imp 2192 2402
imp 1048 2403
imp 2185 2404
imp 2183 2405
all 2406
all 2407
all 2408
all 2409
all 2410
all 2411
all 2412
imp 2236 1195
imp 2228 2414
imp 1048 2415
imp 1081 2416
imp 2222 2417
all 2418
all 2419
all 2420
all 2421
all 2422
all 2423
all 2424
all 2425
imp 2263 1195
imp 2255 2427
imp 1048 2428
imp 1081 2429
imp 2251 2430
all 2431
all 2432
all 2433
all 2434
all 2435
all 2436
all 2437
all 2438
all 2439
spec 1210 1128 1577
spec 2440 1129 2441
spec 2426 1118 2442
spec 2413 1096 2443
spec 2400 1079 2444
spec 2388 1060 2445
spec 2371 728 2446
spec 2355 436 2447
spec 2340 140 2448
spec 2326 125 2449
spec 2313 20 2450
mp 1871 2451 1577
mp 1120 2452 1577
mp 1081 2453 1577
mp 1869 2454 1577
mp 1860 2455 1577
mp 1852 2456 1577
mp 1850 2457 1577
mp 1299 2458 1577
mp 1834 2459 1577
mp 1833 2460 1577
mp 2302 2303 2461
mp 1805 2300 2462
mp 1798 1803 2463
mp 1783 1795 2464
mp 1748 1781 2465
mp 1742 1577 1577
intro 2467
intro 2468
mp 1745 2466 2469
intro 2470
dne 2471
= 0 1737
= 1737 0
* 140 1300
= 2475 472
refl 1589
law 2477
subst 2476 159 436 1577 2478
* 125 140
* 20 2480
= 0 2475
= 2475 0
= 1523 0
* 752 140
* 2480 0
* 125 472
= 2486 2487
spec 1627 125 1628
spec 2488 140 2489
* 597 436
* 0 436
= 2491 2492
refl 1612
law 2494
subst 2493 539 752 1646 2495
= 0 2491
* 597 0
* 140 319
= 2498 2499
spec 1669 20 1670
spec 2500 140 2501
subst 2497 1612 1598 2502 2495
subst 2484 1612 2485 2496 2503
subst 2484 2485 2481 2490 2504
= 439 2492
spec 69 140 1577
spec 2506 20 2507
subst 2476 159 747 2508 2478
subst 2483 1598 2481 2505 2509
subst 2482 1589 2481 2510 2478
* 436 2480
= 2512 0
* 125 1216
= 2514 319
spec 2506 125 2507
refl 1644
law 2517
subst 2515 597 2480 2516 2518
* 747 125
* 1498 0
* 125 439
= 2521 2522
spec 1627 140 1628
spec 2523 125 2524
* 1300 140
= 2526 1613
refl 1657
law 2528
subst 2527 159 747 2508 2529
= 0 2526
* 1300 0
* 436 319
= 2532 2533
* 1958 0
* 728 62
= 2535 2536
all 2537
spec 89 140 1577
spec 2538 20 2539
spec 2534 125 2540
subst 2531 1657 1641 2541 2529
subst 2513 1657 2520 2530 2542
subst 2513 2520 1644 2525 2543
subst 2513 1644 2481 2519 2544
= 1737 439
refl 1586
law 2547
subst 2546 539 752 1646 2548
subst 2474 1641 2481 2545 2549
subst 2474 2481 1589 2511 2550
subst 2474 1589 1498 2479 2551
subst 2473 1586 1498 2552 2548
subst 432 1498 1586 2553 1577
mp 1741 2472 2554
mp 510 1736 2555
intro 2556
intro 2557
gen 2558
mp 1510 1710 2559
intro 2560
mp 1513 1584 2561
intro 2562
mp 1516 1577 2563
= 73 1503
imp 2565 92
all 2566
imp 2567 92
* 436 1060
= 62 2569
imp 2570 92
all 2571
imp 2572 92
imp 2573 371
imp 1142 2574
all 2575
imp 2576 92
imp 2568 2577
imp 2578 92
imp 2579 92
imp 1719 2580
imp 2581 92
* 8 1097
= 892 2583
imp 2584 92
all 2585
imp 2586 92
* 8 1503
= 892 2588
imp 2589 92
all 2590
imp 2591 92
* 20 1138
= 62 2593
imp 2594 92
all 2595
imp 2596 92
* 20 2569
= 62 2598
imp 2599 92
all 2600
imp 2601 92
imp 2602 756
imp 2597 2603
all 2604
imp 2605 92
imp 2592 2606
imp 2607 92
imp 2608 92
imp 2587 2609
imp 2610 92
imp 2582 2611
= 73 2569
imp 2613 92
all 2614
imp 2615 92
* 728 1079
= 62 2617
imp 2618 92
all 2619
imp 2620 92
imp 2621 371
imp 1464 2622
all 2623
imp 2624 92
imp 2616 2625
imp 2626 92
imp 2627 92
imp 1787 2628
imp 2629 92
* 8 1138
= 892 2631
imp 2632 92
all 2633
imp 2634 92
* 8 2569
= 892 2636
imp 2637 92
all 2638
imp 2639 92
* 20 1460
= 62 2641
imp 2642 92
all 2643
imp 2644 92
* 20 2617
= 62 2646
imp 2647 92
all 2648
imp 2649 92
imp 2650 756
imp 2645 2651
all 2652
imp 2653 92
imp 2640 2654
imp 2655 92
imp 2656 92
imp 2635 2657
imp 2658 92
imp 2630 2659
all 2660
= 73 1460
imp 2662 92
all 2663
imp 2664 92
imp 1134 882
all 2666
imp 2667 92
imp 881 2668
imp 2669 92
imp 2670 92
imp 2665 2671
imp 2672 92
* 8 1460
= 892 2674
imp 2675 92
all 2676
imp 2677 92
* 20 1130
= 62 2679
imp 2680 92
all 2681
imp 2682 92
imp 2683 757
all 2684
imp 2685 92
imp 902 2686
imp 2687 92
imp 2688 92
imp 2678 2689
imp 2690 92
imp 2673 2691
all 2692
all 2693
spec 913 1061 1577
spec 2694 747 2695
spec 2661 0 2696
spec 2612 125 2697
mp 1516 2698 2563
mp 1550 2564 2699
intro 2700
intro 2701
intro 2702
intro 2703
intro 2704
intro 2705
intro 2706
intro 2707
intro 2708
intro 2709
intro 2710
intro 2711
gen 2712
gen 2713
gen 2714
gen 2715
gen 2716
gen 2717
gen 2718
gen 2719
gen 2720
gen 2721
gen 2722
gen 2723
mp 1576 1577 2724
imp 732 816
all 2726
imp 510 816
all 2728
= 62 159
imp 2730 92
all 2731
imp 2732 92
imp 2733 768
imp 1752 2734
all 2735
imp 1215 2736
imp 1809 2737
imp 2729 2738
imp 2727 2739
imp 1265 800
all 2741
imp 732 800
all 2743
imp 1328 1221
all 2745
imp 1809 2746
imp 1813 2747
imp 2744 2748
imp 2742 2749
all 2750
imp 1250 800
all 2752
imp 1250 769
all 2754
* 1079 140
= 62 2756
imp 2757 92
all 2758
imp 2759 92
imp 2760 1221
all 2761
imp 829 2762
imp 2755 2763
imp 1213 2764
imp 2753 2765
all 2766
all 2767
spec 1230 125 1577
spec 2768 20 2769
spec 2751 8 2770
spec 2740 0 2771
imp 2010 92
all 2773
imp 2774 92
= 472 1118
imp 2776 92
all 2777
imp 2778 92
= 439 1129
imp 2780 92
all 2781
imp 2782 92
imp 2042 769
all 2784
imp 2785 2727
imp 409 2786
imp 2783 2787
= 945 1128
imp 2789 92
all 2790
imp 2791 92
= 62 1451
imp 2793 92
all 2794
imp 2795 92
imp 2796 769
all 2797
imp 2798 2742
imp 432 2799
imp 2792 2800
all 2801
= 1936 125
imp 2803 92
all 2804
imp 2805 92
imp 829 2753
imp 432 2807
imp 2806 2808
all 2809
all 2810
spec 922 125 1577
spec 2811 1096 2812
spec 2802 8 2813
spec 2788 1060 2814
= 1498 1096
spec 2777 436 1577
= 1503 0
* 728 140
= 0 2819
* 0 728
= 945 2821
spec 69 436 1577
spec 2822 125 2823
refl 1300
law 2825
subst 2820 1300 1498 2824 2826
subst 2818 1300 1096 1577 2827
mp 2816 2817 2828
intro 2829
mp 2779 2815 2830
= 893 1060
spec 2773 140 1577
= 742 0
= 0 1087
spec 2506 8 2507
refl 470
law 2837
subst 2835 470 893 2836 2838
subst 2834 470 1060 1577 2839
mp 2832 2833 2840
intro 2841
mp 2775 2831 2842
mp 1242 2843 1577
mp 916 2772 2844
= 945 1096
imp 2846 92
all 2847
imp 2848 92
imp 1246 1265
imp 1235 2850
all 2851
imp 2852 92
imp 2849 2853
imp 2854 92
imp 2855 92
imp 1257 2856
imp 2857 92
imp 1279 1215
imp 1301 2859
imp 1295 2860
imp 2858 2861
= 1936 1129
imp 2863 92
all 2864
imp 2865 92
= 1936 1118
imp 2867 92
all 2868
imp 2869 92
imp 1235 1250
imp 2042 2871
all 2872
imp 2873 92
imp 2870 2874
imp 2875 92
imp 2876 92
imp 2866 2877
imp 2878 92
= 1958 1118
imp 2846 771
imp 2880 2881
imp 1957 2882
imp 2879 2883
all 2884
= 319 1128
imp 2886 92
all 2887
imp 2888 92
imp 2042 375
imp 2796 2890
all 2891
imp 2892 92
imp 2051 2893
imp 2894 92
imp 2895 92
imp 2889 2896
imp 2897 92
= 72 1129
= 73 1118
imp 2900 771
imp 2899 2901
imp 318 2902
imp 2898 2903
all 2904
all 2905
= 319 1451
imp 2907 92
all 2908
imp 2909 92
= 62 1853
imp 2911 92
all 2912
imp 2913 92
imp 2914 733
all 2915
imp 2916 92
imp 727 2917
imp 2918 92
imp 2919 92
imp 2910 2920
imp 2921 92
= 72 1128
imp 2923 1020
imp 318 2924
imp 2922 2925
all 2926
all 2927
all 2928
spec 1027 1079 1577
spec 2929 1060 2930
spec 2906 140 2931
spec 2885 20 2932
spec 2862 8 2933
mp 1291 2934 1577
mp 1299 2935 1577
mp 1302 2936 1577
mp 1303 2937 1577
mp 1213 2845 2938
imp 2042 1945
all 2940
imp 2941 92
imp 1944 2942
imp 2943 92
imp 2944 92
imp 2866 2945
imp 2946 92
= 2819 1118
imp 1258 1809
imp 2948 2949
imp 1957 2950
imp 2947 2951
* 1079 0
= 2953 1128
imp 2954 92
all 2955
imp 2956 92
= 2953 1096
imp 2958 92
all 2959
imp 2960 92
imp 1246 1239
imp 2796 2962
all 2963
imp 2964 92
imp 2961 2965
imp 2966 92
imp 2967 92
imp 2957 2968
imp 2969 92
= 263 1079
imp 2971 92
all 2972
imp 2973 92
= 1086 1129
imp 1941 771
imp 2975 2976
imp 2974 2977
imp 2970 2978
all 2979
imp 1235 375
imp 2914 2981
all 2982
imp 2983 92
imp 1995 2984
imp 2985 92
imp 2986 92
imp 2910 2987
imp 2988 92
= 73 1096
imp 2990 771
imp 2923 2991
imp 318 2992
imp 2989 2993
all 2994
all 2995
= 319 1853
imp 2997 92
all 2998
imp 2999 92
= 62 1883
imp 3001 92
all 3002
imp 3003 92
imp 3004 733
all 3005
imp 3006 92
imp 727 3007
imp 3008 92
imp 3009 92
imp 3000 3010
imp 3011 92
= 72 1451
imp 3013 1020
imp 318 3014
imp 3012 3015
all 3016
all 3017
all 3018
spec 1027 1096 1577
spec 3019 728 3020
spec 2996 436 3021
spec 2980 125 3022
spec 2952 0 3023
mp 1274 3024 1577
mp 1295 3025 1577
mp 1301 3026 1577
mp 1304 3027 1577
mp 1215 2939 3028
imp 1235 769
all 3030
imp 3031 916
imp 432 3032
imp 2779 3033
imp 2785 2744
imp 432 3035
imp 2783 3036
all 3037
= 945 125
imp 3039 92
all 3040
imp 3041 92
imp 829 2742
imp 432 3043
imp 3042 3044
all 3045
all 3046
spec 922 20 1577
spec 3047 1079 3048
spec 3038 0 3049
spec 3034 728 3050
= 747 1079
spec 1997 140 1577
= 1498 0
= 0 1300
refl 159
law 3056
subst 3055 159 747 2508 3057
subst 3054 159 1079 1577 3058
mp 3052 3053 3059
intro 3060
mp 1999 3051 3061
= 2492 728
spec 1263 436 1577
* 8 728
= 3065 0
= 0 1958
spec 2822 0 2823
refl 439
law 3069
subst 3067 439 2492 3068 3070
subst 3066 439 728 1577 3071
mp 3063 3064 3072
intro 3073
mp 1265 3062 3074
mp 1253 3075 1577
mp 829 3029 3076
mp 1223 1577 3077
= 62 1870
imp 3079 92
all 3080
imp 3081 92
= 62 1119
imp 3083 92
all 3084
imp 3085 92
imp 3086 252
imp 3082 3087
all 3088
imp 3089 92
imp 1323 3090
imp 3091 92
imp 3092 92
imp 1318 3093
imp 3094 92
* 1216 54
* 1047 54
= 3097 0
* 140 436
= 0 1047
spec 2822 140 2823
refl 1216
law 3102
subst 3100 1216 3099 3101 3103
* 3099 54
spec 56 3099 1577
= 3097 55
refl 3096
law 3108
subst 3107 1216 3099 3101 3109
subst 3098 3105 3099 3106 3110
subst 3098 3099 1216 3104 3111
* 1324 54
* 3113 0
= 3114 1314
imp 3115 92
all 3116
imp 3117 92
= 3114 8
imp 3119 92
all 3120
imp 3121 92
* 1080 54
= 62 3123
imp 3124 92
all 3125
imp 3126 92
imp 252 3127
imp 3082 3128
all 3129
imp 3130 92
imp 3122 3131
imp 3132 92
imp 3133 92
imp 3118 3134
imp 3135 92
* 1216 62
* 1047 72
= 3138 0
* 470 439
* 1087 1958
= 3141 0
* 1060 439
* 1079 1958
= 3144 2953
refl 3143
law 3146
subst 3145 439 728 1577 3147
* 0 1958
= 3141 3149
refl 3140
law 3151
subst 3150 470 1060 1577 3152
subst 3142 3143 1324 3148 3153
* 8 3099
* 0 3155
= 0 3141
* 893 2492
* 742 3065
= 3159 0
* 0 3099
* 8 3161
* 436 728
* 8 3163
* 20 3164
= 3165 0
* 67 3099
* 8 73
= 892 3168
spec 89 0 1577
spec 88 8 3170
spec 3169 3099 3171
* 62 3099
* 72 3163
* 0 3163
= 3174 3175
* 0 20
= 73 3177
spec 69 8 1577
spec 3178 0 3179
refl 3173
law 3181
subst 3176 62 67 3180 3182
= 0 3174
spec 1607 0 1608
spec 87 3099 3185
subst 3184 3173 3162 3186 3182
subst 3166 3173 3167 3183 3187
subst 3166 3167 3156 3172 3188
* 140 2492
* 8 3190
* 436 3065
* 20 3192
= 3193 73
= 3192 0
* 1613 436
* 8 436
* 3197 0
* 8 439
= 3198 3199
spec 88 140 3170
spec 3200 436 3201
* 472 436
* 437 728
= 3204 2821
spec 2506 0 2507
refl 3203
law 3207
subst 3205 472 1613 3206 3208
= 0 3204
spec 2538 0 2539
spec 1668 436 3211
subst 3210 3203 3190 3212 3208
subst 3195 3203 3196 3209 3213
subst 3195 3196 3161 3202 3214
refl 3191
law 3216
subst 3194 3190 3161 3215 3217
* 742 0
* 20 439
= 3219 3220
spec 1607 140 1608
spec 3221 2492 3222
subst 3160 3191 3162 3218 3223
subst 3160 3162 3156 3189 3224
* 893 439
* 742 1958
= 3227 3219
refl 3226
law 3229
subst 3228 439 2492 3068 3230
subst 3150 470 893 2836 3152
subst 3142 3226 3158 3231 3232
subst 3142 3158 3156 3225 3233
subst 3157 3140 3156 3234 3152
* 3099 67
* 3163 891
= 3237 0
* 0 3197
* 140 3239
* 20 728
* 8 3241
* 436 3242
= 3243 0
* 140 3197
* 0 3245
* 436 3241
* 8 3247
= 3248 62
= 3247 0
* 893 436
spec 3221 436 3222
* 470 436
* 1087 728
= 3254 2821
refl 3253
law 3256
subst 3255 470 893 2836 3257
= 0 3254
* 1087 0
* 436 73
= 3260 3261
spec 2538 8 2539
spec 3262 436 3263
subst 3259 3253 3245 3264 3257
subst 3250 3253 3251 3258 3265
subst 3250 3251 3155 3252 3266
refl 3246
law 3268
subst 3249 3245 3155 3267 3269
* 1613 3197
spec 3200 3197 3201
* 472 3197
* 437 3241
* 0 3241
= 3274 3275
refl 3273
law 3277
subst 3276 472 1613 3206 3278
= 0 3274
spec 1668 3197 3211
subst 3280 3273 3240 3281 3278
subst 3244 3273 3271 3279 3282
subst 3244 3271 3246 3272 3283
subst 3244 3246 3156 3270 3284
* 436 67
* 140 3286
* 728 891
* 436 3288
= 3289 439
= 3288 0
* 0 437
* 8 1083
= 3293 62
spec 2822 8 2823
refl 3292
law 3296
subst 3294 437 3197 3295 3297
* 2492 8
* 3065 0
* 8 945
= 3300 3301
spec 88 436 3170
spec 3302 8 3303
* 439 8
* 1958 20
= 3306 3177
refl 3305
law 3308
subst 3307 439 2492 3068 3309
= 0 3306
* 1086 0
* 1060 62
= 3312 3313
all 3314
spec 89 436 1577
spec 3315 0 3316
spec 2537 8 3317
subst 3311 3305 3286 3318 3309
subst 3291 3305 3299 3310 3319
subst 3291 3299 3292 3304 3320
subst 3291 3292 3239 3298 3321
refl 3287
law 3323
subst 3290 3286 3239 3322 3324
* 3163 0
* 436 945
= 3326 3327
spec 2538 436 2539
spec 3328 67 3329
subst 3238 3287 3240 3325 3330
subst 3238 3240 3156 3285 3331
* 3099 62
* 3163 72
= 3334 3326
refl 3333
law 3336
subst 3335 62 67 3180 3337
* 0 72
= 3138 3339
refl 3137
law 3341
subst 3340 1216 3099 3101 3342
subst 3139 3333 3236 3338 3343
subst 3139 3236 3156 3332 3344
subst 3139 3156 3140 3235 3345
subst 3139 3140 1324 3154 3346
* 1324 539
= 3114 3348
imp 3349 92
all 3350
imp 3351 92
* 1080 597
= 62 3353
imp 3354 92
all 3355
imp 3356 92
imp 3357 3127
imp 252 3358
all 3359
imp 3360 92
imp 3352 3361
imp 3362 92
imp 3363 92
imp 3122 3364
imp 3365 92
* 1216 539
* 1047 597
= 3368 0
* 1300 159
* 2819 1300
= 3371 0
* 1096 159
* 1118 1300
= 3374 1121
refl 3373
law 3376
subst 3375 159 1079 1577 3377
* 0 1300
= 3371 3379
refl 3370
law 3381
subst 3380 1300 1096 1577 3382
subst 3372 3373 1319 3378 3383
* 125 3099
* 20 3385
= 0 3371
* 1498 747
* 1503 1498
= 3389 0
* 20 3099
* 125 3391
* 125 3163
* 140 3393
= 3394 0
* 752 3099
spec 2488 3099 2489
* 539 3099
* 597 3163
= 3399 3175
refl 3398
law 3401
subst 3400 539 752 1646 3402
= 0 3399
spec 2500 3099 2501
subst 3404 3398 3392 3405 3402
subst 3395 3398 3396 3403 3406
subst 3395 3396 3386 3397 3407
* 436 747
* 125 3409
* 728 1498
* 140 3411
= 3412 472
= 3411 0
* 20 1216
* 125 1047
= 3416 319
refl 3415
law 3418
subst 3417 1216 3099 3101 3419
* 742 140
* 125 728
* 3422 0
* 125 945
= 3423 3424
spec 1627 436 1628
spec 3425 140 3426
* 1087 140
* 728 125
* 3429 436
= 3430 2492
spec 2822 20 2823
refl 3428
law 3433
subst 3431 1087 742 3432 3434
= 0 3430
* 3429 0
* 728 319
= 3437 3438
spec 3315 20 3316
spec 3439 140 3440
subst 3436 3428 3409 3441 3434
subst 3414 3428 3421 3435 3442
subst 3414 3421 3415 3427 3443
subst 3414 3415 3391 3420 3444
refl 3410
law 3446
subst 3413 3409 3391 3445 3447
* 1503 0
* 140 945
= 3449 3450
spec 1669 436 1670
spec 3451 747 3452
subst 3390 3410 3392 3448 3453
subst 3390 3392 3386 3408 3454
* 1498 159
* 1503 1300
= 3457 3449
refl 3456
law 3459
subst 3458 159 747 2508 3460
subst 3380 1300 1498 2824 3382
subst 3372 3456 3388 3461 3462
subst 3372 3388 3386 3455 3463
subst 3387 3370 3386 3464 3382
* 3099 752
* 3163 2480
= 3467 0
* 20 1498
* 140 3469
* 125 1503
* 436 3471
= 3472 0
* 20 1523
* 125 1533
= 3475 319
= 1533 0
* 2480 436
* 3099 0
* 140 439
= 3479 3480
spec 1669 140 1670
spec 3481 436 3482
* 1216 728
= 3484 2821
refl 2491
law 3486
subst 3485 597 2480 2516 3487
= 0 3484
* 1216 0
* 436 472
= 3490 3491
spec 2538 125 2539
spec 3492 436 3493
subst 3489 2491 1523 3494 3487
subst 3477 2491 3478 3488 3495
subst 3477 3478 3385 3483 3496
refl 3474
law 3498
subst 3476 1523 3385 3497 3499
* 747 1498
spec 2523 1498 2524
* 159 1498
* 1300 1503
* 0 1503
= 3504 3505
refl 3503
law 3507
subst 3506 159 747 2508 3508
= 0 3504
spec 2534 1498 2540
subst 3510 3503 3470 3511 3508
subst 3473 3503 3501 3509 3512
subst 3473 3501 3474 3502 3513
subst 3473 3474 3386 3500 3514
* 436 752
* 140 3516
* 728 2480
* 436 3518
= 3519 439
= 3518 0
* 20 1300
* 125 2819
= 3523 319
refl 3522
law 3525
subst 3524 1300 1498 2824 3526
* 742 125
spec 3425 125 3426
* 1087 125
* 3429 140
= 3531 1613
refl 3530
law 3533
subst 3532 1087 742 3432 3534
= 0 3531
spec 3439 125 3440
subst 3536 3530 3516 3537 3534
subst 3521 3530 3528 3535 3538
subst 3521 3528 3522 3529 3539
subst 3521 3522 3469 3527 3540
refl 3517
law 3542
subst 3520 3516 3469 3541 3543
spec 3328 752 3329
subst 3468 3517 3470 3544 3545
subst 3468 3470 3386 3515 3546
* 3099 539
* 3163 597
= 3549 3326
refl 3548
law 3551
subst 3550 539 752 1646 3552
* 0 597
= 3368 3554
refl 3367
law 3556
subst 3555 1216 3099 3101 3557
subst 3369 3548 3466 3553 3558
subst 3369 3466 3386 3547 3559
subst 3369 3386 3370 3465 3560
subst 3369 3370 1319 3384 3561
= 58 597
imp 3563 92
all 3564
imp 3565 92
= 58 72
imp 3567 92
all 3568
imp 3569 92
imp 806 779
imp 1220 3571
all 3572
imp 3573 92
imp 3570 3574
imp 3575 92
imp 3576 92
imp 3566 3577
imp 3578 92
= 58 1216
imp 3580 92
all 3581
imp 3582 92
= 58 539
imp 3584 92
all 3585
imp 3586 92
imp 1011 779
imp 1752 3588
all 3589
imp 3590 92
imp 3587 3591
imp 3592 92
imp 3593 92
imp 3583 3594
imp 3595 92
* 8 54
* 3597 0
* 8 1216
= 3598 3599
imp 3600 92
all 3601
imp 3602 92
= 3598 1643
imp 3604 92
all 3605
imp 3606 92
* 20 1047
= 62 3608
imp 3609 92
all 3610
imp 3611 92
= 62 1644
imp 3613 92
all 3614
imp 3615 92
* 20 54
= 62 3617
imp 3618 92
all 3619
imp 3620 92
imp 3616 3621
imp 3612 3622
all 3623
imp 3624 92
imp 3607 3625
imp 3626 92
imp 3627 92
imp 3603 3628
imp 3629 92
imp 3596 3630
= 73 1047
imp 3632 92
all 3633
imp 3634 92
= 73 597
imp 3636 92
all 3637
imp 3638 92
imp 1220 371
imp 1328 3640
all 3641
imp 3642 92
imp 3639 3643
imp 3644 92
imp 3645 92
imp 3635 3646
imp 3647 92
* 8 1047
= 892 3649
imp 3650 92
all 3651
imp 3652 92
* 8 597
= 892 3654
imp 3655 92
all 3656
imp 3657 92
* 20 1324
= 62 3659
imp 3660 92
all 3661
imp 3662 92
= 62 3415
imp 3664 92
all 3665
imp 3666 92
imp 3667 756
imp 3663 3668
all 3669
imp 3670 92
imp 3658 3671
imp 3672 92
imp 3673 92
imp 3653 3674
imp 3675 92
imp 3648 3676
all 3677
= 73 1324
imp 3679 92
all 3680
imp 3681 92
= 62 1080
imp 3683 92
all 3684
imp 3685 92
imp 3686 882
all 3687
imp 3688 92
imp 881 3689
imp 3690 92
imp 3691 92
imp 3682 3692
imp 3693 92
* 8 1324
= 892 3695
imp 3696 92
all 3697
imp 3698 92
* 20 1080
= 62 3700
imp 3701 92
all 3702
imp 3703 92
imp 3704 757
all 3705
imp 3706 92
imp 902 3707
imp 3708 92
imp 3709 92
imp 3699 3710
imp 3711 92
imp 3694 3712
all 3713
all 3714
spec 913 539 1577
spec 3715 62 3716
spec 3678 54 3717
spec 3631 1216 3718
imp 1752 780
all 3720
imp 3721 92
imp 100 3722
imp 3723 92
imp 3724 92
imp 3583 3725
imp 3726 92
imp 1800 3727
spec 790 539 1577
spec 3728 62 3729
mp 1223 3730 3077
mp 3579 3719 3731
subst 3366 3367 1319 3562 3732
subst 3136 3137 1324 3347 3733
subst 3095 3096 1216 3112 3734
mp 1337 3078 3735
intro 3736
intro 3737
intro 3738
intro 3739
intro 3740
intro 3741
intro 3742
intro 3743
intro 3744
intro 3745
intro 3746
gen 3747
gen 3748
gen 3749
gen 3750
gen 3751
gen 3752
gen 3753
gen 3754
gen 3755
gen 3756
mp 1360 1577 3757
= 62 58
* 54 206
= 234 3760
= 3760 206
= 11 140
imp 3763 92
all 3764
imp 3765 92
* 125 181
= 571 3767
imp 3768 92
all 3769
imp 3770 92
* 54 8
= 0 3772
* 54 9
= 981 3774
= 3772 8
= 3774 9
= 8 125
imp 3777 3778
imp 3776 3779
imp 3775 3780
imp 3773 3781
imp 3771 3782
imp 3766 3783
* 140 275
= 182 3785
imp 3786 92
all 3787
imp 3788 92
* 54 20
= 0 3790
* 54 181
= 3767 3792
= 3790 20
= 3792 181
imp 3795 40
imp 3794 3796
imp 3793 3797
imp 3791 3798
imp 3789 3799
imp 217 3800
all 3801
= 182 125
imp 3803 92
all 3804
imp 3805 92
* 54 125
= 0 3807
* 54 275
= 20 3809
= 3807 125
= 3809 275
imp 3812 612
imp 3811 3813
imp 3810 3814
imp 3808 3815
imp 3806 3816
imp 217 3817
all 3818
all 3819
* 54 570
= 20 3821
= 125 140
= 3821 570
= 140 8
imp 3824 3825
imp 3823 3826
imp 3822 3827
imp 313 3828
imp 3806 3829
imp 217 3830
all 3831
all 3832
all 3833
= 20 140
= 125 436
= 140 572
= 436 8
imp 3837 3838
imp 3836 3839
imp 3835 3840
imp 313 3841
imp 3806 3842
imp 217 3843
all 3844
all 3845
all 3846
all 3847
all 3848
= 28 728
imp 3850 92
all 3851
imp 3852 92
+ 728 0
= 3854 20
imp 3855 92
all 3856
imp 3857 92
+ 1060 0
= 3859 8
imp 3860 92
all 3861
imp 3862 92
= 11 1060
imp 3864 92
all 3865
imp 3866 92
= 728 0
imp 3867 3868
imp 3863 3869
spec 227 436 1577
spec 3870 8 3871
= 182 728
imp 3873 92
all 3874
imp 3875 92
imp 3876 92
= 592 8
imp 3878 92
all 3879
imp 3880 92
imp 3881 92
= 11 125
imp 3883 92
all 3884
imp 3885 92
imp 3882 3886
spec 993 8 1577
spec 3887 436 3888
+ 21 140
+ 3890 728
s 3891
+ 3892 0
= 3893 3891
imp 3894 92
all 3895
imp 3896 92
+ 11 125
+ 3898 436
spec 194 3899 1577
+ 8 140
+ 3901 728
+ 3902 181
+ 3903 0
= 3904 3891
imp 3905 92
all 3906
imp 3907 92
= 3893 3903
imp 3909 92
all 3910
imp 3911 92
+ 924 436
+ 3913 1060
s 3914
+ 3915 0
+ 20 436
+ 3917 1060
+ 3918 275
= 3916 3919
imp 3920 92
all 3921
imp 3922 92
+ 3919 0
= 3924 8
imp 3925 92
all 3926
imp 3927 92
= 3916 8
imp 3929 92
all 3930
imp 3931 92
imp 3928 3932
imp 3923 3933
+ 943 728
+ 3935 1079
s 3936
+ 3937 0
= 3938 20
imp 3939 92
all 3940
imp 3941 92
= 3938 8
imp 3943 92
all 3944
imp 3945 92
imp 121 3946
imp 3942 3947
all 3948
+ 0 125
+ 3950 436
+ 3951 9
s 3899
spec 138 3953 1577
spec 3949 3952 3954
spec 3934 3899 3955
+ 3953 1
= 3957 3952
spec 3910 1 1577
+ 3892 1
= 3960 0
* 1 140
* 54 436
+ 3963 54
+ 3962 3964
+ 3807 3965
+ 934 3966
+ 3772 3967
+ 58 3968
= 0 3903
= 3903 0
* 1 8
+ 3963 1
+ 3962 3973
+ 3807 3974
+ 934 3975
+ 3972 3976
+ 58 3977
* 1 125
* 1 436
+ 3980 54
+ 3962 3981
+ 3979 3982
+ 934 3983
+ 3772 3984
+ 51 3985
+ 3978 3986
+ 3977 3985
= 3988 3968
+ 54 1
= 3990 54
* 54 140
* 54 728
+ 3993 1
+ 3980 3994
+ 3992 3995
+ 3979 3996
+ 934 3997
* 1 728
+ 3999 54
+ 3980 4000
+ 3962 4001
+ 3979 4002
+ 3790 4003
+ 3998 4004
+ 3993 54
+ 3980 4006
+ 3992 4007
+ 3979 4008
+ 3790 4009
= 4005 4010
+ 58 3998
+ 51 4004
+ 4012 4013
+ 58 4010
= 4014 4015
imp 4011 4016
imp 3991 4017
* 54 1060
+ 4019 1
+ 3999 4020
+ 3963 4021
+ 3962 4022
+ 3979 4023
* 1 1060
+ 4025 54
+ 3999 4026
+ 3980 4027
+ 3962 4028
+ 3807 4029
+ 4024 4030
= 4031 8
+ 58 4024
+ 51 4030
+ 4033 4034
+ 58 8
= 4035 4036
imp 4032 4037
imp 3991 4038
all 4039
= 3990 20
* 54 1079
+ 4042 1
+ 4025 4043
+ 3993 4044
+ 3980 4045
+ 3962 4046
* 1 1079
+ 4048 54
+ 4025 4049
+ 3999 4050
+ 3980 4051
+ 3992 4052
+ 4047 4053
= 4054 8
+ 58 4047
+ 51 4053
+ 4056 4057
= 4058 348
imp 4055 4059
imp 4041 4060
all 4061
all 4062
* 54 1096
+ 4064 1
+ 4048 4065
+ 4019 4066
+ 3999 4067
+ 3980 4068
+ 4069 125
= 4070 8
+ 58 4069
+ 51 125
+ 4072 4073
= 4074 348
imp 4071 4075
imp 4041 4076
all 4077
all 4078
all 4079
+ 58 140
+ 4081 4073
= 4082 348
imp 944 4083
imp 4041 4084
all 4085
all 4086
all 4087
all 4088
+ 54 436
= 4090 20
+ 4081 947
= 4092 348
imp 944 4093
imp 4091 4094
all 4095
all 4096
all 4097
all 4098
all 4099
spec 957 54 1577
spec 4100 1 4101
spec 4089 3977 4102
spec 4080 3985 4103
spec 4063 54 4104
spec 4040 3968 4105
spec 4018 0 4106
spec 3 54 1577
mp 3991 4107 4108
+ 3976 3984
= 4110 3967
+ 1 54
= 4112 54
+ 3997 4003
= 4114 4009
+ 51 3997
+ 58 4003
+ 4116 4117
+ 58 4009
= 4118 4119
imp 4115 4120
imp 4113 4121
+ 4023 4029
= 4123 8
+ 51 4023
+ 58 4029
+ 4125 4126
= 4127 4036
imp 4124 4128
imp 4113 4129
all 4130
= 4112 20
+ 4046 4052
= 4133 8
+ 51 4046
+ 58 4052
+ 4135 4136
= 4137 348
imp 4134 4138
imp 4132 4139
all 4140
all 4141
+ 4068 125
= 4143 8
+ 51 4068
+ 58 125
+ 4145 4146
= 4147 348
imp 4144 4148
imp 4132 4149
all 4150
all 4151
all 4152
+ 51 140
+ 4154 4146
= 4155 348
imp 944 4156
imp 4132 4157
all 4158
all 4159
all 4160
all 4161
+ 1 436
= 4163 20
+ 4154 947
= 4165 348
imp 944 4166
imp 4164 4167
all 4168
all 4169
all 4170
all 4171
all 4172
spec 957 1 1577
spec 4173 54 4174
spec 4162 3976 4175
spec 4153 3984 4176
spec 4142 54 4177
spec 4131 3967 4178
spec 4122 8 4179
spec 6 54 1577
mp 4113 4180 4181
+ 3975 3983
= 4183 3966
+ 1 1
= 4185 1
+ 3996 4002
= 4187 4008
+ 51 3996
+ 51 4002
+ 4189 4190
+ 51 4008
= 4191 4192
imp 4188 4193
imp 4186 4194
+ 4022 4028
= 4196 8
+ 51 4022
+ 51 4028
+ 4198 4199
+ 51 8
= 4200 4201
imp 4197 4202
imp 4186 4203
all 4204
= 4185 20
+ 4045 4051
= 4207 8
+ 51 4045
+ 51 4051
+ 4209 4210
= 4211 348
imp 4208 4212
imp 4206 4213
all 4214
all 4215
+ 4067 125
= 4217 8
+ 51 4067
+ 4219 4073
= 4220 348
imp 4218 4221
imp 4206 4222
all 4223
all 4224
all 4225
+ 4154 4073
= 4227 348
imp 944 4228
imp 4206 4229
all 4230
all 4231
all 4232
all 4233
spec 4173 1 4174
spec 4234 3975 4235
spec 4226 3983 4236
spec 4216 1 4237
spec 4205 3966 4238
spec 4195 20 4239
spec 3 1 1577
mp 4186 4240 4241
+ 3974 3982
= 4243 3965
+ 3995 4001
= 4245 4007
+ 58 3995
+ 51 4001
+ 4247 4248
+ 58 4007
= 4249 4250
imp 4246 4251
imp 3991 4252
+ 4021 4027
= 4254 8
+ 58 4021
+ 51 4027
+ 4256 4257
= 4258 4036
imp 4255 4259
imp 3991 4260
all 4261
+ 4044 4050
= 4263 8
+ 58 4044
+ 51 4050
+ 4265 4266
= 4267 348
imp 4264 4268
imp 4041 4269
all 4270
all 4271
+ 4066 125
= 4273 8
+ 58 4066
+ 4275 4073
= 4276 348
imp 4274 4277
imp 4041 4278
all 4279
all 4280
all 4281
spec 4089 3974 4102
spec 4282 3982 4283
spec 4272 54 4284
spec 4262 3965 4285
spec 4253 125 4286
mp 3991 4287 4108
+ 3973 3981
= 4289 3964
+ 3994 4000
= 4291 4006
+ 51 3994
+ 51 4000
+ 4293 4294
+ 51 4006
= 4295 4296
imp 4292 4297
imp 4186 4298
+ 4020 4026
= 4300 8
+ 51 4020
+ 51 4026
+ 4302 4303
= 4304 4201
imp 4301 4305
imp 4186 4306
all 4307
+ 4043 4049
= 4309 8
+ 51 4043
+ 51 4049
+ 4311 4312
= 4313 348
imp 4310 4314
imp 4206 4315
all 4316
all 4317
+ 4065 125
= 4319 8
+ 51 4065
+ 4321 4073
= 4322 348
imp 4320 4323
imp 4206 4324
all 4325
all 4326
all 4327
spec 4234 3973 4235
spec 4328 3981 4329
spec 4318 1 4330
spec 4308 3964 4331
spec 4299 140 4332
mp 4186 4333 4241
+ 58 1
+ 51 54
+ 4335 4336
+ 58 54
= 4337 4338
imp 4113 4339
imp 3991 4340
= 4112 8
= 4337 4036
imp 4342 4343
imp 3991 4344
all 4345
= 4337 348
imp 4342 4347
imp 4041 4348
all 4349
all 4350
= 1387 8
+ 4335 4073
= 4353 348
imp 4352 4354
imp 4041 4355
all 4356
all 4357
all 4358
spec 4089 1 4102
spec 4359 54 4360
spec 4351 54 4361
spec 4346 54 4362
spec 4341 436 4363
mp 3991 4364 4108
mp 4113 4365 4181
mp 4290 4334 4366
mp 4244 4288 4367
mp 4184 4242 4368
mp 4111 4182 4369
mp 3989 4109 4370
= 9 3986
= 3951 3978
+ 3772 3998
= 3902 4374
= 181 0
+ 4374 0
= 3903 4377
imp 4376 4378
imp 4375 4379
= 3918 8
= 275 0
= 3919 11
imp 4382 4383
imp 4381 4384
all 4385
+ 125 728
+ 4387 1079
= 4388 8
+ 4388 20
= 4390 11
imp 613 4391
imp 4389 4392
all 4393
all 4394
spec 930 3951 1577
spec 4395 9 4396
spec 4386 3978 4397
spec 4380 3986 4398
= 3902 0
+ 3980 1
+ 3962 4401
+ 3807 4402
+ 934 4403
+ 3972 4404
+ 58 4405
+ 3979 3974
+ 934 4407
+ 3972 4408
+ 51 4409
+ 4406 4410
+ 4405 4409
= 4412 3977
+ 3999 1
+ 3980 4414
+ 3992 4415
+ 3979 4416
+ 934 4417
+ 3962 3995
+ 3979 4419
+ 934 4420
+ 4418 4421
= 4422 3998
+ 58 4418
+ 51 4421
+ 4424 4425
= 4426 4012
imp 4423 4427
imp 3991 4428
+ 4025 1
+ 3999 4430
+ 3963 4431
+ 3962 4432
+ 3979 4433
+ 3980 4021
+ 3962 4435
+ 3979 4436
+ 4434 4437
= 4438 8
+ 58 4434
+ 51 4437
+ 4440 4441
= 4442 4036
imp 4439 4443
imp 3991 4444
all 4445
+ 4048 1
+ 4025 4447
+ 3993 4448
+ 3980 4449
+ 3962 4450
+ 3999 4044
+ 3980 4452
+ 3962 4453
+ 4451 4454
= 4455 8
+ 58 4451
+ 51 4454
+ 4457 4458
= 4459 348
imp 4456 4460
imp 4041 4461
all 4462
all 4463
* 1 1096
+ 4465 1
+ 4048 4466
+ 4019 4467
+ 3999 4468
+ 3980 4469
+ 4470 125
= 4471 8
+ 58 4470
+ 4473 4073
= 4474 348
imp 4472 4475
imp 4041 4476
all 4477
all 4478
all 4479
spec 4089 4405 4102
spec 4480 4409 4481
spec 4464 54 4482
spec 4446 3977 4483
spec 4429 0 4484
mp 3991 4485 4108
+ 4404 4408
= 4487 3976
+ 4417 4420
= 4489 3997
+ 51 4417
+ 51 4420
+ 4491 4492
= 4493 4116
imp 4490 4494
imp 4186 4495
+ 4433 4436
= 4497 8
+ 51 4433
+ 51 4436
+ 4499 4500
= 4501 4201
imp 4498 4502
imp 4186 4503
all 4504
+ 4450 4453
= 4506 8
+ 51 4450
+ 51 4453
+ 4508 4509
= 4510 348
imp 4507 4511
imp 4206 4512
all 4513
all 4514
+ 4469 125
= 4516 8
+ 51 4469
+ 4518 4073
= 4519 348
imp 4517 4520
imp 4206 4521
all 4522
all 4523
all 4524
spec 4234 4404 4235
spec 4525 4408 4526
spec 4515 1 4527
spec 4505 3976 4528
spec 4496 8 4529
mp 4186 4530 4241
+ 4403 4407
= 4532 3975
+ 4416 4419
= 4534 3996
+ 51 4416
+ 51 4419
+ 4536 4537
= 4538 4189
imp 4535 4539
imp 4186 4540
+ 4432 4435
= 4542 8
+ 51 4432
+ 51 4435
+ 4544 4545
= 4546 4201
imp 4543 4547
imp 4186 4548
all 4549
+ 4449 4452
= 4551 8
+ 51 4449
+ 51 4452
+ 4553 4554
= 4555 348
imp 4552 4556
imp 4206 4557
all 4558
all 4559
+ 4468 125
= 4561 8
+ 51 4468
+ 4563 4073
= 4564 348
imp 4562 4565
imp 4206 4566
all 4567
all 4568
all 4569
spec 4234 4403 4235
spec 4570 4407 4571
spec 4560 1 4572
spec 4550 3975 4573
spec 4541 20 4574
mp 4186 4575 4241
+ 4402 3974
= 4577 3974
+ 4415 3995
= 4579 3995
+ 58 4415
+ 51 3995
+ 4581 4582
= 4583 4247
imp 4580 4584
imp 3991 4585
+ 4431 4021
= 4587 8
+ 58 4431
+ 51 4021
+ 4589 4590
= 4591 4036
imp 4588 4592
imp 3991 4593
all 4594
+ 4448 4044
= 4596 8
+ 58 4448
+ 51 4044
+ 4598 4599
= 4600 348
imp 4597 4601
imp 4041 4602
all 4603
all 4604
+ 4467 125
= 4606 8
+ 58 4467
+ 4608 4073
= 4609 348
imp 4607 4610
imp 4041 4611
all 4612
all 4613
all 4614
spec 4089 4402 4102
spec 4615 3974 4616
spec 4605 54 4617
spec 4595 3974 4618
spec 4586 125 4619
mp 3991 4620 4108
+ 4401 3973
= 4622 3973
+ 4414 3994
= 4624 3994
+ 51 4414
+ 4626 4293
= 4627 4293
imp 4625 4628
imp 4186 4629
+ 4430 4020
= 4631 8
+ 51 4430
+ 4633 4302
= 4634 4201
imp 4632 4635
imp 4186 4636
all 4637
+ 4447 4043
= 4639 8
+ 51 4447
+ 4641 4311
= 4642 348
imp 4640 4643
imp 4206 4644
all 4645
all 4646
+ 4466 125
= 4648 8
+ 51 4466
+ 4650 4073
= 4651 348
imp 4649 4652
imp 4206 4653
all 4654
all 4655
all 4656
spec 4234 4401 4235
spec 4657 3973 4658
spec 4647 1 4659
spec 4638 3973 4660
spec 4630 140 4661
mp 4186 4662 4241
+ 51 1
+ 4664 4335
= 4665 4335
imp 4186 4666
imp 4113 4667
= 4185 8
= 4665 4036
imp 4669 4670
imp 4113 4671
all 4672
= 4665 348
imp 4669 4674
imp 4132 4675
all 4676
all 4677
+ 4664 4146
= 4679 348
imp 4352 4680
imp 4132 4681
all 4682
all 4683
all 4684
spec 4162 1 4175
spec 4685 1 4686
spec 4678 54 4687
spec 4673 1 4688
spec 4668 436 4689
mp 4113 4690 4181
mp 4186 4691 4241
mp 4623 4663 4692
mp 4578 4621 4693
mp 4533 4576 4694
mp 4488 4531 4695
mp 4413 4486 4696
= 436 4410
= 3950 4406
+ 3772 4418
= 3901 4700
+ 4700 0
= 3902 4702
imp 3868 4703
imp 4701 4704
= 3917 8
= 1060 0
= 3918 11
imp 4707 4708
imp 4706 4709
all 4710
= 4387 8
+ 4387 20
= 4713 11
imp 613 4714
imp 4712 4715
all 4716
all 4717
spec 930 3950 1577
spec 4718 436 4719
spec 4711 4406 4720
spec 4705 4410 4721
= 3901 0
+ 3979 4402
+ 934 4724
+ 3972 4725
+ 58 4726
+ 51 4405
+ 4727 4728
+ 4726 4405
= 4730 4405
+ 3962 4415
+ 3979 4732
+ 934 4733
+ 4734 4418
= 4735 4418
+ 58 4734
+ 51 4418
+ 4737 4738
= 4739 4424
imp 4736 4740
imp 3991 4741
+ 3980 4431
+ 3962 4743
+ 3979 4744
+ 4745 4434
= 4746 8
+ 58 4745
+ 51 4434
+ 4748 4749
= 4750 4036
imp 4747 4751
imp 3991 4752
all 4753
+ 3999 4448
+ 3980 4755
+ 3962 4756
+ 4757 4451
= 4758 8
+ 58 4757
+ 51 4451
+ 4760 4761
= 4762 348
imp 4759 4763
imp 4041 4764
all 4765
all 4766
+ 4025 4467
+ 3999 4768
+ 3980 4769
+ 4770 125
= 4771 8
+ 58 4770
+ 4773 4073
= 4774 348
imp 4772 4775
imp 4041 4776
all 4777
all 4778
all 4779
spec 4089 4726 4102
spec 4780 4405 4781
spec 4767 54 4782
spec 4754 4405 4783
spec 4742 0 4784
mp 3991 4785 4108
+ 4725 4404
= 4787 4404
+ 4733 4417
= 4789 4417
+ 51 4733
+ 4791 4491
= 4792 4491
imp 4790 4793
imp 4186 4794
+ 4744 4433
= 4796 8
+ 51 4744
+ 4798 4499
= 4799 4201
imp 4797 4800
imp 4186 4801
all 4802
+ 4756 4450
= 4804 8
+ 51 4756
+ 4806 4508
= 4807 348
imp 4805 4808
imp 4206 4809
all 4810
all 4811
+ 4769 125
= 4813 8
+ 51 4769
+ 4815 4073
= 4816 348
imp 4814 4817
imp 4206 4818
all 4819
all 4820
all 4821
spec 4234 4725 4235
spec 4822 4404 4823
spec 4812 1 4824
spec 4803 4404 4825
spec 4795 8 4826
mp 4186 4827 4241
+ 4724 4403
= 4829 4403
+ 4732 4416
= 4831 4416
+ 51 4732
+ 4833 4536
= 4834 4536
imp 4832 4835
imp 4186 4836
+ 4743 4432
= 4838 8
+ 51 4743
+ 4840 4544
= 4841 4201
imp 4839 4842
imp 4186 4843
all 4844
+ 4755 4449
= 4846 8
+ 51 4755
+ 4848 4553
= 4849 348
imp 4847 4850
imp 4206 4851
all 4852
all 4853
+ 4768 125
= 4855 8
+ 51 4768
+ 4857 4073
= 4858 348
imp 4856 4859
imp 4206 4860
all 4861
all 4862
all 4863
spec 4234 4724 4235
spec 4864 4403 4865
spec 4854 1 4866
spec 4845 4403 4867
spec 4837 20 4868
mp 4186 4869 4241
+ 4402 4402
= 4871 4402
+ 4415 4415
= 4873 4415
+ 51 4415
+ 4875 4581
= 4876 4581
imp 4874 4877
imp 4113 4878
+ 4431 4431
= 4880 8
+ 51 4431
+ 4882 4589
= 4883 4036
imp 4881 4884
imp 4113 4885
all 4886
+ 4448 4448
= 4888 8
+ 51 4448
+ 4890 4598
= 4891 348
imp 4889 4892
imp 4132 4893
all 4894
all 4895
+ 51 4467
+ 4897 4146
= 4898 348
imp 4607 4899
imp 4132 4900
all 4901
all 4902
all 4903
spec 4162 4402 4175
spec 4904 4402 4905
spec 4896 54 4906
spec 4887 4402 4907
spec 4879 125 4908
mp 4113 4909 4181
+ 4401 4401
= 4911 4401
+ 4414 4414
= 4913 4414
+ 4626 4626
= 4915 4626
imp 4914 4916
imp 4186 4917
+ 4430 4430
= 4919 8
+ 4633 4633
= 4921 4201
imp 4920 4922
imp 4186 4923
all 4924
+ 4447 4447
= 4926 8
+ 4641 4641
= 4928 348
imp 4927 4929
imp 4206 4930
all 4931
all 4932
spec 4657 4401 4658
spec 4933 1 4934
spec 4925 4401 4935
spec 4918 140 4936
mp 4186 4937 4241
+ 4664 4664
= 4939 4664
imp 4186 4940
imp 4186 4941
= 4939 4201
imp 4669 4943
imp 4186 4944
all 4945
= 4939 348
imp 4669 4947
imp 4206 4948
all 4949
all 4950
+ 4664 4073
= 4952 348
imp 4352 4953
imp 4206 4954
all 4955
all 4956
all 4957
spec 4234 1 4235
spec 4958 1 4959
spec 4951 1 4960
spec 4946 1 4961
spec 4942 436 4962
mp 4186 4963 4241
mp 4186 4964 4241
mp 4912 4938 4965
mp 4872 4910 4966
mp 4830 4870 4967
mp 4788 4828 4968
mp 4731 4786 4969
= 125 4728
= 0 4727
+ 3772 4734
= 8 4973
= 140 0
+ 4973 0
= 3901 4976
imp 4975 4977
imp 4974 4978
= 436 0
= 3917 11
imp 4980 4981
imp 40 4982
all 4983
spec 930 0 1577
spec 929 125 4985
spec 4984 4727 4986
spec 4979 4728 4987
= 0 4973
= 4973 0
add0 0
law 4991
+ 0 4726
+ 8 4734
= 4994 11
= 4734 0
add0 1
law 4997
+ 1 4725
+ 1 4733
= 5000 5
= 4733 0
+ 1 4724
+ 1 4732
= 5004 5
= 4732 0
+ 1 4402
+ 1 4415
= 5008 5
= 4415 0
+ 1 4401
+ 1 4414
= 5012 5
= 4414 0
= 4414 2
spec 52 436 1577
refl 4401
law 5017
subst 5015 3980 1 5016 5018
subst 5014 4185 1 4998 5019
refl 5011
law 5021
subst 5013 4401 1 5020 5022
+ 0 4414
= 4415 5024
spec 52 140 1577
refl 4402
law 5027
subst 5025 3962 1 5026 5028
subst 5010 5011 4185 5023 5029
subst 5010 4185 1 4998 5030
refl 5007
law 5032
subst 5009 4402 1 5031 5033
+ 0 4415
= 4732 5035
spec 52 125 1577
refl 4724
law 5038
subst 5036 3979 1 5037 5039
subst 5006 5007 4185 5034 5040
subst 5006 4185 1 4998 5041
refl 5003
law 5043
subst 5005 4724 1 5042 5044
+ 0 4732
= 4733 5046
spec 52 20 1577
refl 4725
law 5049
subst 5047 934 1 5048 5050
subst 5002 5003 4185 5045 5051
subst 5002 4185 1 4998 5052
refl 4999
law 5054
subst 5001 4725 1 5053 5055
+ 0 4733
= 4734 5057
spec 52 8 1577
refl 4726
law 5060
subst 5058 3972 1 5059 5061
subst 4996 4999 4185 5056 5062
subst 4996 4185 1 4998 5063
refl 4993
law 5065
subst 4995 4726 1 5064 5066
+ 0 4734
= 4973 5068
spec 59 0 1577
refl 4727
law 5071
subst 5069 58 0 5070 5072
subst 4990 4993 2 5067 5073
subst 4990 2 0 4992 5074
subst 4989 4727 0 5075 5072
mp 4972 4988 5076
+ 3972 4418
= 0 5078
= 5078 0
spec 6 125 1577
+ 1 4405
+ 1 4418
= 5083 5
= 4418 0
+ 1 4404
+ 1 4417
= 5087 5
= 4417 0
+ 1 4403
+ 1 4416
= 5091 5
= 4416 0
add0 125
law 5094
+ 125 4402
+ 140 4415
= 5097 141
refl 5096
law 5099
subst 5098 4402 1 5031 5100
= 4416 5035
spec 59 125 1577
refl 4403
law 5104
subst 5102 3807 125 5103 5105
subst 5093 5096 1383 5101 5106
subst 5093 1383 125 5095 5107
refl 5090
law 5109
subst 5092 4403 125 5108 5110
+ 0 4416
= 4417 5112
refl 4404
law 5114
subst 5113 934 1 5048 5115
subst 5089 5090 1387 5111 5116
subst 5089 1387 125 5081 5117
refl 5086
law 5119
subst 5088 4404 125 5118 5120
+ 0 4417
= 4418 5122
refl 4405
law 5124
subst 5123 3972 1 5059 5125
subst 5085 5086 1387 5121 5126
subst 5085 1387 125 5081 5127
refl 5082
law 5129
subst 5084 4405 125 5128 5130
+ 0 4418
= 5078 5132
spec 52 0 1577
refl 4728
law 5135
subst 5133 51 1 5134 5136
subst 5080 5082 1387 5131 5137
subst 5080 1387 125 5081 5138
subst 5079 4728 125 5139 5136
mp 4971 5077 5140
subst 4723 4729 4406 4970 5141
mp 4699 4722 5142
+ 3972 4421
= 0 5144
= 5144 0
spec 6 436 1577
+ 1 4409
+ 1 4421
= 5149 5
= 4421 0
+ 1 4408
+ 1 4420
= 5153 5
= 4420 0
+ 1 4407
+ 1 4419
= 5157 5
= 4419 0
+ 1 3974
+ 1 3995
= 5161 5
= 3995 0
+ 1 3973
+ 1 3994
= 5165 5
= 3994 0
+ 436 1
add0 436
law 5169
= 3994 2
spec 59 436 1577
refl 3973
law 5173
subst 5171 3963 436 5172 5174
subst 5167 5168 436 5170 5175
refl 5164
law 5177
subst 5166 3973 436 5176 5178
+ 0 3994
= 3995 5180
refl 3974
law 5182
subst 5181 3962 1 5026 5183
subst 5163 5164 4163 5179 5184
subst 5163 4163 436 5147 5185
refl 5160
law 5187
subst 5162 3974 436 5186 5188
+ 0 3995
= 4419 5190
refl 4407
law 5192
subst 5191 3979 1 5037 5193
subst 5159 5160 4163 5189 5194
subst 5159 4163 436 5147 5195
refl 5156
law 5197
subst 5158 4407 436 5196 5198
+ 0 4419
= 4420 5200
refl 4408
law 5202
subst 5201 934 1 5048 5203
subst 5155 5156 4163 5199 5204
subst 5155 4163 436 5147 5205
refl 5152
law 5207
subst 5154 4408 436 5206 5208
+ 0 4420
= 4421 5210
refl 4409
law 5212
subst 5211 3972 1 5059 5213
subst 5151 5152 4163 5209 5214
subst 5151 4163 436 5147 5215
refl 5148
law 5217
subst 5150 4409 436 5216 5218
+ 0 4421
= 5144 5220
refl 4410
law 5222
subst 5221 51 1 5134 5223
subst 5146 5148 4163 5219 5224
subst 5146 4163 436 5147 5225
subst 5145 4410 436 5226 5223
mp 4698 5143 5227
subst 4400 4411 3978 4697 5228
mp 4373 4399 5229
+ 54 8
+ 54 20
= 5232 0
+ 3972 3984
+ 51 5234
+ 3772 4725
+ 51 5236
+ 5235 5237
+ 5234 5236
= 5239 3985
+ 934 4003
+ 3790 4733
+ 5241 5242
= 5243 4004
+ 51 5241
+ 51 5242
+ 5245 5246
= 5247 4013
imp 5244 5248
imp 4186 5249
+ 3979 4029
+ 3807 4744
+ 5251 5252
= 5253 8
+ 51 5251
+ 51 5252
+ 5255 5256
= 5257 4201
imp 5254 5258
imp 4186 5259
all 5260
+ 3962 4052
+ 3992 4756
+ 5262 5263
= 5264 8
+ 51 5262
+ 51 5263
+ 5266 5267
= 5268 348
imp 5265 5269
imp 4206 5270
all 5271
all 5272
+ 4465 54
+ 4048 5274
+ 4025 5275
+ 3999 5276
+ 3980 5277
+ 5278 125
= 5279 8
+ 51 5278
+ 5281 4073
= 5282 348
imp 5280 5283
imp 4206 5284
all 5285
all 5286
all 5287
spec 4234 5234 4235
spec 5288 5236 5289
spec 5273 1 5290
spec 5261 3985 5291
spec 5250 0 5292
mp 4186 5293 4241
+ 3984 4725
= 5295 3984
+ 4003 4733
= 5297 4003
+ 51 4003
+ 58 4733
+ 5299 5300
= 5301 4117
imp 5298 5302
imp 4113 5303
+ 4029 4744
= 5305 8
+ 51 4029
+ 58 4744
+ 5307 5308
= 5309 4036
imp 5306 5310
imp 4113 5311
all 5312
+ 4052 4756
= 5314 8
+ 51 4052
+ 58 4756
+ 5316 5317
= 5318 348
imp 5315 5319
imp 4132 5320
all 5321
all 5322
+ 5277 125
= 5324 8
+ 51 5277
+ 5326 4146
= 5327 348
imp 5325 5328
imp 4132 5329
all 5330
all 5331
all 5332
spec 4162 3984 4175
spec 5333 4725 5334
spec 5323 54 5335
spec 5313 3984 5336
spec 5304 8 5337
mp 4113 5338 4181
+ 3983 4724
= 5340 3983
+ 4002 4732
= 5342 4002
+ 4190 4833
= 5344 4190
imp 5343 5345
imp 4186 5346
+ 4028 4743
= 5348 8
+ 4199 4840
= 5350 4201
imp 5349 5351
imp 4186 5352
all 5353
+ 4051 4755
= 5355 8
+ 4210 4848
= 5357 348
imp 5356 5358
imp 4206 5359
all 5360
all 5361
+ 5276 125
= 5363 8
+ 51 5276
+ 5365 4073
= 5366 348
imp 5364 5367
imp 4206 5368
all 5369
all 5370
all 5371
spec 4234 3983 4235
spec 5372 4724 5373
spec 5362 1 5374
spec 5354 3983 5375
spec 5347 20 5376
mp 4186 5377 4241
+ 3982 4402
= 5379 3982
+ 4001 4415
= 5381 4001
+ 4248 4875
= 5383 4248
imp 5382 5384
imp 4186 5385
+ 4027 4431
= 5387 8
+ 4257 4882
= 5389 4201
imp 5388 5390
imp 4186 5391
all 5392
+ 4050 4448
= 5394 8
+ 4266 4890
= 5396 348
imp 5395 5397
imp 4206 5398
all 5399
all 5400
+ 5275 125
= 5402 8
+ 51 5275
+ 5404 4073
= 5405 348
imp 5403 5406
imp 4206 5407
all 5408
all 5409
all 5410
spec 4234 3982 4235
spec 5411 4402 5412
spec 5401 1 5413
spec 5393 3982 5414
spec 5386 125 5415
mp 4186 5416 4241
+ 3981 4401
= 5418 3981
+ 4000 4414
= 5420 4000
+ 4294 4626
= 5422 4294
imp 5421 5423
imp 4186 5424
+ 4026 4430
= 5426 8
+ 4303 4633
= 5428 4201
imp 5427 5429
imp 4186 5430
all 5431
+ 4049 4447
= 5433 8
+ 4312 4641
= 5435 348
imp 5434 5436
imp 4206 5437
all 5438
all 5439
+ 5274 125
= 5441 8
+ 51 5274
+ 5443 4073
= 5444 348
imp 5442 5445
imp 4206 5446
all 5447
all 5448
all 5449
spec 4234 3981 4235
spec 5450 4401 5451
spec 5440 1 5452
spec 5432 3981 5453
spec 5425 140 5454
mp 4186 5455 4241
+ 4336 4664
= 5457 4336
imp 3991 5458
imp 4186 5459
= 3990 8
= 5457 4201
imp 5461 5462
imp 4186 5463
all 5464
= 5457 348
imp 5461 5466
imp 4206 5467
all 5468
all 5469
+ 54 125
= 5471 8
+ 4336 4073
= 5473 348
imp 5472 5474
imp 4206 5475
all 5476
all 5477
all 5478
spec 4234 54 4235
spec 5479 1 5480
spec 5470 1 5481
spec 5465 54 5482
spec 5460 436 5483
mp 4186 5484 4241
mp 3991 5485 4108
mp 5419 5456 5486
mp 5380 5417 5487
mp 5341 5378 5488
mp 5296 5339 5489
mp 5240 5294 5490
= 8 5237
= 54 5235
+ 3972 5241
= 54 5494
+ 5494 0
= 5232 5496
imp 613 5497
imp 5495 5498
= 54 8
= 125 0
= 5471 11
imp 5501 5502
imp 5500 5503
all 5504
= 5232 11
imp 613 5506
imp 5500 5507
all 5508
all 5509
spec 930 54 1577
spec 5510 8 5511
spec 5505 5235 5512
spec 5499 5237 5513
= 54 5234
= 54 0
+ 3972 0
= 54 5517
imp 5516 5518
spec 939 0 1577
spec 938 54 5520
spec 5519 5234 5521
= 54 3984
= 54 935
imp 5516 5524
+ 3979 0
= 8 5526
imp 117 5527
all 5528
spec 939 8 1577
spec 5529 54 5530
spec 5525 3984 5531
= 54 3983
= 54 5526
imp 5516 5534
+ 3962 0
= 8 5536
imp 117 5537
all 5538
spec 939 20 1577
spec 5539 54 5540
spec 5535 3983 5541
= 54 3982
= 54 5536
imp 5516 5544
+ 3980 0
= 8 5546
imp 117 5547
all 5548
spec 939 125 1577
spec 5549 54 5550
spec 5545 3982 5551
= 54 3981
= 54 5546
imp 5516 5554
+ 3999 0
= 8 5556
imp 117 5557
all 5558
spec 939 140 1577
spec 5559 54 5560
spec 5555 3981 5561
= 54 54
= 54 5556
imp 5516 5564
+ 4025 0
= 8 5566
imp 117 5567
all 5568
spec 939 436 1577
spec 5569 54 5570
spec 5565 54 5571
refl 54
law 5573
mp 5563 5572 5574
mp 5553 5562 5575
mp 5543 5552 5576
mp 5533 5542 5577
mp 5523 5532 5578
mp 5515 5522 5579
mp 5493 5514 5580
+ 3972 5242
= 0 5582
= 5582 0
+ 1 8
spec 6 8 1577
+ 1 5236
+ 1 5242
= 5588 5
= 5242 0
+ 8 1
add0 8
law 5592
+ 8 4725
+ 20 4733
= 5595 28
refl 5594
law 5597
subst 5596 4725 1 5053 5598
= 5242 5057
spec 59 8 1577
refl 5236
law 5602
subst 5600 3772 8 5601 5603
subst 5590 5594 5591 5599 5604
subst 5590 5591 8 5593 5605
refl 5587
law 5607
subst 5589 5236 8 5606 5608
+ 0 5242
= 5582 5610
refl 5237
law 5612
subst 5611 51 1 5134 5613
subst 5584 5587 5585 5609 5614
subst 5584 5585 8 5586 5615
subst 5583 5237 8 5616 5613
mp 5492 5581 5617
subst 5233 5238 3986 5491 5618
spec 932 8 1577
subst 4376 5231 3986 5619 5620
mp 4372 5230 5621
subst 3971 3987 3969 4371 5622
refl 3952
law 5624
subst 3970 3952 3969 5623 5625
+ 51 4726
+ 3969 5627
+ 3968 4726
= 5629 3968
+ 4010 4734
= 5631 4010
+ 51 4734
+ 4015 5633
= 5634 4015
imp 5632 5635
imp 3991 5636
+ 4019 54
+ 3999 5638
+ 3963 5639
+ 3962 5640
+ 3807 5641
+ 5642 4745
= 5643 8
+ 58 5642
+ 51 4745
+ 5645 5646
= 5647 4036
imp 5644 5648
imp 3991 5649
all 5650
+ 4042 54
+ 4025 5652
+ 3993 5653
+ 3980 5654
+ 3992 5655
+ 5656 4757
= 5657 8
+ 58 5656
+ 51 4757
+ 5659 5660
= 5661 348
imp 5658 5662
imp 4041 5663
all 5664
all 5665
+ 4064 54
+ 4048 5667
+ 4019 5668
+ 3999 5669
+ 3963 5670
+ 5671 125
= 5672 8
+ 58 5671
+ 5674 4073
= 5675 348
imp 5673 5676
imp 4041 5677
all 5678
all 5679
all 5680
spec 4089 3968 4102
spec 5681 4726 5682
spec 5666 54 5683
spec 5651 3968 5684
spec 5637 0 5685
mp 3991 5686 4108
+ 3967 4725
= 5688 3967
+ 4009 4733
= 5690 4009
+ 4119 4791
= 5692 4119
imp 5691 5693
imp 3991 5694
+ 5641 4744
= 5696 8
+ 58 5641
+ 5698 4798
= 5699 4036
imp 5697 5700
imp 3991 5701
all 5702
+ 5655 4756
= 5704 8
+ 58 5655
+ 5706 4806
= 5707 348
imp 5705 5708
imp 4041 5709
all 5710
all 5711
+ 5670 125
= 5713 8
+ 58 5670
+ 5715 4073
= 5716 348
imp 5714 5717
imp 4041 5718
all 5719
all 5720
all 5721
spec 4089 3967 4102
spec 5722 4725 5723
spec 5712 54 5724
spec 5703 3967 5725
spec 5695 8 5726
mp 3991 5727 4108
+ 3966 4724
= 5729 3966
+ 4008 4732
= 5731 4008
+ 4192 4833
= 5733 4192
imp 5732 5734
imp 4186 5735
+ 5640 4743
= 5737 8
+ 51 5640
+ 5739 4840
= 5740 4201
imp 5738 5741
imp 4186 5742
all 5743
+ 5654 4755
= 5745 8
+ 51 5654
+ 5747 4848
= 5748 348
imp 5746 5749
imp 4206 5750
all 5751
all 5752
+ 5669 125
= 5754 8
+ 51 5669
+ 5756 4073
= 5757 348
imp 5755 5758
imp 4206 5759
all 5760
all 5761
all 5762
spec 4234 3966 4235
spec 5763 4724 5764
spec 5753 1 5765
spec 5744 3966 5766
spec 5736 20 5767
mp 4186 5768 4241
+ 3965 4402
= 5770 3965
+ 4007 4415
= 5772 4007
+ 4250 4875
= 5774 4250
imp 5773 5775
imp 3991 5776
+ 5639 4431
= 5778 8
+ 58 5639
+ 5780 4882
= 5781 4036
imp 5779 5782
imp 3991 5783
all 5784
+ 5653 4448
= 5786 8
+ 58 5653
+ 5788 4890
= 5789 348
imp 5787 5790
imp 4041 5791
all 5792
all 5793
+ 5668 125
= 5795 8
+ 58 5668
+ 5797 4073
= 5798 348
imp 5796 5799
imp 4041 5800
all 5801
all 5802
all 5803
spec 4089 3965 4102
spec 5804 4402 5805
spec 5794 54 5806
spec 5785 3965 5807
spec 5777 125 5808
mp 3991 5809 4108
+ 3964 4401
= 5811 3964
+ 4006 4414
= 5813 4006
+ 4296 4626
= 5815 4296
imp 5814 5816
imp 4186 5817
+ 5638 4430
= 5819 8
+ 51 5638
+ 5821 4633
= 5822 4201
imp 5820 5823
imp 4186 5824
all 5825
+ 5652 4447
= 5827 8
+ 51 5652
+ 5829 4641
= 5830 348
imp 5828 5831
imp 4206 5832
all 5833
all 5834
+ 5667 125
= 5836 8
+ 51 5667
+ 5838 4073
= 5839 348
imp 5837 5840
imp 4206 5841
all 5842
all 5843
all 5844
spec 4234 3964 4235
spec 5845 4401 5846
spec 5835 1 5847
spec 5826 3964 5848
spec 5818 140 5849
mp 4186 5850 4241
+ 4338 4664
= 5852 4338
imp 3991 5853
imp 3991 5854
= 5852 4036
imp 5461 5856
imp 3991 5857
all 5858
= 5852 348
imp 5461 5860
imp 4041 5861
all 5862
all 5863
+ 4338 4073
= 5865 348
imp 5472 5866
imp 4041 5867
all 5868
all 5869
all 5870
spec 4089 54 4102
spec 5871 1 5872
spec 5864 54 5873
spec 5859 54 5874
spec 5855 436 5875
mp 3991 5876 4108
mp 3991 5877 4108
mp 5812 5851 5878
mp 5771 5810 5879
mp 5730 5769 5880
mp 5689 5728 5881
mp 5630 5687 5882
= 1 5627
= 3953 3969
+ 3772 4010
= 3892 5886
= 1 0
+ 5886 0
= 3960 5889
imp 5888 5890
imp 5887 5891
= 3915 8
+ 3915 1
= 5894 11
imp 5888 5895
imp 5893 5896
all 5897
= 3937 8
+ 3937 20
= 5900 11
imp 613 5901
imp 5899 5902
all 5903
all 5904
spec 930 3953 1577
spec 5905 1 5906
spec 5898 3969 5907
spec 5892 5627 5908
= 3892 0
+ 54 3899
+ 54 3891
= 5912 0
+ 3772 3976
+ 58 5914
+ 5235 5915
+ 5234 5914
= 5917 3968
+ 3790 3997
+ 5241 5919
= 5920 4010
+ 58 5919
+ 5245 5922
= 5923 4015
imp 5921 5924
imp 4113 5925
+ 3807 4023
+ 5251 5927
= 5928 8
+ 58 5927
+ 5255 5930
= 5931 4036
imp 5929 5932
imp 4113 5933
all 5934
+ 3992 4046
+ 5262 5936
= 5937 8
+ 58 5936
+ 5266 5939
= 5940 348
imp 5938 5941
imp 4132 5942
all 5943
all 5944
+ 5281 4146
= 5946 348
imp 5280 5947
imp 4132 5948
all 5949
all 5950
all 5951
spec 4162 5234 4175
spec 5952 5914 5953
spec 5945 54 5954
spec 5935 3968 5955
spec 5926 0 5956
mp 4113 5957 4181
+ 3984 3976
= 5959 3967
+ 4003 3997
= 5961 4009
+ 58 3997
+ 5299 5963
= 5964 4119
imp 5962 5965
imp 4113 5966
+ 4029 4023
= 5968 8
+ 58 4023
+ 5307 5970
= 5971 4036
imp 5969 5972
imp 4113 5973
all 5974
+ 4052 4046
= 5976 8
+ 58 4046
+ 5316 5978
= 5979 348
imp 5977 5980
imp 4132 5981
all 5982
all 5983
spec 5333 3976 5334
spec 5984 54 5985
spec 5975 3967 5986
spec 5967 8 5987
mp 4113 5988 4181
+ 3983 3975
= 5990 3966
+ 4002 3996
= 5992 4008
+ 4190 4189
= 5994 4192
imp 5993 5995
imp 4186 5996
+ 4028 4022
= 5998 8
+ 4199 4198
= 6000 4201
imp 5999 6001
imp 4186 6002
all 6003
+ 4051 4045
= 6005 8
+ 4210 4209
= 6007 348
imp 6006 6008
imp 4206 6009
all 6010
all 6011
spec 5372 3975 5373
spec 6012 1 6013
spec 6004 3966 6014
spec 5997 20 6015
mp 4186 6016 4241
+ 3982 3974
= 6018 3965
+ 4001 3995
= 6020 4007
+ 4248 4247
= 6022 4250
imp 6021 6023
imp 4113 6024
+ 4027 4021
= 6026 8
+ 4257 4256
= 6028 4036
imp 6027 6029
imp 4113 6030
all 6031
+ 4050 4044
= 6033 8
+ 4266 4265
= 6035 348
imp 6034 6036
imp 4132 6037
all 6038
all 6039
+ 5404 4146
= 6041 348
imp 5403 6042
imp 4132 6043
all 6044
all 6045
all 6046
spec 4162 3982 4175
spec 6047 3974 6048
spec 6040 54 6049
spec 6032 3965 6050
spec 6025 125 6051
mp 4113 6052 4181
+ 3981 3973
= 6054 3964
+ 4000 3994
= 6056 4006
+ 4294 4293
= 6058 4296
imp 6057 6059
imp 4186 6060
+ 4026 4020
= 6062 8
+ 4303 4302
= 6064 4201
imp 6063 6065
imp 4186 6066
all 6067
+ 4049 4043
= 6069 8
+ 4312 4311
= 6071 348
imp 6070 6072
imp 4206 6073
all 6074
all 6075
spec 5450 3973 5451
spec 6076 1 6077
spec 6068 3964 6078
spec 6061 140 6079
mp 4186 6080 4241
+ 4336 4335
= 6082 4338
imp 3991 6083
imp 4113 6084
= 6082 4036
imp 5461 6086
imp 4113 6087
all 6088
= 6082 348
imp 5461 6090
imp 4132 6091
all 6092
all 6093
+ 4336 4146
= 6095 348
imp 5472 6096
imp 4132 6097
all 6098
all 6099
all 6100
spec 4162 54 4175
spec 6101 1 6102
spec 6094 54 6103
spec 6089 54 6104
spec 6085 436 6105
mp 4113 6106 4181
mp 3991 6107 4108
mp 6055 6081 6108
mp 6019 6053 6109
mp 5991 6017 6110
mp 5960 5989 6111
mp 5918 5958 6112
= 3899 5915
= 3891 0
= 5912 5496
imp 6115 6116
imp 5495 6117
= 3914 0
+ 54 3914
= 6120 11
imp 6119 6121
imp 5500 6122
all 6123
spec 5510 3899 5511
spec 6124 5235 6125
spec 6118 5915 6126
mp 5493 6127 5580
+ 3772 4404
+ 58 6129
+ 6130 4410
+ 6129 4409
= 6132 5914
+ 3790 4417
+ 6134 4421
= 6135 5919
+ 58 6134
+ 6137 4425
= 6138 5922
imp 6136 6139
imp 3991 6140
+ 3807 4433
+ 6142 4437
= 6143 8
+ 58 6142
+ 6145 4441
= 6146 4036
imp 6144 6147
imp 3991 6148
all 6149
+ 3992 4450
+ 6151 4454
= 6152 8
+ 58 6151
+ 6154 4458
= 6155 348
imp 6153 6156
imp 4041 6157
all 6158
all 6159
+ 3963 4469
+ 6161 125
= 6162 8
+ 58 6161
+ 6164 4073
= 6165 348
imp 6163 6166
imp 4041 6167
all 6168
all 6169
all 6170
spec 4089 6129 4102
spec 6171 4409 6172
spec 6160 54 6173
spec 6150 5914 6174
spec 6141 0 6175
mp 3991 6176 4108
+ 58 4417
+ 6178 4492
= 6179 5963
imp 4490 6180
imp 3991 6181
+ 58 4433
+ 6183 4500
= 6184 4036
imp 4498 6185
imp 3991 6186
all 6187
+ 58 4450
+ 6189 4509
= 6190 348
imp 4507 6191
imp 4041 6192
all 6193
all 6194
+ 58 4469
+ 6196 4073
= 6197 348
imp 4517 6198
imp 4041 6199
all 6200
all 6201
all 6202
spec 4089 4404 4102
spec 6203 4408 6204
spec 6195 54 6205
spec 6188 3976 6206
spec 6182 8 6207
mp 3991 6208 4108
mp 4488 6209 4695
mp 6133 6177 6210
= 3898 6130
+ 3772 6134
= 3890 6213
+ 6213 0
= 3891 6215
imp 3868 6216
imp 6214 6217
= 3913 8
= 3914 11
imp 4707 6220
imp 6219 6221
all 6222
= 3935 8
+ 3935 20
= 6225 11
imp 613 6226
imp 6224 6227
all 6228
all 6229
spec 930 3898 1577
spec 6230 436 6231
spec 6223 6130 6232
spec 6218 4410 6233
= 3890 0
+ 58 5236
+ 6236 4728
+ 5236 4405
= 6238 6129
+ 5242 4418
= 6240 6134
+ 58 5242
+ 6242 4738
= 6243 6137
imp 6241 6244
imp 3991 6245
+ 5252 4434
= 6247 8
+ 58 5252
+ 6249 4749
= 6250 4036
imp 6248 6251
imp 3991 6252
all 6253
+ 5263 4451
= 6255 8
+ 58 5263
+ 6257 4761
= 6258 348
imp 6256 6259
imp 4041 6260
all 6261
all 6262
+ 3963 4769
+ 6264 125
= 6265 8
+ 58 6264
+ 6267 4073
= 6268 348
imp 6266 6269
imp 4041 6270
all 6271
all 6272
all 6273
spec 4089 5236 4102
spec 6274 4405 6275
spec 6263 54 6276
spec 6254 6129 6277
spec 6246 0 6278
mp 3991 6279 4108
+ 5300 4491
= 6281 6178
imp 4790 6282
imp 3991 6283
+ 5308 4499
= 6285 4036
imp 4797 6286
imp 3991 6287
all 6288
+ 5317 4508
= 6290 348
imp 4805 6291
imp 4041 6292
all 6293
all 6294
+ 58 4769
+ 6296 4073
= 6297 348
imp 4814 6298
imp 4041 6299
all 6300
all 6301
all 6302
spec 4089 4725 4102
spec 6303 4404 6304
spec 6295 54 6305
spec 6289 4404 6306
spec 6284 8 6307
mp 3991 6308 4108
mp 4788 6309 4968
mp 6239 6280 6310
= 11 6236
+ 3772 5242
= 21 6313
+ 6313 0
= 3890 6315
imp 4975 6316
imp 6314 6317
= 924 8
= 3913 11
imp 4980 6320
imp 6319 6321
all 6322
+ 943 20
= 6324 11
imp 613 6325
imp 944 6326
all 6327
all 6328
spec 930 11 1577
spec 6329 125 6330
spec 6323 6236 6331
spec 6318 4728 6332
= 21 0
+ 5237 4727
+ 5236 4726
= 6336 5236
+ 5242 4734
= 6338 5242
+ 5246 4737
= 6340 6242
imp 6339 6341
imp 4113 6342
+ 5252 4745
= 6344 8
+ 5256 4748
= 6346 4036
imp 6345 6347
imp 4113 6348
all 6349
+ 5263 4757
= 6351 8
+ 5267 4760
= 6353 348
imp 6352 6354
imp 4132 6355
all 6356
all 6357
+ 51 6264
+ 6359 4146
= 6360 348
imp 6266 6361
imp 4132 6362
all 6363
all 6364
all 6365
spec 4162 5236 4175
spec 6366 4726 6367
spec 6358 54 6368
spec 6350 5236 6369
spec 6343 0 6370
mp 4113 6371 4181
+ 4725 4725
= 6373 4725
+ 4733 4733
= 6375 4733
+ 5300 4791
= 6377 5300
imp 6376 6378
imp 3991 6379
+ 4744 4744
= 6381 8
+ 5308 4798
= 6383 4036
imp 6382 6384
imp 3991 6385
all 6386
+ 4756 4756
= 6388 8
+ 5317 4806
= 6390 348
imp 6389 6391
imp 4041 6392
all 6393
all 6394
spec 6303 4725 6304
spec 6395 54 6396
spec 6387 4725 6397
spec 6380 8 6398
mp 3991 6399 4108
+ 4724 4724
= 6401 4724
+ 4732 4732
= 6403 4732
+ 4833 4833
= 6405 4833
imp 6404 6406
imp 4186 6407
+ 4743 4743
= 6409 8
+ 4840 4840
= 6411 4201
imp 6410 6412
imp 4186 6413
all 6414
+ 4755 4755
= 6416 8
+ 4848 4848
= 6418 348
imp 6417 6419
imp 4206 6420
all 6421
all 6422
spec 4864 4724 4865
spec 6423 1 6424
spec 6415 4724 6425
spec 6408 20 6426
mp 4186 6427 4241
+ 4875 4875
= 6429 4875
imp 4874 6430
imp 4186 6431
+ 4882 4882
= 6433 4201
imp 4881 6434
imp 4186 6435
all 6436
+ 4890 4890
= 6438 348
imp 4889 6439
imp 4206 6440
all 6441
all 6442
+ 4897 4073
= 6444 348
imp 4607 6445
imp 4206 6446
all 6447
all 6448
all 6449
spec 4234 4402 4235
spec 6450 4402 6451
spec 6443 1 6452
spec 6437 4402 6453
spec 6432 125 6454
mp 4186 6455 4241
mp 4872 6456 4966
mp 6402 6428 6457
mp 6374 6400 6458
mp 6337 6372 6459
= 20 5582
+ 5582 0
= 21 6462
imp 117 6463
imp 6461 6464
= 146 11
imp 613 6466
imp 3825 6467
all 6468
all 6469
spec 930 8 1577
spec 6470 0 6471
spec 928 5237 6472
spec 6465 4727 6473
mp 5492 6474 5617
mp 4972 6475 5076
subst 6334 6335 6236 6460 6476
mp 6312 6333 6477
mp 4971 6478 5140
subst 6235 6237 6130 6311 6479
mp 6212 6234 6480
mp 4698 6481 5227
subst 6115 6131 5915 6211 6482
mp 6114 6128 6483
subst 5913 5916 3969 6113 6484
spec 932 3899 1577
subst 5910 5911 3969 6485 6486
mp 5885 5909 6487
= 1 4726
= 1 5517
imp 5888 6490
spec 938 1 5520
spec 6491 4726 6492
= 1 4725
= 1 935
imp 5888 6495
spec 5529 1 5530
spec 6496 4725 6497
= 1 4724
= 1 5526
imp 5888 6500
spec 5539 1 5540
spec 6501 4724 6502
= 1 4402
= 1 5536
imp 5888 6505
spec 5549 1 5550
spec 6506 4402 6507
= 1 4401
= 1 5546
imp 5888 6510
spec 5559 1 5560
spec 6511 4401 6512
= 1 1
= 1 5556
imp 5888 6515
spec 5569 1 5570
spec 6516 1 6517
refl 1
law 6519
mp 6514 6518 6520
mp 6509 6513 6521
mp 6504 6508 6522
mp 6499 6503 6523
mp 6494 6498 6524
mp 6489 6493 6525
mp 5884 6488 6526
subst 3961 5628 3969 5883 6527
subst 3961 3969 3952 5626 6528
mp 3958 3959 6529
intro 6530
mp 3912 3956 6531
+ 3902 0
= 6533 3890
imp 6534 92
all 6535
imp 6536 92
+ 3918 0
= 6538 3913
imp 6539 92
all 6540
imp 6541 92
+ 3913 8
= 3924 6543
imp 6544 92
all 6545
imp 6546 92
imp 3881 6547
imp 6542 6548
+ 4388 0
= 6550 3935
imp 6551 92
all 6552
imp 6553 92
+ 4390 0
+ 3935 8
= 6555 6556
imp 6557 92
all 6558
imp 6559 92
imp 121 6560
imp 6554 6561
all 6562
+ 140 1060
+ 6564 1096
+ 6565 0
= 6566 125
imp 6567 92
all 6568
imp 6569 92
+ 6565 20
+ 6571 0
= 6572 148
imp 6573 92
all 6574
imp 6575 92
imp 121 6576
imp 6570 6577
all 6578
all 6579
spec 157 3951 1577
spec 6580 3898 6581
spec 6563 9 6582
spec 6549 436 6583
= 3854 140
imp 6585 92
all 6586
imp 6587 92
+ 3901 0
= 6589 21
imp 6590 92
all 6591
imp 6592 92
+ 3917 0
= 6594 924
imp 6595 92
all 6596
imp 6597 92
+ 924 8
= 6538 6599
imp 6600 92
all 6601
imp 6602 92
imp 3863 6603
imp 6598 6604
+ 4387 0
= 6606 943
imp 6607 92
all 6608
imp 6609 92
+ 4713 0
+ 943 8
= 6611 6612
imp 6613 92
all 6614
imp 6615 92
imp 121 6616
imp 6610 6617
all 6618
+ 6564 0
= 6620 125
imp 6621 92
all 6622
imp 6623 92
+ 6564 20
+ 6625 0
= 6626 148
imp 6627 92
all 6628
imp 6629 92
imp 121 6630
imp 6624 6631
all 6632
all 6633
spec 157 3950 1577
spec 6634 11 6635
spec 6619 436 6636
spec 6605 125 6637
= 141 8
imp 6639 92
all 6640
imp 6641 92
+ 436 0
= 6643 8
imp 6644 92
all 6645
imp 6646 92
= 6594 148
imp 6648 92
all 6649
imp 6650 92
imp 6647 6651
imp 690 6652
= 126 140
imp 6654 92
all 6655
imp 6656 92
+ 924 0
= 6658 1388
imp 6659 92
all 6660
imp 6661 92
imp 121 6662
imp 6657 6663
all 6664
spec 157 0 1577
spec 156 8 6666
spec 6665 125 6667
spec 6653 0 6668
mp 217 6669 1577
imp 4975 6647
spec 123 125 1577
spec 6671 0 6672
= 0 8
refl 0
law 6675
subst 6674 0 125 1577 6676
mp 5501 6673 6677
mp 6642 6670 6678
mp 6593 6638 6679
= 436 125
imp 3868 3863
spec 123 436 1577
spec 6682 125 6683
= 0 140
refl 125
law 6686
subst 6685 125 436 1577 6687
mp 6681 6684 6688
mp 6588 6680 6689
mp 6537 6584 6690
mp 3876 6691 1577
mp 3908 6532 6692
mp 3897 3900 6693
intro 6694
mp 3877 3889 6695
mp 3858 3872 6696
s 728
+ 6698 0
= 6699 20
imp 6700 92
all 6701
imp 6702 92
imp 6703 92
s 1060
+ 6705 0
= 6706 8
imp 6707 92
all 6708
imp 6709 92
imp 6710 92
imp 6711 3867
spec 993 436 1577
spec 6712 8 6713
+ 125 436
+ 6715 6698
+ 6716 20
s 6717
+ 6718 0
= 6719 6717
imp 6720 92
all 6721
imp 6722 92
+ 1382 572
+ 6724 8
spec 194 6725 1577
+ 181 125
+ 6727 436
+ 6728 6698
+ 6729 0
= 6730 6717
imp 6731 92
all 6732
imp 6733 92
= 6719 6729
imp 6735 92
all 6736
imp 6737 92
+ 140 728
+ 6739 6705
+ 6740 125
s 6741
+ 6742 0
+ 275 140
+ 6744 728
+ 6745 6705
= 6743 6746
imp 6747 92
all 6748
imp 6749 92
+ 6746 0
= 6751 8
imp 6752 92
all 6753
imp 6754 92
= 6743 8
imp 6756 92
all 6757
imp 6758 92
imp 6755 6759
imp 6750 6760
+ 436 1060
s 1079
+ 6762 6763
+ 6764 140
s 6765
+ 6766 0
= 6767 20
imp 6768 92
all 6769
imp 6770 92
= 6767 8
imp 6772 92
all 6773
imp 6774 92
imp 121 6775
imp 6771 6776
all 6777
+ 9 20
+ 6779 140
+ 6780 572
s 6725
spec 138 6782 1577
spec 6778 6781 6783
spec 6761 6725 6784
+ 6782 1
= 6786 6781
spec 6736 1 1577
+ 6718 1
= 6789 0
s 54
+ 3963 6791
+ 3992 6792
+ 3979 6793
+ 3790 6794
+ 3772 6795
+ 51 6796
= 0 6729
= 6729 0
+ 3992 3981
+ 3979 6800
+ 3790 6801
+ 3772 6802
+ 51 6803
+ 3979 3965
+ 934 6805
+ 3972 6806
+ 51 6807
+ 6804 6808
+ 6803 6807
= 6810 6796
+ 3963 4000
+ 3962 6812
+ 3807 6813
+ 3790 6814
+ 3962 4007
+ 3979 6816
+ 934 6817
+ 6815 6818
+ 3993 6791
+ 3963 6820
+ 3962 6821
+ 3807 6822
+ 3790 6823
= 6819 6824
+ 51 6815
+ 51 6818
+ 6826 6827
+ 51 6824
= 6828 6829
imp 6825 6830
imp 4186 6831
+ 3993 4026
+ 3980 6833
+ 3992 6834
+ 3807 6835
+ 3980 5639
+ 3962 6837
+ 3979 6838
+ 6836 6839
= 6840 8
+ 51 6836
+ 51 6839
+ 6842 6843
= 6844 4201
imp 6841 6845
imp 4186 6846
all 6847
+ 4019 4049
+ 3999 6849
+ 3963 6850
+ 3992 6851
+ 3999 5653
+ 3980 6853
+ 3962 6854
+ 6852 6855
= 6856 8
+ 51 6852
+ 51 6855
+ 6858 6859
= 6860 348
imp 6857 6861
imp 4206 6862
all 6863
all 6864
+ 4042 5274
+ 4025 6866
+ 3993 6867
+ 3963 6868
+ 6869 125
= 6870 8
+ 51 6869
+ 6872 4073
= 6873 348
imp 6871 6874
imp 4206 6875
all 6876
all 6877
all 6878
spec 4234 6803 4235
spec 6879 6807 6880
spec 6865 1 6881
spec 6848 6796 6882
spec 6832 0 6883
mp 4186 6884 4241
+ 6802 6806
= 6886 6795
+ 6814 6817
= 6888 6823
+ 58 6814
+ 51 6817
+ 6890 6891
+ 58 6823
= 6892 6893
imp 6889 6894
imp 3991 6895
+ 6835 6838
= 6897 8
+ 58 6835
+ 51 6838
+ 6899 6900
= 6901 4036
imp 6898 6902
imp 3991 6903
all 6904
+ 6851 6854
= 6906 8
+ 58 6851
+ 51 6854
+ 6908 6909
= 6910 348
imp 6907 6911
imp 4041 6912
all 6913
all 6914
+ 6868 125
= 6916 8
+ 58 6868
+ 6918 4073
= 6919 348
imp 6917 6920
imp 4041 6921
all 6922
all 6923
all 6924
spec 4089 6802 4102
spec 6925 6806 6926
spec 6915 54 6927
spec 6905 6795 6928
spec 6896 8 6929
mp 3991 6930 4108
+ 6801 6805
= 6932 6794
+ 6813 6816
= 6934 6822
+ 58 6813
+ 51 6816
+ 6936 6937
+ 58 6822
= 6938 6939
imp 6935 6940
imp 3991 6941
+ 6834 6837
= 6943 8
+ 58 6834
+ 51 6837
+ 6945 6946
= 6947 4036
imp 6944 6948
imp 3991 6949
all 6950
+ 6850 6853
= 6952 8
+ 58 6850
+ 51 6853
+ 6954 6955
= 6956 348
imp 6953 6957
imp 4041 6958
all 6959
all 6960
+ 6867 125
= 6962 8
+ 58 6867
+ 6964 4073
= 6965 348
imp 6963 6966
imp 4041 6967
all 6968
all 6969
all 6970
spec 4089 6801 4102
spec 6971 6805 6972
spec 6961 54 6973
spec 6951 6794 6974
spec 6942 20 6975
mp 3991 6976 4108
+ 6800 3965
= 6978 6793
+ 6812 4007
= 6980 6821
+ 51 6812
+ 51 4007
+ 6982 6983
+ 51 6821
= 6984 6985
imp 6981 6986
imp 4186 6987
+ 6833 5639
= 6989 8
+ 51 6833
+ 51 5639
+ 6991 6992
= 6993 4201
imp 6990 6994
imp 4186 6995
all 6996
+ 6849 5653
= 6998 8
+ 51 6849
+ 51 5653
+ 7000 7001
= 7002 348
imp 6999 7003
imp 4206 7004
all 7005
all 7006
+ 6866 125
= 7008 8
+ 51 6866
+ 7010 4073
= 7011 348
imp 7009 7012
imp 4206 7013
all 7014
all 7015
all 7016
spec 4234 6800 4235
spec 7017 3965 7018
spec 7007 1 7019
spec 6997 6793 7020
spec 6988 125 7021
mp 4186 7022 4241
+ 3981 3964
= 7024 6792
+ 4000 4006
= 7026 6820
+ 58 4000
+ 7028 4296
+ 58 6820
= 7029 7030
imp 7027 7031
imp 3991 7032
+ 4026 5638
= 7034 8
+ 58 4026
+ 7036 5821
= 7037 4036
imp 7035 7038
imp 3991 7039
all 7040
+ 4049 5652
= 7042 8
+ 58 4049
+ 7044 5829
= 7045 348
imp 7043 7046
imp 4041 7047
all 7048
all 7049
+ 58 5274
+ 7051 4073
= 7052 348
imp 5442 7053
imp 4041 7054
all 7055
all 7056
all 7057
spec 4089 3981 4102
spec 7058 3964 7059
spec 7050 54 7060
spec 7041 6792 7061
spec 7033 140 7062
mp 3991 7063 4108
+ 54 54
= 7065 6791
+ 4336 4338
+ 58 6791
= 7067 7068
imp 7066 7069
imp 4113 7070
= 7065 8
= 7067 4036
imp 7072 7073
imp 4113 7074
all 7075
= 7067 348
imp 7072 7077
imp 4132 7078
all 7079
all 7080
spec 6101 54 6102
spec 7081 54 7082
spec 7076 6791 7083
spec 7071 436 7084
mp 4113 7085 4181
= 7065 0
s 3990
= 7088 206
refl 7088
law 7090
subst 7089 3990 54 4108 7091
addS 54 1
law 7093
subst 7087 7088 6791 7092 7094
mp 7066 7086 7095
mp 7025 7064 7096
mp 6979 7023 7097
mp 6933 6977 7098
mp 6887 6931 7099
mp 6811 6885 7100
= 572 6808
= 6780 6804
+ 3972 6815
= 6728 7104
= 6698 0
+ 7104 0
= 6729 7107
imp 7106 7108
imp 7105 7109
= 6745 8
= 6705 0
= 6746 11
imp 7112 7113
imp 7111 7114
all 7115
+ 570 436
+ 7117 1060
= 7118 8
+ 7118 20
= 7120 11
imp 613 7121
imp 7119 7122
all 7123
all 7124
spec 930 6780 1577
spec 7125 572 7126
spec 7116 6804 7127
spec 7110 6808 7128
= 6728 0
+ 3790 3983
+ 3772 7131
+ 51 7132
+ 3992 4401
+ 3979 7134
+ 934 7135
+ 3972 7136
+ 51 7137
+ 7133 7138
+ 7132 7137
= 7140 6803
+ 3807 4002
+ 3790 7142
+ 3963 4414
+ 3962 7144
+ 3979 7145
+ 934 7146
+ 7143 7147
= 7148 6815
+ 51 7143
+ 51 7147
+ 7150 7151
= 7152 6826
imp 7149 7153
imp 4186 7154
+ 3992 4028
+ 3807 7156
+ 3993 4430
+ 3980 7158
+ 3962 7159
+ 3979 7160
+ 7157 7161
= 7162 8
+ 51 7157
+ 51 7161
+ 7164 7165
= 7166 4201
imp 7163 7167
imp 4186 7168
all 7169
+ 3963 4051
+ 3992 7171
+ 4019 4447
+ 3999 7173
+ 3980 7174
+ 3962 7175
+ 7172 7176
= 7177 8
+ 51 7172
+ 51 7176
+ 7179 7180
= 7181 348
imp 7178 7182
imp 4206 7183
all 7184
all 7185
+ 3993 5276
+ 3963 7187
+ 7188 125
= 7189 8
+ 51 7188
+ 7191 4073
= 7192 348
imp 7190 7193
imp 4206 7194
all 7195
all 7196
all 7197
spec 4234 7132 4235
spec 7198 7137 7199
spec 7186 1 7200
spec 7170 6803 7201
spec 7155 0 7202
mp 4186 7203 4241
+ 7131 7136
= 7205 6802
+ 7142 7146
= 7207 6814
+ 58 7142
+ 51 7146
+ 7209 7210
= 7211 6890
imp 7208 7212
imp 3991 7213
+ 7156 7160
= 7215 8
+ 58 7156
+ 51 7160
+ 7217 7218
= 7219 4036
imp 7216 7220
imp 3991 7221
all 7222
+ 7171 7175
= 7224 8
+ 58 7171
+ 51 7175
+ 7226 7227
= 7228 348
imp 7225 7229
imp 4041 7230
all 7231
all 7232
+ 7187 125
= 7234 8
+ 58 7187
+ 7236 4073
= 7237 348
imp 7235 7238
imp 4041 7239
all 7240
all 7241
all 7242
spec 4089 7131 4102
spec 7243 7136 7244
spec 7233 54 7245
spec 7223 6802 7246
spec 7214 8 7247
mp 3991 7248 4108
+ 3983 7135
= 7250 6801
+ 4002 7145
= 7252 6813
+ 58 4002
+ 51 7145
+ 7254 7255
= 7256 6936
imp 7253 7257
imp 3991 7258
+ 4028 7159
= 7260 8
+ 58 4028
+ 51 7159
+ 7262 7263
= 7264 4036
imp 7261 7265
imp 3991 7266
all 7267
+ 4051 7174
= 7269 8
+ 58 4051
+ 51 7174
+ 7271 7272
= 7273 348
imp 7270 7274
imp 4041 7275
all 7276
all 7277
+ 58 5276
+ 7279 4073
= 7280 348
imp 5364 7281
imp 4041 7282
all 7283
all 7284
all 7285
spec 4089 3983 4102
spec 7286 7135 7287
spec 7278 54 7288
spec 7268 6801 7289
spec 7259 20 7290
mp 3991 7291 4108
+ 3982 7134
= 7293 6800
+ 4001 7144
= 7295 6812
+ 51 7144
+ 4248 7297
= 7298 6982
imp 7296 7299
imp 4186 7300
+ 4027 7158
= 7302 8
+ 51 7158
+ 4257 7304
= 7305 4201
imp 7303 7306
imp 4186 7307
all 7308
+ 4050 7173
= 7310 8
+ 51 7173
+ 4266 7312
= 7313 348
imp 7311 7314
imp 4206 7315
all 7316
all 7317
spec 5411 7134 5412
spec 7318 1 7319
spec 7309 6800 7320
spec 7301 125 7321
mp 4186 7322 4241
+ 58 4414
+ 4294 7324
= 7325 7028
imp 5421 7326
imp 4113 7327
+ 58 4430
+ 4303 7329
= 7330 4036
imp 5427 7331
imp 4113 7332
all 7333
+ 58 4447
+ 4312 7335
= 7336 348
imp 5434 7337
imp 4132 7338
all 7339
all 7340
+ 5443 4146
= 7342 348
imp 5442 7343
imp 4132 7344
all 7345
all 7346
all 7347
spec 4162 3981 4175
spec 7348 4401 7349
spec 7341 54 7350
spec 7334 3981 7351
spec 7328 140 7352
mp 4113 7353 4181
mp 5419 7354 5486
mp 7294 7323 7355
mp 7251 7292 7356
mp 7206 7249 7357
mp 7141 7204 7358
= 140 7138
= 6779 7133
+ 3972 7143
= 6727 7362
+ 7362 0
= 6728 7364
imp 4980 7365
imp 7363 7366
= 6744 8
= 6745 11
imp 3868 7369
imp 7368 7370
all 7371
= 7117 8
+ 7117 20
= 7374 11
imp 613 7375
imp 7373 7376
all 7377
all 7378
spec 930 6779 1577
spec 7379 140 7380
spec 7372 7133 7381
spec 7367 7138 7382
= 6727 0
+ 3790 4724
+ 3972 7385
+ 51 7386
+ 3986 7387
+ 3985 7386
= 7389 7132
+ 3807 4732
+ 934 7391
+ 4004 7392
= 7393 7143
+ 51 7392
+ 4013 7395
= 7396 7150
imp 7394 7397
imp 4186 7398
+ 3992 4743
+ 3979 7400
+ 4030 7401
= 7402 8
+ 51 7401
+ 4034 7404
= 7405 4201
imp 7403 7406
imp 4186 7407
all 7408
+ 3963 4755
+ 3962 7410
+ 4053 7411
= 7412 8
+ 51 7411
+ 4057 7414
= 7415 348
imp 7413 7416
imp 4206 7417
all 7418
all 7419
+ 3963 5277
+ 7421 125
= 7422 8
+ 51 7421
+ 7424 4073
= 7425 348
imp 7423 7426
imp 4206 7427
all 7428
all 7429
all 7430
spec 4234 3985 4235
spec 7431 7386 7432
spec 7420 1 7433
spec 7409 7132 7434
spec 7399 0 7435
mp 4186 7436 4241
+ 3984 7385
= 7438 7131
+ 4003 7391
= 7440 7142
+ 51 7391
+ 4117 7442
= 7443 7209
imp 7441 7444
imp 3991 7445
+ 4029 7400
= 7447 8
+ 51 7400
+ 4126 7449
= 7450 4036
imp 7448 7451
imp 3991 7452
all 7453
+ 4052 7410
= 7455 8
+ 51 7410
+ 4136 7457
= 7458 348
imp 7456 7459
imp 4041 7460
all 7461
all 7462
+ 58 5277
+ 7464 4073
= 7465 348
imp 5325 7466
imp 4041 7467
all 7468
all 7469
all 7470
spec 4089 3984 4102
spec 7471 7385 7472
spec 7463 54 7473
spec 7454 7131 7474
spec 7446 8 7475
mp 3991 7476 4108
+ 58 4732
+ 4190 7478
= 7479 7254
imp 5343 7480
imp 4113 7481
+ 58 4743
+ 4199 7483
= 7484 4036
imp 5349 7485
imp 4113 7486
all 7487
+ 58 4755
+ 4210 7489
= 7490 348
imp 5356 7491
imp 4132 7492
all 7493
all 7494
+ 5365 4146
= 7496 348
imp 5364 7497
imp 4132 7498
all 7499
all 7500
all 7501
spec 4162 3983 4175
spec 7502 4724 7503
spec 7495 54 7504
spec 7488 3983 7505
spec 7482 20 7506
mp 4113 7507 4181
mp 5341 7508 5488
mp 7439 7477 7509
mp 7390 7437 7510
= 20 7387
+ 3972 4004
= 181 7513
+ 7513 0
= 6727 7515
imp 5501 7516
imp 7514 7517
= 275 8
= 6744 11
imp 4975 7520
imp 7519 7521
all 7522
= 570 8
+ 570 20
= 7525 11
imp 613 7526
imp 7524 7527
all 7528
all 7529
spec 930 9 1577
spec 7530 20 7531
spec 7523 3986 7532
spec 7518 7387 7533
mp 4372 7534 5621
+ 3972 7392
= 0 7536
= 7536 0
+ 1 20
spec 6 20 1577
+ 1 7386
+ 1 7392
= 7542 5
= 7392 0
+ 1 7385
+ 1 7391
= 7546 5
= 7391 0
+ 20 1
add0 20
law 7550
+ 20 4724
+ 125 4732
= 7553 126
refl 7552
law 7555
subst 7554 4724 1 5042 7556
= 7391 5046
spec 59 20 1577
refl 7385
law 7560
subst 7558 3790 20 7559 7561
subst 7548 7552 7549 7557 7562
subst 7548 7549 20 7551 7563
refl 7545
law 7565
subst 7547 7385 20 7564 7566
+ 0 7391
= 7392 7568
refl 7386
law 7570
subst 7569 3972 1 5059 7571
subst 7544 7545 7539 7567 7572
subst 7544 7539 20 7540 7573
refl 7541
law 7575
subst 7543 7386 20 7574 7576
+ 0 7392
= 7536 7578
refl 7387
law 7580
subst 7579 51 1 5134 7581
subst 7538 7541 7539 7577 7582
subst 7538 7539 20 7540 7583
subst 7537 7387 20 7584 7581
mp 7512 7535 7585
subst 7384 7388 7133 7511 7586
mp 7361 7383 7587
+ 3972 7147
= 0 7589
= 7589 0
+ 1 140
spec 6 140 1577
+ 1 7137
+ 1 7147
= 7595 5
= 7147 0
+ 1 7136
+ 1 7146
= 7599 5
= 7146 0
+ 1 7135
+ 1 7145
= 7603 5
= 7145 0
+ 1 7134
+ 1 7144
= 7607 5
= 7144 0
+ 140 1
add0 140
law 7611
+ 140 4401
+ 436 4414
= 7614 6643
refl 7613
law 7616
subst 7615 4401 1 5020 7617
= 7144 5024
spec 59 140 1577
refl 7134
law 7621
subst 7619 3992 140 7620 7622
subst 7609 7613 7610 7618 7623
subst 7609 7610 140 7612 7624
refl 7606
law 7626
subst 7608 7134 140 7625 7627
+ 0 7144
= 7145 7629
refl 7135
law 7631
subst 7630 3979 1 5037 7632
subst 7605 7606 7592 7628 7633
subst 7605 7592 140 7593 7634
refl 7602
law 7636
subst 7604 7135 140 7635 7637
+ 0 7145
= 7146 7639
refl 7136
law 7641
subst 7640 934 1 5048 7642
subst 7601 7602 7592 7638 7643
subst 7601 7592 140 7593 7644
refl 7598
law 7646
subst 7600 7136 140 7645 7647
+ 0 7146
= 7147 7649
refl 7137
law 7651
subst 7650 3972 1 5059 7652
subst 7597 7598 7592 7648 7653
subst 7597 7592 140 7593 7654
refl 7594
law 7656
subst 7596 7137 140 7655 7657
+ 0 7147
= 7589 7659
refl 7138
law 7661
subst 7660 51 1 5134 7662
subst 7591 7594 7592 7658 7663
subst 7591 7592 140 7593 7664
subst 7590 7138 140 7665 7662
mp 7360 7588 7666
subst 7130 7139 6804 7359 7667
mp 7103 7129 7668
+ 54 728
= 7670 0
+ 5235 4410
+ 5234 4409
= 7673 6807
+ 5241 4421
= 7675 6818
+ 5245 4425
= 7677 6827
imp 7676 7678
imp 4186 7679
+ 5251 4437
= 7681 8
+ 5255 4441
= 7683 4201
imp 7682 7684
imp 4186 7685
all 7686
+ 5262 4454
= 7688 8
+ 5266 4458
= 7690 348
imp 7689 7691
imp 4206 7692
all 7693
all 7694
spec 5288 4409 5289
spec 7695 1 7696
spec 7687 6807 7697
spec 7680 0 7698
mp 4186 7699 4241
+ 3984 4408
= 7701 6806
+ 4003 4420
= 7703 6817
+ 5299 4492
= 7705 6891
imp 7704 7706
imp 4186 7707
+ 4029 4436
= 7709 8
+ 5307 4500
= 7711 4201
imp 7710 7712
imp 4186 7713
all 7714
+ 4052 4453
= 7716 8
+ 5316 4509
= 7718 348
imp 7717 7719
imp 4206 7720
all 7721
all 7722
+ 5326 4073
= 7724 348
imp 5325 7725
imp 4206 7726
all 7727
all 7728
all 7729
spec 4234 3984 4235
spec 7730 4408 7731
spec 7723 1 7732
spec 7715 6806 7733
spec 7708 8 7734
mp 4186 7735 4241
+ 3983 4407
= 7737 6805
+ 4002 4419
= 7739 6816
+ 4190 4537
= 7741 6937
imp 7740 7742
imp 4186 7743
+ 4028 4435
= 7745 8
+ 4199 4545
= 7747 4201
imp 7746 7748
imp 4186 7749
all 7750
+ 4051 4452
= 7752 8
+ 4210 4554
= 7754 348
imp 7753 7755
imp 4206 7756
all 7757
all 7758
spec 5372 4407 5373
spec 7759 1 7760
spec 7751 6805 7761
spec 7744 20 7762
mp 4186 7763 4241
+ 4248 4582
= 7765 6983
imp 6021 7766
imp 4186 7767
+ 4257 4590
= 7769 4201
imp 6027 7770
imp 4186 7771
all 7772
+ 4266 4599
= 7774 348
imp 6034 7775
imp 4206 7776
all 7777
all 7778
spec 5411 3974 5412
spec 7779 1 7780
spec 7773 3965 7781
spec 7768 125 7782
mp 4186 7783 4241
mp 6019 7784 6109
mp 7738 7764 7785
mp 7702 7736 7786
mp 7674 7700 7787
= 7670 5496
imp 3868 7789
imp 5495 7790
+ 54 1060
= 7792 11
imp 4707 7793
imp 5500 7794
all 7795
spec 5510 436 5511
spec 7796 5235 7797
spec 7791 4410 7798
mp 5493 7799 5580
mp 4698 7800 5227
subst 7671 7672 6808 7788 7801
spec 932 436 1577
subst 7106 4090 6808 7802 7803
mp 7102 7669 7804
subst 6799 6809 6797 7101 7805
refl 6781
law 7807
subst 6798 6781 6797 7806 7808
+ 6797 5627
+ 6796 4726
= 7811 6796
+ 6824 4734
= 7813 6824
+ 6829 5633
= 7815 6829
imp 7814 7816
imp 4186 7817
+ 4019 6791
+ 3993 7819
+ 3980 7820
+ 3992 7821
+ 3807 7822
+ 7823 4745
= 7824 8
+ 51 7823
+ 7826 5646
= 7827 4201
imp 7825 7828
imp 4186 7829
all 7830
+ 4042 6791
+ 4019 7832
+ 3999 7833
+ 3963 7834
+ 3992 7835
+ 7836 4757
= 7837 8
+ 51 7836
+ 7839 5660
= 7840 348
imp 7838 7841
imp 4206 7842
all 7843
all 7844
+ 4064 6791
+ 4042 7846
+ 4025 7847
+ 3993 7848
+ 3963 7849
+ 7850 125
= 7851 8
+ 51 7850
+ 7853 4073
= 7854 348
imp 7852 7855
imp 4206 7856
all 7857
all 7858
all 7859
spec 4234 6796 4235
spec 7860 4726 7861
spec 7845 1 7862
spec 7831 6796 7863
spec 7818 0 7864
mp 4186 7865 4241
+ 6795 4725
= 7867 6795
+ 6823 4733
= 7869 6823
+ 6893 4791
= 7871 6893
imp 7870 7872
imp 3991 7873
+ 7822 4744
= 7875 8
+ 58 7822
+ 7877 4798
= 7878 4036
imp 7876 7879
imp 3991 7880
all 7881
+ 7835 4756
= 7883 8
+ 58 7835
+ 7885 4806
= 7886 348
imp 7884 7887
imp 4041 7888
all 7889
all 7890
+ 7849 125
= 7892 8
+ 58 7849
+ 7894 4073
= 7895 348
imp 7893 7896
imp 4041 7897
all 7898
all 7899
all 7900
spec 4089 6795 4102
spec 7901 4725 7902
spec 7891 54 7903
spec 7882 6795 7904
spec 7874 8 7905
mp 3991 7906 4108
+ 6794 4724
= 7908 6794
+ 6822 4732
= 7910 6822
+ 6939 4833
= 7912 6939
imp 7911 7913
imp 3991 7914
+ 7821 4743
= 7916 8
+ 58 7821
+ 7918 4840
= 7919 4036
imp 7917 7920
imp 3991 7921
all 7922
+ 7834 4755
= 7924 8
+ 58 7834
+ 7926 4848
= 7927 348
imp 7925 7928
imp 4041 7929
all 7930
all 7931
+ 7848 125
= 7933 8
+ 58 7848
+ 7935 4073
= 7936 348
imp 7934 7937
imp 4041 7938
all 7939
all 7940
all 7941
spec 4089 6794 4102
spec 7942 4724 7943
spec 7932 54 7944
spec 7923 6794 7945
spec 7915 20 7946
mp 3991 7947 4108
+ 6793 4402
= 7949 6793
+ 6821 4415
= 7951 6821
+ 6985 4875
= 7953 6985
imp 7952 7954
imp 4186 7955
+ 7820 4431
= 7957 8
+ 51 7820
+ 7959 4882
= 7960 4201
imp 7958 7961
imp 4186 7962
all 7963
+ 7833 4448
= 7965 8
+ 51 7833
+ 7967 4890
= 7968 348
imp 7966 7969
imp 4206 7970
all 7971
all 7972
+ 7847 125
= 7974 8
+ 51 7847
+ 7976 4073
= 7977 348
imp 7975 7978
imp 4206 7979
all 7980
all 7981
all 7982
spec 4234 6793 4235
spec 7983 4402 7984
spec 7973 1 7985
spec 7964 6793 7986
spec 7956 125 7987
mp 4186 7988 4241
+ 6792 4401
= 7990 6792
+ 6820 4414
= 7992 6820
+ 7030 4626
= 7994 7030
imp 7993 7995
imp 3991 7996
+ 7819 4430
= 7998 8
+ 58 7819
+ 8000 4633
= 8001 4036
imp 7999 8002
imp 3991 8003
all 8004
+ 7832 4447
= 8006 8
+ 58 7832
+ 8008 4641
= 8009 348
imp 8007 8010
imp 4041 8011
all 8012
all 8013
+ 7846 125
= 8015 8
+ 58 7846
+ 8017 4073
= 8018 348
imp 8016 8019
imp 4041 8020
all 8021
all 8022
all 8023
spec 4089 6792 4102
spec 8024 4401 8025
spec 8014 54 8026
spec 8005 6792 8027
spec 7997 140 8028
mp 3991 8029 4108
+ 6791 1
= 8031 6791
+ 7068 4664
= 8033 7068
imp 8032 8034
imp 3991 8035
= 8031 8
= 8033 4036
imp 8037 8038
imp 3991 8039
all 8040
= 8033 348
imp 8037 8042
imp 4041 8043
all 8044
all 8045
+ 6791 125
= 8047 8
+ 7068 4073
= 8049 348
imp 8048 8050
imp 4041 8051
all 8052
all 8053
all 8054
spec 4089 6791 4102
spec 8055 1 8056
spec 8046 54 8057
spec 8041 6791 8058
spec 8036 436 8059
mp 3991 8060 4108
spec 3 6791 1577
mp 8032 8061 8062
mp 7991 8030 8063
mp 7950 7989 8064
mp 7909 7948 8065
mp 7868 7907 8066
mp 7812 7866 8067
= 6782 6797
+ 3972 6824
= 6718 8070
+ 8070 0
= 6789 8072
imp 5888 8073
imp 8071 8074
= 6742 8
+ 6742 1
= 8077 11
imp 5888 8078
imp 8076 8079
all 8080
= 6766 8
+ 6766 20
= 8083 11
imp 613 8084
imp 8082 8085
all 8086
all 8087
spec 930 6782 1577
spec 8088 1 8089
spec 8081 6797 8090
spec 8075 5627 8091
= 6718 0
+ 54 6725
+ 54 6717
= 8095 0
+ 3992 3964
+ 3979 8097
+ 3790 8098
+ 3772 8099
+ 51 8100
+ 5235 8101
+ 5234 8100
= 8103 6796
+ 3963 4006
+ 3962 8105
+ 3807 8106
+ 3790 8107
+ 5241 8108
= 8109 6824
+ 51 8108
+ 5245 8111
= 8112 6829
imp 8110 8113
imp 4186 8114
+ 3993 5638
+ 3980 8116
+ 3992 8117
+ 3807 8118
+ 5251 8119
= 8120 8
+ 51 8119
+ 5255 8122
= 8123 4201
imp 8121 8124
imp 4186 8125
all 8126
+ 4019 5652
+ 3999 8128
+ 3963 8129
+ 3992 8130
+ 5262 8131
= 8132 8
+ 51 8131
+ 5266 8134
= 8135 348
imp 8133 8136
imp 4206 8137
all 8138
all 8139
spec 5288 8100 5289
spec 8140 1 8141
spec 8127 6796 8142
spec 8115 0 8143
mp 4186 8144 4241
+ 3984 8099
= 8146 6795
+ 4003 8107
= 8148 6823
+ 58 8107
+ 5299 8150
= 8151 6893
imp 8149 8152
imp 4113 8153
+ 4029 8118
= 8155 8
+ 58 8118
+ 5307 8157
= 8158 4036
imp 8156 8159
imp 4113 8160
all 8161
+ 4052 8130
= 8163 8
+ 58 8130
+ 5316 8165
= 8166 348
imp 8164 8167
imp 4132 8168
all 8169
all 8170
spec 5333 8099 5334
spec 8171 54 8172
spec 8162 6795 8173
spec 8154 8 8174
mp 4113 8175 4181
+ 3983 8098
= 8177 6794
+ 4002 8106
= 8179 6822
+ 58 8106
+ 4190 8181
= 8182 6939
imp 8180 8183
imp 4113 8184
+ 4028 8117
= 8186 8
+ 58 8117
+ 4199 8188
= 8189 4036
imp 8187 8190
imp 4113 8191
all 8192
+ 4051 8129
= 8194 8
+ 58 8129
+ 4210 8196
= 8197 348
imp 8195 8198
imp 4132 8199
all 8200
all 8201
spec 7502 8098 7503
spec 8202 54 8203
spec 8193 6794 8204
spec 8185 20 8205
mp 4113 8206 4181
+ 3982 8097
= 8208 6793
+ 4001 8105
= 8210 6821
+ 51 8105
+ 4248 8212
= 8213 6985
imp 8211 8214
imp 4186 8215
+ 4027 8116
= 8217 8
+ 51 8116
+ 4257 8219
= 8220 4201
imp 8218 8221
imp 4186 8222
all 8223
+ 4050 8128
= 8225 8
+ 51 8128
+ 4266 8227
= 8228 348
imp 8226 8229
imp 4206 8230
all 8231
all 8232
spec 5411 8097 5412
spec 8233 1 8234
spec 8224 6793 8235
spec 8216 125 8236
mp 4186 8237 4241
+ 58 4006
+ 4294 8239
= 8240 7030
imp 7027 8241
imp 4113 8242
+ 58 5638
+ 4303 8244
= 8245 4036
imp 7035 8246
imp 4113 8247
all 8248
+ 58 5652
+ 4312 8250
= 8251 348
imp 7043 8252
imp 4132 8253
all 8254
all 8255
spec 7348 3964 7349
spec 8256 54 8257
spec 8249 6792 8258
spec 8243 140 8259
mp 4113 8260 4181
mp 7025 8261 7096
mp 8209 8238 8262
mp 8178 8207 8263
mp 8147 8176 8264
mp 8104 8145 8265
= 6725 8101
= 6717 0
= 8095 5496
imp 8268 8269
imp 5495 8270
= 6741 0
+ 54 6741
= 8273 11
imp 8272 8274
imp 5500 8275
all 8276
spec 5510 6725 5511
spec 8277 5235 8278
spec 8271 8101 8279
mp 5493 8280 5580
+ 3972 8099
+ 51 8282
+ 8283 5237
+ 8282 5236
= 8285 8100
+ 934 8107
+ 8287 5242
= 8288 8108
+ 51 8287
+ 8290 5246
= 8291 8111
imp 8289 8292
imp 4186 8293
+ 3979 8118
+ 8295 5252
= 8296 8
+ 51 8295
+ 8298 5256
= 8299 4201
imp 8297 8300
imp 4186 8301
all 8302
+ 3962 8130
+ 8304 5263
= 8305 8
+ 51 8304
+ 8307 5267
= 8308 348
imp 8306 8309
imp 4206 8310
all 8311
all 8312
+ 4042 5667
+ 4025 8314
+ 3993 8315
+ 3980 8316
+ 8317 125
= 8318 8
+ 51 8317
+ 8320 4073
= 8321 348
imp 8319 8322
imp 4206 8323
all 8324
all 8325
all 8326
spec 4234 8282 4235
spec 8327 5236 8328
spec 8313 1 8329
spec 8303 8100 8330
spec 8294 0 8331
mp 4186 8332 4241
+ 8099 4725
= 8334 8099
+ 8107 4733
= 8336 8107
+ 51 8107
+ 8338 5300
= 8339 8150
imp 8337 8340
imp 4113 8341
+ 8118 4744
= 8343 8
+ 51 8118
+ 8345 5308
= 8346 4036
imp 8344 8347
imp 4113 8348
all 8349
+ 8130 4756
= 8351 8
+ 51 8130
+ 8353 5317
= 8354 348
imp 8352 8355
imp 4132 8356
all 8357
all 8358
+ 8316 125
= 8360 8
+ 51 8316
+ 8362 4146
= 8363 348
imp 8361 8364
imp 4132 8365
all 8366
all 8367
all 8368
spec 4162 8099 4175
spec 8369 4725 8370
spec 8359 54 8371
spec 8350 8099 8372
spec 8342 8 8373
mp 4113 8374 4181
+ 8098 4724
= 8376 8098
+ 8106 4732
= 8378 8106
+ 8181 4833
= 8380 8181
imp 8379 8381
imp 3991 8382
+ 8117 4743
= 8384 8
+ 8188 4840
= 8386 4036
imp 8385 8387
imp 3991 8388
all 8389
+ 8129 4755
= 8391 8
+ 8196 4848
= 8393 348
imp 8392 8394
imp 4041 8395
all 8396
all 8397
+ 8315 125
= 8399 8
+ 58 8315
+ 8401 4073
= 8402 348
imp 8400 8403
imp 4041 8404
all 8405
all 8406
all 8407
spec 4089 8098 4102
spec 8408 4724 8409
spec 8398 54 8410
spec 8390 8098 8411
spec 8383 20 8412
mp 3991 8413 4108
+ 8097 4402
= 8415 8097
+ 8105 4415
= 8417 8105
+ 8212 4875
= 8419 8212
imp 8418 8420
imp 4186 8421
+ 8116 4431
= 8423 8
+ 8219 4882
= 8425 4201
imp 8424 8426
imp 4186 8427
all 8428
+ 8128 4448
= 8430 8
+ 8227 4890
= 8432 348
imp 8431 8433
imp 4206 8434
all 8435
all 8436
+ 8314 125
= 8438 8
+ 51 8314
+ 8440 4073
= 8441 348
imp 8439 8442
imp 4206 8443
all 8444
all 8445
all 8446
spec 4234 8097 4235
spec 8447 4402 8448
spec 8437 1 8449
spec 8429 8097 8450
spec 8422 125 8451
mp 4186 8452 4241
+ 8239 4626
= 8454 8239
imp 5814 8455
imp 3991 8456
+ 8244 4633
= 8458 4036
imp 5820 8459
imp 3991 8460
all 8461
+ 8250 4641
= 8463 348
imp 5828 8464
imp 4041 8465
all 8466
all 8467
+ 58 5667
+ 8469 4073
= 8470 348
imp 5837 8471
imp 4041 8472
all 8473
all 8474
all 8475
spec 4089 3964 4102
spec 8476 4401 8477
spec 8468 54 8478
spec 8462 3964 8479
spec 8457 140 8480
mp 3991 8481 4108
mp 5812 8482 5878
mp 8416 8453 8483
mp 8377 8414 8484
mp 8335 8375 8485
mp 8286 8333 8486
= 6724 8283
+ 3972 8287
= 6716 8489
+ 8489 0
= 6717 8491
imp 613 8492
imp 8490 8493
= 6740 8
= 6741 11
imp 5501 8496
imp 8495 8497
all 8498
= 6764 8
+ 6764 20
= 8501 11
imp 613 8502
imp 8500 8503
all 8504
all 8505
spec 930 6724 1577
spec 8506 8 8507
spec 8499 8283 8508
spec 8494 5237 8509
= 6716 0
+ 3790 7135
+ 3972 8512
+ 51 8513
+ 8514 6808
+ 8513 6807
= 8516 8282
+ 3807 7145
+ 934 8518
+ 8519 6818
= 8520 8287
+ 51 8519
+ 8522 6827
= 8523 8290
imp 8521 8524
imp 4186 8525
+ 3992 7159
+ 3979 8527
+ 8528 6839
= 8529 8
+ 51 8528
+ 8531 6843
= 8532 4201
imp 8530 8533
imp 4186 8534
all 8535
+ 3963 7174
+ 3962 8537
+ 8538 6855
= 8539 8
+ 51 8538
+ 8541 6859
= 8542 348
imp 8540 8543
imp 4206 8544
all 8545
all 8546
+ 4042 4466
+ 4025 8548
+ 3993 8549
+ 3980 8550
+ 8551 125
= 8552 8
+ 51 8551
+ 8554 4073
= 8555 348
imp 8553 8556
imp 4206 8557
all 8558
all 8559
all 8560
spec 4234 8513 4235
spec 8561 6807 8562
spec 8547 1 8563
spec 8536 8282 8564
spec 8526 0 8565
mp 4186 8566 4241
+ 8512 6806
= 8568 8099
+ 8518 6817
= 8570 8107
+ 51 8518
+ 8572 6891
= 8573 8338
imp 8571 8574
imp 4186 8575
+ 8527 6838
= 8577 8
+ 51 8527
+ 8579 6900
= 8580 4201
imp 8578 8581
imp 4186 8582
all 8583
+ 8537 6854
= 8585 8
+ 51 8537
+ 8587 6909
= 8588 348
imp 8586 8589
imp 4206 8590
all 8591
all 8592
+ 8550 125
= 8594 8
+ 51 8550
+ 8596 4073
= 8597 348
imp 8595 8598
imp 4206 8599
all 8600
all 8601
all 8602
spec 4234 8512 4235
spec 8603 6806 8604
spec 8593 1 8605
spec 8584 8099 8606
spec 8576 8 8607
mp 4186 8608 4241
+ 7135 6805
= 8610 8098
+ 7145 6816
= 8612 8106
+ 58 7145
+ 8614 6937
= 8615 8181
imp 8613 8616
imp 3991 8617
+ 7159 6837
= 8619 8
+ 58 7159
+ 8621 6946
= 8622 4036
imp 8620 8623
imp 3991 8624
all 8625
+ 7174 6853
= 8627 8
+ 58 7174
+ 8629 6955
= 8630 348
imp 8628 8631
imp 4041 8632
all 8633
all 8634
+ 8549 125
= 8636 8
+ 58 8549
+ 8638 4073
= 8639 348
imp 8637 8640
imp 4041 8641
all 8642
all 8643
all 8644
spec 4089 7135 4102
spec 8645 6805 8646
spec 8635 54 8647
spec 8626 8098 8648
spec 8618 20 8649
mp 3991 8650 4108
+ 7134 3965
= 8652 8097
+ 7144 4007
= 8654 8105
+ 7297 6983
= 8656 8212
imp 8655 8657
imp 4186 8658
+ 7158 5639
= 8660 8
+ 7304 6992
= 8662 4201
imp 8661 8663
imp 4186 8664
all 8665
+ 7173 5653
= 8667 8
+ 7312 7001
= 8669 348
imp 8668 8670
imp 4206 8671
all 8672
all 8673
+ 8548 125
= 8675 8
+ 51 8548
+ 8677 4073
= 8678 348
imp 8676 8679
imp 4206 8680
all 8681
all 8682
all 8683
spec 4234 7134 4235
spec 8684 3965 8685
spec 8674 1 8686
spec 8666 8097 8687
spec 8659 125 8688
mp 4186 8689 4241
+ 4401 3964
= 8691 3964
+ 4414 4006
= 8693 4006
+ 7324 4296
= 8695 8239
imp 8694 8696
imp 3991 8697
+ 4430 5638
= 8699 8
+ 7329 5821
= 8701 4036
imp 8700 8702
imp 3991 8703
all 8704
+ 4447 5652
= 8706 8
+ 7335 5829
= 8708 348
imp 8707 8709
imp 4041 8710
all 8711
all 8712
+ 58 4466
+ 8714 4073
= 8715 348
imp 4649 8716
imp 4041 8717
all 8718
all 8719
all 8720
spec 4089 4401 4102
spec 8721 3964 8722
spec 8713 54 8723
spec 8705 3964 8724
spec 8698 140 8725
mp 3991 8726 4108
+ 4664 4338
= 8728 4338
imp 4113 8729
imp 4113 8730
= 8728 4036
imp 4342 8732
imp 4113 8733
all 8734
= 8728 348
imp 4342 8736
imp 4132 8737
all 8738
all 8739
spec 4685 54 4686
spec 8740 54 8741
spec 8735 54 8742
spec 8731 436 8743
mp 4113 8744 4181
mp 4113 8745 4181
mp 8692 8727 8746
mp 8653 8690 8747
mp 8611 8651 8748
mp 8569 8609 8749
mp 8517 8567 8750
= 1382 8514
+ 3972 8519
= 6715 8753
+ 8753 0
= 6716 8755
imp 7106 8756
imp 8754 8757
= 6739 8
= 6740 11
imp 7112 8760
imp 8759 8761
all 8762
= 6762 8
+ 6762 20
= 8765 11
imp 613 8766
imp 8764 8767
all 8768
all 8769
spec 930 1382 1577
spec 8770 572 8771
spec 8763 8514 8772
spec 8758 6808 8773
= 6715 0
+ 7387 7138
+ 7386 7137
= 8777 8513
+ 7392 7147
= 8779 8519
+ 7395 7151
= 8781 8522
imp 8780 8782
imp 4186 8783
+ 7401 7161
= 8785 8
+ 7404 7165
= 8787 4201
imp 8786 8788
imp 4186 8789
all 8790
+ 7411 7176
= 8792 8
+ 7414 7180
= 8794 348
imp 8793 8795
imp 4206 8796
all 8797
all 8798
+ 3993 4768
+ 3980 8800
+ 8801 125
= 8802 8
+ 51 8801
+ 8804 4073
= 8805 348
imp 8803 8806
imp 4206 8807
all 8808
all 8809
all 8810
spec 4234 7386 4235
spec 8811 7137 8812
spec 8799 1 8813
spec 8791 8513 8814
spec 8784 0 8815
mp 4186 8816 4241
+ 7385 7136
= 8818 8512
+ 7391 7146
= 8820 8518
+ 7442 7210
= 8822 8572
imp 8821 8823
imp 4186 8824
+ 7400 7160
= 8826 8
+ 7449 7218
= 8828 4201
imp 8827 8829
imp 4186 8830
all 8831
+ 7410 7175
= 8833 8
+ 7457 7227
= 8835 348
imp 8834 8836
imp 4206 8837
all 8838
all 8839
+ 8800 125
= 8841 8
+ 51 8800
+ 8843 4073
= 8844 348
imp 8842 8845
imp 4206 8846
all 8847
all 8848
all 8849
spec 4234 7385 4235
spec 8850 7136 8851
spec 8840 1 8852
spec 8832 8512 8853
spec 8825 8 8854
mp 4186 8855 4241
+ 4724 7135
= 8857 7135
+ 4732 7145
= 8859 7145
+ 7478 7255
= 8861 8614
imp 8860 8862
imp 3991 8863
+ 4743 7159
= 8865 8
+ 7483 7263
= 8867 4036
imp 8866 8868
imp 3991 8869
all 8870
+ 4755 7174
= 8872 8
+ 7489 7272
= 8874 348
imp 8873 8875
imp 4041 8876
all 8877
all 8878
+ 58 4768
+ 8880 4073
= 8881 348
imp 4856 8882
imp 4041 8883
all 8884
all 8885
all 8886
spec 4089 4724 4102
spec 8887 7135 8888
spec 8879 54 8889
spec 8871 7135 8890
spec 8864 20 8891
mp 3991 8892 4108
+ 4402 7134
= 8894 7134
+ 4415 7144
= 8896 7144
+ 4875 7297
= 8898 7297
imp 8897 8899
imp 4186 8900
+ 4431 7158
= 8902 8
+ 4882 7304
= 8904 4201
imp 8903 8905
imp 4186 8906
all 8907
+ 4448 7173
= 8909 8
+ 4890 7312
= 8911 348
imp 8910 8912
imp 4206 8913
all 8914
all 8915
spec 6450 7134 6451
spec 8916 1 8917
spec 8908 7134 8918
spec 8901 125 8919
mp 4186 8920 4241
+ 4626 7324
= 8922 7324
imp 4914 8923
imp 4113 8924
+ 4633 7329
= 8926 4036
imp 4920 8927
imp 4113 8928
all 8929
+ 4641 7335
= 8931 348
imp 4927 8932
imp 4132 8933
all 8934
all 8935
+ 4650 4146
= 8937 348
imp 4649 8938
imp 4132 8939
all 8940
all 8941
all 8942
spec 4162 4401 4175
spec 8943 4401 8944
spec 8936 54 8945
spec 8930 4401 8946
spec 8925 140 8947
mp 4113 8948 4181
mp 4912 8949 4965
mp 8895 8921 8950
mp 8858 8893 8951
mp 8819 8856 8952
mp 8778 8817 8953
= 125 7536
+ 7536 0
= 6715 8956
imp 4980 8957
imp 8955 8958
= 6739 11
imp 3868 8960
imp 3825 8961
all 8962
+ 436 20
= 8964 11
imp 613 8965
imp 3838 8966
all 8967
all 8968
spec 930 20 1577
spec 8969 140 8970
spec 8963 7387 8971
spec 8959 7138 8972
mp 7512 8973 7585
mp 7360 8974 7666
subst 8775 8776 8514 8954 8975
mp 8752 8774 8976
mp 7102 8977 7804
subst 8511 8515 8283 8751 8978
mp 8488 8510 8979
mp 5492 8980 5617
subst 8268 8284 8101 8487 8981
mp 8267 8281 8982
subst 8096 8102 6797 8266 8983
spec 932 6725 1577
subst 8093 8094 6797 8984 8985
mp 8069 8092 8986
mp 5884 8987 6526
subst 6790 7810 6797 8068 8988
subst 6790 6797 6781 7809 8989
mp 6787 6788 8990
intro 8991
mp 6738 6785 8992
+ 6728 0
= 8994 6716
imp 8995 92
all 8996
imp 8997 92
+ 6745 0
= 8999 6740
imp 9000 92
all 9001
imp 9002 92
+ 6740 8
= 6751 9004
imp 9005 92
all 9006
imp 9007 92
imp 6710 9008
imp 9003 9009
+ 7118 0
= 9011 6764
imp 9012 92
all 9013
imp 9014 92
+ 7120 0
+ 6764 8
= 9016 9017
imp 9018 92
all 9019
imp 9020 92
imp 121 9021
imp 9015 9022
all 9023
+ 572 728
+ 9025 1079
+ 9026 0
= 9027 125
imp 9028 92
all 9029
imp 9030 92
+ 9026 20
+ 9032 0
= 9033 148
imp 9034 92
all 9035
imp 9036 92
imp 121 9037
imp 9031 9038
all 9039
all 9040
spec 157 6780 1577
spec 9041 6724 9042
spec 9024 572 9043
spec 9010 8 9044
= 6643 6698
imp 9046 92
all 9047
imp 9048 92
+ 6727 0
= 9050 6715
imp 9051 92
all 9052
imp 9053 92
+ 6744 0
= 9055 6739
imp 9056 92
all 9057
imp 9058 92
= 3854 8
imp 9060 92
all 9061
imp 9062 92
+ 6739 8
= 8999 9064
imp 9065 92
all 9066
imp 9067 92
imp 9063 9068
imp 9059 9069
+ 7117 0
= 9071 6762
imp 9072 92
all 9073
imp 9074 92
+ 7374 0
+ 6762 8
= 9076 9077
imp 9078 92
all 9079
imp 9080 92
imp 121 9081
imp 9075 9082
all 9083
+ 9025 0
= 9085 125
imp 9086 92
all 9087
imp 9088 92
+ 9025 20
+ 9090 0
= 9091 148
imp 9092 92
all 9093
imp 9094 92
imp 121 9095
imp 9089 9096
all 9097
all 9098
spec 157 6779 1577
spec 9099 1382 9100
spec 9084 140 9101
spec 9070 572 9102
= 126 436
imp 9104 92
all 9105
imp 9106 92
= 592 140
imp 9108 92
all 9109
imp 9110 92
= 9055 1388
imp 9112 92
all 9113
imp 9114 92
imp 6642 9115
imp 9111 9116
= 571 436
imp 9118 92
all 9119
imp 9120 92
+ 7525 0
= 9122 1415
imp 9123 92
all 9124
imp 9125 92
imp 121 9126
imp 9121 9127
all 9128
+ 572 0
= 9130 125
imp 9131 92
all 9132
imp 9133 92
+ 572 20
+ 9135 0
= 9136 148
imp 9137 92
all 9138
imp 9139 92
imp 121 9140
imp 9134 9141
all 9142
all 9143
spec 157 9 1577
spec 9144 20 9145
spec 9129 20 9146
spec 9117 140 9147
mp 3806 9148 1577
imp 5501 6642
spec 123 20 1577
spec 9150 140 9151
mp 3835 9152 1577
mp 9107 9149 9153
mp 9054 9103 9154
imp 4980 9063
spec 123 140 1577
spec 9156 572 9157
mp 3837 9158 1577
mp 9049 9155 9159
mp 8998 9045 9160
mp 6703 9161 1577
mp 6734 8993 9162
mp 6723 6726 9163
intro 9164
mp 6704 6714 9165
mp 3853 6697 9166
intro 9167
intro 9168
intro 9169
intro 9170
intro 9171
intro 9172
gen 9173
gen 9174
gen 9175
gen 9176
gen 9177
gen 9178
spec 3849 0 9179
spec 3848 3760 9180
spec 3834 58 9181
spec 3820 234 9182
spec 3802 20 9183
spec 3784 62 9184
mp 960 9185 1577
mp 985 9186 1577
mp 3759 9187 1577
mp 3761 9188 1577
mp 59 9189 1577
mp 3762 9190 1577
intro 9191
= 3774 0
= 0 9
= 9 0
+ 0 54
spec 18 0 1577
spec 17 54 9197
+ 8 54
= 0 9199
= 9199 0
s 2
s 5591
= 9203 206
refl 9202
law 9205
subst 9204 2 0 4992 9206
addS 0 1
law 9208
subst 9201 9202 206 9207 9209
refl 9196
law 9211
subst 9200 9196 206 9210 9212
subst 9195 9196 263 9198 9213
refl 206
law 9215
subst 9194 206 263 9214 9216
* 54 263
* 54 5231
= 9219 0
* 54 54
+ 9221 58
+ 9221 3772
= 9223 0
+ 54 58
+ 54 3772
= 9226 263
refl 9225
law 9228
subst 9227 58 0 5070 9229
+ 0 3772
= 9223 9231
spec 59 54 1577
refl 9222
law 9234
subst 9232 9221 54 9233 9235
subst 9224 9225 263 9230 9236
= 9218 9222
* 54 11
+ 3772 58
= 9239 9240
all 9241
spec 77 54 1577
spec 9242 54 9243
spec 9238 0 9244
subst 9220 9222 263 9237 9245
= 3774 58
refl 3760
law 9248
subst 9247 206 263 9214 9249
subst 9193 9218 263 9246 9250
subst 9193 263 206 9217 9251
mp 3762 9192 9252
intro 9253
mp 59 9254 5070
intro 9255
* 0 9
= 981 9257
refl 234
law 9259
subst 9258 8 54 1577 9260
mp 3761 9256 9261
intro 9262
= 72 67
refl 62
law 9265
subst 9264 8 54 1577 9266
mp 3759 9263 9267
intro 9268
imp 312 204
+ 161 0
= 9271 140
imp 9272 92
imp 538 9273
imp 9274 92
imp 9275 92
all 9276
imp 9277 92
imp 318 9278
imp 9279 92
imp 9270 9280
imp 9281 92
* 125 9
= 571 9283
imp 9284 92
all 9285
imp 9286 92
imp 9282 9287
imp 318 9288
= 298 436
imp 9290 92
imp 297 9291
imp 9292 92
imp 9293 92
all 9294
imp 9295 92
imp 343 9296
imp 9297 92
imp 557 9298
imp 9299 92
= 9130 981
imp 9301 92
all 9302
imp 9303 92
imp 9300 9304
imp 343 9305
all 9306
spec 989 20 1577
spec 9307 8 9308
spec 9289 0 9309
mp 343 9310 1577
mp 561 9311 1577
mp 985 9269 9312
intro 9313
all 9273
imp 9315 92
imp 9282 9316
all 9291
imp 9318 92
imp 9300 9319
all 9320
spec 963 20 1577
spec 9321 8 9322
spec 9317 0 9323
mp 561 9324 1577
mp 960 9314 9325
intro 9326
imp 768 267
imp 246 92
spec 568 0 1577
spec 567 1 9330
+ 9203 0
= 9332 5591
imp 9333 92
all 9334
imp 9335 92
spec 194 2 1577
+ 5231 0
= 9338 5591
imp 9339 92
all 9340
imp 9341 92
= 9332 5231
imp 9343 92
all 9344
imp 9345 92
s 7549
+ 9347 0
= 9348 5232
imp 9349 92
all 9350
imp 9351 92
+ 5232 0
= 9353 8
imp 9354 92
all 9355
imp 9356 92
= 9348 8
imp 9358 92
all 9359
imp 9360 92
imp 9357 9361
imp 9352 9362
= 1422 20
imp 9364 92
all 9365
imp 9366 92
= 1422 8
imp 9368 92
all 9369
imp 9370 92
imp 121 9371
imp 9367 9372
all 9373
spec 138 9202 1577
spec 9374 263 9375
spec 9363 2 9376
+ 9202 1
= 9378 263
spec 9344 1 1577
+ 9203 1
= 9381 0
= 0 5231
= 5231 0
spec 6085 0 6105
mp 4113 9385 4181
mp 3991 9386 4108
= 0 4335
= 54 4336
+ 3972 54
= 54 9390
+ 9390 0
= 5231 9392
imp 117 9393
imp 9391 9394
spec 5510 0 5511
spec 5509 4336 9396
spec 9395 4335 9397
spec 5519 54 5521
mp 5563 9399 5574
mp 9389 9398 9400
+ 3772 1
= 0 9402
= 9402 0
= 9402 2
refl 4335
law 9406
subst 9405 58 0 5070 9407
subst 9404 2 0 4992 9408
subst 9403 4335 0 9409 9407
mp 9388 9401 9410
subst 9384 6082 4338 9387 9411
refl 263
law 9413
subst 9383 263 4338 9412 9414
spec 5855 0 5875
mp 3991 9416 4108
mp 3991 9417 4108
= 1 4664
= 9202 4338
+ 3772 54
= 9203 9421
+ 9421 0
= 9381 9423
imp 5888 9424
imp 9422 9425
= 9347 8
+ 9347 1
= 9428 11
imp 5888 9429
imp 9427 9430
all 9431
= 1421 8
+ 1421 20
= 9434 11
imp 613 9435
imp 9433 9436
all 9437
all 9438
spec 930 9202 1577
spec 9439 1 9440
spec 9432 4338 9441
spec 9426 4664 9442
= 9203 0
+ 54 2
+ 54 5591
= 9446 0
= 2 4335
= 5591 0
= 9446 9392
imp 9449 9450
imp 9391 9451
= 7549 0
+ 54 7549
= 9454 11
imp 9453 9455
imp 5500 9456
all 9457
spec 5510 2 5511
spec 9458 4336 9459
spec 9452 4335 9460
mp 9389 9461 9400
+ 4335 4664
= 9463 4335
imp 4186 9464
imp 3991 9465
= 9463 4036
imp 4669 9467
imp 3991 9468
all 9469
= 9463 348
imp 4669 9471
imp 4041 9472
all 9473
all 9474
spec 4359 1 4360
spec 9475 54 9476
spec 9470 1 9477
spec 9466 0 9478
mp 3991 9479 4108
mp 4186 9480 4241
= 8 9402
+ 9402 0
= 5591 9483
imp 5888 9484
imp 9482 9485
= 7549 11
imp 5888 9487
imp 40 9488
all 9489
spec 929 1 4985
spec 9490 4335 9491
spec 9486 4664 9492
mp 9388 9493 9410
spec 6491 1 6492
mp 6514 9495 6520
mp 9419 9494 9496
subst 9449 9463 4335 9481 9497
mp 9448 9462 9498
subst 9447 6082 4338 9387 9499
spec 932 2 1577
subst 9444 9445 4338 9500 9501
mp 9420 9443 9502
mp 9419 9503 9496
subst 9382 5852 4338 9418 9504
subst 9382 4338 263 9415 9505
mp 9379 9380 9506
intro 9507
mp 9346 9377 9508
= 9353 21
imp 9510 92
all 9511
imp 9512 92
imp 121 9513
imp 343 9514
= 9353 148
imp 9516 92
all 9517
imp 9518 92
imp 121 9519
imp 318 9520
all 9521
all 9522
spec 157 54 1577
spec 9523 0 9524
spec 9522 0 9525
spec 9515 1 9526
imp 5516 267
spec 123 54 1577
spec 9528 0 9529
subst 6674 0 54 1577 6676
mp 5516 9530 9531
mp 267 9527 9532
mp 246 9533 1577
mp 9342 9509 9534
mp 9336 9337 9535
intro 9536
mp 9329 9331 9537
intro 9538
gen 9539
spec 9328 8 9540
mp 1361 9541 1577
mp 343 9327 9542
intro 9543
intro 9544
gen 9545
gen 9546
gen 9547
mp 1366 1577 9548
= 9130 140
imp 9550 92
all 9551
imp 9552 92
s 1087
+ 9554 0
= 9555 470
imp 9556 92
all 9557
imp 9558 92
imp 121 9559
imp 343 9560
imp 9553 9561
all 9562
= 6699 125
imp 9564 92
all 9565
imp 9566 92
s 1083
+ 9568 0
= 9569 161
imp 9570 92
all 9571
imp 9572 92
imp 121 9573
imp 343 9574
imp 9567 9575
all 9576
all 9577
spec 1006 20 1577
spec 9578 8 9579
spec 9563 0 9580
spec 1003 0 9581
mp 1370 9582 1577
mp 267 9583 1577
spec 110 0 1577
mp 110 9584 9585
intro 9586
intro 9587
gen 9588
gen 9589
gen 9590
mp 1381 1577 9591
+ 8 436
+ 9593 7610
s 9594
+ 9595 0
+ 7592 8964
= 9596 9597
imp 9598 92
all 9599
imp 9600 92
imp 347 9601
+ 8 728
+ 9603 5168
s 9604
+ 9605 0
+ 728 20
+ 4163 9607
= 9606 9608
imp 9609 92
all 9610
imp 9611 92
imp 347 9612
all 9613
+ 8 125
+ 728 1
+ 9615 9616
s 9617
+ 9618 0
+ 1 728
+ 9620 924
= 9619 9621
imp 9622 92
all 9623
imp 9624 92
imp 347 9625
all 9626
all 9627
+ 9615 7610
s 9629
+ 9630 0
+ 7592 924
= 9631 9632
imp 9633 92
all 9634
imp 9635 92
imp 347 9636
all 9637
all 9638
all 9639
+ 9632 0
= 9641 9629
imp 9642 92
all 9643
imp 9644 92
imp 9645 92
+ 4163 943
+ 9647 0
= 9648 8
imp 9649 92
all 9650
imp 9651 92
imp 9652 92
= 10 9647
imp 9654 92
all 9655
imp 9656 92
imp 9653 9657
+ 45 1383
+ 1387 21
spec 568 9660 1577
spec 9658 9659 9661
+ 20 9629
s 9663
+ 9664 0
= 9665 9663
imp 9666 92
all 9667
imp 9668 92
+ 8 9659
spec 194 9670 1577
+ 9 9632
+ 9672 0
= 9673 9663
imp 9674 92
all 9675
imp 9676 92
= 9665 9672
imp 9678 92
all 9679
imp 9680 92
+ 1382 5168
+ 125 9682
s 9683
+ 9684 0
+ 181 9647
= 9685 9686
imp 9687 92
all 9688
imp 9689 92
+ 9686 0
= 9691 8
imp 9692 92
all 9693
imp 9694 92
= 9685 8
imp 9696 92
all 9697
imp 9698 92
imp 9695 9699
imp 9690 9700
+ 6715 9616
+ 140 9702
s 9703
+ 9704 0
= 9705 20
imp 9706 92
all 9707
imp 9708 92
= 9705 8
imp 9710 92
all 9711
imp 9712 92
imp 121 9713
imp 9709 9714
all 9715
+ 206 9660
s 9670
spec 138 9718 1577
spec 9716 9717 9719
spec 9701 9670 9720
+ 9718 1
= 9722 9717
spec 9679 1 1577
+ 9664 1
= 9725 0
+ 3807 54
+ 3790 9727
+ 3772 9728
+ 58 9729
= 0 9672
= 9672 0
+ 3979 54
+ 934 9733
+ 3972 9734
+ 58 9735
+ 3807 1
+ 3790 9737
+ 3772 9738
+ 51 9739
+ 9736 9740
+ 9735 9739
= 9742 9729
+ 3962 54
+ 3979 9744
+ 934 9745
+ 3992 1
+ 3807 9747
+ 3790 9748
+ 9746 9749
+ 3992 54
+ 3807 9751
+ 3790 9752
= 9750 9753
+ 58 9746
+ 51 9749
+ 9755 9756
+ 58 9753
= 9757 9758
imp 9754 9759
imp 3991 9760
+ 3992 3973
+ 3807 9762
+ 3983 9763
= 9764 8
+ 58 3983
+ 51 9763
+ 9766 9767
= 9768 4036
imp 9765 9769
imp 3991 9770
all 9771
+ 3963 3994
+ 3992 9773
+ 4002 9774
= 9775 8
+ 51 9774
+ 7254 9777
= 9778 348
imp 9776 9779
imp 4041 9780
all 9781
all 9782
+ 4028 125
= 9784 8
+ 7262 4073
= 9786 348
imp 9785 9787
imp 4041 9788
all 9789
all 9790
all 9791
spec 4089 9735 4102
spec 9792 9739 9793
spec 9783 54 9794
spec 9772 9729 9795
spec 9761 0 9796
mp 3991 9797 4108
+ 9734 9738
= 9799 9728
+ 9745 9748
= 9801 9752
+ 51 9745
+ 58 9748
+ 9803 9804
+ 58 9752
= 9805 9806
imp 9802 9807
imp 4113 9808
+ 3982 9762
= 9810 8
+ 51 3982
+ 58 9762
+ 9812 9813
= 9814 4036
imp 9811 9815
imp 4113 9816
all 9817
+ 4001 9773
= 9819 8
+ 58 9773
+ 4248 9821
= 9822 348
imp 9820 9823
imp 4132 9824
all 9825
all 9826
+ 4027 125
= 9828 8
+ 4257 4146
= 9830 348
imp 9829 9831
imp 4132 9832
all 9833
all 9834
all 9835
spec 4162 9734 4175
spec 9836 9738 9837
spec 9827 54 9838
spec 9818 9728 9839
spec 9809 8 9840
mp 4113 9841 4181
+ 9733 9737
= 9843 9727
+ 9744 9747
= 9845 9751
+ 51 9744
+ 58 9747
+ 9847 9848
+ 58 9751
= 9849 9850
imp 9846 9851
imp 4113 9852
= 6054 8
+ 51 3981
+ 58 3973
+ 9855 9856
= 9857 4036
imp 9854 9858
imp 4113 9859
all 9860
= 6056 8
+ 58 3994
+ 4294 9863
= 9864 348
imp 9862 9865
imp 4132 9866
all 9867
all 9868
+ 4026 125
= 9870 8
+ 4303 4146
= 9872 348
imp 9871 9873
imp 4132 9874
all 9875
all 9876
all 9877
spec 4162 9733 4175
spec 9878 9737 9879
spec 9869 54 9880
spec 9861 9727 9881
spec 9853 20 9882
mp 4113 9883 4181
spec 6085 125 6105
mp 4113 9885 4181
mp 3991 9886 4108
mp 9844 9884 9887
mp 9800 9842 9888
mp 9743 9798 9889
= 9660 9740
= 206 9736
+ 3772 9746
= 9 9893
= 9632 0
+ 9893 0
= 9672 9896
imp 9895 9897
imp 9894 9898
= 181 8
= 9647 0
= 9686 11
imp 9901 9902
imp 9900 9903
all 9904
+ 275 20
= 9906 11
imp 613 9907
imp 7519 9908
all 9909
all 9910
spec 930 206 1577
spec 9911 9660 9912
spec 9905 9736 9913
spec 9899 9740 9914
+ 51 9735
+ 3979 1
+ 934 9917
+ 3972 9918
+ 58 9919
+ 9916 9920
+ 9735 9919
= 9922 9735
+ 3962 1
+ 3979 9924
+ 934 9925
+ 9746 9926
= 9927 9746
+ 51 9746
+ 58 9926
+ 9929 9930
= 9931 9755
imp 9928 9932
imp 4113 9933
= 5340 8
+ 51 3983
+ 58 4724
+ 9936 9937
= 9938 4036
imp 9935 9939
imp 4113 9940
all 9941
= 5342 8
= 7479 348
imp 9943 9944
imp 4132 9945
all 9946
all 9947
+ 4199 4146
= 9949 348
imp 9785 9950
imp 4132 9951
all 9952
all 9953
all 9954
spec 4162 9735 4175
spec 9955 9919 9956
spec 9948 54 9957
spec 9942 9735 9958
spec 9934 0 9959
mp 4113 9960 4181
+ 9734 9918
= 9962 9734
+ 9745 9925
= 9964 9745
+ 51 9925
+ 9803 9966
= 9967 9803
imp 9965 9968
imp 4186 9969
= 5379 8
+ 51 4402
+ 9812 9972
= 9973 4201
imp 9971 9974
imp 4186 9975
all 9976
= 5381 8
= 5383 348
imp 9978 9979
imp 4206 9980
all 9981
all 9982
+ 4257 4073
= 9984 348
imp 9829 9985
imp 4206 9986
all 9987
all 9988
all 9989
spec 4234 9734 4235
spec 9990 9918 9991
spec 9983 1 9992
spec 9977 9734 9993
spec 9970 8 9994
mp 4186 9995 4241
+ 9733 9917
= 9997 9733
+ 9744 9924
= 9999 9744
+ 51 9924
+ 9847 10001
= 10002 9847
imp 10000 10003
imp 4186 10004
= 5418 8
+ 51 4401
+ 9855 10007
= 10008 4201
imp 10006 10009
imp 4186 10010
all 10011
= 5420 8
= 5422 348
imp 10013 10014
imp 4206 10015
all 10016
all 10017
+ 4303 4073
= 10019 348
imp 9871 10020
imp 4206 10021
all 10022
all 10023
all 10024
spec 4234 9733 4235
spec 10025 9917 10026
spec 10018 1 10027
spec 10012 9733 10028
spec 10005 20 10029
mp 4186 10030 4241
spec 5460 125 5483
mp 4186 10032 4241
mp 3991 10033 4108
mp 9998 10031 10034
mp 9963 9996 10035
mp 9923 9961 10036
= 0 9920
= 54 9916
+ 3972 9746
= 54 10040
+ 10040 0
= 5231 10042
imp 117 10043
imp 10041 10044
spec 5509 9916 9396
spec 10045 9920 10046
= 54 9735
spec 5519 9735 5521
= 54 9734
spec 5525 9734 5531
= 54 9733
spec 5535 9733 5541
spec 5545 54 5551
mp 5563 10054 5574
mp 10052 10053 10055
mp 10050 10051 10056
mp 10048 10049 10057
mp 10039 10047 10058
+ 3772 9926
= 0 10060
= 10060 0
+ 0 9919
+ 8 9926
= 10064 11
= 9926 0
+ 1 9918
+ 1 9925
= 10068 5
= 9925 0
+ 1 9917
+ 1 9924
= 10072 5
= 9924 0
= 9924 2
refl 9917
law 10076
subst 10075 3979 1 5037 10077
subst 10074 4185 1 4998 10078
refl 10071
law 10080
subst 10073 9917 1 10079 10081
+ 0 9924
= 9925 10083
refl 9918
law 10085
subst 10084 934 1 5048 10086
subst 10070 10071 4185 10082 10087
subst 10070 4185 1 4998 10088
refl 10067
law 10090
subst 10069 9918 1 10089 10091
+ 0 9925
= 9926 10093
refl 9919
law 10095
subst 10094 3972 1 5059 10096
subst 10066 10067 4185 10092 10097
subst 10066 4185 1 4998 10098
refl 10063
law 10100
subst 10065 9919 1 10099 10101
+ 0 9926
= 10060 10103
refl 9920
law 10105
subst 10104 58 0 5070 10106
subst 10062 10063 2 10102 10107
subst 10062 2 0 4992 10108
subst 10061 9920 0 10109 10106
mp 10038 10059 10110
subst 9384 9921 9736 10037 10111
spec 932 0 1577
subst 9195 263 9736 10112 10113
mp 9892 9915 10114
+ 934 9737
+ 3972 10116
+ 51 10117
+ 3790 9917
+ 3772 10119
+ 51 10120
+ 10118 10121
+ 10117 10120
= 10123 9739
+ 3979 9747
+ 934 10125
+ 3807 9924
+ 3790 10127
+ 10126 10128
= 10129 9749
+ 51 10126
+ 51 10128
+ 10131 10132
= 10133 9756
imp 10130 10134
imp 4186 10135
+ 3807 7134
+ 4407 10137
= 10138 8
+ 51 4407
+ 51 10137
+ 10140 10141
= 10142 4201
imp 10139 10143
imp 4186 10144
all 10145
+ 3992 7144
+ 4419 10147
= 10148 8
+ 51 10147
+ 4537 10150
= 10151 348
imp 10149 10152
imp 4206 10153
all 10154
all 10155
+ 4435 125
= 10157 8
+ 4545 4073
= 10159 348
imp 10158 10160
imp 4206 10161
all 10162
all 10163
all 10164
spec 4234 10117 4235
spec 10165 10120 10166
spec 10156 1 10167
spec 10146 9739 10168
spec 10136 0 10169
mp 4186 10170 4241
+ 10116 10119
= 10172 9738
+ 10125 10127
= 10174 9748
+ 51 10125
+ 58 10127
+ 10176 10177
= 10178 9804
imp 10175 10179
imp 4113 10180
+ 3974 7134
= 10182 8
+ 51 3974
+ 58 7134
+ 10184 10185
= 10186 4036
imp 10183 10187
imp 4113 10188
all 10189
+ 3995 7144
= 10191 8
+ 58 7144
+ 4582 10193
= 10194 348
imp 10192 10195
imp 4132 10196
all 10197
all 10198
+ 4021 125
= 10200 8
+ 4590 4146
= 10202 348
imp 10201 10203
imp 4132 10204
all 10205
all 10206
all 10207
spec 4162 10116 4175
spec 10208 10119 10209
spec 10199 54 10210
spec 10190 9738 10211
spec 10181 8 10212
mp 4113 10213 4181
+ 9737 9917
= 10215 9737
+ 9747 9924
= 10217 9747
+ 51 9747
+ 58 9924
+ 10219 10220
= 10221 9848
imp 10218 10222
imp 4113 10223
+ 3973 4401
= 10225 8
+ 51 3973
+ 58 4401
+ 10227 10228
= 10229 4036
imp 10226 10230
imp 4113 10231
all 10232
+ 3994 4414
= 10234 8
+ 4293 7324
= 10236 348
imp 10235 10237
imp 4132 10238
all 10239
all 10240
+ 4020 125
= 10242 8
+ 4302 4146
= 10244 348
imp 10243 10245
imp 4132 10246
all 10247
all 10248
all 10249
spec 4162 9737 4175
spec 10250 9917 10251
spec 10241 54 10252
spec 10233 9737 10253
spec 10224 20 10254
mp 4113 10255 4181
spec 9466 125 9478
mp 3991 10257 4108
mp 4186 10258 4241
mp 10216 10256 10259
mp 10173 10214 10260
mp 10124 10171 10261
= 21 10121
= 1387 10118
+ 3972 10126
= 7592 10265
= 924 0
+ 10265 0
= 9632 10268
imp 10267 10269
imp 10266 10270
= 4163 8
= 943 0
= 9647 11
imp 10273 10274
imp 10272 10275
all 10276
= 9620 8
+ 9620 20
= 10279 11
imp 613 10280
imp 10278 10281
all 10282
all 10283
spec 930 1387 1577
spec 10284 21 10285
spec 10277 10118 10286
spec 10271 10121 10287
= 7592 0
+ 51 9919
+ 10290 10118
+ 9919 10117
= 10292 10117
+ 9926 10126
= 10294 10126
+ 51 9926
+ 10296 10131
= 10297 10131
imp 10295 10298
imp 4186 10299
+ 4724 4407
= 10301 8
+ 51 4724
+ 10303 10140
= 10304 4201
imp 10302 10305
imp 4186 10306
all 10307
+ 4732 4419
= 10309 8
+ 4833 4537
= 10311 348
imp 10310 10312
imp 4206 10313
all 10314
all 10315
+ 4743 125
= 10317 8
+ 4840 4073
= 10319 348
imp 10318 10320
imp 4206 10321
all 10322
all 10323
all 10324
spec 4234 9919 4235
spec 10325 10117 10326
spec 10316 1 10327
spec 10308 10117 10328
spec 10300 0 10329
mp 4186 10330 4241
+ 9918 10116
= 10332 10116
+ 9925 10125
= 10334 10125
+ 9966 10176
= 10336 10176
imp 10335 10337
imp 4186 10338
= 4577 8
+ 9972 10184
= 10341 4201
imp 10340 10342
imp 4186 10343
all 10344
= 4579 8
+ 4875 4582
= 10347 348
imp 10346 10348
imp 4206 10349
all 10350
all 10351
+ 4431 125
= 10353 8
+ 4882 4073
= 10355 348
imp 10354 10356
imp 4206 10357
all 10358
all 10359
all 10360
spec 4234 9918 4235
spec 10361 10116 10362
spec 10352 1 10363
spec 10345 10116 10364
spec 10339 8 10365
mp 4186 10366 4241
+ 9917 9737
= 10368 9737
+ 9924 9747
= 10370 9747
+ 10001 10219
= 10372 10219
imp 10371 10373
imp 4186 10374
= 4622 8
+ 10007 10227
= 10377 4201
imp 10376 10378
imp 4186 10379
all 10380
= 4624 8
= 4627 348
imp 10382 10383
imp 4206 10384
all 10385
all 10386
+ 4430 125
= 10388 8
+ 4633 4073
= 10390 348
imp 10389 10391
imp 4206 10392
all 10393
all 10394
all 10395
spec 4234 9917 4235
spec 10396 9737 10397
spec 10387 1 10398
spec 10381 9737 10399
spec 10375 20 10400
mp 4186 10401 4241
spec 4668 125 4689
mp 4113 10403 4181
mp 4186 10404 4241
mp 10369 10402 10405
mp 10333 10367 10406
mp 10293 10331 10407
= 125 10118
= 1 10290
+ 3972 9926
= 1 10411
+ 10411 0
= 7592 10413
imp 4975 10414
imp 10412 10415
= 1 8
= 4163 11
imp 4980 10418
imp 10417 10419
all 10420
= 7539 11
imp 613 10422
imp 10417 10423
all 10424
all 10425
spec 930 1 1577
spec 10426 125 10427
spec 10421 10290 10428
spec 10416 10118 10429
= 1 9919
spec 6491 9919 6492
= 1 9918
spec 6496 9918 6497
= 1 9917
spec 6501 9917 6502
spec 6506 1 6507
mp 6514 10437 6520
mp 10435 10436 10438
mp 10433 10434 10439
mp 10431 10432 10440
mp 10410 10430 10441
= 0 10265
= 10265 0
+ 1 10117
+ 1 10126
= 10446 5
= 10126 0
+ 1 10116
+ 1 10125
= 10450 5
= 10125 0
+ 1 9737
+ 1 9747
= 10454 5
= 9747 0
= 9747 2
refl 9737
law 10458
subst 10457 3807 125 5103 10459
subst 10456 1383 125 5095 10460
refl 10453
law 10462
subst 10455 9737 125 10461 10463
+ 0 9747
= 10125 10465
refl 10116
law 10467
subst 10466 934 1 5048 10468
subst 10452 10453 1387 10464 10469
subst 10452 1387 125 5081 10470
refl 10449
law 10472
subst 10451 10116 125 10471 10473
+ 0 10125
= 10126 10475
refl 10117
law 10477
subst 10476 3972 1 5059 10478
subst 10448 10449 1387 10474 10479
subst 10448 1387 125 5081 10480
refl 10445
law 10482
subst 10447 10117 125 10481 10483
+ 0 10126
= 10265 10485
refl 10118
law 10487
subst 10486 51 1 5134 10488
subst 10444 10445 1387 10484 10489
subst 10444 1387 125 5081 10490
subst 10443 10118 125 10491 10488
mp 10409 10442 10492
subst 10289 10291 10118 10408 10493
mp 10264 10288 10494
+ 3972 10119
+ 51 10496
+ 3772 9918
+ 51 10498
+ 10497 10499
+ 10496 10498
= 10501 10120
+ 934 10127
+ 3790 9925
+ 10503 10504
= 10505 10128
+ 51 10503
+ 51 10504
+ 10507 10508
= 10509 10132
imp 10506 10510
imp 4186 10511
+ 7135 4403
= 10513 8
+ 51 7135
+ 51 4403
+ 10515 10516
= 10517 4201
imp 10514 10518
imp 4186 10519
all 10520
+ 7145 4416
= 10522 8
+ 7255 4536
= 10524 348
imp 10523 10525
imp 4206 10526
all 10527
all 10528
+ 7159 125
= 10530 8
+ 7263 4073
= 10532 348
imp 10531 10533
imp 4206 10534
all 10535
all 10536
all 10537
spec 4234 10496 4235
spec 10538 10498 10539
spec 10529 1 10540
spec 10521 10120 10541
spec 10512 0 10542
mp 4186 10543 4241
+ 10119 9918
= 10545 10119
+ 10127 9925
= 10547 10127
+ 51 10127
+ 58 9925
+ 10549 10550
= 10551 10177
imp 10548 10552
imp 4113 10553
+ 7134 4402
= 10555 8
+ 51 7134
+ 58 4402
+ 10557 10558
= 10559 4036
imp 10556 10560
imp 4113 10561
all 10562
+ 7144 4415
= 10564 8
+ 7297 4581
= 10566 348
imp 10565 10567
imp 4132 10568
all 10569
all 10570
+ 7158 125
= 10572 8
+ 7304 4146
= 10574 348
imp 10573 10575
imp 4132 10576
all 10577
all 10578
all 10579
spec 4162 10119 4175
spec 10580 9918 10581
spec 10571 54 10582
spec 10563 10119 10583
spec 10554 8 10584
mp 4113 10585 4181
+ 9917 9917
= 10587 9917
+ 9924 9924
= 10589 9924
+ 10220 10001
= 10591 10220
imp 10590 10592
imp 3991 10593
= 4911 8
+ 10228 10007
= 10596 4036
imp 10595 10597
imp 3991 10598
all 10599
= 4913 8
+ 7324 4626
= 10602 348
imp 10601 10603
imp 4041 10604
all 10605
all 10606
+ 7329 4073
= 10608 348
imp 10389 10609
imp 4041 10610
all 10611
all 10612
all 10613
spec 4089 9917 4102
spec 10614 9917 10615
spec 10607 54 10616
spec 10600 9917 10617
spec 10594 20 10618
mp 3991 10619 4108
spec 4942 125 4962
mp 4186 10621 4241
mp 4186 10622 4241
mp 10588 10620 10623
mp 10546 10586 10624
mp 10502 10544 10625
= 8 10499
= 20 10497
+ 3972 10503
= 125 10629
+ 10629 0
= 924 10631
imp 613 10632
imp 10630 10633
= 943 11
imp 5501 10635
imp 3825 10636
all 10637
spec 8969 8 8970
spec 10638 10497 10639
spec 10634 10499 10640
= 0 10629
= 10629 0
+ 1 10496
+ 1 10503
= 10645 5
= 10503 0
+ 1 10119
+ 1 10127
= 10649 5
= 10127 0
+ 20 9917
+ 125 9924
= 10653 126
refl 10652
law 10655
subst 10654 9917 1 10079 10656
= 10127 10083
refl 10119
law 10659
subst 10658 3790 20 7559 10660
subst 10651 10652 7549 10657 10661
subst 10651 7549 20 7551 10662
refl 10648
law 10664
subst 10650 10119 20 10663 10665
+ 0 10127
= 10503 10667
refl 10496
law 10669
subst 10668 3972 1 5059 10670
subst 10647 10648 7539 10666 10671
subst 10647 7539 20 7540 10672
refl 10644
law 10674
subst 10646 10496 20 10673 10675
+ 0 10503
= 10629 10677
refl 10497
law 10679
subst 10678 51 1 5134 10680
subst 10643 10644 7539 10676 10681
subst 10643 7539 20 7540 10682
subst 10642 10497 20 10683 10680
mp 10628 10641 10684
+ 3972 10504
= 0 10686
= 10686 0
+ 1 10498
+ 1 10504
= 10690 5
= 10504 0
+ 8 9918
+ 20 9925
= 10694 28
refl 10693
law 10696
subst 10695 9918 1 10089 10697
= 10504 10093
refl 10498
law 10700
subst 10699 3772 8 5601 10701
subst 10692 10693 5591 10698 10702
subst 10692 5591 8 5593 10703
refl 10689
law 10705
subst 10691 10498 8 10704 10706
+ 0 10504
= 10686 10708
refl 10499
law 10710
subst 10709 51 1 5134 10711
subst 10688 10689 5585 10707 10712
subst 10688 5585 8 5586 10713
subst 10687 10499 8 10714 10711
mp 10627 10685 10715
subst 10267 10500 10121 10626 10716
mp 10263 10495 10717
subst 9895 10122 9740 10262 10718
mp 9891 10115 10719
subst 9732 9741 9730 9890 10720
refl 9717
law 10722
subst 9731 9717 9730 10721 10723
+ 9730 10290
+ 9729 9919
= 10726 9729
+ 9753 9926
= 10728 9753
+ 9758 10296
= 10730 9758
imp 10729 10731
imp 3991 10732
+ 3807 8097
+ 10734 4724
= 10735 8
+ 58 10734
+ 10737 10303
= 10738 4036
imp 10736 10739
imp 3991 10740
all 10741
+ 3992 8105
+ 10743 4732
= 10744 8
+ 58 10743
+ 10746 4833
= 10747 348
imp 10745 10748
imp 4041 10749
all 10750
all 10751
+ 3963 8116
+ 10753 125
= 10754 8
+ 58 10753
+ 10756 4073
= 10757 348
imp 10755 10758
imp 4041 10759
all 10760
all 10761
all 10762
spec 4089 9729 4102
spec 10763 9919 10764
spec 10752 54 10765
spec 10742 9729 10766
spec 10733 0 10767
mp 3991 10768 4108
+ 9728 9918
= 10770 9728
+ 9752 9925
= 10772 9752
+ 9806 9966
= 10774 9806
imp 10773 10775
imp 3991 10776
= 8415 8
+ 58 8097
+ 10779 9972
= 10780 4036
imp 10778 10781
imp 3991 10782
all 10783
= 8417 8
+ 58 8105
+ 10786 4875
= 10787 348
imp 10785 10788
imp 4041 10789
all 10790
all 10791
+ 8116 125
= 10793 8
+ 58 8116
+ 10795 4073
= 10796 348
imp 10794 10797
imp 4041 10798
all 10799
all 10800
all 10801
spec 4089 9728 4102
spec 10802 9918 10803
spec 10792 54 10804
spec 10784 9728 10805
spec 10777 8 10806
mp 3991 10807 4108
+ 9727 9917
= 10809 9727
+ 9751 9924
= 10811 9751
+ 9850 10001
= 10813 9850
imp 10812 10814
imp 3991 10815
= 5811 8
+ 58 3964
+ 10818 10007
= 10819 4036
imp 10817 10820
imp 3991 10821
all 10822
= 5813 8
= 8454 348
imp 10824 10825
imp 4041 10826
all 10827
all 10828
+ 5638 125
= 10830 8
+ 8244 4073
= 10832 348
imp 10831 10833
imp 4041 10834
all 10835
all 10836
all 10837
spec 4089 9727 4102
spec 10838 9917 10839
spec 10829 54 10840
spec 10823 9727 10841
spec 10816 20 10842
mp 3991 10843 4108
spec 5855 125 5875
mp 3991 10845 4108
mp 3991 10846 4108
mp 10810 10844 10847
mp 10771 10808 10848
mp 10727 10769 10849
= 9718 9730
+ 3772 9753
= 9664 10852
+ 10852 0
= 9725 10854
imp 5888 10855
imp 10853 10856
= 9684 8
+ 9684 1
= 10859 11
imp 5888 10860
imp 10858 10861
all 10862
= 9704 8
+ 9704 20
= 10865 11
imp 613 10866
imp 10864 10867
all 10868
all 10869
spec 930 9718 1577
spec 10870 1 10871
spec 10863 9730 10872
spec 10857 10290 10873
= 9664 0
+ 54 9670
+ 54 9663
= 10877 0
+ 58 9739
+ 9916 10879
+ 58 9749
+ 9929 10881
= 10882 9758
imp 9754 10883
imp 4113 10884
+ 58 9763
+ 9936 10886
= 10887 4036
imp 9765 10888
imp 4113 10889
all 10890
+ 58 9774
+ 4190 10892
= 10893 348
imp 9776 10894
imp 4132 10895
all 10896
all 10897
spec 9955 9739 9956
spec 10898 54 10899
spec 10891 9729 10900
spec 10885 0 10901
mp 4113 10902 4181
mp 9743 10903 9889
= 9670 10879
= 9663 0
= 10877 10042
imp 10906 10907
imp 10041 10908
= 9683 0
+ 54 9683
= 10911 11
imp 10910 10912
imp 5500 10913
all 10914
spec 5510 9670 5511
spec 10915 9916 10916
spec 10909 10879 10917
mp 10039 10918 10058
+ 3972 9738
+ 58 10920
+ 10499 10921
+ 10498 10920
= 10923 9739
+ 934 9748
+ 10504 10925
= 10926 9749
+ 58 10925
+ 10508 10928
= 10929 10881
imp 10927 10930
imp 4113 10931
+ 3979 9762
+ 4403 10933
= 10934 8
+ 58 10933
+ 10516 10936
= 10937 4036
imp 10935 10938
imp 4113 10939
all 10940
+ 3962 9773
+ 4416 10942
= 10943 8
+ 58 10942
+ 4536 10945
= 10946 348
imp 10944 10947
imp 4132 10948
all 10949
all 10950
+ 4432 125
= 10952 8
+ 4544 4146
= 10954 348
imp 10953 10955
imp 4132 10956
all 10957
all 10958
all 10959
spec 4162 10498 4175
spec 10960 10920 10961
spec 10951 54 10962
spec 10941 9739 10963
spec 10932 0 10964
mp 4113 10965 4181
+ 9918 9738
= 10967 9738
+ 9925 9748
= 10969 9748
+ 51 9748
+ 10550 10971
= 10972 9804
imp 10970 10973
imp 3991 10974
+ 4402 9762
= 10976 8
+ 51 9762
+ 10558 10978
= 10979 4036
imp 10977 10980
imp 3991 10981
all 10982
+ 4415 9773
= 10984 8
+ 51 9773
+ 4581 10986
= 10987 348
imp 10985 10988
imp 4041 10989
all 10990
all 10991
+ 4589 4073
= 10993 348
imp 10354 10994
imp 4041 10995
all 10996
all 10997
all 10998
spec 4089 9918 4102
spec 10999 9738 11000
spec 10992 54 11001
spec 10983 9738 11002
spec 10975 8 11003
mp 3991 11004 4108
+ 10001 9848
= 11006 9848
imp 10371 11007
imp 4113 11008
+ 10007 9856
= 11010 4036
imp 10376 11011
imp 4113 11012
all 11013
+ 4626 9863
= 11015 348
imp 10382 11016
imp 4132 11017
all 11018
all 11019
+ 4633 4146
= 11021 348
imp 10389 11022
imp 4132 11023
all 11024
all 11025
all 11026
spec 4162 9917 4175
spec 11027 9737 11028
spec 11020 54 11029
spec 11014 9737 11030
spec 11009 20 11031
mp 4113 11032 4181
mp 10369 11033 10405
mp 10968 11005 11034
mp 10924 10966 11035
= 9659 10921
= 20 10686
= 9629 0
+ 10686 0
= 9663 11040
imp 11039 11041
imp 11038 11042
= 9682 0
= 9683 11
imp 11044 11045
imp 612 11046
all 11047
spec 6470 9659 6471
spec 11048 10499 11049
spec 11043 10921 11050
mp 10627 11051 10715
+ 58 10496
+ 11053 10118
+ 10496 10117
= 11055 10920
+ 10503 10126
= 11057 10925
+ 58 10503
+ 11059 10131
= 11060 10928
imp 11058 11061
imp 3991 11062
+ 7135 4407
= 11064 8
+ 58 7135
+ 11066 10140
= 11067 4036
imp 11065 11068
imp 3991 11069
all 11070
+ 7145 4419
= 11072 8
+ 8614 4537
= 11074 348
imp 11073 11075
imp 4041 11076
all 11077
all 11078
+ 8621 4073
= 11080 348
imp 10531 11081
imp 4041 11082
all 11083
all 11084
all 11085
spec 4089 10496 4102
spec 11086 10117 11087
spec 11079 54 11088
spec 11071 10920 11089
spec 11063 0 11090
mp 3991 11091 4108
+ 10119 10116
= 11093 9738
+ 10127 10125
= 11095 9748
+ 10549 10176
= 11097 10971
imp 11096 11098
imp 4186 11099
+ 7134 3974
= 11101 8
+ 10557 10184
= 11103 4201
imp 11102 11104
imp 4186 11105
all 11106
+ 7144 3995
= 11108 8
+ 7297 4582
= 11110 348
imp 11109 11111
imp 4206 11112
all 11113
all 11114
+ 7304 4073
= 11116 348
imp 10573 11117
imp 4206 11118
all 11119
all 11120
all 11121
spec 4234 10119 4235
spec 11122 10116 11123
spec 11115 1 11124
spec 11107 9738 11125
spec 11100 8 11126
mp 4186 11127 4241
+ 10220 10219
= 11129 9848
imp 10371 11130
imp 3991 11131
+ 10228 10227
= 11133 4036
imp 10376 11134
imp 3991 11135
all 11136
+ 7324 4293
= 11138 348
imp 10382 11139
imp 4041 11140
all 11141
all 11142
spec 10614 9737 10615
spec 11143 54 11144
spec 11137 9737 11145
spec 11132 20 11146
mp 3991 11147 4108
mp 10369 11148 10405
mp 11094 11128 11149
mp 11056 11092 11150
= 1383 10118
= 45 11053
+ 3772 10503
= 9615 11154
= 7610 0
+ 11154 0
= 9629 11157
imp 11156 11158
imp 11155 11159
= 1382 8
= 5168 0
= 9682 11
imp 11162 11163
imp 11161 11164
all 11165
= 6715 8
+ 6715 20
= 11168 11
imp 613 11169
imp 11167 11170
all 11171
all 11172
spec 930 45 1577
spec 11173 1383 11174
spec 11166 11053 11175
spec 11160 10118 11176
= 9615 0
+ 9920 10497
+ 9919 10496
= 11180 10496
+ 9926 10503
= 11182 10503
+ 9930 10507
= 11184 11059
imp 11183 11185
imp 3991 11186
= 8857 8
+ 9937 10515
= 11189 4036
imp 11188 11190
imp 3991 11191
all 11192
= 8859 8
= 8861 348
imp 11194 11195
imp 4041 11196
all 11197
all 11198
+ 7483 4073
= 11200 348
imp 10318 11201
imp 4041 11202
all 11203
all 11204
all 11205
spec 4089 9919 4102
spec 11206 10496 11207
spec 11199 54 11208
spec 11193 10496 11209
spec 11187 0 11210
mp 3991 11211 4108
+ 9918 10119
= 11213 10119
+ 9925 10127
= 11215 10127
+ 9966 10549
= 11217 10549
imp 11216 11218
imp 4186 11219
= 8894 8
+ 9972 10557
= 11222 4201
imp 11221 11223
imp 4186 11224
all 11225
= 8896 8
= 8898 348
imp 11227 11228
imp 4206 11229
all 11230
all 11231
spec 10361 10119 10362
spec 11232 1 11233
spec 11226 10119 11234
spec 11220 8 11235
mp 4186 11236 4241
+ 10001 10220
= 11238 10220
imp 10590 11239
imp 4113 11240
+ 10007 10228
= 11242 4036
imp 10595 11243
imp 4113 11244
all 11245
= 8922 348
imp 10601 11247
imp 4132 11248
all 11249
all 11250
spec 11027 9917 11028
spec 11251 54 11252
spec 11246 9917 11253
spec 11241 20 11254
mp 4113 11255 4181
mp 10588 11256 10623
mp 11214 11237 11257
mp 11181 11212 11258
= 8 10060
+ 10060 0
= 9615 11261
imp 5501 11262
imp 11260 11263
= 1382 11
imp 4975 11265
imp 40 11266
all 11267
spec 929 20 4985
spec 11268 9920 11269
spec 11264 10497 11270
mp 10038 11271 10110
mp 10628 11272 10684
subst 11178 11179 11053 11259 11273
mp 11153 11177 11274
+ 10118 10290
+ 10117 9919
= 11277 10117
+ 10126 9926
= 11279 10126
+ 10131 10296
= 11281 10131
imp 11280 11282
imp 4186 11283
+ 4407 4724
= 11285 8
+ 10140 10303
= 11287 4201
imp 11286 11288
imp 4186 11289
all 11290
+ 4419 4732
= 11292 8
+ 4537 4833
= 11294 348
imp 11293 11295
imp 4206 11296
all 11297
all 11298
spec 10165 9919 10166
spec 11299 1 11300
spec 11291 10117 11301
spec 11284 0 11302
mp 4186 11303 4241
+ 10116 9918
= 11305 10116
+ 10125 9925
= 11307 10125
+ 10176 9966
= 11309 10176
imp 11308 11310
imp 4186 11311
+ 3974 4402
= 11313 8
+ 10184 9972
= 11315 4201
imp 11314 11316
imp 4186 11317
all 11318
+ 3995 4415
= 11320 8
+ 4582 4875
= 11322 348
imp 11321 11323
imp 4206 11324
all 11325
all 11326
+ 4590 4073
= 11328 348
imp 10201 11329
imp 4206 11330
all 11331
all 11332
all 11333
spec 4234 10116 4235
spec 11334 9918 11335
spec 11327 1 11336
spec 11319 10116 11337
spec 11312 8 11338
mp 4186 11339 4241
+ 10219 10001
= 11341 10219
imp 10218 11342
imp 4186 11343
+ 10227 10007
= 11345 4201
imp 10226 11346
imp 4186 11347
all 11348
+ 4293 4626
= 11350 348
imp 10235 11351
imp 4206 11352
all 11353
all 11354
+ 4302 4073
= 11356 348
imp 10243 11357
imp 4206 11358
all 11359
all 11360
all 11361
spec 4234 9737 4235
spec 11362 9917 11363
spec 11355 1 11364
spec 11349 9737 11365
spec 11344 20 11366
mp 4186 11367 4241
mp 10216 11368 10259
mp 11306 11340 11369
mp 11278 11304 11370
= 140 10265
= 7610 10268
imp 5888 11373
imp 11372 11374
= 5168 11
imp 5888 11376
imp 3838 11377
all 11378
= 728 8
= 9607 11
imp 613 11381
imp 11380 11382
all 11383
all 11384
spec 930 125 1577
spec 11385 1 11386
spec 11379 10118 11387
spec 11375 10290 11388
mp 10409 11389 10492
mp 10410 11390 10441
subst 11156 11276 10118 11371 11391
mp 11152 11275 11392
subst 11039 11054 10921 11151 11393
mp 11037 11052 11394
subst 10906 10922 10879 11036 11395
mp 10905 10919 11396
subst 10878 10880 9730 10904 11397
spec 932 9670 1577
subst 10875 10876 9730 11398 11399
mp 10851 10874 11400
mp 10410 11401 10441
subst 9726 10725 9730 10850 11402
subst 9726 9730 9717 10724 11403
mp 9723 9724 11404
intro 11405
mp 9681 9721 11406
= 9691 148
imp 11408 92
all 11409
imp 11410 92
imp 9652 11411
imp 3806 11412
+ 9906 0
= 11414 1388
imp 11415 92
all 11416
imp 11417 92
imp 121 11418
imp 9111 11419
all 11420
= 9122 148
imp 11422 92
all 11423
imp 11424 92
imp 121 11425
imp 968 11426
all 11427
all 11428
spec 157 206 1577
spec 11429 8 11430
spec 11421 9660 11431
spec 11413 9659 11432
mp 347 11433 1577
mp 9645 11434 1577
mp 9677 11407 11435
mp 9669 9671 11436
intro 11437
mp 9646 9662 11438
intro 11439
gen 11440
gen 11441
gen 11442
gen 11443
spec 9640 20 11444
spec 9628 125 11445
spec 9614 0 11446
spec 9602 8 11447
mp 199 11448 1577
intro 11449
gen 11450
gen 11451
gen 11452
gen 11453
mp 1398 9592 11454
intro 11455
mp 1401 9549 11456
intro 11457
mp 1404 3758 11458
intro 11459
mp 1407 1577 11460
+ 0 941
+ 20 1412
= 11462 11463
+ 1079 436
s 11465
+ 11466 0
+ 1060 9607
= 11467 11468
imp 11469 92
all 11470
imp 11471 92
= 9332 924
imp 11473 92
all 11474
imp 11475 92
imp 11472 11476
imp 11464 11477
+ 0 9603
+ 125 11465
= 11479 11480
+ 1096 728
s 11482
+ 11483 0
+ 1060 125
+ 20 11485
= 11484 11486
imp 11487 92
all 11488
imp 11489 92
= 9332 943
imp 11491 92
all 11492
imp 11493 92
imp 11490 11494
imp 11481 11495
all 11496
+ 8 20
+ 0 11498
+ 140 11482
= 11499 11500
+ 1118 1060
s 11502
+ 11503 0
+ 125 140
+ 20 11505
= 11504 11506
imp 11507 92
all 11508
imp 11509 92
= 9332 1055
imp 11511 92
all 11512
imp 11513 92
imp 11510 11514
imp 11501 11515
all 11516
all 11517
+ 125 11502
= 11499 11519
+ 1129 1079
s 11521
+ 11522 0
+ 20 6715
= 11523 11524
imp 11525 92
all 11526
imp 11527 92
+ 140 436
= 9332 11529
imp 11530 92
all 11531
imp 11532 92
imp 11528 11533
imp 11520 11534
all 11535
all 11536
all 11537
+ 140 1079
+ 125 11539
= 11499 11540
+ 436 1096
s 11542
+ 11543 0
+ 20 4387
= 11544 11545
imp 11546 92
all 11547
imp 11548 92
= 9332 6739
imp 11550 92
all 11551
imp 11552 92
imp 11549 11553
imp 11541 11554
all 11555
all 11556
all 11557
all 11558
+ 125 11529
= 11499 11560
+ 436 728
s 11562
+ 11563 0
+ 125 1060
+ 20 11565
= 11564 11566
imp 11567 92
all 11568
imp 11569 92
= 9332 6564
imp 11571 92
all 11572
imp 11573 92
imp 11570 11574
imp 11561 11575
all 11576
all 11577
all 11578
all 11579
all 11580
all 11581
= 6620 5591
imp 11583 92
all 11584
imp 11585 92
imp 11586 92
+ 436 1079
+ 11588 0
= 11589 8
imp 11590 92
all 11591
imp 11592 92
imp 11593 92
= 10 11588
imp 11595 92
all 11596
imp 11597 92
imp 11594 11598
spec 568 4387 1577
spec 11599 2 11600
+ 140 11562
+ 11602 11566
+ 11603 5591
s 11604
+ 11605 0
= 11606 11604
imp 11607 92
all 11608
imp 11609 92
+ 20 728
+ 8 11611
+ 11560 11612
+ 11613 2
spec 194 11614 1577
+ 20 125
+ 8 11616
+ 11617 11563
+ 11618 6564
+ 11619 0
= 11620 11604
imp 11621 92
all 11622
imp 11623 92
= 11606 11619
imp 11625 92
all 11626
imp 11627 92
+ 728 1060
+ 436 11629
+ 11630 11540
+ 11631 7549
s 11632
+ 11633 0
s 11629
+ 11506 11635
+ 11636 11588
= 11634 11637
imp 11638 92
all 11639
imp 11640 92
+ 11637 0
= 11642 8
imp 11643 92
all 11644
imp 11645 92
= 11634 8
imp 11647 92
all 11648
imp 11649 92
imp 11646 11650
imp 11641 11651
+ 1060 1079
+ 728 11653
+ 140 11542
+ 11654 11655
+ 11656 1383
s 11657
+ 11658 0
= 11659 20
imp 11660 92
all 11661
imp 11662 92
= 11659 8
imp 11664 92
all 11665
imp 11666 92
imp 121 11667
imp 11663 11668
all 11669
s 11529
+ 11499 11671
+ 11672 4387
s 11614
spec 138 11674 1577
spec 11670 11673 11675
spec 11652 11614 11676
+ 11674 1
= 11678 11673
spec 11626 1 1577
+ 11605 1
= 11681 0
+ 3807 10743
+ 3790 11683
+ 3772 11684
+ 58 11685
= 0 11619
= 11619 0
+ 3992 6812
+ 3979 11689
+ 3790 11690
+ 3772 11691
+ 58 11692
+ 3807 4419
+ 934 11694
+ 3972 11695
+ 51 11696
+ 11693 11697
+ 11692 11696
= 11699 11685
+ 3963 6833
+ 3962 11701
+ 3807 11702
+ 3790 11703
+ 3992 4435
+ 3979 11705
+ 934 11706
+ 11704 11707
+ 3992 10753
+ 3807 11709
+ 3790 11710
= 11708 11711
+ 58 11704
+ 51 11707
+ 11713 11714
+ 58 11711
= 11715 11716
imp 11712 11717
imp 3991 11718
+ 3993 6849
+ 3980 11720
+ 3992 11721
+ 3807 11722
+ 3963 4452
+ 3962 11724
+ 3979 11725
+ 11723 11726
= 11727 8
+ 58 11723
+ 51 11726
+ 11729 11730
= 11731 4036
imp 11728 11732
imp 3991 11733
all 11734
+ 4019 6866
+ 3999 11736
+ 3963 11737
+ 3992 11738
+ 4025 4066
+ 3993 11740
+ 3980 11741
+ 3962 11742
+ 11739 11743
= 11744 8
+ 58 11739
+ 51 11743
+ 11746 11747
= 11748 348
imp 11745 11749
imp 4041 11750
all 11751
all 11752
* 1 1118
+ 11754 54
+ 4064 11755
+ 4042 11756
+ 4025 11757
+ 3993 11758
+ 3963 11759
+ 11760 125
= 11761 8
+ 58 11760
+ 11763 4073
= 11764 348
imp 11762 11765
imp 4041 11766
all 11767
all 11768
all 11769
spec 4089 11692 4102
spec 11770 11696 11771
spec 11753 54 11772
spec 11735 11685 11773
spec 11719 0 11774
mp 3991 11775 4108
+ 11691 11695
= 11777 11684
+ 11703 11706
= 11779 11710
+ 58 11703
+ 51 11706
+ 11781 11782
+ 58 11710
= 11783 11784
imp 11780 11785
imp 3991 11786
+ 11722 11725
= 11788 8
+ 58 11722
+ 51 11725
+ 11790 11791
= 11792 4036
imp 11789 11793
imp 3991 11794
all 11795
+ 11738 11742
= 11797 8
+ 58 11738
+ 51 11742
+ 11799 11800
= 11801 348
imp 11798 11802
imp 4041 11803
all 11804
all 11805
+ 11759 125
= 11807 8
+ 58 11759
+ 11809 4073
= 11810 348
imp 11808 11811
imp 4041 11812
all 11813
all 11814
all 11815
spec 4089 11691 4102
spec 11816 11695 11817
spec 11806 54 11818
spec 11796 11684 11819
spec 11787 8 11820
mp 3991 11821 4108
+ 11690 11694
= 11823 11683
+ 11702 11705
= 11825 11709
+ 58 11702
+ 51 11705
+ 11827 11828
+ 58 11709
= 11829 11830
imp 11826 11831
imp 3991 11832
+ 11721 11724
= 11834 8
+ 58 11721
+ 51 11724
+ 11836 11837
= 11838 4036
imp 11835 11839
imp 3991 11840
all 11841
+ 11737 11741
= 11843 8
+ 58 11737
+ 51 11741
+ 11845 11846
= 11847 348
imp 11844 11848
imp 4041 11849
all 11850
all 11851
+ 11758 125
= 11853 8
+ 58 11758
+ 11855 4073
= 11856 348
imp 11854 11857
imp 4041 11858
all 11859
all 11860
all 11861
spec 4089 11690 4102
spec 11862 11694 11863
spec 11852 54 11864
spec 11842 11683 11865
spec 11833 20 11866
mp 3991 11867 4108
+ 11689 4419
= 11869 10743
+ 11701 4435
= 11871 10753
+ 51 11701
+ 58 4435
+ 11873 11874
= 11875 10756
imp 11872 11876
imp 4113 11877
+ 11720 4452
= 11879 8
+ 51 11720
+ 58 4452
+ 11881 11882
= 11883 4036
imp 11880 11884
imp 4113 11885
all 11886
+ 11736 11740
= 11888 8
+ 51 11736
+ 58 11740
+ 11890 11891
= 11892 348
imp 11889 11893
imp 4132 11894
all 11895
all 11896
+ 11757 125
= 11898 8
+ 51 11757
+ 11900 4146
= 11901 348
imp 11899 11902
imp 4132 11903
all 11904
all 11905
all 11906
spec 4162 11689 4175
spec 11907 4419 11908
spec 11897 54 11909
spec 11887 10743 11910
spec 11878 125 11911
mp 4113 11912 4181
+ 6812 3995
= 11914 8105
+ 6833 4021
= 11916 8116
+ 58 6833
+ 11918 4590
= 11919 10795
imp 11917 11920
imp 3991 11921
+ 6849 4044
= 11923 8
+ 58 6849
+ 11925 4599
= 11926 4036
imp 11924 11927
imp 3991 11928
all 11929
+ 6866 4066
= 11931 8
+ 58 6866
+ 51 4066
+ 11933 11934
= 11935 348
imp 11932 11936
imp 4041 11937
all 11938
all 11939
+ 11756 125
= 11941 8
+ 58 11756
+ 11943 4073
= 11944 348
imp 11942 11945
imp 4041 11946
all 11947
all 11948
all 11949
spec 4089 6812 4102
spec 11950 3995 11951
spec 11940 54 11952
spec 11930 8105 11953
spec 11922 140 11954
mp 3991 11955 4108
= 6062 5638
+ 7036 4302
= 11958 8244
imp 11957 11959
imp 3991 11960
+ 7044 4311
= 11962 4036
imp 6070 11963
imp 3991 11964
all 11965
+ 5274 4065
= 11967 8
+ 7051 4321
= 11969 348
imp 11968 11970
imp 4041 11971
all 11972
all 11973
+ 11755 125
= 11975 8
+ 58 11755
+ 11977 4073
= 11978 348
imp 11976 11979
imp 4041 11980
all 11981
all 11982
all 11983
spec 4089 4000 4102
spec 11984 3994 11985
spec 11974 54 11986
spec 11966 4006 11987
spec 11961 436 11988
mp 3991 11989 4108
spec 6085 728 6105
mp 4113 11991 4181
mp 3991 11992 4108
mp 6057 11990 11993
mp 11915 11956 11994
mp 11870 11913 11995
mp 11824 11868 11996
mp 11778 11822 11997
mp 11700 11776 11998
= 4387 11697
= 11672 11693
+ 3772 11704
= 11618 12002
= 6564 0
+ 12002 0
= 11619 12005
imp 12004 12006
imp 12003 12007
= 11636 8
= 11588 0
= 11637 11
imp 12010 12011
imp 12009 12012
all 12013
s 11653
+ 11560 12015
= 12016 8
+ 12016 20
= 12018 11
imp 613 12019
imp 12017 12020
all 12021
all 12022
spec 930 11672 1577
spec 12023 4387 12024
spec 12014 11693 12025
spec 12008 11697 12026
= 11618 0
+ 58 6313
+ 934 11690
+ 3972 12030
+ 51 12031
+ 12029 12032
+ 6313 12031
= 12034 11692
+ 3790 5252
+ 3979 11702
+ 934 12037
+ 12036 12038
= 12039 11704
+ 58 12036
+ 51 12038
+ 12041 12042
= 12043 11713
imp 12040 12044
imp 3991 12045
+ 3807 5263
+ 3962 11721
+ 3979 12048
+ 12047 12049
= 12050 8
+ 58 12047
+ 51 12049
+ 12052 12053
= 12054 4036
imp 12051 12055
imp 3991 12056
all 12057
+ 3992 6264
+ 3980 11737
+ 3962 12060
+ 12059 12061
= 12062 8
+ 58 12059
+ 51 12061
+ 12064 12065
= 12066 348
imp 12063 12067
imp 4041 12068
all 12069
all 12070
+ 11754 1
+ 4465 12072
+ 4048 12073
+ 4025 12074
+ 3993 12075
+ 3963 12076
+ 12077 125
= 12078 8
+ 58 12077
+ 12080 4073
= 12081 348
imp 12079 12082
imp 4041 12083
all 12084
all 12085
all 12086
spec 4089 6313 4102
spec 12087 12031 12088
spec 12071 54 12089
spec 12058 11692 12090
spec 12046 0 12091
mp 3991 12092 4108
+ 5242 12030
= 12094 11691
+ 5252 12037
= 12096 11703
+ 51 12037
+ 6249 12098
= 12099 11781
imp 12097 12100
imp 3991 12101
+ 5263 12048
= 12103 8
+ 51 12048
+ 6257 12105
= 12106 4036
imp 12104 12107
imp 3991 12108
all 12109
+ 6264 12060
= 12111 8
+ 51 12060
+ 6267 12113
= 12114 348
imp 12112 12115
imp 4041 12116
all 12117
all 12118
+ 12076 125
= 12120 8
+ 58 12076
+ 12122 4073
= 12123 348
imp 12121 12124
imp 4041 12125
all 12126
all 12127
all 12128
spec 4089 5242 4102
spec 12129 12030 12130
spec 12119 54 12131
spec 12110 11691 12132
spec 12102 8 12133
mp 3991 12134 4108
+ 4733 11690
= 12136 11690
+ 4744 11702
= 12138 11702
+ 51 11702
+ 5308 12140
= 12141 11827
imp 12139 12142
imp 3991 12143
+ 4756 11721
= 12145 8
+ 51 11721
+ 5317 12147
= 12148 4036
imp 12146 12149
imp 3991 12150
all 12151
+ 4769 11737
= 12153 8
+ 51 11737
+ 6296 12155
= 12156 348
imp 12154 12157
imp 4041 12158
all 12159
all 12160
+ 12075 125
= 12162 8
+ 58 12075
+ 12164 4073
= 12165 348
imp 12163 12166
imp 4041 12167
all 12168
all 12169
all 12170
spec 4089 4733 4102
spec 12171 11690 12172
spec 12161 54 12173
spec 12152 11690 12174
spec 12144 20 12175
mp 3991 12176 4108
+ 4732 11689
= 12178 11689
+ 4743 11701
= 12180 11701
+ 4840 11873
= 12182 11873
imp 12181 12183
imp 4186 12184
+ 4755 11720
= 12186 8
+ 4848 11881
= 12188 4201
imp 12187 12189
imp 4186 12190
all 12191
+ 4768 11736
= 12193 8
+ 4857 11890
= 12195 348
imp 12194 12196
imp 4206 12197
all 12198
all 12199
+ 12074 125
= 12201 8
+ 51 12074
+ 12203 4073
= 12204 348
imp 12202 12205
imp 4206 12206
all 12207
all 12208
all 12209
spec 4234 4732 4235
spec 12210 11689 12211
spec 12200 1 12212
spec 12192 11689 12213
spec 12185 125 12214
mp 4186 12215 4241
+ 4415 6812
= 12217 6812
+ 4431 6833
= 12219 6833
+ 4882 11918
= 12221 11918
imp 12220 12222
imp 4113 12223
+ 4448 6849
= 12225 8
+ 4890 11925
= 12227 4036
imp 12226 12228
imp 4113 12229
all 12230
+ 4467 6866
= 12232 8
+ 4897 11933
= 12234 348
imp 12233 12235
imp 4132 12236
all 12237
all 12238
+ 12073 125
= 12240 8
+ 51 12073
+ 12242 4146
= 12243 348
imp 12241 12244
imp 4132 12245
all 12246
all 12247
all 12248
spec 4162 4415 4175
spec 12249 6812 12250
spec 12239 54 12251
spec 12231 6812 12252
spec 12224 140 12253
mp 4113 12254 4181
+ 4414 4000
= 12256 4000
+ 4430 4026
= 12258 4026
+ 4633 7036
= 12260 7036
imp 12259 12261
imp 4113 12262
+ 4447 4049
= 12264 8
+ 4641 7044
= 12266 4036
imp 12265 12267
imp 4113 12268
all 12269
+ 4466 5274
= 12271 8
+ 4650 7051
= 12273 348
imp 12272 12274
imp 4132 12275
all 12276
all 12277
+ 12072 125
= 12279 8
+ 51 12072
+ 12281 4146
= 12282 348
imp 12280 12283
imp 4132 12284
all 12285
all 12286
all 12287
spec 4162 4414 4175
spec 12288 4000 12289
spec 12278 54 12290
spec 12270 4000 12291
spec 12263 436 12292
mp 4113 12293 4181
+ 4664 4336
= 12295 4336
imp 4113 12296
imp 4186 12297
= 12295 4201
imp 4342 12299
imp 4186 12300
all 12301
= 12295 348
imp 4342 12303
imp 4206 12304
all 12305
all 12306
spec 4958 54 4959
spec 12307 1 12308
spec 12302 54 12309
spec 12298 728 12310
mp 4186 12311 4241
mp 4113 12312 4181
mp 12257 12294 12313
mp 12218 12255 12314
mp 12179 12216 12315
mp 12137 12177 12316
mp 12095 12135 12317
mp 12035 12093 12318
= 11671 12032
= 11499 12029
+ 3772 12036
= 11617 12322
= 11563 0
+ 12322 0
= 11618 12325
imp 12324 12326
imp 12323 12327
= 11506 8
= 11635 0
= 11636 11
imp 12330 12331
imp 12329 12332
all 12333
= 11560 8
+ 11560 20
= 12336 11
imp 613 12337
imp 12335 12338
all 12339
all 12340
spec 930 11499 1577
spec 12341 11671 12342
spec 12334 12029 12343
spec 12328 12032 12344
= 11617 0
+ 3972 4734
+ 58 12347
+ 51 6313
+ 12348 12349
+ 12347 6313
= 12351 6313
+ 934 4745
+ 12353 12036
= 12354 12036
+ 58 12353
+ 51 12036
+ 12356 12357
= 12358 12041
imp 12355 12359
imp 3991 12360
+ 3979 4757
+ 12362 12047
= 12363 8
+ 58 12362
+ 51 12047
+ 12365 12366
= 12367 4036
imp 12364 12368
imp 3991 12369
all 12370
+ 3962 4770
+ 12372 12059
= 12373 8
+ 58 12372
+ 51 12059
+ 12375 12376
= 12377 348
imp 12374 12378
imp 4041 12379
all 12380
all 12381
+ 3999 12075
+ 3980 12383
+ 12384 125
= 12385 8
+ 58 12384
+ 12387 4073
= 12388 348
imp 12386 12389
imp 4041 12390
all 12391
all 12392
all 12393
spec 4089 12347 4102
spec 12394 6313 12395
spec 12382 54 12396
spec 12371 6313 12397
spec 12361 0 12398
mp 3991 12399 4108
+ 4734 5242
= 12401 5242
+ 4745 5252
= 12403 5252
+ 5646 6249
= 12405 6249
imp 12404 12406
imp 4113 12407
+ 4757 5263
= 12409 8
+ 5660 6257
= 12411 4036
imp 12410 12412
imp 4113 12413
all 12414
+ 4770 6264
= 12416 8
+ 51 4770
+ 12418 6267
= 12419 348
imp 12417 12420
imp 4132 12421
all 12422
all 12423
+ 12383 125
= 12425 8
+ 51 12383
+ 12427 4146
= 12428 348
imp 12426 12429
imp 4132 12430
all 12431
all 12432
all 12433
spec 4162 4734 4175
spec 12434 5242 12435
spec 12424 54 12436
spec 12415 5242 12437
spec 12408 8 12438
mp 4113 12439 4181
= 6381 4744
+ 4798 5308
= 12442 5308
imp 12441 12443
imp 4113 12444
+ 4806 5317
= 12446 4036
imp 6389 12447
imp 4113 12448
all 12449
+ 4769 4769
= 12451 8
+ 4815 6296
= 12453 348
imp 12452 12454
imp 4132 12455
all 12456
all 12457
+ 51 12075
+ 12459 4146
= 12460 348
imp 12163 12461
imp 4132 12462
all 12463
all 12464
all 12465
spec 4162 4733 4175
spec 12466 4733 12467
spec 12458 54 12468
spec 12450 4733 12469
spec 12445 20 12470
mp 4113 12471 4181
= 6409 4743
= 6411 4840
imp 12473 12474
imp 4186 12475
= 6418 4201
imp 6417 12477
imp 4186 12478
all 12479
+ 4768 4768
= 12481 8
+ 4857 4857
= 12483 348
imp 12482 12484
imp 4206 12485
all 12486
all 12487
spec 12210 4732 12211
spec 12488 1 12489
spec 12480 4732 12490
spec 12476 125 12491
mp 4186 12492 4241
= 4880 4431
= 6433 4882
imp 12494 12495
imp 4186 12496
= 6438 4201
imp 4889 12498
imp 4186 12499
all 12500
+ 4467 4467
= 12502 8
+ 4897 4897
= 12504 348
imp 12503 12505
imp 4206 12506
all 12507
all 12508
+ 12242 4073
= 12510 348
imp 12241 12511
imp 4206 12512
all 12513
all 12514
all 12515
spec 4234 4415 4235
spec 12516 4415 12517
spec 12509 1 12518
spec 12501 4415 12519
spec 12497 140 12520
mp 4186 12521 4241
= 4919 4430
= 4921 4633
imp 12523 12524
imp 4186 12525
= 4928 4201
imp 4927 12527
imp 4186 12528
all 12529
+ 4466 4466
= 12531 8
+ 4650 4650
= 12533 348
imp 12532 12534
imp 4206 12535
all 12536
all 12537
+ 12281 4073
= 12539 348
imp 12280 12540
imp 4206 12541
all 12542
all 12543
all 12544
spec 4234 4414 4235
spec 12545 4414 12546
spec 12538 1 12547
spec 12530 4414 12548
spec 12526 436 12549
mp 4186 12550 4241
spec 4942 728 4962
mp 4186 12552 4241
mp 4186 12553 4241
mp 4914 12551 12554
mp 4874 12522 12555
mp 6404 12493 12556
mp 6376 12472 12557
mp 12402 12440 12558
mp 12352 12400 12559
= 11498 12349
= 0 12348
+ 3772 12353
= 8 12563
= 11616 0
+ 12563 0
= 11617 12566
imp 12565 12567
imp 12564 12568
= 11505 0
= 11506 11
imp 12570 12571
imp 40 12572
all 12573
spec 929 11498 4985
spec 12574 12348 12575
spec 12569 12349 12576
= 0 12563
= 12563 0
+ 0 12347
+ 8 12353
= 12581 11
= 12353 0
+ 1 4734
+ 1 4745
= 12585 5
= 4745 0
+ 1 4744
= 12588 5
= 4744 0
+ 1 4743
= 12591 5
= 4743 0
+ 1 4431
= 12594 5
= 4431 0
+ 1 4430
= 12597 5
= 4430 0
= 4430 2
spec 52 728 1577
refl 4414
law 12602
subst 12600 3999 1 12601 12603
subst 12599 4185 1 4998 12604
refl 5012
law 12606
subst 12598 4414 1 12605 12607
+ 0 4430
= 4431 12609
refl 4415
law 12611
subst 12610 3980 1 5016 12612
subst 12596 5012 4185 12608 12613
subst 12596 4185 1 4998 12614
refl 5008
law 12616
subst 12595 4415 1 12615 12617
+ 0 4431
= 4743 12619
refl 4732
law 12621
subst 12620 3962 1 5026 12622
subst 12593 5008 4185 12618 12623
subst 12593 4185 1 4998 12624
refl 5004
law 12626
subst 12592 4732 1 12625 12627
+ 0 4743
= 4744 12629
refl 4733
law 12631
subst 12630 3979 1 5037 12632
subst 12590 5004 4185 12628 12633
subst 12590 4185 1 4998 12634
refl 5000
law 12636
subst 12589 4733 1 12635 12637
+ 0 4744
= 4745 12639
refl 4734
law 12641
subst 12640 934 1 5048 12642
subst 12587 5000 4185 12638 12643
subst 12587 4185 1 4998 12644
refl 12584
law 12646
subst 12586 4734 1 12645 12647
+ 0 4745
= 12353 12649
refl 12347
law 12651
subst 12650 3972 1 5059 12652
subst 12583 12584 4185 12648 12653
subst 12583 4185 1 4998 12654
refl 12580
law 12656
subst 12582 12347 1 12655 12657
+ 0 12353
= 12563 12659
refl 12348
law 12661
subst 12660 58 0 5070 12662
subst 12579 12580 2 12658 12663
subst 12579 2 0 4992 12664
subst 12578 12348 0 12665 12662
mp 12562 12577 12666
+ 51 4973
+ 51 5582
+ 12668 12669
+ 4973 5582
= 12671 6313
+ 3790 4745
+ 934 5252
+ 12673 12674
= 12675 12036
+ 51 12673
+ 51 12674
+ 12677 12678
= 12679 12357
imp 12676 12680
imp 4186 12681
+ 3807 4757
+ 3979 5263
+ 12683 12684
= 12685 8
+ 51 12683
+ 51 12684
+ 12687 12688
= 12689 4201
imp 12686 12690
imp 4186 12691
all 12692
+ 3992 4770
+ 3962 6264
+ 12694 12695
= 12696 8
+ 51 12694
+ 51 12695
+ 12698 12699
= 12700 348
imp 12697 12701
imp 4206 12702
all 12703
all 12704
+ 3963 12383
+ 12706 125
= 12707 8
+ 51 12706
+ 12709 4073
= 12710 348
imp 12708 12711
imp 4206 12712
all 12713
all 12714
all 12715
spec 4234 4973 4235
spec 12716 5582 12717
spec 12705 1 12718
spec 12693 6313 12719
spec 12682 0 12720
mp 4186 12721 4241
+ 4748 5256
= 12723 6249
imp 12404 12724
imp 3991 12725
+ 4760 5267
= 12727 4036
imp 12410 12728
imp 3991 12729
all 12730
+ 4773 6359
= 12732 348
imp 12417 12733
imp 4041 12734
all 12735
all 12736
+ 58 12383
+ 12738 4073
= 12739 348
imp 12426 12740
imp 4041 12741
all 12742
all 12743
all 12744
spec 4089 4734 4102
spec 12745 5242 12746
spec 12737 54 12747
spec 12731 5242 12748
spec 12726 8 12749
mp 3991 12750 4108
mp 12402 12751 12558
mp 12672 12722 12752
= 20 12669
= 8 12668
+ 3972 12673
= 20 12756
+ 12756 0
= 11616 12758
imp 5501 12759
imp 12757 12760
= 11505 11
imp 4975 12762
imp 612 12763
all 12764
spec 6470 20 6471
spec 12765 12668 12766
spec 12761 12669 12767
= 0 12756
= 12756 0
+ 1 4973
+ 1 12673
= 12772 5
= 12673 0
+ 20 4745
= 12775 28
refl 4994
law 12777
subst 12776 4734 1 12645 12778
= 12673 12649
refl 4973
law 12781
subst 12780 3772 8 5601 12782
subst 12774 4994 5591 12779 12783
subst 12774 5591 8 5593 12784
refl 12771
law 12786
subst 12773 4973 8 12785 12787
+ 0 12673
= 12756 12789
refl 12668
law 12791
subst 12790 51 1 5134 12792
subst 12770 12771 5585 12788 12793
subst 12770 5585 8 5586 12794
subst 12769 12668 8 12795 12792
mp 12755 12768 12796
+ 3972 12674
= 0 12798
= 12798 0
+ 1 5582
+ 1 12674
= 12802 5
= 12674 0
+ 1 5252
= 12805 5
= 5252 0
+ 125 4744
= 12808 126
refl 5595
law 12810
subst 12809 4733 1 12635 12811
= 5252 12639
refl 5242
law 12814
subst 12813 3790 20 7559 12815
subst 12807 5595 7549 12812 12816
subst 12807 7549 20 7551 12817
refl 5588
law 12819
subst 12806 5242 20 12818 12820
+ 0 5252
= 12674 12822
refl 5582
law 12824
subst 12823 3972 1 5059 12825
subst 12804 5588 7539 12821 12826
subst 12804 7539 20 7540 12827
refl 12801
law 12829
subst 12803 5582 20 12828 12830
+ 0 12674
= 12798 12832
refl 12669
law 12834
subst 12833 51 1 5134 12835
subst 12800 12801 7539 12831 12836
subst 12800 7539 20 7540 12837
subst 12799 12669 20 12838 12835
mp 12754 12797 12839
subst 12565 12670 12349 12753 12840
mp 12561 12667 12841
subst 12346 12350 12029 12560 12842
mp 12321 12345 12843
+ 54 11529
+ 54 11562
= 12846 0
+ 51 5494
+ 3979 10147
+ 934 12849
+ 3972 12850
+ 51 12851
+ 12848 12852
+ 5494 12851
= 12854 12031
+ 934 5251
+ 3963 7158
+ 3962 12857
+ 3979 12858
+ 934 12859
+ 12856 12860
= 12861 12038
+ 51 12856
+ 51 12860
+ 12863 12864
= 12865 12042
imp 12862 12866
imp 4186 12867
+ 3979 5262
+ 3993 7173
+ 3980 12870
+ 3962 12871
+ 3979 12872
+ 12869 12873
= 12874 8
+ 51 12869
+ 51 12873
+ 12876 12877
= 12878 4201
imp 12875 12879
imp 4186 12880
all 12881
+ 3962 5278
+ 4019 8548
+ 3999 12884
+ 3980 12885
+ 3962 12886
+ 12883 12887
= 12888 8
+ 51 12883
+ 51 12887
+ 12890 12891
= 12892 348
imp 12889 12893
imp 4206 12894
all 12895
all 12896
+ 4465 11755
+ 4048 12898
+ 4025 12899
+ 3999 12900
+ 3980 12901
+ 12902 125
= 12903 8
+ 51 12902
+ 12905 4073
= 12906 348
imp 12904 12907
imp 4206 12908
all 12909
all 12910
all 12911
spec 4234 5494 4235
spec 12912 12851 12913
spec 12897 1 12914
spec 12882 12031 12915
spec 12868 0 12916
mp 4186 12917 4241
+ 5241 12850
= 12919 12030
+ 5251 12859
= 12921 12037
+ 51 12859
+ 5255 12923
= 12924 12098
imp 12922 12925
imp 4186 12926
+ 5262 12872
= 12928 8
+ 51 12872
+ 5266 12930
= 12931 4201
imp 12929 12932
imp 4186 12933
all 12934
+ 5278 12886
= 12936 8
+ 51 12886
+ 5281 12938
= 12939 348
imp 12937 12940
imp 4206 12941
all 12942
all 12943
+ 12901 125
= 12945 8
+ 51 12901
+ 12947 4073
= 12948 348
imp 12946 12949
imp 4206 12950
all 12951
all 12952
all 12953
spec 4234 5241 4235
spec 12954 12850 12955
spec 12944 1 12956
spec 12935 12030 12957
spec 12927 8 12958
mp 4186 12959 4241
+ 4003 12849
= 12961 11690
+ 4029 12858
= 12963 11702
+ 51 12858
+ 5307 12965
= 12966 12140
imp 12964 12967
imp 4186 12968
+ 4052 12871
= 12970 8
+ 51 12871
+ 5316 12972
= 12973 4201
imp 12971 12974
imp 4186 12975
all 12976
+ 5277 12885
= 12978 8
+ 51 12885
+ 5326 12980
= 12981 348
imp 12979 12982
imp 4206 12983
all 12984
all 12985
+ 12900 125
= 12987 8
+ 51 12900
+ 12989 4073
= 12990 348
imp 12988 12991
imp 4206 12992
all 12993
all 12994
all 12995
spec 4234 4003 4235
spec 12996 12849 12997
spec 12986 1 12998
spec 12977 11690 12999
spec 12969 20 13000
mp 4186 13001 4241
+ 4002 10147
= 13003 11689
+ 4028 12857
= 13005 11701
+ 51 12857
+ 4199 13007
= 13008 11873
imp 13006 13009
imp 4186 13010
+ 4051 12870
= 13012 8
+ 51 12870
+ 4210 13014
= 13015 4201
imp 13013 13016
imp 4186 13017
all 13018
+ 5276 12884
= 13020 8
+ 51 12884
+ 5365 13022
= 13023 348
imp 13021 13024
imp 4206 13025
all 13026
all 13027
+ 12899 125
= 13029 8
+ 51 12899
+ 13031 4073
= 13032 348
imp 13030 13033
imp 4206 13034
all 13035
all 13036
all 13037
spec 4234 4002 4235
spec 13038 10147 13039
spec 13028 1 13040
spec 13019 11689 13041
spec 13011 125 13042
mp 4186 13043 4241
= 7302 6833
+ 58 7158
+ 4257 13046
= 13047 11918
imp 13045 13048
imp 4113 13049
+ 58 7173
+ 4266 13051
= 13052 4036
imp 7311 13053
imp 4113 13054
all 13055
+ 5275 8548
= 13057 8
+ 58 8548
+ 5404 13059
= 13060 348
imp 13058 13061
imp 4132 13062
all 13063
all 13064
+ 12898 125
= 13066 8
+ 51 12898
+ 13068 4146
= 13069 348
imp 13067 13070
imp 4132 13071
all 13072
all 13073
all 13074
spec 4162 4001 4175
spec 13075 7144 13076
spec 13065 54 13077
spec 13056 6812 13078
spec 13050 140 13079
mp 4113 13080 4181
= 5426 4026
= 7330 7036
imp 13082 13083
imp 4113 13084
= 7336 4036
imp 5434 13086
imp 4113 13087
all 13088
+ 5274 4466
= 13090 8
+ 5443 8714
= 13092 348
imp 13091 13093
imp 4132 13094
all 13095
all 13096
+ 51 11755
+ 13098 4146
= 13099 348
imp 11976 13100
imp 4132 13101
all 13102
all 13103
all 13104
spec 4162 4000 4175
spec 13105 4414 13106
spec 13097 54 13107
spec 13089 4000 13108
spec 13085 436 13109
mp 4113 13110 4181
spec 5460 728 5483
mp 4186 13112 4241
mp 3991 13113 4108
mp 5421 13111 13114
mp 7296 13081 13115
mp 13004 13044 13116
mp 12962 13002 13117
mp 12920 12960 13118
mp 12855 12918 13119
= 11529 12852
= 54 12848
+ 3972 12856
= 54 13123
= 11562 0
+ 13123 0
= 12846 13126
imp 13125 13127
imp 13124 13128
= 11629 0
+ 54 11629
= 13131 11
imp 13130 13132
imp 5500 13133
all 13134
spec 5510 11529 5511
spec 13135 12848 13136
spec 13129 12852 13137
spec 5519 5494 5521
= 54 5241
spec 5525 5241 5531
= 54 4003
spec 5535 4003 5541
= 54 4002
spec 5545 4002 5551
= 54 4001
spec 5555 4001 5561
= 54 4000
spec 5565 4000 5571
= 54 5566
imp 5516 13150
+ 4048 0
= 8 13152
imp 117 13153
all 13154
spec 939 728 1577
spec 13155 54 13156
spec 13151 54 13157
mp 5563 13158 5574
mp 13148 13149 13159
mp 13146 13147 13160
mp 13144 13145 13161
mp 13142 13143 13162
mp 13140 13141 13163
mp 5495 13139 13164
mp 13122 13138 13165
+ 51 5078
+ 51 7589
+ 13167 13168
+ 5078 7589
= 13170 12851
+ 934 4434
+ 934 7161
+ 13172 13173
= 13174 12860
+ 51 13172
+ 51 13173
+ 13176 13177
= 13178 12864
imp 13175 13179
imp 4186 13180
+ 3979 4451
+ 3979 7176
+ 13182 13183
= 13184 8
+ 51 13182
+ 51 13183
+ 13186 13187
= 13188 4201
imp 13185 13189
imp 4186 13190
all 13191
+ 3962 4470
+ 3999 8549
+ 3980 13194
+ 3962 13195
+ 13193 13196
= 13197 8
+ 51 13193
+ 51 13196
+ 13199 13200
= 13201 348
imp 13198 13202
imp 4206 13203
all 13204
all 13205
+ 4042 12073
+ 4025 13207
+ 3999 13208
+ 3980 13209
+ 13210 125
= 13211 8
+ 51 13210
+ 13213 4073
= 13214 348
imp 13212 13215
imp 4206 13216
all 13217
all 13218
all 13219
spec 4234 5078 4235
spec 13220 7589 13221
spec 13206 1 13222
spec 13192 12851 13223
spec 13181 0 13224
mp 4186 13225 4241
+ 4418 7147
= 13227 12850
+ 4434 7161
= 13229 12859
+ 4749 7165
= 13231 12923
imp 13230 13232
imp 4186 13233
+ 4451 7176
= 13235 8
+ 4761 7180
= 13237 4201
imp 13236 13238
imp 4186 13239
all 13240
+ 4470 13195
= 13242 8
+ 51 4470
+ 51 13195
+ 13244 13245
= 13246 348
imp 13243 13247
imp 4206 13248
all 13249
all 13250
+ 13209 125
= 13252 8
+ 51 13209
+ 13254 4073
= 13255 348
imp 13253 13256
imp 4206 13257
all 13258
all 13259
all 13260
spec 4234 4418 4235
spec 13261 7147 13262
spec 13251 1 13263
spec 13241 12850 13264
spec 13234 8 13265
mp 4186 13266 4241
+ 4417 7146
= 13268 12849
+ 4433 7160
= 13270 12858
+ 4499 7218
= 13272 12965
imp 13271 13273
imp 4186 13274
+ 4450 7175
= 13276 8
+ 4508 7227
= 13278 4201
imp 13277 13279
imp 4186 13280
all 13281
+ 4469 13194
= 13283 8
+ 51 13194
+ 4518 13285
= 13286 348
imp 13284 13287
imp 4206 13288
all 13289
all 13290
+ 13208 125
= 13292 8
+ 51 13208
+ 13294 4073
= 13295 348
imp 13293 13296
imp 4206 13297
all 13298
all 13299
all 13300
spec 4234 4417 4235
spec 13301 7146 13302
spec 13291 1 13303
spec 13282 12849 13304
spec 13275 20 13305
mp 4186 13306 4241
+ 4416 7145
= 13308 10147
+ 4432 7159
= 13310 12857
+ 4544 7263
= 13312 13007
imp 13311 13313
imp 4186 13314
+ 4449 7174
= 13316 8
+ 4553 7272
= 13318 4201
imp 13317 13319
imp 4186 13320
all 13321
+ 4468 8549
= 13323 8
+ 51 8549
+ 4563 13325
= 13326 348
imp 13324 13327
imp 4206 13328
all 13329
all 13330
+ 13207 125
= 13332 8
+ 51 13207
+ 13334 4073
= 13335 348
imp 13333 13336
imp 4206 13337
all 13338
all 13339
all 13340
spec 4234 4416 4235
spec 13341 7145 13342
spec 13331 1 13343
spec 13322 10147 13344
spec 13315 125 13345
mp 4186 13346 4241
= 8902 7158
+ 4589 7304
= 13349 13046
imp 13348 13350
imp 3991 13351
+ 4598 7312
= 13353 4036
imp 8910 13354
imp 3991 13355
all 13356
+ 4467 8548
= 13358 8
+ 4608 8677
= 13360 348
imp 13359 13361
imp 4041 13362
all 13363
all 13364
+ 58 12073
+ 13366 4073
= 13367 348
imp 12241 13368
imp 4041 13369
all 13370
all 13371
all 13372
spec 4089 4415 4102
spec 13373 7144 13374
spec 13365 54 13375
spec 13357 7144 13376
spec 13352 140 13377
mp 3991 13378 4108
= 8926 7329
imp 12523 13380
imp 4113 13381
= 8931 4036
imp 4927 13383
imp 4113 13384
all 13385
+ 4650 8714
= 13387 348
imp 12532 13388
imp 4132 13389
all 13390
all 13391
spec 12288 4414 12289
spec 13392 54 13393
spec 13386 4414 13394
spec 13382 436 13395
mp 4113 13396 4181
mp 4914 13397 12554
mp 8897 13379 13398
mp 13309 13347 13399
mp 13269 13307 13400
mp 13228 13267 13401
mp 13171 13226 13402
= 436 13168
= 140 13167
+ 3972 13172
= 436 13406
+ 13406 0
= 11562 13408
imp 3868 13409
imp 13407 13410
= 11629 11
imp 4707 13412
imp 11380 13413
all 13414
= 1060 8
+ 1060 20
= 13417 11
imp 613 13418
imp 13416 13419
all 13420
all 13421
spec 930 140 1577
spec 13422 436 13423
spec 13415 13167 13424
spec 13411 13168 13425
= 0 13406
= 13406 0
+ 1 5078
+ 1 13172
= 13430 5
= 13172 0
+ 1 4434
= 13433 5
= 4434 0
+ 1 4433
= 13436 5
= 4433 0
+ 1 4432
= 13439 5
= 4432 0
+ 436 4431
= 13442 6643
refl 5097
law 13444
subst 13443 4415 1 12615 13445
= 4432 12619
refl 4416
law 13448
subst 13447 3992 140 7620 13449
subst 13441 5097 7610 13446 13450
subst 13441 7610 140 7612 13451
refl 5091
law 13453
subst 13440 4416 140 13452 13454
+ 0 4432
= 4433 13456
refl 4417
law 13458
subst 13457 3979 1 5037 13459
subst 13438 5091 7592 13455 13460
subst 13438 7592 140 7593 13461
refl 5087
law 13463
subst 13437 4417 140 13462 13464
+ 0 4433
= 4434 13466
refl 4418
law 13468
subst 13467 934 1 5048 13469
subst 13435 5087 7592 13465 13470
subst 13435 7592 140 7593 13471
refl 5083
law 13473
subst 13434 4418 140 13472 13474
+ 0 4434
= 13172 13476
refl 5078
law 13478
subst 13477 3972 1 5059 13479
subst 13432 5083 7592 13475 13480
subst 13432 7592 140 7593 13481
refl 13429
law 13483
subst 13431 5078 140 13482 13484
+ 0 13172
= 13406 13486
refl 13167
law 13488
subst 13487 51 1 5134 13489
subst 13428 13429 7592 13485 13490
subst 13428 7592 140 7593 13491
subst 13427 13167 140 13492 13489
mp 13405 13426 13493
+ 3972 13173
= 0 13495
= 13495 0
+ 1 7589
+ 1 13173
= 13499 5
= 13173 0
+ 1 7161
= 13502 5
= 7161 0
+ 1 7160
= 13505 5
= 7160 0
+ 1 7159
= 13508 5
= 7159 0
+ 1 7158
= 13511 5
= 7158 0
+ 728 4430
= 13514 3854
refl 7614
law 13516
subst 13515 4414 1 12605 13517
= 7158 12609
refl 7144
law 13520
subst 13519 3963 436 5172 13521
subst 13513 7614 5168 13518 13522
subst 13513 5168 436 5170 13523
refl 7607
law 13525
subst 13512 7144 436 13524 13526
+ 0 7158
= 7159 13528
refl 7145
law 13530
subst 13529 3962 1 5026 13531
subst 13510 7607 4163 13527 13532
subst 13510 4163 436 5147 13533
refl 7603
law 13535
subst 13509 7145 436 13534 13536
+ 0 7159
= 7160 13538
refl 7146
law 13540
subst 13539 3979 1 5037 13541
subst 13507 7603 4163 13537 13542
subst 13507 4163 436 5147 13543
refl 7599
law 13545
subst 13506 7146 436 13544 13546
+ 0 7160
= 7161 13548
refl 7147
law 13550
subst 13549 934 1 5048 13551
subst 13504 7599 4163 13547 13552
subst 13504 4163 436 5147 13553
refl 7595
law 13555
subst 13503 7147 436 13554 13556
+ 0 7161
= 13173 13558
refl 7589
law 13560
subst 13559 3972 1 5059 13561
subst 13501 7595 4163 13557 13562
subst 13501 4163 436 5147 13563
refl 13498
law 13565
subst 13500 7589 436 13564 13566
+ 0 13173
= 13495 13568
refl 13168
law 13570
subst 13569 51 1 5134 13571
subst 13497 13498 4163 13567 13572
subst 13497 4163 436 5147 13573
subst 13496 13168 436 13574 13571
mp 13404 13494 13575
subst 13125 13169 12852 13403 13576
mp 13121 13166 13577
subst 12847 12853 12032 13120 13578
spec 932 11529 1577
subst 12324 12845 12032 13579 13580
mp 12320 12844 13581
subst 12028 12033 11693 12319 13582
mp 12001 12027 13583
+ 51 7536
+ 51 5144
+ 13585 13586
+ 7536 5144
= 13588 11696
+ 934 7401
+ 934 4437
+ 13590 13591
= 13592 11707
+ 51 13590
+ 51 13591
+ 13594 13595
= 13596 11714
imp 13593 13597
imp 4186 13598
+ 3979 7411
+ 3979 4454
+ 13600 13601
= 13602 8
+ 51 13600
+ 51 13601
+ 13604 13605
= 13606 4201
imp 13603 13607
imp 4186 13608
all 13609
+ 3962 8801
+ 3999 11740
+ 3980 13612
+ 3962 13613
+ 13611 13614
= 13615 8
+ 51 13611
+ 51 13614
+ 13617 13618
= 13619 348
imp 13616 13620
imp 4206 13621
all 13622
all 13623
+ 4019 12074
+ 3999 13625
+ 3980 13626
+ 13627 125
= 13628 8
+ 51 13627
+ 13630 4073
= 13631 348
imp 13629 13632
imp 4206 13633
all 13634
all 13635
all 13636
spec 4234 7536 4235
spec 13637 5144 13638
spec 13624 1 13639
spec 13610 11696 13640
spec 13599 0 13641
mp 4186 13642 4241
+ 7392 4421
= 13644 11695
+ 7401 4437
= 13646 11706
+ 7404 4441
= 13648 11782
imp 13647 13649
imp 4186 13650
+ 7411 4454
= 13652 8
+ 7414 4458
= 13654 4201
imp 13653 13655
imp 4186 13656
all 13657
+ 8801 13613
= 13659 8
+ 51 13613
+ 8804 13661
= 13662 348
imp 13660 13663
imp 4206 13664
all 13665
all 13666
+ 13626 125
= 13668 8
+ 51 13626
+ 13670 4073
= 13671 348
imp 13669 13672
imp 4206 13673
all 13674
all 13675
all 13676
spec 4234 7392 4235
spec 13677 4421 13678
spec 13667 1 13679
spec 13658 11695 13680
spec 13651 8 13681
mp 4186 13682 4241
+ 7391 4420
= 13684 11694
+ 7400 4436
= 13686 11705
+ 7449 4500
= 13688 11828
imp 13687 13689
imp 4186 13690
+ 7410 4453
= 13692 8
+ 7457 4509
= 13694 4201
imp 13693 13695
imp 4186 13696
all 13697
+ 8800 13612
= 13699 8
+ 51 13612
+ 8843 13701
= 13702 348
imp 13700 13703
imp 4206 13704
all 13705
all 13706
+ 13625 125
= 13708 8
+ 51 13625
+ 13710 4073
= 13711 348
imp 13709 13712
imp 4206 13713
all 13714
all 13715
all 13716
spec 4234 7391 4235
spec 13717 4420 13718
spec 13707 1 13719
spec 13698 11694 13720
spec 13691 20 13721
mp 4186 13722 4241
= 10309 4419
+ 4743 4435
= 13725 4435
+ 7483 4545
= 13727 11874
imp 13726 13728
imp 3991 13729
+ 4755 4452
= 13731 8
+ 7489 4554
= 13733 4036
imp 13732 13734
imp 3991 13735
all 13736
+ 4768 11740
= 13738 8
+ 51 11740
+ 8880 13740
= 13741 348
imp 13739 13742
imp 4041 13743
all 13744
all 13745
+ 58 12074
+ 13747 4073
= 13748 348
imp 12202 13749
imp 4041 13750
all 13751
all 13752
all 13753
spec 4089 4732 4102
spec 13754 4419 13755
spec 13746 54 13756
spec 13737 4419 13757
spec 13730 125 13758
mp 3991 13759 4108
= 4587 4021
+ 4882 4590
= 13762 4590
imp 13761 13763
imp 4186 13764
+ 4890 4599
= 13766 4201
imp 4597 13767
imp 4186 13768
all 13769
+ 4467 4066
= 13771 8
+ 4897 11934
= 13773 348
imp 13772 13774
imp 4206 13775
all 13776
all 13777
spec 12516 3995 12517
spec 13778 1 13779
spec 13770 3995 13780
spec 13765 140 13781
mp 4186 13782 4241
= 4631 4020
= 4634 4302
imp 13784 13785
imp 4186 13786
= 4642 4201
imp 4640 13788
imp 4186 13789
all 13790
+ 4466 4065
= 13792 8
+ 4650 4321
= 13794 348
imp 13793 13795
imp 4206 13796
all 13797
all 13798
spec 12545 3994 12546
spec 13799 1 13800
spec 13791 3994 13801
spec 13787 436 13802
mp 4186 13803 4241
spec 4668 728 4689
mp 4113 13805 4181
mp 4186 13806 4241
mp 4625 13804 13807
mp 4580 13783 13808
mp 13724 13760 13809
mp 13685 13723 13810
mp 13645 13683 13811
mp 13589 13643 13812
= 728 13586
= 125 13585
+ 3972 13590
= 140 13816
+ 13816 0
= 6564 13818
imp 4707 13819
imp 13817 13820
= 1079 0
= 11588 11
imp 13822 13823
imp 3838 13824
all 13825
spec 11385 728 11386
spec 13826 13585 13827
spec 13821 13586 13828
= 0 13816
= 13816 0
+ 1 7536
+ 1 13590
= 13833 5
= 13590 0
+ 1 7401
= 13836 5
= 7401 0
+ 1 7400
= 13839 5
= 7400 0
+ 140 4743
= 13842 141
refl 7553
law 13844
subst 13843 4732 1 12625 13845
= 7400 12629
refl 7391
law 13848
subst 13847 3807 125 5103 13849
subst 13841 7553 1383 13846 13850
subst 13841 1383 125 5095 13851
refl 7546
law 13853
subst 13840 7391 125 13852 13854
+ 0 7400
= 7401 13856
refl 7392
law 13858
subst 13857 934 1 5048 13859
subst 13838 7546 1387 13855 13860
subst 13838 1387 125 5081 13861
refl 7542
law 13863
subst 13837 7392 125 13862 13864
+ 0 7401
= 13590 13866
refl 7536
law 13868
subst 13867 3972 1 5059 13869
subst 13835 7542 1387 13865 13870
subst 13835 1387 125 5081 13871
refl 13832
law 13873
subst 13834 7536 125 13872 13874
+ 0 13590
= 13816 13876
refl 13585
law 13878
subst 13877 51 1 5134 13879
subst 13831 13832 1387 13875 13880
subst 13831 1387 125 5081 13881
subst 13830 13585 125 13882 13879
mp 13815 13829 13883
+ 3972 13591
= 0 13885
= 13885 0
spec 6 728 1577
+ 1 5144
+ 1 13591
= 13890 5
= 13591 0
+ 1 4437
= 13893 5
= 4437 0
+ 1 4436
= 13896 5
= 4436 0
+ 1 4435
= 13899 5
= 4435 0
+ 1 4021
= 13902 5
= 4021 0
+ 1 4020
= 13905 5
= 4020 0
add0 728
law 13908
= 4020 2
spec 59 728 1577
refl 3994
law 13912
subst 13910 3993 728 13911 13913
subst 13907 9616 728 13909 13914
refl 5165
law 13916
subst 13906 3994 728 13915 13917
+ 0 4020
= 4021 13919
refl 3995
law 13921
subst 13920 3980 1 5016 13922
subst 13904 5165 9620 13918 13923
subst 13904 9620 728 13888 13924
refl 5161
law 13926
subst 13903 3995 728 13925 13927
+ 0 4021
= 4435 13929
refl 4419
law 13931
subst 13930 3962 1 5026 13932
subst 13901 5161 9620 13928 13933
subst 13901 9620 728 13888 13934
refl 5157
law 13936
subst 13900 4419 728 13935 13937
+ 0 4435
= 4436 13939
refl 4420
law 13941
subst 13940 3979 1 5037 13942
subst 13898 5157 9620 13938 13943
subst 13898 9620 728 13888 13944
refl 5153
law 13946
subst 13897 4420 728 13945 13947
+ 0 4436
= 4437 13949
refl 4421
law 13951
subst 13950 934 1 5048 13952
subst 13895 5153 9620 13948 13953
subst 13895 9620 728 13888 13954
refl 5149
law 13956
subst 13894 4421 728 13955 13957
+ 0 4437
= 13591 13959
refl 5144
law 13961
subst 13960 3972 1 5059 13962
subst 13892 5149 9620 13958 13963
subst 13892 9620 728 13888 13964
refl 13889
law 13966
subst 13891 5144 728 13965 13967
+ 0 13591
= 13885 13969
refl 13586
law 13971
subst 13970 51 1 5134 13972
subst 13887 13889 9620 13968 13973
subst 13887 9620 728 13888 13974
subst 13886 13586 728 13975 13972
mp 13814 13884 13976
subst 12004 13587 11697 13813 13977
mp 12000 13584 13978
subst 11688 11698 11686 11999 13979
refl 11673
law 13981
subst 11687 11673 11686 13980 13982
+ 51 12347
+ 11686 13984
+ 11685 12347
= 13986 11685
+ 11711 12353
= 13988 11711
+ 51 12353
+ 11716 13990
= 13991 11716
imp 13989 13992
imp 3991 13993
+ 3993 8128
+ 3963 13995
+ 3992 13996
+ 3807 13997
+ 13998 12362
= 13999 8
+ 58 13998
+ 51 12362
+ 14001 14002
= 14003 4036
imp 14000 14004
imp 3991 14005
all 14006
+ 4019 8314
+ 3993 14008
+ 3963 14009
+ 3992 14010
+ 14011 12372
= 14012 8
+ 58 14011
+ 51 12372
+ 14014 14015
= 14016 348
imp 14013 14017
imp 4041 14018
all 14019
all 14020
* 54 1118
+ 14022 54
+ 4064 14023
+ 4042 14024
+ 4019 14025
+ 3993 14026
+ 3963 14027
+ 14028 125
= 14029 8
+ 58 14028
+ 14031 4073
= 14032 348
imp 14030 14033
imp 4041 14034
all 14035
all 14036
all 14037
spec 4089 11685 4102
spec 14038 12347 14039
spec 14021 54 14040
spec 14007 11685 14041
spec 13994 0 14042
mp 3991 14043 4108
+ 11684 4734
= 14045 11684
+ 11710 4745
= 14047 11710
+ 11784 5646
= 14049 11784
imp 14048 14050
imp 3991 14051
+ 13997 4757
= 14053 8
+ 58 13997
+ 14055 5660
= 14056 4036
imp 14054 14057
imp 3991 14058
all 14059
+ 14010 4770
= 14061 8
+ 58 14010
+ 14063 12418
= 14064 348
imp 14062 14065
imp 4041 14066
all 14067
all 14068
+ 14027 125
= 14070 8
+ 58 14027
+ 14072 4073
= 14073 348
imp 14071 14074
imp 4041 14075
all 14076
all 14077
all 14078
spec 4089 11684 4102
spec 14079 4734 14080
spec 14069 54 14081
spec 14060 11684 14082
spec 14052 8 14083
mp 3991 14084 4108
+ 11683 4733
= 14086 11683
+ 11709 4744
= 14088 11709
+ 11830 4798
= 14090 11830
imp 14089 14091
imp 3991 14092
+ 13996 4756
= 14094 8
+ 58 13996
+ 14096 4806
= 14097 4036
imp 14095 14098
imp 3991 14099
all 14100
+ 14009 4769
= 14102 8
+ 58 14009
+ 14104 4815
= 14105 348
imp 14103 14106
imp 4041 14107
all 14108
all 14109
+ 14026 125
= 14111 8
+ 58 14026
+ 14113 4073
= 14114 348
imp 14112 14115
imp 4041 14116
all 14117
all 14118
all 14119
spec 4089 11683 4102
spec 14120 4733 14121
spec 14110 54 14122
spec 14101 11683 14123
spec 14093 20 14124
mp 3991 14125 4108
= 10744 10743
+ 10753 4743
= 14128 10753
+ 10756 4840
= 14130 10756
imp 14129 14131
imp 3991 14132
+ 13995 4755
= 14134 8
+ 58 13995
+ 14136 4848
= 14137 4036
imp 14135 14138
imp 3991 14139
all 14140
+ 14008 4768
= 14142 8
+ 58 14008
+ 14144 4857
= 14145 348
imp 14143 14146
imp 4041 14147
all 14148
all 14149
+ 14025 125
= 14151 8
+ 58 14025
+ 14153 4073
= 14154 348
imp 14152 14155
imp 4041 14156
all 14157
all 14158
all 14159
spec 4089 10743 4102
spec 14160 4732 14161
spec 14150 54 14162
spec 14141 10743 14163
spec 14133 125 14164
mp 3991 14165 4108
= 8423 8116
+ 10795 4882
= 14168 10795
imp 14167 14169
imp 3991 14170
+ 58 8128
+ 14172 4890
= 14173 4036
imp 8431 14174
imp 3991 14175
all 14176
+ 8314 4467
= 14178 8
+ 58 8314
+ 14180 4897
= 14181 348
imp 14179 14182
imp 4041 14183
all 14184
all 14185
+ 14024 125
= 14187 8
+ 58 14024
+ 14189 4073
= 14190 348
imp 14188 14191
imp 4041 14192
all 14193
all 14194
all 14195
spec 4089 8105 4102
spec 14196 4415 14197
spec 14186 54 14198
spec 14177 8105 14199
spec 14171 140 14200
mp 3991 14201 4108
= 5819 5638
= 8458 8244
imp 14203 14204
imp 3991 14205
= 8463 4036
imp 5828 14207
imp 3991 14208
all 14209
+ 5667 4466
= 14211 8
+ 8469 4650
= 14213 348
imp 14212 14214
imp 4041 14215
all 14216
all 14217
+ 14023 125
= 14219 8
+ 58 14023
+ 14221 4073
= 14222 348
imp 14220 14223
imp 4041 14224
all 14225
all 14226
all 14227
spec 4089 4006 4102
spec 14228 4414 14229
spec 14218 54 14230
spec 14210 4006 14231
spec 14206 436 14232
mp 3991 14233 4108
spec 5855 728 5875
mp 3991 14235 4108
mp 3991 14236 4108
mp 5814 14234 14237
mp 8418 14202 14238
mp 14127 14166 14239
mp 14087 14126 14240
mp 14046 14085 14241
mp 13987 14044 14242
= 1 13984
= 11674 11686
+ 3772 11711
= 11605 14246
+ 14246 0
= 11681 14248
imp 5888 14249
imp 14247 14250
= 11633 8
+ 11633 1
= 14253 11
imp 5888 14254
imp 14252 14255
all 14256
= 11658 8
+ 11658 20
= 14259 11
imp 613 14260
imp 14258 14261
all 14262
all 14263
spec 930 11674 1577
spec 14264 1 14265
spec 14257 11686 14266
spec 14251 13984 14267
= 11605 0
+ 54 11614
+ 54 11604
= 14271 0
+ 3807 9774
+ 3790 14273
+ 3772 14274
+ 58 14275
+ 12848 14276
+ 5494 14275
= 14278 11685
+ 3993 4020
+ 3963 14280
+ 3992 14281
+ 3807 14282
+ 3790 14283
+ 12856 14284
= 14285 11711
+ 58 14284
+ 12863 14287
= 14288 11716
imp 14286 14289
imp 4113 14290
+ 4019 4043
+ 3993 14292
+ 3963 14293
+ 3992 14294
+ 3807 14295
+ 12869 14296
= 14297 8
+ 58 14296
+ 12876 14299
= 14300 4036
imp 14298 14301
imp 4113 14302
all 14303
+ 4042 4065
+ 4019 14305
+ 3993 14306
+ 3963 14307
+ 3992 14308
+ 12883 14309
= 14310 8
+ 58 14309
+ 12890 14312
= 14313 348
imp 14311 14314
imp 4132 14315
all 14316
all 14317
+ 12905 4146
= 14319 348
imp 12904 14320
imp 4132 14321
all 14322
all 14323
all 14324
spec 4162 5494 4175
spec 14325 14275 14326
spec 14318 54 14327
spec 14304 11685 14328
spec 14291 0 14329
mp 4113 14330 4181
+ 5241 14274
= 14332 11684
+ 5251 14283
= 14334 11710
+ 58 14283
+ 5255 14336
= 14337 11784
imp 14335 14338
imp 4113 14339
+ 5262 14295
= 14341 8
+ 58 14295
+ 5266 14343
= 14344 4036
imp 14342 14345
imp 4113 14346
all 14347
+ 5278 14308
= 14349 8
+ 58 14308
+ 5281 14351
= 14352 348
imp 14350 14353
imp 4132 14354
all 14355
all 14356
+ 12947 4146
= 14358 348
imp 12946 14359
imp 4132 14360
all 14361
all 14362
all 14363
spec 4162 5241 4175
spec 14364 14274 14365
spec 14357 54 14366
spec 14348 11684 14367
spec 14340 8 14368
mp 4113 14369 4181
+ 4003 14273
= 14371 11683
+ 4029 14282
= 14373 11709
+ 58 14282
+ 5307 14375
= 14376 11830
imp 14374 14377
imp 4113 14378
+ 4052 14294
= 14380 8
+ 58 14294
+ 5316 14382
= 14383 4036
imp 14381 14384
imp 4113 14385
all 14386
+ 5277 14307
= 14388 8
+ 58 14307
+ 5326 14390
= 14391 348
imp 14389 14392
imp 4132 14393
all 14394
all 14395
+ 12989 4146
= 14397 348
imp 12988 14398
imp 4132 14399
all 14400
all 14401
all 14402
spec 4162 4003 4175
spec 14403 14273 14404
spec 14396 54 14405
spec 14387 11683 14406
spec 14379 20 14407
mp 4113 14408 4181
= 9775 10743
+ 4028 14281
= 14411 10753
+ 58 14281
+ 4199 14413
= 14414 10756
imp 14412 14415
imp 4113 14416
+ 4051 14293
= 14418 8
+ 58 14293
+ 4210 14420
= 14421 4036
imp 14419 14422
imp 4113 14423
all 14424
+ 5276 14306
= 14426 8
+ 58 14306
+ 5365 14428
= 14429 348
imp 14427 14430
imp 4132 14431
all 14432
all 14433
+ 13031 4146
= 14435 348
imp 13030 14436
imp 4132 14437
all 14438
all 14439
all 14440
spec 4162 4002 4175
spec 14441 9774 14442
spec 14434 54 14443
spec 14425 10743 14444
spec 14417 125 14445
mp 4113 14446 4181
= 9819 8105
+ 4027 14280
= 14449 8116
+ 58 14280
+ 4257 14451
= 14452 10795
imp 14450 14453
imp 4113 14454
+ 4050 14292
= 14456 8
+ 58 14292
+ 4266 14458
= 14459 4036
imp 14457 14460
imp 4113 14461
all 14462
+ 5275 14305
= 14464 8
+ 58 14305
+ 5404 14466
= 14467 348
imp 14465 14468
imp 4132 14469
all 14470
all 14471
spec 13075 9773 13076
spec 14472 54 14473
spec 14463 8105 14474
spec 14455 140 14475
mp 4113 14476 4181
+ 58 4020
+ 4303 14478
= 14479 8244
imp 11957 14480
imp 4113 14481
+ 58 4043
+ 4312 14483
= 14484 4036
imp 6070 14485
imp 4113 14486
all 14487
+ 58 4065
+ 5443 14489
= 14490 348
imp 11968 14491
imp 4132 14492
all 14493
all 14494
spec 13105 3994 13106
spec 14495 54 14496
spec 14488 4006 14497
spec 14482 436 14498
mp 4113 14499 4181
mp 6057 14500 11993
mp 14448 14477 14501
mp 14410 14447 14502
mp 14372 14409 14503
mp 14333 14370 14504
mp 14279 14331 14505
= 11614 14276
= 11604 0
= 14271 13126
imp 14508 14509
imp 13124 14510
= 11632 0
+ 54 11632
= 14513 11
imp 14512 14514
imp 5500 14515
all 14516
spec 5510 11614 5511
spec 14517 12848 14518
spec 14511 14276 14519
mp 13122 14520 13165
+ 51 14275
+ 14522 12348
+ 14275 12347
= 14524 14275
+ 14284 12353
= 14526 14284
+ 51 14284
+ 14528 12356
= 14529 14287
imp 14527 14530
imp 4113 14531
+ 14296 12362
= 14533 8
+ 51 14296
+ 14535 12365
= 14536 4036
imp 14534 14537
imp 4113 14538
all 14539
+ 14309 12372
= 14541 8
+ 51 14309
+ 14543 12375
= 14544 348
imp 14542 14545
imp 4132 14546
all 14547
all 14548
+ 14022 1
+ 4064 14550
+ 4042 14551
+ 4019 14552
+ 3993 14553
+ 3963 14554
+ 14555 125
= 14556 8
+ 51 14555
+ 14558 4146
= 14559 348
imp 14557 14560
imp 4132 14561
all 14562
all 14563
all 14564
spec 4162 14275 4175
spec 14565 12347 14566
spec 14549 54 14567
spec 14540 14275 14568
spec 14532 0 14569
mp 4113 14570 4181
+ 14274 4734
= 14572 14274
+ 14283 4745
= 14574 14283
+ 14336 5646
= 14576 14336
imp 14575 14577
imp 3991 14578
+ 14295 4757
= 14580 8
+ 14343 5660
= 14582 4036
imp 14581 14583
imp 3991 14584
all 14585
+ 14308 4770
= 14587 8
+ 14351 12418
= 14589 348
imp 14588 14590
imp 4041 14591
all 14592
all 14593
+ 14554 125
= 14595 8
+ 58 14554
+ 14597 4073
= 14598 348
imp 14596 14599
imp 4041 14600
all 14601
all 14602
all 14603
spec 4089 14274 4102
spec 14604 4734 14605
spec 14594 54 14606
spec 14586 14274 14607
spec 14579 8 14608
mp 3991 14609 4108
+ 14273 4733
= 14611 14273
+ 14282 4744
= 14613 14282
+ 14375 4798
= 14615 14375
imp 14614 14616
imp 3991 14617
+ 14294 4756
= 14619 8
+ 14382 4806
= 14621 4036
imp 14620 14622
imp 3991 14623
all 14624
+ 14307 4769
= 14626 8
+ 14390 4815
= 14628 348
imp 14627 14629
imp 4041 14630
all 14631
all 14632
+ 14553 125
= 14634 8
+ 58 14553
+ 14636 4073
= 14637 348
imp 14635 14638
imp 4041 14639
all 14640
all 14641
all 14642
spec 4089 14273 4102
spec 14643 4733 14644
spec 14633 54 14645
spec 14625 14273 14646
spec 14618 20 14647
mp 3991 14648 4108
+ 9774 4732
= 14650 9774
+ 14281 4743
= 14652 14281
+ 14413 4840
= 14654 14413
imp 14653 14655
imp 3991 14656
+ 14293 4755
= 14658 8
+ 14420 4848
= 14660 4036
imp 14659 14661
imp 3991 14662
all 14663
+ 14306 4768
= 14665 8
+ 14428 4857
= 14667 348
imp 14666 14668
imp 4041 14669
all 14670
all 14671
+ 14552 125
= 14673 8
+ 58 14552
+ 14675 4073
= 14676 348
imp 14674 14677
imp 4041 14678
all 14679
all 14680
all 14681
spec 4089 9774 4102
spec 14682 4732 14683
spec 14672 54 14684
spec 14664 9774 14685
spec 14657 125 14686
mp 3991 14687 4108
+ 9773 4415
= 14689 9773
+ 14280 4431
= 14691 14280
+ 14451 4882
= 14693 14451
imp 14692 14694
imp 3991 14695
+ 14292 4448
= 14697 8
+ 14458 4890
= 14699 4036
imp 14698 14700
imp 3991 14701
all 14702
+ 14305 4467
= 14704 8
+ 14466 4897
= 14706 348
imp 14705 14707
imp 4041 14708
all 14709
all 14710
+ 14551 125
= 14712 8
+ 58 14551
+ 14714 4073
= 14715 348
imp 14713 14716
imp 4041 14717
all 14718
all 14719
all 14720
spec 4089 9773 4102
spec 14721 4415 14722
spec 14711 54 14723
spec 14703 9773 14724
spec 14696 140 14725
mp 3991 14726 4108
= 10234 3994
+ 4020 4430
= 14729 4020
+ 14478 4633
= 14731 14478
imp 14730 14732
imp 3991 14733
+ 4043 4447
= 14735 8
+ 14483 4641
= 14737 4036
imp 14736 14738
imp 3991 14739
all 14740
+ 4065 4466
= 14742 8
+ 14489 4650
= 14744 348
imp 14743 14745
imp 4041 14746
all 14747
all 14748
+ 14550 125
= 14750 8
+ 58 14550
+ 14752 4073
= 14753 348
imp 14751 14754
imp 4041 14755
all 14756
all 14757
all 14758
spec 4089 3994 4102
spec 14759 4414 14760
spec 14749 54 14761
spec 14741 3994 14762
spec 14734 436 14763
mp 3991 14764 4108
spec 9466 728 9478
mp 3991 14766 4108
mp 4186 14767 4241
mp 14728 14765 14768
mp 14690 14727 14769
mp 14651 14688 14770
mp 14612 14649 14771
mp 14573 14610 14772
mp 14525 14571 14773
= 2 12348
= 11613 14522
+ 3972 14284
= 11603 14777
+ 14777 0
= 11604 14779
imp 9449 14780
imp 14778 14781
= 11631 8
= 11632 11
imp 9453 14784
imp 14783 14785
all 14786
= 11656 8
+ 11656 20
= 14789 11
imp 613 14790
imp 14788 14791
all 14792
all 14793
spec 930 11613 1577
spec 14794 2 14795
spec 14787 14522 14796
spec 14782 12348 14797
= 11603 0
+ 3807 10147
+ 934 14800
+ 3972 14801
+ 51 14802
+ 3790 4420
+ 3772 14804
+ 51 14805
+ 14803 14806
+ 14802 14805
= 14808 14275
+ 3992 12857
+ 3979 14810
+ 934 14811
+ 3807 4436
+ 3790 14813
+ 14812 14814
= 14815 14284
+ 51 14812
+ 51 14814
+ 14817 14818
= 14819 14528
imp 14816 14820
imp 4186 14821
+ 3963 12870
+ 3962 14823
+ 3979 14824
+ 3992 4453
+ 3807 14826
+ 14825 14827
= 14828 8
+ 51 14825
+ 51 14827
+ 14830 14831
= 14832 4201
imp 14829 14833
imp 4186 14834
all 14835
+ 3993 12884
+ 3980 14837
+ 3962 14838
+ 3963 13612
+ 3992 14840
+ 14839 14841
= 14842 8
+ 51 14839
+ 51 14841
+ 14844 14845
= 14846 348
imp 14843 14847
imp 4206 14848
all 14849
all 14850
+ 4064 12072
+ 4042 14852
+ 4019 14853
+ 3999 14854
+ 3980 14855
+ 14856 125
= 14857 8
+ 51 14856
+ 14859 4073
= 14860 348
imp 14858 14861
imp 4206 14862
all 14863
all 14864
all 14865
spec 4234 14802 4235
spec 14866 14805 14867
spec 14851 1 14868
spec 14836 14275 14869
spec 14822 0 14870
mp 4186 14871 4241
+ 14801 14804
= 14873 14274
+ 14811 14813
= 14875 14283
+ 51 14811
+ 58 14813
+ 14877 14878
= 14879 14336
imp 14876 14880
imp 4113 14881
+ 14824 14826
= 14883 8
+ 51 14824
+ 58 14826
+ 14885 14886
= 14887 4036
imp 14884 14888
imp 4113 14889
all 14890
+ 14838 14840
= 14892 8
+ 51 14838
+ 58 14840
+ 14894 14895
= 14896 348
imp 14893 14897
imp 4132 14898
all 14899
all 14900
+ 14855 125
= 14902 8
+ 51 14855
+ 14904 4146
= 14905 348
imp 14903 14906
imp 4132 14907
all 14908
all 14909
all 14910
spec 4162 14801 4175
spec 14911 14804 14912
spec 14901 54 14913
spec 14891 14274 14914
spec 14882 8 14915
mp 4113 14916 4181
+ 14800 4420
= 14918 14273
+ 14810 4436
= 14920 14282
+ 51 14810
+ 58 4436
+ 14922 14923
= 14924 14375
imp 14921 14925
imp 4113 14926
+ 14823 4453
= 14928 8
+ 51 14823
+ 58 4453
+ 14930 14931
= 14932 4036
imp 14929 14933
imp 4113 14934
all 14935
+ 14837 13612
= 14937 8
+ 51 14837
+ 58 13612
+ 14939 14940
= 14941 348
imp 14938 14942
imp 4132 14943
all 14944
all 14945
+ 14854 125
= 14947 8
+ 51 14854
+ 14949 4146
= 14950 348
imp 14948 14951
imp 4132 14952
all 14953
all 14954
all 14955
spec 4162 14800 4175
spec 14956 4420 14957
spec 14946 54 14958
spec 14936 14273 14959
spec 14927 20 14960
mp 4113 14961 4181
+ 10147 4419
= 14963 9774
+ 12857 4435
= 14965 14281
+ 58 12857
+ 14967 4545
= 14968 14413
imp 14966 14969
imp 3991 14970
+ 12870 4452
= 14972 8
+ 58 12870
+ 14974 4554
= 14975 4036
imp 14973 14976
imp 3991 14977
all 14978
+ 12884 11740
= 14980 8
+ 58 12884
+ 14982 13740
= 14983 348
imp 14981 14984
imp 4041 14985
all 14986
all 14987
+ 14853 125
= 14989 8
+ 58 14853
+ 14991 4073
= 14992 348
imp 14990 14993
imp 4041 14994
all 14995
all 14996
all 14997
spec 4089 10147 4102
spec 14998 4419 14999
spec 14988 54 15000
spec 14979 9774 15001
spec 14971 125 15002
mp 3991 15003 4108
= 11108 9773
+ 7158 4021
= 15006 14280
+ 13046 4590
= 15008 14451
imp 15007 15009
imp 3991 15010
+ 7173 4044
= 15012 8
+ 13051 4599
= 15014 4036
imp 15013 15015
imp 3991 15016
all 15017
+ 8548 4066
= 15019 8
+ 13059 11934
= 15021 348
imp 15020 15022
imp 4041 15023
all 15024
all 15025
+ 14852 125
= 15027 8
+ 58 14852
+ 15029 4073
= 15030 348
imp 15028 15031
imp 4041 15032
all 15033
all 15034
all 15035
spec 4089 7144 4102
spec 15036 3995 15037
spec 15026 54 15038
spec 15018 9773 15039
spec 15011 140 15040
mp 3991 15041 4108
+ 7329 4302
= 15043 14478
imp 13784 15044
imp 3991 15045
+ 7335 4311
= 15047 4036
imp 4640 15048
imp 3991 15049
all 15050
+ 8714 4321
= 15052 348
imp 13793 15053
imp 4041 15054
all 15055
all 15056
+ 58 12072
+ 15058 4073
= 15059 348
imp 12280 15060
imp 4041 15061
all 15062
all 15063
all 15064
spec 4089 4414 4102
spec 15065 3994 15066
spec 15057 54 15067
spec 15051 3994 15068
spec 15046 436 15069
mp 3991 15070 4108
mp 4625 15071 13807
mp 15005 15042 15072
mp 14964 15004 15073
mp 14919 14962 15074
mp 14874 14917 15075
mp 14809 14872 15076
= 11612 14806
= 11560 14803
+ 3972 14812
= 11602 15080
= 11566 0
+ 15080 0
= 11603 15083
imp 15082 15084
imp 15081 15085
= 11630 8
= 11540 0
= 11631 11
imp 15088 15089
imp 15087 15090
all 15091
= 11654 8
+ 11654 20
= 15094 11
imp 613 15095
imp 15093 15096
all 15097
all 15098
spec 930 11560 1577
spec 15099 11612 15100
spec 15092 14803 15101
spec 15086 14806 15102
= 11602 0
+ 13585 12852
+ 7536 12851
= 15106 14802
+ 13590 12860
= 15108 14812
+ 13594 12864
= 15110 14817
imp 15109 15111
imp 4186 15112
+ 13600 12873
= 15114 8
+ 13604 12877
= 15116 4201
imp 15115 15117
imp 4186 15118
all 15119
+ 13611 12887
= 15121 8
+ 13617 12891
= 15123 348
imp 15122 15124
imp 4206 15125
all 15126
all 15127
spec 13637 12851 13638
spec 15128 1 15129
spec 15120 14802 15130
spec 15113 0 15131
mp 4186 15132 4241
+ 7392 12850
= 15134 14801
+ 7401 12859
= 15136 14811
+ 7404 12923
= 15138 14877
imp 15137 15139
imp 4186 15140
+ 7411 12872
= 15142 8
+ 7414 12930
= 15144 4201
imp 15143 15145
imp 4186 15146
all 15147
+ 8801 12886
= 15149 8
+ 8804 12938
= 15151 348
imp 15150 15152
imp 4206 15153
all 15154
all 15155
spec 13677 12850 13678
spec 15156 1 15157
spec 15148 14801 15158
spec 15141 8 15159
mp 4186 15160 4241
+ 7391 12849
= 15162 14800
+ 7400 12858
= 15164 14810
+ 7449 12965
= 15166 14922
imp 15165 15167
imp 4186 15168
+ 7410 12871
= 15170 8
+ 7457 12972
= 15172 4201
imp 15171 15173
imp 4186 15174
all 15175
+ 8800 12885
= 15177 8
+ 8843 12980
= 15179 348
imp 15178 15180
imp 4206 15181
all 15182
all 15183
spec 13717 12849 13718
spec 15184 1 15185
spec 15176 14800 15186
spec 15169 20 15187
mp 4186 15188 4241
+ 4732 10147
= 15190 10147
+ 4743 12857
= 15192 12857
+ 7483 13007
= 15194 14967
imp 15193 15195
imp 3991 15196
+ 4755 12870
= 15198 8
+ 7489 13014
= 15200 4036
imp 15199 15201
imp 3991 15202
all 15203
+ 4768 12884
= 15205 8
+ 8880 13022
= 15207 348
imp 15206 15208
imp 4041 15209
all 15210
all 15211
spec 13754 10147 13755
spec 15212 54 15213
spec 15204 10147 15214
spec 15197 125 15215
mp 3991 15216 4108
+ 4882 13046
= 15218 13046
imp 13348 15219
imp 4113 15220
+ 4890 13051
= 15222 4036
imp 8910 15223
imp 4113 15224
all 15225
+ 4897 13059
= 15227 348
imp 13359 15228
imp 4132 15229
all 15230
all 15231
spec 12249 7144 12250
spec 15232 54 15233
spec 15226 7144 15234
spec 15221 140 15235
mp 4113 15236 4181
mp 8897 15237 13398
mp 15191 15217 15238
mp 15163 15189 15239
mp 15135 15161 15240
mp 15107 15133 15241
= 11602 13818
imp 13125 15243
imp 13817 15244
= 11630 11
imp 13130 15246
imp 3838 15247
all 15248
spec 11385 11529 11386
spec 15249 13585 15250
spec 15245 12852 15251
mp 13815 15252 13883
mp 13121 15253 13577
subst 15104 15105 14803 15242 15254
mp 15079 15103 15255
+ 3972 14804
+ 51 15257
+ 12668 15258
+ 4973 15257
= 15260 14805
+ 934 14813
+ 12673 15262
= 15263 14814
+ 51 15262
+ 12677 15265
= 15266 14818
imp 15264 15267
imp 4186 15268
+ 3979 14826
+ 12683 15270
= 15271 8
+ 51 15270
+ 12687 15273
= 15274 4201
imp 15272 15275
imp 4186 15276
all 15277
+ 3962 14840
+ 12694 15279
= 15280 8
+ 51 15279
+ 12698 15282
= 15283 348
imp 15281 15284
imp 4206 15285
all 15286
all 15287
spec 12716 15257 12717
spec 15288 1 15289
spec 15278 14805 15290
spec 15269 0 15291
mp 4186 15292 4241
+ 4734 14804
= 15294 14804
+ 4745 14813
= 15296 14813
+ 51 14813
+ 4748 15298
= 15299 14878
imp 15297 15300
imp 3991 15301
+ 4757 14826
= 15303 8
+ 51 14826
+ 4760 15305
= 15306 4036
imp 15304 15307
imp 3991 15308
all 15309
+ 4770 14840
= 15311 8
+ 51 14840
+ 4773 15313
= 15314 348
imp 15312 15315
imp 4041 15316
all 15317
all 15318
spec 12745 14804 12746
spec 15319 54 15320
spec 15310 14804 15321
spec 15302 8 15322
mp 3991 15323 4108
+ 4733 4420
= 15325 4420
+ 4744 4436
= 15327 4436
+ 4798 14923
= 15329 14923
imp 15328 15330
imp 4113 15331
+ 4756 4453
= 15333 8
+ 4806 14931
= 15335 4036
imp 15334 15336
imp 4113 15337
all 15338
+ 4769 13612
= 15340 8
+ 4815 14940
= 15342 348
imp 15341 15343
imp 4132 15344
all 15345
all 15346
spec 12466 4420 12467
spec 15347 54 15348
spec 15339 4420 15349
spec 15332 20 15350
mp 4113 15351 4181
+ 4840 4545
= 15353 4545
imp 13726 15354
imp 4186 15355
+ 4848 4554
= 15357 4201
imp 13732 15358
imp 4186 15359
all 15360
+ 4857 13740
= 15362 348
imp 13739 15363
imp 4206 15364
all 15365
all 15366
spec 12210 4419 12211
spec 15367 1 15368
spec 15361 4419 15369
spec 15356 125 15370
mp 4186 15371 4241
mp 13724 15372 13809
mp 15326 15352 15373
mp 15295 15324 15374
mp 15261 15293 15375
= 11611 15258
= 11565 0
= 11566 12758
imp 15378 15379
imp 12757 15380
= 11539 0
= 11540 11
imp 15382 15383
imp 612 15384
all 15385
spec 6470 11611 6471
spec 15386 12668 15387
spec 15381 15258 15388
mp 12755 15389 12796
+ 12669 13586
+ 5582 5144
= 15392 15257
+ 12674 13591
= 15394 15262
+ 12678 13595
= 15396 15265
imp 15395 15397
imp 4186 15398
+ 12684 13601
= 15400 8
+ 12688 13605
= 15402 4201
imp 15401 15403
imp 4186 15404
all 15405
+ 12695 13614
= 15407 8
+ 12699 13618
= 15409 348
imp 15408 15410
imp 4206 15411
all 15412
all 15413
+ 3980 12076
+ 15415 125
= 15416 8
+ 51 15415
+ 15418 4073
= 15419 348
imp 15417 15420
imp 4206 15421
all 15422
all 15423
all 15424
spec 4234 5582 4235
spec 15425 5144 15426
spec 15414 1 15427
spec 15406 15257 15428
spec 15399 0 15429
mp 4186 15430 4241
+ 5242 4421
= 15432 14804
+ 5252 4437
= 15434 14813
+ 5256 4441
= 15436 15298
imp 15435 15437
imp 4186 15438
+ 5263 4454
= 15440 8
+ 5267 4458
= 15442 4201
imp 15441 15443
imp 4186 15444
all 15445
+ 6264 13613
= 15447 8
+ 6359 13661
= 15449 348
imp 15448 15450
imp 4206 15451
all 15452
all 15453
+ 51 12076
+ 15455 4073
= 15456 348
imp 12121 15457
imp 4206 15458
all 15459
all 15460
all 15461
spec 4234 5242 4235
spec 15462 4421 15463
spec 15454 1 15464
spec 15446 14804 15465
spec 15439 8 15466
mp 4186 15467 4241
+ 5308 4500
= 15469 14923
imp 15328 15470
imp 3991 15471
+ 5317 4509
= 15473 4036
imp 15334 15474
imp 3991 15475
all 15476
+ 6296 13701
= 15478 348
imp 15341 15479
imp 4041 15480
all 15481
all 15482
spec 12171 4420 12172
spec 15483 54 15484
spec 15477 4420 15485
spec 15472 20 15486
mp 3991 15487 4108
mp 15326 15488 15373
mp 15433 15468 15489
mp 15393 15431 15490
= 125 12798
+ 12798 0
= 11565 15493
imp 4707 15494
imp 15492 15495
= 11539 11
imp 13822 15497
imp 3825 15498
all 15499
spec 8969 728 8970
spec 15500 12669 15501
spec 15496 13586 15502
mp 12754 15503 12839
mp 13814 15504 13976
subst 15378 15391 15258 15491 15505
mp 15377 15390 15506
subst 15082 15259 14806 15376 15507
mp 15078 15256 15508
subst 14799 14807 14522 15077 15509
mp 14776 14798 15510
+ 12348 13984
+ 12347 12347
= 15513 12347
+ 12353 12353
= 15515 12353
+ 12356 13990
= 15517 12356
imp 15516 15518
imp 3991 15519
+ 12362 12362
= 15521 8
+ 12365 14002
= 15523 4036
imp 15522 15524
imp 3991 15525
all 15526
+ 12372 12372
= 15528 8
+ 12375 14015
= 15530 348
imp 15529 15531
imp 4041 15532
all 15533
all 15534
spec 12394 12347 12395
spec 15535 54 15536
spec 15527 12347 15537
spec 15520 0 15538
mp 3991 15539 4108
+ 4734 4734
= 15541 4734
+ 4745 4745
= 15543 4745
+ 5646 5646
= 15545 5646
imp 15544 15546
imp 4186 15547
+ 4757 4757
= 15549 8
+ 5660 5660
= 15551 4201
imp 15550 15552
imp 4186 15553
all 15554
+ 4770 4770
= 15556 8
+ 12418 12418
= 15558 348
imp 15557 15559
imp 4206 15560
all 15561
all 15562
+ 12427 4073
= 15564 348
imp 12426 15565
imp 4206 15566
all 15567
all 15568
all 15569
spec 4234 4734 4235
spec 15570 4734 15571
spec 15563 1 15572
spec 15555 4734 15573
spec 15548 8 15574
mp 4186 15575 4241
+ 4798 4798
= 15577 4798
imp 12441 15578
imp 4186 15579
+ 4806 4806
= 15581 4201
imp 6389 15582
imp 4186 15583
all 15584
+ 4815 4815
= 15586 348
imp 12452 15587
imp 4206 15588
all 15589
all 15590
+ 12459 4073
= 15592 348
imp 12163 15593
imp 4206 15594
all 15595
all 15596
all 15597
spec 4234 4733 4235
spec 15598 4733 15599
spec 15591 1 15600
spec 15585 4733 15601
spec 15580 20 15602
mp 4186 15603 4241
mp 6376 15604 12557
mp 15542 15576 15605
mp 15514 15540 15606
= 5591 12566
imp 5888 15608
imp 12564 15609
spec 9490 12348 9491
spec 15610 13984 15611
mp 12562 15612 12666
= 1 12347
spec 6491 12347 6492
= 1 4734
spec 6496 4734 6497
= 1 4733
spec 6501 4733 6502
= 1 4732
spec 6506 4732 6507
= 1 4415
spec 6511 4415 6512
= 1 4414
spec 6516 4414 6517
= 1 5566
imp 5888 15626
spec 13155 1 13156
spec 15627 1 15628
mp 6514 15629 6520
mp 15624 15625 15630
mp 15622 15623 15631
mp 15620 15621 15632
mp 15618 15619 15633
mp 15616 15617 15634
mp 15614 15615 15635
mp 14244 15613 15636
subst 9449 15512 12348 15607 15637
mp 14775 15511 15638
subst 14508 14523 14276 14774 15639
mp 14507 14521 15640
subst 14272 14277 11686 14506 15641
spec 932 11614 1577
subst 14269 14270 11686 15642 15643
mp 14245 14268 15644
mp 14244 15645 15636
subst 11682 13985 11686 14243 15646
subst 11682 11686 11673 13983 15647
mp 11679 11680 15648
intro 15649
mp 11628 11677 15650
+ 11618 0
= 15652 11603
imp 15653 92
all 15654
imp 15655 92
+ 11636 0
= 15657 11631
imp 15658 92
all 15659
imp 15660 92
+ 11631 8
= 11642 15662
imp 15663 92
all 15664
imp 15665 92
imp 11593 15666
imp 15661 15667
+ 12016 0
= 15669 11656
imp 15670 92
all 15671
imp 15672 92
+ 12018 0
+ 11656 8
= 15674 15675
imp 15676 92
all 15677
imp 15678 92
imp 121 15679
imp 15673 15680
all 15681
+ 1079 1096
s 15683
+ 11602 15684
+ 15685 0
= 15686 125
imp 15687 92
all 15688
imp 15689 92
+ 15685 20
+ 15691 0
= 15692 148
imp 15693 92
all 15694
imp 15695 92
imp 121 15696
imp 15690 15697
all 15698
all 15699
spec 157 11672 1577
spec 15700 11613 15701
spec 15682 4387 15702
spec 15668 2 15703
+ 11617 0
= 15705 11602
imp 15706 92
all 15707
imp 15708 92
+ 11506 0
= 15710 11630
imp 15711 92
all 15712
imp 15713 92
+ 11635 0
= 15715 8
imp 15716 92
all 15717
imp 15718 92
+ 11630 8
= 15657 15720
imp 15721 92
all 15722
imp 15723 92
imp 15719 15724
imp 15714 15725
+ 11560 0
= 15727 11654
imp 15728 92
all 15729
imp 15730 92
+ 12336 0
+ 11654 8
= 15732 15733
imp 15734 92
all 15735
imp 15736 92
imp 121 15737
imp 15731 15738
all 15739
+ 11602 0
= 15741 125
imp 15742 92
all 15743
imp 15744 92
+ 11602 20
+ 15746 0
= 15747 148
imp 15748 92
all 15749
imp 15750 92
imp 121 15751
imp 15745 15752
all 15753
all 15754
spec 157 11499 1577
spec 15755 11560 15756
spec 15740 11671 15757
spec 15726 11612 15758
= 15710 8
imp 15760 92
all 15761
imp 15762 92
imp 12346 15763
spec 123 11499 1577
spec 15764 11560 15765
mp 11561 15766 1577
mp 15709 15759 15767
mp 11570 15768 1577
mp 15656 15704 15769
mp 11586 15770 1577
mp 11624 15651 15771
mp 11610 11615 15772
intro 15773
mp 11587 11601 15774
intro 15775
intro 15776
gen 15777
gen 15778
gen 15779
gen 15780
gen 15781
gen 15782
gen 15783
spec 11582 0 15784
spec 11581 125 15785
spec 11559 728 15786
spec 11538 8 15787
spec 11518 140 15788
spec 11497 436 15789
spec 11478 20 15790
mp 1411 15791 1577
mp 1420 15792 1577
intro 15793
intro 15794
gen 15795
gen 15796
gen 15797
gen 15798
gen 15799
gen 15800
gen 15801
mp 1435 11461 15802
intro 15803
mp 1438 2725 15804
intro 15805
intro 15806
spec 859 0 1577
* 140 54
= 1517 15809
imp 15810 92
all 15811
imp 15812 92
imp 650 92
= 140 1
imp 15815 92
= 3260 437
imp 15817 92
all 15818
imp 15819 92
imp 15820 432
imp 15816 15821
= 436 1
imp 15823 92
* 1083 0
= 15825 1958
imp 15826 92
all 15827
imp 15828 92
imp 15829 432
imp 15824 15830
all 15831
spec 718 125 1577
spec 15832 0 15833
spec 15822 54 15834
= 1 125
imp 5888 92
imp 267 15837
spec 202 1 1577
spec 15838 125 15839
mp 656 15840 1577
subst 6685 125 1 1577 6687
mp 15836 15841 15842
intro 15843
mp 15814 15835 15844
= 3260 8
imp 15846 92
all 15847
imp 15848 92
* 125 54
= 0 15809
spec 56 125 1577
refl 15850
law 15853
subst 15851 15850 125 15852 15854
= 1517 436
imp 15856 92
all 15857
imp 15858 92
= 1517 728
imp 15860 92
all 15861
imp 15862 92
mp 1480 1577 1577
intro 15864
intro 15865
mp 1482 1577 15866
intro 15867
dne 15868
mp 1477 1577 1577
intro 15870
intro 15871
mp 1479 15869 15872
intro 15873
dne 15874
spec 1476 319 15875
imp 432 15820
imp 432 15829
all 15878
spec 712 125 1577
spec 15879 0 15880
spec 15877 20 15881
mp 371 15882 1577
subst 15849 539 436 1577 15883
mp 15863 15876 15884
spec 15877 8 15881
mp 252 15886 1577
subst 15849 161 140 1577 15887
mp 15859 15885 15888
subst 15849 125 15850 15855 15889
mp 15813 15845 15890
mp 779 15808 15891
intro 15892
intro 15893
gen 15894
intro 15895
intro 15896
intro 15897
intro 15898
gen 15899
gen 15900
gen 15901
gen 15902
gen 15903
mp 1028 15807 15904
intro 15905
imp 806 1746
all 15907
imp 1011 768
imp 252 15909
all 15910
imp 1013 15911
spec 836 62 1577
spec 15912 539 15913
imp 371 1746
all 15915
= 62 1300
imp 15917 92
all 15918
imp 15919 92
imp 15920 769
all 15921
imp 771 15922
imp 1215 15923
all 15924
spec 1017 8 1577
spec 15925 0 15926
spec 1015 539 15927
imp 1220 800
all 15929
spec 1801 8 1802
spec 1811 8 1825
mp 916 15932 1577
mp 1213 15933 1577
mp 15930 15931 15934
mp 15916 15928 15935
imp 1220 769
all 15937
spec 1801 0 1802
spec 1811 0 1825
mp 1215 15940 1577
mp 829 15941 1577
mp 15938 15939 15942
mp 1748 15936 15943
mp 15908 15914 15944
intro 15945
intro 15946
intro 15947
intro 15948
gen 15949
gen 15950
gen 15951
gen 15952
mp 1231 15906 15953
intro 15954
spec 1212 0 1577
imp 1011 371
imp 371 1011
imp 15958 92
imp 15957 15959
imp 252 1143
all 15961
imp 252 1135
all 15963
imp 1220 375
imp 375 1220
imp 15966 92
imp 15965 15967
imp 15968 92
imp 15964 15969
imp 252 1457
all 15971
= 62 1083
imp 15973 92
all 15974
imp 15975 92
imp 15976 252
imp 252 15976
imp 15978 92
imp 15977 15979
imp 15980 92
imp 15972 15981
all 15982
spec 826 125 1577
spec 15983 20 15984
spec 15970 0 15985
imp 371 1143
all 15987
imp 829 771
imp 881 15989
spec 832 8 1792
spec 15990 125 15991
mp 252 15992 1577
imp 1809 15964
spec 836 125 1577
spec 15994 8 15995
mp 916 15996 1577
mp 15988 15993 15997
mp 15962 15986 15998
mp 15957 1577 1577
intro 16000
intro 16001
mp 15960 15999 16002
intro 16003
dne 16004
mp 1011 16005 1577
mp 371 15956 16006
mp 252 16007 1577
intro 16008
intro 16009
gen 16010
intro 16011
intro 16012
gen 16013
gen 16014
gen 16015
mp 1018 15955 16016
intro 16017
spec 1465 0 1577
* 1138 125
= 62 16020
imp 16021 92
all 16022
imp 16023 92
imp 16024 1142
imp 1142 16024
imp 16026 92
imp 16025 16027
* 1460 140
= 62 16029
imp 16030 92
all 16031
imp 16032 92
imp 16033 1464
imp 1464 16033
imp 16035 92
imp 16034 16036
imp 16037 92
imp 15962 16038
* 1130 20
= 62 16040
imp 16041 92
all 16042
imp 16043 92
imp 16044 1134
imp 1134 16044
imp 16046 92
imp 16045 16047
imp 16048 92
imp 802 16049
all 16050
spec 814 1097 1577
spec 16051 20 16052
spec 16039 0 16053
imp 371 816
all 16055
spec 15990 20 15991
mp 252 16057 1577
imp 1215 15962
spec 836 20 1577
spec 16059 8 16060
imp 1471 1215
imp 1834 16062
imp 1299 16063
imp 1850 16064
= 437 1060
imp 1304 771
imp 16066 16067
imp 1295 16068
imp 1904 16069
all 16070
= 319 1079
imp 16072 92
all 16073
imp 16074 92
imp 1239 375
imp 1246 16076
all 16077
imp 16078 92
imp 16075 16079
imp 16080 92
imp 16081 92
imp 1999 16082
imp 16083 92
= 72 1079
= 73 1060
imp 16086 771
imp 16085 16087
imp 318 16088
imp 16084 16089
all 16090
all 16091
imp 1235 733
all 16093
imp 16094 92
imp 727 16095
imp 16096 92
imp 16097 92
imp 1995 16098
imp 16099 92
imp 2009 1020
imp 318 16101
imp 16100 16102
all 16103
all 16104
all 16105
spec 1027 436 1577
spec 16106 140 16107
spec 16092 125 16108
spec 16071 20 16109
spec 16065 8 16110
mp 1483 16111 1577
mp 656 16112 1577
mp 1484 16113 1577
mp 1485 16114 1577
mp 1213 16061 16115
mp 16056 16058 16116
mp 818 16054 16117
mp 16025 1577 1577
intro 16119
intro 16120
mp 16028 16118 16121
intro 16122
dne 16123
* 1452 125
= 62 16125
imp 16126 92
all 16127
imp 16128 92
imp 1489 16033
imp 16129 16130
imp 1869 16131
imp 1081 16132
imp 1120 16133
imp 1871 16134
+ 1976 1875
+ 16136 1079
+ 1919 1879
+ 16138 1096
= 16137 16139
* 1854 20
= 62 16141
imp 16142 92
all 16143
imp 16144 92
* 1130 436
= 62 16146
imp 16147 92
all 16148
imp 16149 92
imp 1142 16150
imp 16145 16151
imp 16140 16152
imp 1440 16153
imp 1439 16154
imp 1873 16155
all 16156
+ 2028 1861
+ 16158 1096
+ 1976 1865
+ 16160 1118
= 16159 16161
* 1884 20
= 62 16163
imp 16164 92
all 16165
imp 16166 92
imp 1464 16129
imp 16167 16168
imp 16162 16169
imp 1120 16170
imp 1871 16171
imp 1917 16172
all 16173
all 16174
* 1129 125
= 16176 1
* 1451 20
+ 2079 16178
+ 16179 125
+ 16158 1129
= 16180 16181
* 1926 20
= 62 16183
imp 16184 92
all 16185
imp 16186 92
+ 1128 140
= 62 16188
imp 16189 92
all 16190
imp 16191 92
* 1854 125
= 62 16193
imp 16194 92
all 16195
imp 16196 92
imp 16192 16197
imp 16187 16198
imp 16182 16199
imp 16177 16200
imp 1873 16201
imp 1974 16202
all 16203
all 16204
all 16205
* 1853 20
+ 2115 16207
+ 16208 125
+ 16179 140
= 16209 16210
* 1982 20
= 62 16212
imp 16213 92
all 16214
imp 16215 92
* 1884 125
= 62 16217
imp 16218 92
all 16219
imp 16220 92
imp 1059 16221
imp 16216 16222
imp 16211 16223
imp 1049 16224
imp 1917 16225
imp 2026 16226
all 16227
all 16228
all 16229
all 16230
* 1883 436
= 16232 1
* 1883 20
+ 2155 16234
+ 16235 125
+ 2115 1087
+ 16237 140
= 16236 16238
* 2034 20
= 62 16240
imp 16241 92
all 16242
imp 16243 92
+ 1925 728
* 16245 125
= 62 16246
imp 16247 92
all 16248
imp 16249 92
imp 1059 16250
imp 16244 16251
imp 16239 16252
imp 1049 16253
imp 16233 16254
imp 2077 16255
all 16256
all 16257
all 16258
all 16259
all 16260
+ 2187 1083
+ 16262 125
+ 2155 1087
+ 16264 140
= 16263 16265
* 2085 20
= 62 16267
imp 16268 92
all 16269
imp 16270 92
imp 16271 1174
imp 16266 16272
imp 1049 16273
imp 1048 16274
imp 2111 16275
all 16276
all 16277
all 16278
all 16279
all 16280
all 16281
* 2084 1060
= 16283 1
* 2084 8
+ 16285 1083
+ 16286 125
= 16287 1089
+ 2120 1079
* 16289 20
= 62 16290
imp 16291 92
all 16292
imp 16293 92
imp 16294 1174
imp 16288 16295
imp 1049 16296
imp 1048 16297
imp 16284 16298
all 16299
all 16300
all 16301
all 16302
all 16303
all 16304
all 16305
spec 1187 1129 1577
spec 16306 1118 16307
spec 16282 1096 16308
spec 16261 1079 16309
spec 16231 1060 16310
spec 16206 728 16311
spec 16175 20 16312
spec 16157 8 16313
spec 16135 0 16314
mp 1439 16315 1577
mp 1440 16316 1577
mp 1441 16317 1577
mp 1450 16318 1577
* 1460 8
= 2679 0
* 8 1118
* 8 1129
+ 16322 16323
= 0 16040
= 16040 0
+ 1118 1129
* 16327 8
+ 1129 1128
* 16329 20
= 16330 0
+ 1446 1442
+ 1865 1861
= 16333 0
+ 16322 1442
* 20 1129
+ 16336 1861
+ 16336 0
= 16337 16338
* 0 1128
= 1878 16340
spec 69 1129 1577
spec 16341 8 16342
refl 16335
law 16344
subst 16339 1442 16323 16343 16345
+ 0 1861
= 16333 16347
* 1129 0
* 0 1129
= 16349 16350
spec 69 1118 1577
spec 16351 8 16352
refl 16332
law 16354
subst 16348 1446 16322 16353 16355
subst 16334 16335 16324 16346 16356
* 16329 0
+ 16349 1878
= 16358 16359
+ 1128 8
* 16361 0
+ 1878 62
= 16362 16363
all 16364
spec 83 1118 1577
spec 16365 1129 16366
spec 16360 8 16367
subst 16331 16332 16324 16357 16368
= 16040 3177
+ 1128 0
+ 0 1128
= 16371 16372
spec 18 1129 1577
spec 16373 1118 16374
refl 16320
law 16376
subst 16370 1460 16327 16375 16377
subst 16326 16328 16324 16369 16378
subst 16325 16320 16324 16379 16377
* 8 16327
+ 1129 0
* 20 16382
+ 16336 73
= 16383 16384
* 125 11
+ 161 319
= 16386 16387
all 16388
spec 77 8 1577
spec 16389 1118 16390
spec 16385 1129 16391
= 2679 73
refl 2674
law 16394
subst 16393 1460 16327 16375 16395
subst 16321 16381 16324 16392 16396
subst 16321 16324 16320 16380 16397
= 73 161
imp 16399 92
all 16400
imp 16401 92
imp 881 16402
spec 797 8 1693
spec 16403 1460 16404
mp 252 16405 1577
subst 432 2674 16320 16398 16406
mp 16044 16319 16407
mp 1150 16408 1577
mp 16024 16124 16409
mp 1142 16019 16410
= 0 159
refl 161
law 16413
subst 16412 161 898 1636 16414
spec 16403 125 16404
mp 252 16416 1577
subst 432 898 161 16415 16417
subst 432 161 140 1577 16418
mp 510 16411 16419
intro 16420
intro 16421
gen 16422
intro 16423
intro 16424
intro 16425
intro 16426
intro 16427
intro 16428
intro 16429
intro 16430
intro 16431
intro 16432
gen 16433
gen 16434
gen 16435
gen 16436
gen 16437
gen 16438
gen 16439
gen 16440
gen 16441
gen 16442
gen 16443
mp 1211 16018 16444
intro 16445
+ 1083 1087
* 941 20
+ 1814 3429
= 16449 0
+ 742 3241
= 0 1091
= 1091 0
* 11562 20
* 11629 125
= 16455 0
+ 1087 1083
+ 3429 1814
= 16458 0
+ 742 1083
+ 3422 1814
+ 3422 0
= 16461 16462
* 0 1060
= 1936 16464
spec 69 728 1577
spec 16465 20 16466
refl 16460
law 16468
subst 16463 1083 3241 16467 16469
+ 0 1814
= 16458 16471
refl 16457
law 16473
subst 16472 1087 742 3432 16474
subst 16459 16460 16451 16470 16475
* 11629 0
+ 945 1936
= 16477 16478
+ 1060 8
* 16480 0
+ 1936 62
= 16481 16482
all 16483
spec 83 436 1577
spec 16484 728 16485
spec 16479 20 16486
subst 16456 16457 16451 16476 16487
= 1091 1615
+ 0 1060
= 3859 16490
spec 18 728 1577
spec 16491 436 16492
refl 16448
law 16494
subst 16489 941 11562 16493 16495
subst 16453 16454 16451 16488 16496
subst 16452 16448 16451 16497 16495
+ 3241 742
* 125 1060
+ 16500 0
+ 0 16500
= 16501 16502
spec 18 3241 1577
spec 16503 742 16504
+ 3241 1087
+ 16500 3429
= 16507 16501
refl 16506
law 16509
subst 16508 1087 742 3432 16510
+ 0 3429
= 16449 16512
refl 16447
law 16514
subst 16513 1083 3241 16467 16515
subst 16450 16506 16499 16511 16516
subst 16450 16499 16451 16505 16517
subst 16450 16451 16448 16498 16518
+ 1443 1447
= 62 16520
imp 16521 92
all 16522
imp 16523 92
+ 1083 1082
+ 16525 125
+ 1087 1086
+ 16527 140
= 16526 16528
* 1082 1086
= 16530 1
* 1083 1087
= 16532 1
* 1814 3429
= 16534 1
* 1443 1447
= 16536 1
= 1216 1
+ 1814 1443
+ 16539 140
+ 3429 1447
+ 16541 436
= 16540 16542
+ 1862 1866
= 62 16544
imp 16545 92
all 16546
imp 16547 92
= 62 941
imp 16549 92
all 16550
imp 16551 92
* 1060 140
+ 2756 16553
= 62 16554
imp 16555 92
all 16556
imp 16557 92
imp 16552 16558
imp 16548 16559
imp 16543 16560
imp 16538 16561
imp 16537 16562
imp 16535 16563
* 2756 16553
= 16565 1
* 1862 1866
= 16567 1
= 1958 1
+ 2756 1862
+ 16570 8
+ 16553 1866
+ 16572 728
= 16571 16573
+ 1875 1879
= 62 16575
imp 16576 92
all 16577
imp 16578 92
= 62 13417
imp 16580 92
all 16581
imp 16582 92
* 1096 436
* 1079 436
+ 16584 16585
= 62 16586
imp 16587 92
all 16588
imp 16589 92
imp 16583 16590
imp 16579 16591
imp 16574 16592
imp 16569 16593
imp 16568 16594
imp 16566 16595
all 16596
* 16584 16585
= 16598 1
* 1875 1879
= 16600 1
+ 16584 1875
+ 16602 8
+ 16585 1879
+ 16604 20
= 16603 16605
* 1128 436
* 1129 436
+ 16607 16608
= 62 16609
imp 16610 92
all 16611
imp 16612 92
* 1118 728
* 1096 728
+ 16614 16615
= 62 16616
imp 16617 92
all 16618
imp 16619 92
imp 1038 16620
imp 16613 16621
imp 16606 16622
imp 1034 16623
imp 16601 16624
imp 16599 16625
all 16626
all 16627
* 16614 16615
= 16629 1
* 16607 125
= 16631 1
+ 16614 16607
+ 16633 8
+ 16615 125
+ 16635 20
= 16634 16636
* 1451 728
+ 16638 140
= 62 16639
imp 16640 92
all 16641
imp 16642 92
* 1129 1060
* 1118 1060
+ 16644 16645
= 62 16646
imp 16647 92
all 16648
imp 16649 92
imp 1038 16650
imp 16643 16651
imp 16637 16652
imp 1034 16653
imp 16632 16654
imp 16630 16655
all 16656
all 16657
all 16658
* 16644 16645
= 16660 1
+ 16644 140
+ 16662 8
+ 16645 125
+ 16664 20
= 16663 16665
* 1128 1079
* 1129 1079
+ 16667 16668
= 62 16669
imp 16670 92
all 16671
imp 16672 92
imp 1038 16673
imp 1059 16674
imp 16666 16675
imp 1034 16676
imp 1049 16677
imp 16661 16678
all 16679
all 16680
all 16681
all 16682
* 16667 436
= 16684 1
+ 16667 140
+ 16686 8
= 16687 1053
* 1451 1096
+ 16689 728
= 62 16690
imp 16691 92
all 16692
imp 16693 92
imp 1038 16694
imp 1059 16695
imp 16688 16696
imp 1034 16697
imp 1049 16698
imp 16685 16699
all 16700
all 16701
all 16702
all 16703
all 16704
spec 1077 1083 1577
spec 16705 1087 16706
spec 16683 1082 16707
spec 16659 1086 16708
spec 16628 140 16709
spec 16597 125 16710
spec 16564 0 16711
= 16534 0
* 20 20
* 1047 16714
* 125 125
* 1324 16716
= 16717 0
* 1 16714
spec 52 16714 1577
* 0 16716
= 16717 16721
refl 16715
law 16723
subst 16722 1047 1 1577 16724
subst 16718 16719 1 16720 16725
* 20 3163
* 20 16727
= 0 16717
* 3163 16714
* 728 1060
* 16731 16716
= 16732 0
* 20 3241
* 436 16734
* 125 16500
* 728 16736
= 16737 0
* 20 3247
* 728 16500
* 125 16740
= 16741 319
= 16740 0
* 742 728
spec 3425 728 3426
* 3429 1060
= 16746 16464
refl 3254
law 16748
subst 16747 1087 742 3432 16749
= 0 16746
spec 3439 728 3440
subst 16751 3254 3247 16752 16749
subst 16743 3254 16744 16750 16753
subst 16743 16744 16727 16745 16754
refl 16739
law 16756
subst 16742 3247 16727 16755 16757
* 742 3241
spec 3425 3241 3426
* 1087 3241
* 3429 16500
* 0 16500
= 16762 16763
refl 16761
law 16765
subst 16764 1087 742 3432 16766
= 0 16762
spec 3439 3241 3440
subst 16768 16761 16735 16769 16766
subst 16738 16761 16759 16767 16770
subst 16738 16759 16739 16760 16771
subst 16738 16739 16728 16758 16772
* 728 16714
* 436 16774
* 1060 16716
* 728 16776
= 16777 945
= 16776 0
* 20 1083
* 125 1814
= 16781 319
refl 16780
law 16783
subst 16782 1083 3241 16467 16784
* 3241 20
* 16500 0
* 125 1936
= 16787 16788
spec 1627 728 1628
spec 16789 20 16790
* 1083 20
* 1814 125
= 16793 1615
refl 16792
law 16795
subst 16794 1083 3241 16467 16796
= 0 16793
* 1814 0
* 1060 319
= 16799 16800
* 1082 0
* 1079 62
= 16802 16803
all 16804
spec 89 728 1577
spec 16805 20 16806
spec 16801 20 16807
subst 16798 16792 16774 16808 16796
subst 16779 16792 16786 16797 16809
subst 16779 16786 16780 16791 16810
subst 16779 16780 16734 16785 16811
refl 16775
law 16813
subst 16778 16774 16734 16812 16814
* 16731 0
* 728 1936
= 16816 16817
spec 3315 728 3316
spec 16818 16714 16819
subst 16733 16775 16735 16815 16820
subst 16733 16735 16728 16773 16821
spec 16465 436 16466
subst 16722 1047 3163 16823 16724
subst 16718 16730 16728 16822 16824
subst 16729 16715 16728 16825 16724
* 3241 742
* 16500 3422
= 16828 0
* 728 742
* 20 16830
* 1060 3422
* 125 16832
= 16833 319
= 16832 0
* 125 1324
= 16836 319
refl 3608
law 16838
subst 16837 1047 3163 16823 16839
* 3241 436
spec 16789 436 16790
* 1083 436
* 1814 728
= 16844 2821
refl 16843
law 16846
subst 16845 1083 3241 16467 16847
= 0 16844
spec 16801 436 16807
subst 16849 16843 16830 16850 16847
subst 16835 16843 16841 16848 16851
subst 16835 16841 3608 16842 16852
subst 16835 3608 16727 16840 16853
refl 16831
law 16855
subst 16834 16830 16727 16854 16856
spec 16789 742 16790
subst 16829 16831 16728 16857 16858
* 3241 1087
* 16500 3429
= 16861 16787
refl 16860
law 16863
subst 16862 1087 742 3432 16864
* 0 3429
= 16534 16866
refl 16532
law 16868
subst 16867 1083 3241 16467 16869
subst 16713 16860 16827 16865 16870
subst 16713 16827 16728 16859 16871
subst 16713 16728 16715 16826 16872
subst 16713 16715 1 16726 16873
mp 16533 16712 16874
= 16536 0
* 8 8
* 1080 16877
* 1319 16714
= 16879 0
* 1 16877
spec 52 16877 1577
* 0 16714
= 16879 16883
refl 16878
law 16885
subst 16884 1080 1 1577 16886
subst 16880 16881 1 16882 16887
* 1060 1079
* 8 16889
* 8 16890
= 0 16879
* 16889 16877
* 1079 1096
* 16894 16714
= 16895 0
* 8 1079
* 8 16897
* 1060 16898
* 20 1096
* 20 16900
* 1079 16901
= 16902 0
* 1060 16897
* 8 16904
* 1079 16900
* 20 16906
= 16907 73
= 16906 0
* 8 1060
* 16910 1079
* 20 1079
* 16912 0
* 20 2953
= 16913 16914
spec 1607 1060 1608
spec 16915 1079 16916
* 1086 1079
* 1447 1096
* 0 1096
= 16919 16920
* 0 1079
= 2953 16922
spec 69 1060 1577
spec 16923 8 16924
refl 16918
law 16926
subst 16921 1086 16910 16925 16927
= 0 16919
* 1447 0
* 1079 73
= 16930 16931
* 1096 8
* 16933 0
* 1096 62
= 16934 16935
all 16936
spec 89 1060 1577
spec 16937 8 16938
spec 16932 1079 16939
subst 16929 16918 16904 16940 16927
subst 16909 16918 16911 16928 16941
subst 16909 16911 16890 16917 16942
refl 16905
law 16944
subst 16908 16904 16890 16943 16945
* 16910 16897
spec 16915 16897 16916
* 1086 16897
* 1447 16900
* 0 16900
= 16950 16951
refl 16949
law 16953
subst 16952 1086 16910 16925 16954
= 0 16950
spec 16932 16897 16939
subst 16956 16949 16899 16957 16954
subst 16903 16949 16947 16955 16958
subst 16903 16947 16905 16948 16959
subst 16903 16905 16891 16946 16960
* 1079 16877
* 1060 16962
* 1096 16714
* 1079 16964
= 16965 2953
= 16964 0
* 8 1082
* 20 1443
= 16969 73
= 1124 16920
spec 69 1079 1577
spec 16971 8 16972
refl 16968
law 16974
subst 16970 1082 16897 16973 16975
* 16897 8
* 16900 0
* 20 1124
= 16978 16979
spec 1607 1079 1608
spec 16980 8 16981
* 1082 8
* 1443 20
= 16984 3177
refl 16983
law 16986
subst 16985 1082 16897 16973 16987
= 0 16984
* 1443 0
* 1096 73
= 16990 16991
* 1446 0
* 1118 62
= 16993 16994
all 16995
spec 89 1079 1577
spec 16996 8 16997
spec 16992 8 16998
subst 16989 16983 16962 16999 16987
subst 16967 16983 16977 16988 17000
subst 16967 16977 16968 16982 17001
subst 16967 16968 16898 16976 17002
refl 16963
law 17004
subst 16966 16962 16898 17003 17005
* 16894 0
* 1079 1124
= 17007 17008
spec 16937 1079 16938
spec 17009 16877 17010
subst 16896 16963 16899 17006 17011
subst 16896 16899 16891 16961 17012
spec 16971 1060 16972
subst 16884 1080 16889 17014 16886
subst 16880 16893 16891 17013 17015
subst 16892 16878 16891 17016 16886
* 16897 16910
* 16900 16912
= 17019 0
* 1079 16910
* 8 17021
* 1096 16912
* 20 17023
= 17024 73
= 17023 0
* 8 1080
* 20 1319
= 17028 73
refl 17027
law 17030
subst 17029 1080 16889 17014 17031
* 16897 1060
spec 16980 1060 16981
* 1082 1060
* 1443 1079
= 17036 16922
refl 17035
law 17038
subst 17037 1082 16897 16973 17039
= 0 17036
spec 16992 1060 16998
subst 17041 17035 17021 17042 17039
subst 17026 17035 17033 17040 17043
subst 17026 17033 17027 17034 17044
subst 17026 17027 16890 17032 17045
refl 17022
law 17047
subst 17025 17021 16890 17046 17048
spec 16980 16910 16981
subst 17020 17022 16891 17049 17050
* 16897 1086
* 16900 1447
= 17053 16978
refl 17052
law 17055
subst 17054 1086 16910 16925 17056
* 0 1447
= 16536 17058
refl 16530
law 17060
subst 17059 1082 16897 16973 17061
subst 16876 17052 17018 17057 17062
subst 16876 17018 16891 17051 17063
subst 16876 16891 16878 17017 17064
subst 16876 16878 1 16888 17065
mp 16531 16875 17066
mp 1049 17067 1577
= 16540 0
+ 1443 1814
+ 17070 140
= 17071 0
+ 1447 3429
+ 17073 436
= 17074 0
+ 742 140
+ 16910 17076
= 0 16542
= 16542 0
+ 16910 742
+ 17080 140
+ 16912 3422
+ 17082 0
+ 16912 16462
= 17083 17084
* 125 1096
+ 17086 8
+ 17087 0
+ 17086 11
= 17088 17089
all 17090
spec 26 16910 1577
spec 17091 742 17092
spec 17085 140 17093
+ 0 436
= 16542 17095
= 16541 0
+ 742 16910
+ 0 3422
= 16462 17099
spec 18 742 1577
spec 17100 16910 17101
+ 742 1086
+ 3422 1447
= 17104 16462
refl 17103
law 17106
subst 17105 1086 16910 16925 17107
+ 0 1447
= 16541 17109
refl 16527
law 17111
subst 17110 1087 742 3432 17112
subst 17097 17103 17098 17108 17113
subst 17097 17098 17080 17102 17114
refl 16528
law 17116
subst 17096 16527 17080 17115 17117
subst 17079 17081 17077 17094 17118
subst 17078 16528 17077 17119 17117
= 17074 17095
= 17073 0
+ 16910 1087
+ 16912 3429
+ 16912 0
= 17124 17125
refl 17123
law 17127
subst 17126 1087 742 3432 17128
= 17073 16512
refl 1088
law 17131
subst 17130 1086 16910 16925 17132
subst 17122 17123 17080 17129 17133
refl 1089
law 17135
subst 17121 1088 17080 17134 17136
subst 17075 17081 17077 17094 17137
subst 17075 17077 16528 17120 17138
subst 17072 1089 16528 17139 1577
+ 3241 125
+ 16897 17141
= 0 17071
+ 16897 3241
+ 17144 125
+ 16900 16500
+ 17146 0
+ 16900 16501
= 17147 17148
* 125 1118
+ 17150 8
+ 17151 0
+ 17150 11
= 17152 17153
all 17154
spec 26 16897 1577
spec 17155 3241 17156
spec 17149 125 17157
+ 0 140
= 17071 17159
= 17070 0
+ 16897 1083
+ 16900 1814
+ 16900 0
= 17163 17164
refl 17162
law 17166
subst 17165 1083 3241 16467 17167
= 17070 16471
refl 1084
law 17170
subst 17169 1082 16897 16973 17171
subst 17161 17162 17144 17168 17172
refl 1085
law 17174
subst 17160 1084 17144 17173 17175
subst 17072 17145 17142 17158 17176
subst 17143 1085 17142 17177 17175
= 16540 17159
= 16539 0
+ 3241 16897
spec 16503 16897 16504
+ 3241 1082
+ 16500 1443
= 17184 16501
refl 17183
law 17186
subst 17185 1082 16897 16973 17187
+ 0 1443
= 16539 17189
refl 16525
law 17191
subst 17190 1083 3241 16467 17192
subst 17180 17183 17181 17188 17193
subst 17180 17181 17144 17182 17194
refl 16526
law 17196
subst 17179 16525 17144 17195 17197
subst 17069 17145 17142 17158 17198
subst 17069 17142 1085 17178 17199
subst 17069 1085 16528 17140 17200
mp 16529 17068 17201
* 1146 8
+ 1082 1086
= 1098 0
+ 16910 16897
= 0 16520
= 16520 0
+ 16897 16910
+ 0 16900
= 17164 17210
spec 18 16897 1577
spec 17211 16910 17212
+ 16897 1086
+ 16900 1447
= 17215 17164
refl 17214
law 17217
subst 17216 1086 16910 16925 17218
= 16520 17109
refl 17204
law 17221
subst 17220 1082 16897 16973 17222
subst 17208 17214 17209 17219 17223
subst 17208 17209 17206 17213 17224
subst 17207 17204 17206 17225 17222
* 11653 8
* 15683 20
= 17228 0
+ 1086 1082
+ 1447 1443
= 17231 0
+ 16910 1082
+ 16912 1443
= 17234 17125
refl 17233
law 17236
subst 17235 1082 16897 16973 17237
= 17231 17189
refl 17230
law 17240
subst 17239 1086 16910 16925 17241
subst 17232 17233 17206 17238 17242
* 15683 0
+ 2953 1124
= 17244 17245
+ 1096 8
* 17247 0
+ 1124 62
= 17248 17249
all 17250
spec 83 1060 1577
spec 17251 1079 17252
spec 17246 8 17253
subst 17229 17230 17206 17243 17254
= 1098 3177
+ 1096 0
+ 0 1096
= 17257 17258
spec 18 1079 1577
spec 17259 1060 17260
refl 17203
law 17262
subst 17256 1146 11653 17261 17263
subst 17205 17227 17206 17255 17264
subst 17205 17206 17204 17226 17265
subst 432 17203 17204 17266 1577
mp 16524 17202 17267
mp 1059 17268 1577
subst 432 16447 16448 16519 17269
intro 17270
intro 17271
intro 17272
intro 17273
intro 17274
intro 17275
gen 17276
gen 17277
gen 17278
gen 17279
gen 17280
gen 17281
gen 17282
gen 17283
gen 17284
mp 1188 16446 17285
intro 17286
spec 1458 0 1577
imp 16129 1456
imp 1456 16129
imp 17290 92
imp 17289 17291
imp 17292 92
imp 818 17293
imp 16145 1858
imp 1858 16145
imp 17296 92
imp 17295 17297
imp 17298 92
imp 802 17299
all 17300
spec 814 1460 1577
spec 17301 8 17302
spec 17294 0 17303
imp 1215 771
imp 877 17305
spec 832 20 1792
spec 17306 8 17307
mp 371 17308 1577
mp 1213 17309 16115
mp 802 17304 17310
mp 16045 1577 1577
intro 17312
intro 17313
mp 16048 17311 17314
intro 17315
dne 17316
imp 1489 16129
imp 16033 17318
imp 1869 17319
imp 1081 17320
imp 1120 17321
imp 1871 17322
imp 1142 16145
imp 16150 17324
imp 16140 17325
imp 1440 17326
imp 1439 17327
imp 1873 17328
all 17329
imp 1464 16167
imp 16129 17331
imp 16162 17332
imp 1120 17333
imp 1871 17334
imp 1917 17335
all 17336
all 17337
imp 16192 16187
imp 16197 17339
imp 16182 17340
imp 16177 17341
imp 1873 17342
imp 1974 17343
all 17344
all 17345
all 17346
imp 1059 16216
imp 16221 17348
imp 16211 17349
imp 1049 17350
imp 1917 17351
imp 2026 17352
all 17353
all 17354
all 17355
all 17356
imp 1059 16244
imp 16250 17358
imp 16239 17359
imp 1049 17360
imp 16233 17361
imp 2077 17362
all 17363
all 17364
all 17365
all 17366
all 17367
imp 1059 16271
imp 1095 17369
imp 16266 17370
imp 1049 17371
imp 1048 17372
imp 2111 17373
all 17374
all 17375
all 17376
all 17377
all 17378
all 17379
imp 1059 16294
imp 1095 17381
imp 16288 17382
imp 1049 17383
imp 1048 17384
imp 16284 17385
all 17386
all 17387
all 17388
all 17389
all 17390
all 17391
all 17392
spec 1116 1129 1577
spec 17393 1118 17394
spec 17380 1096 17395
spec 17368 1079 17396
spec 17357 1060 17397
spec 17347 728 17398
spec 17338 20 17399
spec 17330 8 17400
spec 17323 0 17401
mp 1439 17402 1577
mp 1440 17403 1577
mp 1441 17404 1577
mp 1450 17405 1577
* 20 1097
* 125 1138
= 17408 0
+ 16912 16900
= 0 16020
= 16020 0
+ 1096 1118
* 17413 125
= 17414 0
+ 1866 1862
= 17416 0
+ 17086 1862
+ 17086 0
= 17418 17419
* 0 1118
= 1121 17421
spec 69 1096 1577
spec 17422 20 17423
refl 17234
law 17425
subst 17420 1443 16900 17424 17426
+ 0 1862
= 17416 17428
spec 16971 20 16972
refl 17231
law 17431
subst 17429 1447 16912 17430 17432
subst 17417 17234 17410 17427 17433
* 17413 0
+ 1124 1121
= 17435 17436
+ 1118 8
* 17438 0
+ 1121 62
= 17439 17440
all 17441
spec 83 1079 1577
spec 17442 1096 17443
spec 17437 20 17444
subst 17415 17231 17410 17434 17445
= 16020 1615
+ 1118 0
+ 0 1118
= 17448 17449
spec 18 1096 1577
spec 17450 1079 17451
refl 1098
law 17453
subst 17447 1097 15683 17452 17454
subst 17412 17228 17410 17446 17455
subst 17411 1098 17410 17456 17454
* 20 15683
* 125 17257
+ 17086 319
= 17459 17460
* 140 11
+ 470 472
= 17462 17463
all 17464
spec 77 20 1577
spec 17465 1079 17466
spec 17461 1096 17467
= 17408 319
refl 17407
law 17470
subst 17469 1097 15683 17452 17471
subst 17409 17458 17410 17468 17472
subst 17409 17410 1098 17457 17473
= 73 470
imp 17475 92
all 17476
imp 17477 92
imp 877 17478
spec 797 20 1693
spec 17479 1097 17480
mp 371 17481 1577
subst 432 17407 1098 17474 17482
mp 16024 17406 17483
mp 1150 17484 1577
mp 16044 17317 17485
mp 1134 17288 17486
= 0 597
refl 539
law 17489
subst 17488 539 752 1646 17490
spec 17479 125 17480
mp 371 17492 1577
subst 432 752 539 17491 17493
subst 432 539 436 1577 17494
mp 732 17487 17495
intro 17496
intro 17497
gen 17498
intro 17499
intro 17500
intro 17501
intro 17502
intro 17503
intro 17504
intro 17505
intro 17506
intro 17507
intro 17508
gen 17509
gen 17510
gen 17511
gen 17512
gen 17513
gen 17514
gen 17515
gen 17516
gen 17517
gen 17518
gen 17519
mp 1173 17287 17520
intro 17521
= 0 1098
subst 17523 17203 17206 17265 17263
subst 17208 17206 17203 17524 17225
= 62 16449
imp 17526 92
all 17527
imp 17528 92
= 17071 17074
imp 16552 16548
imp 16558 17531
imp 17530 17532
imp 16538 17533
imp 16535 17534
imp 16537 17535
+ 1862 2756
+ 17537 8
+ 1866 16553
+ 17539 728
= 17538 17540
imp 16583 16579
imp 16590 17542
imp 17541 17543
imp 16569 17544
imp 16566 17545
imp 16568 17546
all 17547
+ 1875 16584
+ 17549 8
+ 1879 16585
+ 17551 20
= 17550 17552
imp 1038 16613
imp 16620 17554
imp 17553 17555
imp 1034 17556
imp 16599 17557
imp 16601 17558
all 17559
all 17560
* 16607 16608
= 17562 1
* 16614 125
= 17564 1
+ 16607 16614
+ 17566 8
+ 16608 125
+ 17568 20
= 17567 17569
= 62 16662
imp 17571 92
all 17572
imp 17573 92
* 1128 728
+ 16638 17575
= 62 17576
imp 17577 92
all 17578
imp 17579 92
imp 1038 17580
imp 17574 17581
imp 17570 17582
imp 1034 17583
imp 17565 17584
imp 17563 17585
all 17586
all 17587
all 17588
* 16638 17575
= 17590 1
+ 16639 8
+ 17575 125
+ 17593 20
= 17592 17594
* 1853 1060
* 1451 1060
+ 17596 17597
= 62 17598
imp 17599 92
all 17600
imp 17601 92
imp 1038 17602
imp 1059 17603
imp 17595 17604
imp 1034 17605
imp 1049 17606
imp 17591 17607
all 17608
all 17609
all 17610
all 17611
* 17596 436
= 17613 1
+ 17596 140
+ 17615 8
= 17616 1053
* 1883 1079
+ 17618 728
= 62 17619
imp 17620 92
all 17621
imp 17622 92
imp 1038 17623
imp 1059 17624
imp 17617 17625
imp 1034 17626
imp 1049 17627
imp 17614 17628
all 17629
all 17630
all 17631
all 17632
all 17633
spec 1077 1082 1577
spec 17634 1086 17635
spec 17612 1083 17636
spec 17589 1087 17637
spec 17561 140 17638
spec 17548 125 17639
spec 17536 0 17640
mp 16531 17641 17066
mp 16533 17642 16874
mp 1049 17643 1577
mp 1090 17644 1577
= 0 16449
subst 17646 16447 16451 16518 16515
subst 16453 16451 16447 17647 16497
subst 432 16448 16447 17648 1577
mp 17529 17645 17649
mp 1059 17650 1577
subst 432 17204 17203 17525 17651
intro 17652
intro 17653
intro 17654
intro 17655
intro 17656
intro 17657
gen 17658
gen 17659
gen 17660
gen 17661
gen 17662
gen 17663
gen 17664
gen 17665
gen 17666
mp 1117 17522 17667
intro 17668
= 728 1
imp 17670 92
+ 1050 125
= 62 17672
imp 17673 92
all 17674
imp 17675 92
+ 1060 436
+ 17677 20
= 62 17678
imp 17679 92
all 17680
imp 17681 92
+ 1079 8
= 73 17683
imp 17684 92
all 17685
imp 17686 92
imp 432 17687
imp 2775 17688
spec 872 0 1577
spec 871 728 17690
spec 17689 436 17691
= 62 17677
imp 17693 92
all 17694
imp 17695 92
imp 17687 2775
imp 432 17697
spec 418 0 1577
spec 417 728 17699
spec 17698 140 17700
imp 375 92
imp 510 17702
imp 510 92
imp 732 17704
imp 17705 92
imp 16552 17706
imp 16538 17707
imp 1265 1039
imp 17709 92
imp 16583 17710
imp 16569 17711
all 17712
spec 1045 140 1577
spec 17713 125 17714
spec 17708 0 17715
mp 1049 17716 1577
mp 1059 17717 1577
mp 510 1577 1577
intro 17719
intro 17720
mp 17703 17718 17721
intro 17722
dne 17723
mp 510 17701 17724
+ 1079 728
+ 17726 8
= 73 17727
imp 17728 92
all 17729
imp 17730 92
= 73 17726
imp 17732 92
all 17733
imp 17734 92
imp 17731 17735
imp 432 17736
spec 417 1050 17699
spec 17737 8 17738
= 539 1
= 62 943
imp 17741 92
all 17742
imp 17743 92
imp 371 92
imp 375 17745
imp 17746 92
imp 17744 17747
imp 17740 17748
= 470 1
= 62 8964
imp 17751 92
all 17752
imp 17753 92
imp 510 1039
imp 17755 92
imp 17754 17756
imp 17750 17757
all 17758
spec 1045 20 1577
spec 17759 8 17760
spec 17749 0 17761
mp 1034 17762 1577
mp 1038 17763 1577
mp 252 1577 1577
intro 17765
intro 17766
mp 1040 17764 17767
intro 17768
dne 17769
mp 252 17739 17770
mp 17682 17771 1577
mp 17696 17725 17772
mp 1265 17692 17773
mp 732 17774 1577
intro 17775
= 0 17678
refl 1051
law 17778
subst 17777 1051 1053 1577 17779
subst 432 1053 1051 17780 1577
mp 17682 17776 17781
intro 17782
= 62 1050
imp 17784 92
all 17785
imp 17786 92
= 73 17677
imp 17788 92
all 17789
imp 17790 92
+ 17677 8
= 73 17792
imp 17793 92
all 17794
imp 17795 92
imp 432 17796
imp 17791 17797
spec 871 1052 17690
spec 17798 20 17799
imp 16086 92
all 17801
imp 17802 92
= 73 16480
imp 17804 92
all 17805
imp 17806 92
imp 432 17807
imp 17803 17808
spec 871 436 17690
spec 17809 125 17810
mp 732 17811 1577
mp 17703 17718 1704
intro 17813
dne 17814
mp 375 17812 17815
mp 17787 17800 17816
mp 371 1577 1577
intro 17818
intro 17819
mp 1040 17764 17820
intro 17821
dne 17822
mp 371 17817 17823
mp 17676 17783 17824
intro 17825
= 0 728
refl 436
law 17828
subst 17827 436 1 1577 17829
spec 105 0 1577
subst 432 1 436 17830 17831
mp 732 17826 17832
intro 17833
= 1936 1
= 1060 1
imp 17836 92
imp 17837 204
imp 17835 17838
spec 1032 728 1577
spec 17839 436 17840
mp 1048 17841 1577
mp 17671 17842 1577
mp 15823 17834 17843
mp 1065 1577 17844
intro 17845
mp 1265 17692 1577
imp 17807 17803
imp 432 17848
spec 417 436 17699
spec 17849 125 17850
mp 375 17851 17815
imp 17796 17791
imp 432 17853
spec 417 1052 17699
spec 17854 20 17855
mp 371 17856 17823
mp 17676 17857 1577
mp 17787 17852 17858
mp 732 17847 17859
intro 17860
subst 432 1051 1053 1577 1577
mp 17676 17861 17862
intro 17863
imp 432 17731
imp 17735 17865
spec 871 1050 17690
spec 17866 8 17867
spec 17689 140 17691
mp 1265 17869 1577
mp 510 17870 17724
mp 17696 17868 17871
mp 252 17872 17770
mp 17682 17864 17873
intro 17874
= 0 1060
refl 728
law 17877
subst 17876 728 1 1577 17878
subst 432 1 728 17879 17831
mp 1265 17875 17880
mp 1065 1577 17881
intro 17882
mp 17671 17846 17883
intro 17884
dne 17885
intro 17886
intro 17887
intro 17888
intro 17889
intro 17890
intro 17891
gen 17892
gen 17893
gen 17894
gen 17895
gen 17896
gen 17897
gen 17898
mp 1078 17669 17899
intro 17900
= 924 126
refl 21
law 17903
subst 17902 8 1 1577 17904
subst 10267 7549 20 7551 17905
subst 432 21 20 17906 1577
mp 371 1577 17907
refl 8
law 17909
subst 338 8 1 1577 17910
subst 432 1 8 17911 17831
mp 252 17908 17912
intro 17913
intro 17914
= 319 1
imp 15814 204
imp 17916 17917
spec 1032 20 1577
spec 17918 8 17919
mp 1034 17920 1577
mp 714 17921 1577
mp 337 17915 17922
mp 1041 1577 17923
intro 17924
refl 20
law 17926
subst 313 20 1 1577 17927
subst 432 1 20 17928 17831
mp 371 1577 17929
= 924 45
subst 17931 20 1 1577 17904
subst 10267 5585 8 5586 17932
subst 432 21 8 17933 1577
mp 252 17930 17934
intro 17935
mp 1041 1577 17936
intro 17937
mp 714 17925 17938
intro 17939
dne 17940
intro 17941
intro 17942
gen 17943
gen 17944
gen 17945
mp 1046 17901 17946
intro 17947
= 1 62
spec 15838 62 15839
= 263 161
imp 17951 92
all 17952
imp 17953 92
imp 267 17954
imp 318 17955
spec 867 8 1577
spec 17956 0 17957
imp 10417 92
= 5 20
imp 17960 92
all 17961
imp 17962 92
imp 15837 267
imp 115 17964
spec 223 1 1577
spec 17965 8 17966
spec 115 8 1577
mp 17963 17967 17968
subst 204 1 8 1577 6520
mp 337 1577 17970
intro 17971
mp 17959 17969 17972
mp 343 17958 17973
spec 17965 0 17966
spec 115 0 1577
mp 115 17975 17976
subst 204 1 0 1577 6520
mp 204 1577 17978
intro 17979
mp 15837 17977 17980
mp 267 17974 17981
mp 864 17950 17982
= 0 72
subst 17984 62 1 1577 9266
mp 17949 17983 17985
intro 17986
dne 17987
mp 204 1577 17988
intro 17989
mp 204 1577 1577
intro 17991
mp 205 17990 17992
intro 17993
dne 17994
intro 17995
intro 17996
gen 17997
gen 17998
mp 1033 17948 17999
intro 18000
mp 1028 18001 15904
intro 18002
mp 1018 18003 16016
intro 18004
* 570 20
+ 18006 0
= 18007 161
imp 18008 92
all 18009
imp 18010 92
= 996 18006
imp 18012 92
all 18013
imp 18014 92
s 1300
+ 18016 0
* 572 125
= 18017 18018
imp 18019 92
all 18020
imp 18021 92
+ 18018 0
= 18023 8
imp 18024 92
all 18025
imp 18026 92
= 18017 8
imp 18028 92
all 18029
imp 18030 92
imp 18027 18031
imp 18022 18032
s 2819
+ 18034 0
= 18035 20
imp 18036 92
all 18037
imp 18038 92
= 18035 8
imp 18040 92
all 18041
imp 18042 92
imp 121 18043
imp 18039 18044
all 18045
* 275 8
spec 138 1371 1577
spec 18046 18047 18048
spec 18033 73 18049
+ 159 54
+ 18051 0
= 18052 18006
imp 18053 92
all 18054
imp 18055 92
= 996 18051
imp 18057 92
all 18058
imp 18059 92
+ 1300 54
= 18017 18061
imp 18062 92
all 18063
imp 18064 92
+ 18061 0
= 18066 8
imp 18067 92
all 18068
imp 18069 92
imp 18070 18031
imp 18065 18071
+ 161 54
spec 18046 18073 18048
spec 18072 18047 18074
= 1371 18073
= 995 0
imp 18077 18031
spec 123 1371 1577
spec 18078 18073 18079
+ 54 898
= 0 18051
= 18051 0
+ 898 54
+ 747 0
+ 0 747
= 18085 18086
spec 18 898 1577
spec 18087 54 18088
= 18051 9196
refl 18073
law 18091
subst 18090 161 898 1636 18092
subst 18083 18084 18081 18089 18093
subst 18082 18073 18081 18094 18092
s 898
+ 747 54
= 0 18097
= 18097 0
+ 898 1
s 18100
+ 747 1
s 18102
= 18103 206
add0 898
law 18105
refl 18101
law 18107
subst 18104 18100 898 18106 18108
addS 898 1
law 18110
subst 18099 18101 18096 18109 18111
refl 18084
law 18113
subst 18098 18084 18096 18112 18114
= 995 206
refl 1371
law 18117
subst 18116 161 898 1636 18118
subst 18077 18096 18084 18115 18119
subst 18077 18084 18081 18089 18120
subst 18077 18081 18073 18095 18121
mp 18076 18080 18122
mp 18060 18075 18123
+ 159 20
+ 18125 0
= 18126 18006
imp 18127 92
all 18128
imp 18129 92
= 18052 18125
imp 18131 92
all 18132
imp 18133 92
+ 1300 125
= 18066 18135
imp 18136 92
all 18137
imp 18138 92
+ 18135 0
= 18140 8
imp 18141 92
all 18142
imp 18143 92
imp 18144 18070
imp 18139 18145
+ 2819 54
+ 18147 0
= 18148 20
imp 18149 92
all 18150
imp 18151 92
= 18148 8
imp 18153 92
all 18154
imp 18155 92
imp 121 18156
imp 18152 18157
all 18158
+ 161 8
spec 138 18073 1577
spec 18159 18160 18161
spec 18146 18047 18162
= 160 159
imp 18164 92
all 18165
imp 18166 92
+ 1300 0
= 18168 1300
imp 18169 92
all 18170
imp 18171 92
+ 1300 8
= 18066 18173
imp 18174 92
all 18175
imp 18176 92
imp 267 18177
imp 18172 18178
+ 2819 0
= 18180 2819
imp 18181 92
all 18182
imp 18183 92
+ 2819 20
+ 18185 0
+ 2819 8
= 18186 18187
imp 18188 92
all 18189
imp 18190 92
imp 121 18191
imp 18184 18192
all 18193
* 1060 436
+ 18195 0
= 18196 125
imp 18197 92
all 18198
imp 18199 92
+ 18195 20
+ 18201 0
= 18202 148
imp 18203 92
all 18204
imp 18205 92
imp 121 18206
imp 18200 18207
all 18208
all 18209
spec 157 161 1577
spec 18210 161 18211
spec 18194 54 18212
spec 18179 8 18213
spec 110 161 1577
mp 18167 18214 18215
mp 343 18216 1577
mp 18134 18163 18217
= 18160 18047
= 18125 0
imp 18220 18144
spec 123 18160 1577
spec 18221 18047 18222
+ 8 898
= 0 18006
= 18006 0
* 5471 8
+ 54 140
* 18228 20
= 18229 0
+ 3772 161
+ 3790 159
= 18232 0
+ 8 161
+ 20 159
= 18235 28
refl 18234
law 18237
subst 18236 161 898 1636 18238
+ 0 159
= 18232 18240
refl 18231
law 18242
subst 18241 3772 8 5601 18243
subst 18233 18234 18224 18239 18244
* 18228 0
+ 58 472
= 18246 18247
* 5231 0
+ 58 62
= 18249 18250
all 18251
spec 83 54 1577
spec 18252 125 18253
spec 18248 8 18254
subst 18230 18231 18224 18245 18255
= 18006 3177
= 570 0
+ 125 54
= 141 17159
spec 18 125 1577
spec 18260 54 18261
+ 140 54
= 0 18263
= 18263 0
s 7610
= 18266 206
refl 1421
law 18268
subst 18267 1383 125 5095 18269
addS 125 1
law 18271
subst 18265 1421 275 18270 18272
refl 18259
law 18274
subst 18264 18259 275 18273 18275
subst 18258 18259 5471 18262 18276
refl 18047
law 18278
subst 18257 275 5471 18277 18279
subst 18226 18227 18224 18256 18280
subst 18225 18047 18224 18281 18279
+ 898 8
spec 18087 8 18088
= 18125 45
refl 18160
law 18286
subst 18285 161 898 1636 18287
subst 18220 18283 18224 18284 18288
subst 18220 18224 18047 18282 18289
mp 18219 18223 18290
mp 18130 18218 18291
mp 18056 18124 18292
mp 18015 18050 18293
= 18023 470
imp 18295 92
all 18296
imp 18297 92
imp 134 18298
imp 9553 18299
= 6699 436
imp 18301 92
all 18302
imp 18303 92
* 6698 20
+ 18305 0
= 18306 437
imp 18307 92
all 18308
imp 18309 92
imp 121 18310
imp 18304 18311
all 18312
= 6706 125
imp 18314 92
all 18315
imp 18316 92
* 6705 20
+ 18318 0
= 18319 161
imp 18320 92
all 18321
imp 18322 92
imp 121 18323
imp 18317 18324
all 18325
all 18326
spec 170 275 1577
spec 18327 20 18328
spec 18313 8 18329
spec 18300 0 18330
mp 968 18331 1577
mp 121 18332 1577
mp 18011 18294 18333
intro 18334
intro 18335
intro 18336
gen 18337
gen 18338
gen 18339
gen 18340
mp 1007 18005 18341
intro 18342
imp 217 92
spec 567 8 9330
mp 18344 18345 1577
mp 199 1577 18346
intro 18347
dne 18348
intro 18349
gen 18350
gen 18351
mp 994 18343 18352
intro 18353
mp 558 1577 1577
intro 18355
intro 18356
mp 560 1577 18357
intro 18358
dne 18359
mp 343 18360 1577
+ 8 539
s 18362
+ 18363 0
= 18364 3767
imp 18365 92
all 18366
imp 18367 92
= 571 18363
imp 18369 92
all 18370
imp 18371 92
+ 20 597
s 18373
= 9130 18374
imp 18375 92
all 18376
imp 18377 92
+ 18374 0
= 18379 8
imp 18380 92
all 18381
imp 18382 92
= 9130 8
imp 18384 92
all 18385
imp 18386 92
imp 18383 18387
imp 18378 18388
= 6699 8
imp 18390 92
all 18391
imp 18392 92
imp 121 18393
imp 6703 18394
all 18395
+ 0 72
s 18397
spec 138 275 1577
spec 18396 18398 18399
spec 18389 981 18400
= 275 18398
imp 18258 18387
spec 123 275 1577
spec 18403 18398 18404
= 570 206
+ 539 8
= 18407 0
+ 0 891
= 0 18362
= 18362 11
refl 18397
law 18412
subst 18411 72 891 1618 18413
subst 18410 18397 18409 18414 18413
+ 891 0
+ 752 0
+ 0 752
= 18417 18418
spec 18 891 1577
spec 18419 0 18420
= 18407 16
refl 298
law 18423
subst 18422 72 891 1618 18424
subst 18408 18416 18409 18421 18425
subst 18408 18409 18397 18415 18426
= 0 18407
subst 18428 298 125 1577 18424
subst 4975 298 18397 18427 18429
refl 275
law 18431
subst 18406 125 18397 18430 18432
mp 18402 18405 18433
mp 18372 18401 18434
+ 125 539
+ 18436 0
= 18437 3767
imp 18438 92
all 18439
imp 18440 92
= 18364 18436
imp 18442 92
all 18443
imp 18444 92
+ 140 597
= 18379 18446
imp 18447 92
all 18448
imp 18449 92
+ 18446 0
= 18451 8
imp 18452 92
all 18453
imp 18454 92
imp 18455 18383
imp 18450 18456
+ 125 1216
s 18458
+ 18459 0
= 18460 20
imp 18461 92
all 18462
imp 18463 92
= 18460 8
imp 18465 92
all 18466
imp 18467 92
imp 121 18468
imp 18464 18469
all 18470
+ 20 72
spec 138 18398 1577
spec 18471 18472 18473
spec 18457 981 18474
= 540 539
imp 18476 92
all 18477
imp 18478 92
+ 597 0
= 18480 8
imp 18481 92
all 18482
imp 18483 92
= 18379 1388
imp 18485 92
all 18486
imp 18487 92
imp 18484 18488
imp 660 18489
s 924
+ 18491 0
= 18492 1415
imp 18493 92
all 18494
imp 18495 92
imp 121 18496
imp 596 18497
all 18498
spec 979 0 1577
spec 978 20 18500
spec 18499 72 18501
spec 18490 72 18502
mp 297 18503 1577
spec 110 72 1577
mp 18479 18504 18505
mp 18445 18475 18506
= 18472 981
= 18436 0
imp 18509 18455
spec 123 18472 1577
spec 18510 981 18511
+ 891 20
= 0 3767
= 3767 0
* 20 5231
* 125 5232
= 18517 0
+ 20 891
= 126 3950
spec 18 20 1577
spec 18520 891 18521
+ 3617 72
+ 15850 539
= 18524 0
= 18436 126
refl 18472
law 18527
subst 18526 72 891 1618 18528
+ 0 539
= 18524 18530
spec 56 20 1577
refl 18523
law 18533
subst 18531 3617 20 18532 18534
subst 18525 18472 18519 18529 18535
* 125 263
+ 15850 319
= 18537 18538
spec 17465 54 17466
spec 18539 8 18540
subst 18518 18523 18519 18536 18541
subst 18518 18519 18513 18522 18542
= 3767 319
= 28 45
spec 18 8 1577
spec 18545 54 18546
+ 20 54
= 0 18548
= 18548 0
= 9347 206
refl 9203
law 18552
subst 18551 5591 8 5593 18553
addS 8 1
law 18555
subst 18550 9203 9 18554 18556
refl 9199
law 18558
subst 18549 9199 9 18557 18559
subst 4376 9199 5231 18547 18560
refl 981
law 18562
subst 18544 9 5231 18561 18563
subst 18515 18516 18513 18543 18564
subst 18514 981 18513 18565 18563
subst 18509 18519 18513 18522 18529
subst 18509 18513 981 18566 18567
mp 18508 18512 18568
mp 18441 18507 18569
mp 18368 18435 18570
intro 18571
mp 299 1577 1577
intro 18573
intro 18574
mp 301 1577 18575
intro 18576
dne 18577
mp 299 18572 18578
intro 18579
mp 297 1577 1577
intro 18581
intro 18582
mp 301 1577 18583
intro 18584
dne 18585
mp 297 18580 18586
intro 18587
mp 302 18588 1577
mp 3771 1577 18589
intro 18590
gen 18591
mp 304 18361 18592
intro 18593
dne 18594
intro 18595
intro 18596
gen 18597
gen 18598
gen 18599
mp 990 18354 18600
intro 18601
= 970 7525
imp 18603 92
all 18604
imp 18605 92
s 1052
+ 18607 0
+ 572 125
= 18608 18609
imp 18610 92
all 18611
imp 18612 92
+ 18609 0
= 18614 8
imp 18615 92
all 18616
imp 18617 92
= 18608 8
imp 18619 92
all 18620
imp 18621 92
imp 18618 18622
imp 18613 18623
s 1050
+ 18625 0
= 18626 20
imp 18627 92
all 18628
imp 18629 92
= 18626 8
imp 18631 92
all 18632
imp 18633 92
imp 121 18634
imp 18630 18635
all 18636
+ 275 8
s 148
spec 138 18639 1577
spec 18637 18638 18640
spec 18624 28 18641
= 18639 18638
= 969 0
imp 18644 18622
spec 123 18639 1577
spec 18645 18638 18646
= 0 7525
s 141
= 571 18649
spec 14 125 1577
spec 18650 8 18651
refl 18638
law 18653
subst 18648 18638 18639 18652 18654
mp 18643 18647 18655
mp 18606 18642 18656
= 18614 1388
imp 18658 92
all 18659
imp 18660 92
imp 134 18661
imp 9553 18662
+ 6698 20
+ 18664 0
= 18665 1415
imp 18666 92
all 18667
imp 18668 92
imp 121 18669
imp 18304 18670
all 18671
+ 6705 20
+ 18673 0
= 18674 148
imp 18675 92
all 18676
imp 18677 92
imp 121 18678
imp 18317 18679
all 18680
all 18681
spec 157 275 1577
spec 18682 20 18683
spec 18672 8 18684
spec 18663 0 18685
mp 968 18686 1577
mp 121 18687 1577
mp 11425 18657 18688
intro 18689
intro 18690
gen 18691
gen 18692
gen 18693
gen 18694
mp 980 18602 18695
intro 18696
imp 331 92
all 18698
imp 337 6685
= 348 436
imp 18701 92
all 18702
imp 18703 92
imp 18704 92
imp 347 18705
imp 18706 92
imp 343 18707
imp 18708 92
imp 18700 18709
imp 18710 92
imp 18711 92
all 18712
imp 18713 92
spec 363 20 1577
spec 18714 8 18715
all 542
imp 18717 92
spec 542 0 1577
imp 650 312
= 18480 436
imp 18721 92
imp 606 18722
imp 18723 92
imp 18724 92
all 18725
imp 18726 92
imp 656 18727
imp 18728 92
imp 18720 18729
imp 18730 92
imp 650 6685
+ 472 8
= 18733 436
imp 18734 92
all 18735
imp 18736 92
imp 18737 92
imp 538 18738
imp 18739 92
imp 656 18740
imp 18741 92
imp 18732 18742
imp 18743 92
imp 18744 541
imp 18731 18745
imp 15815 337
= 10 728
imp 18748 92
all 18749
imp 18750 92
+ 1087 0
= 18752 728
imp 18753 92
imp 18751 18754
imp 18755 92
imp 18756 92
all 18757
imp 18758 92
imp 1299 18759
imp 18760 92
imp 18747 18761
imp 18762 92
= 0 436
imp 15815 18764
+ 439 8
= 18766 728
imp 18767 92
all 18768
imp 18769 92
imp 18770 92
imp 606 18771
imp 18772 92
imp 1299 18773
imp 18774 92
imp 18765 18775
imp 18776 92
imp 18777 608
imp 18763 18778
all 18779
= 540 1060
imp 18781 92
imp 538 18782
imp 18783 92
imp 18784 92
all 18785
imp 18786 92
imp 318 18787
imp 18788 92
imp 534 18789
imp 18790 92
imp 312 17827
= 320 1060
imp 18793 92
all 18794
imp 18795 92
imp 18796 92
imp 297 18797
imp 18798 92
imp 318 18799
imp 18800 92
imp 18792 18801
imp 18802 92
= 298 728
imp 18803 18804
imp 18791 18805
all 18806
all 18807
spec 636 125 1577
spec 18808 20 18809
spec 18780 8 18810
spec 18746 0 18811
mp 551 18812 1577
mp 331 18813 1577
mp 299 18719 18814
intro 18815
mp 18718 1577 18816
intro 18817
gen 18818
mp 18699 18716 18819
intro 18820
dne 18821
intro 18822
gen 18823
gen 18824
gen 18825
mp 964 18697 18826
intro 18827
+ 1086 436
+ 1958 140
+ 18829 18830
= 18831 0
* 941 0
+ 18833 943
* 1061 8
+ 18835 1055
= 18836 0
+ 73 943
+ 161 1055
= 18839 9271
refl 18838
law 18841
subst 18840 943 8 1577 18842
+ 67 1055
= 18836 18844
refl 18834
law 18846
subst 18845 941 20 1577 18847
subst 18837 18838 348 18843 18848
+ 2821 11505
+ 2492 18850
= 0 18836
+ 2492 2821
+ 18853 11505
+ 3065 16910
+ 18855 0
+ 16910 0
+ 3065 18857
= 18856 18858
* 20 1060
+ 18860 8
+ 18861 0
+ 18860 11
= 18862 18863
all 18864
spec 26 2492 1577
spec 18865 2821 18866
spec 18859 11505 18867
+ 18853 943
+ 18855 1055
= 18870 18856
= 6643 17095
spec 18 140 1577
spec 18872 125 18873
refl 18869
law 18875
subst 18871 943 11505 18874 18876
+ 0 1055
= 18836 18878
= 18835 0
* 11562 0
* 11629 8
= 18882 0
+ 439 945
+ 1958 1086
= 18885 0
+ 2492 945
+ 3065 1086
+ 3065 0
= 18888 18889
spec 16465 0 16466
refl 18887
law 18892
subst 18890 945 2821 18891 18893
+ 0 1086
= 18885 18895
refl 18884
law 18897
subst 18896 439 2492 3068 18898
subst 18886 18887 18853 18894 18899
spec 16479 0 16486
subst 18883 18884 18853 18900 18901
= 18835 67
refl 18833
law 18904
subst 18903 941 11562 16493 18905
subst 18880 18881 18853 18902 18906
subst 18879 18833 18853 18907 18847
subst 18837 18869 18854 18877 18908
subst 18837 18854 18851 18868 18909
subst 18852 18834 18851 18910 18847
+ 2821 140
+ 2492 125
+ 18912 18913
+ 16910 436
+ 3065 140
+ 18915 18916
= 18917 0
+ 2492 11505
+ 2821 18919
+ 16910 18889
= 18921 18858
+ 16912 11
+ 8 17125
= 18923 18924
all 18925
spec 37 2821 1577
spec 18926 2492 18927
spec 18922 11505 18928
+ 140 18913
+ 2821 18930
+ 436 18916
+ 16910 18932
= 18933 18857
= 18932 0
+ 2492 943
+ 3065 1055
= 18937 18889
refl 18936
law 18939
subst 18938 943 11505 18874 18940
+ 436 18889
+ 3065 6643
= 18942 18943
+ 728 11
+ 8 3854
= 18945 18946
all 18947
spec 37 140 1577
spec 18948 2492 18949
spec 18944 125 18950
subst 18935 18936 18919 18941 18951
refl 18931
law 18953
subst 18934 18930 18919 18952 18954
+ 18915 0
+ 16910 6643
= 18956 18957
+ 16912 8
+ 18959 0
= 18960 18923
all 18961
spec 26 2821 1577
spec 18962 140 18963
spec 18958 18913 18964
subst 18918 18931 18920 18955 18965
subst 18918 18920 18851 18929 18966
+ 18912 947
+ 18915 18830
= 18969 18956
= 18830 17159
refl 947
law 18972
subst 18971 439 2492 3068 18973
refl 18968
law 18975
subst 18970 947 18913 18974 18976
+ 0 18830
= 18831 18978
= 18829 17095
refl 946
law 18981
subst 18980 945 2821 18891 18982
refl 948
law 18984
subst 18979 946 18912 18983 18985
subst 18832 18968 18914 18977 18986
subst 18832 18914 18851 18967 18987
subst 18832 18851 18834 18911 18988
subst 18832 18834 348 18849 18989
intro 18990
intro 18991
gen 18992
gen 18993
gen 18994
gen 18995
gen 18996
gen 18997
gen 18998
mp 958 18828 18999
intro 19000
+ 3979 8
= 0 19002
= 19002 0
spec 6 0 1577
= 19002 16
refl 935
law 19007
subst 19006 934 1 5048 19008
subst 19004 5 0 19005 19009
subst 19003 935 0 19010 19008
subst 613 0 935 19011 1577
intro 19012
gen 19013
gen 19014
gen 19015
mp 940 19001 19016
intro 19017
gen 9214
mp 933 19018 19019
intro 19020
= 11616 28
refl 11498
law 19023
subst 19022 20 0 1577 19024
= 943 3950
refl 924
law 19027
subst 19026 125 8 1577 19028
subst 10273 11498 11 19025 19029
intro 19030
intro 19031
gen 19032
gen 19033
gen 19034
gen 19035
mp 931 19021 19036
intro 19037
spec 915 0 1577
= 439 140
imp 19040 92
all 19041
imp 19042 92
= 73 728
imp 19044 92
all 19045
imp 19046 92
= 945 8
imp 19048 92
all 19049
imp 19050 92
imp 19051 432
imp 19047 19052
spec 703 0 1577
spec 702 140 19054
spec 19053 125 19055
mp 510 19056 1577
mp 19043 19057 1577
mp 375 19039 19058
= 472 8
imp 19060 92
all 19061
imp 19062 92
imp 19063 432
imp 877 19064
spec 702 20 19054
spec 19065 8 19066
mp 371 19067 1577
mp 401 19068 1577
mp 252 19059 19069
intro 19070
intro 19071
gen 19072
intro 19073
intro 19074
intro 19075
gen 19076
gen 19077
gen 19078
gen 19079
mp 923 19038 19080
intro 19081
= 1601 72
imp 19083 92
all 19084
imp 19085 92
imp 409 19086
spec 712 0 1577
spec 711 8 19088
spec 19087 125 19089
mp 877 1577 1577
intro 19091
intro 19092
mp 889 1577 19093
intro 19094
dne 19095
mp 877 19090 19096
mp 897 1577 19097
spec 19087 20 19089
mp 887 1577 1577
intro 19100
intro 19101
mp 889 1577 19102
intro 19103
dne 19104
mp 881 1577 1577
intro 19106
intro 19107
mp 886 19105 19108
intro 19109
dne 19110
mp 881 19099 19111
mp 902 1577 19112
= 62 3422
imp 19114 92
all 19115
imp 19116 92
= 62 2480
imp 19118 92
all 19119
imp 19120 92
imp 1502 19121
imp 19117 19122
imp 1483 19123
= 62 18860
imp 19125 92
all 19126
imp 19127 92
= 62 3241
imp 19129 92
all 19130
imp 19131 92
imp 19132 746
imp 19128 19133
imp 1850 19134
all 19135
= 319 1060
imp 19137 92
all 19138
imp 19139 92
imp 1250 375
imp 1239 19141
all 19142
imp 19143 92
imp 19140 19144
imp 19145 92
imp 19146 92
imp 16075 19147
imp 19148 92
= 62 16912
imp 19150 92
all 19151
imp 19152 92
imp 19128 756
imp 19153 19154
imp 19149 19155
all 19156
all 19157
imp 1246 733
all 19159
imp 19160 92
imp 727 19161
imp 19162 92
imp 19163 92
imp 1999 19164
imp 19165 92
= 62 16900
imp 19167 92
all 19168
imp 19169 92
imp 19170 757
imp 19166 19171
all 19172
all 19173
all 19174
spec 763 140 1577
spec 19175 125 19176
spec 19158 20 19177
spec 19136 8 19178
spec 19124 0 19179
mp 741 19180 1577
mp 746 19181 1577
mp 751 19182 1577
intro 19183
intro 19184
gen 19185
mp 903 19113 19186
intro 19187
mp 906 19098 19188
intro 19189
intro 19190
gen 19191
gen 19192
gen 19193
gen 19194
mp 914 19082 19195
intro 19196
= 472 924
imp 19198 92
all 19199
imp 19200 92
= 472 20
imp 19202 92
all 19203
= 439 943
imp 19205 92
all 19206
imp 19207 92
= 17462 924
spec 19206 11 1577
* 436 21
= 19211 0
+ 1087 437
= 19213 0
= 438 141
refl 482
law 19216
subst 19215 472 20 1577 19217
+ 0 437
= 19213 19219
refl 17463
law 19221
subst 19220 470 125 1577 19222
subst 19214 482 924 19218 19223
* 436 28
+ 1087 439
= 19225 19226
* 728 11
+ 1958 945
= 19228 19229
all 19230
spec 77 140 1577
spec 19231 8 19232
spec 19227 0 19233
subst 19212 17463 924 19224 19234
mp 19209 19210 19235
intro 19236
mp 19208 1577 19237
intro 19238
gen 19239
mp 19204 1577 19240
intro 19241
dne 19242
mp 19201 1577 19243
intro 19244
gen 19245
mp 400 1577 19246
intro 19247
dne 19248
intro 19249
intro 19250
gen 19251
gen 19252
gen 19253
mp 873 19197 19254
intro 19255
+ 9221 0
= 19257 72
imp 19258 92
all 19259
imp 19260 92
= 263 9221
imp 19262 92
all 19263
imp 19264 92
= 19257 8
imp 19266 92
all 19267
imp 19268 92
imp 19269 267
imp 19265 19270
imp 121 267
imp 343 19272
all 19273
spec 138 54 1577
spec 19274 9221 19275
spec 19271 62 19276
= 54 9221
spec 9528 9221 9529
= 0 9221
refl 9221
law 19281
subst 19280 9221 54 9233 19282
mp 19278 19279 19283
mp 19265 19277 19284
= 19257 161
imp 19286 92
all 19287
imp 19288 92
imp 267 19289
imp 318 19290
+ 3790 0
= 19292 470
imp 19293 92
all 19294
imp 19295 92
imp 121 19296
imp 656 19297
all 19298
= 19292 161
imp 19300 92
all 19301
imp 19302 92
imp 121 19303
imp 318 19304
all 19305
all 19306
spec 170 54 1577
spec 19307 8 19308
spec 19299 54 19309
spec 19291 0 19310
mp 343 19311 1577
mp 267 19312 1577
mp 19261 19285 19313
intro 19314
intro 19315
gen 19316
gen 19317
mp 868 19256 19318
intro 19319
spec 857 0 1577
spec 856 54 19321
mp 779 19322 1577
spec 100 0 1577
mp 100 19323 19324
intro 19325
gen 19326
mp 860 19320 19327
intro 19328
imp 3886 613
imp 134 19330
spec 227 8 1577
spec 19331 0 19332
imp 205 134
imp 409 19334
spec 847 8 1577
spec 19335 0 19336
mp 432 19337 1577
mp 205 19338 1577
mp 121 19333 19339
spec 847 0 1577
spec 846 8 19341
mp 252 19342 1577
mp 1029 19343 1577
mp 217 19340 19344
mp 117 1577 19345
intro 19346
subst 117 1 8 17911 1577
intro 19348
= 51 20
imp 19350 92
all 19351
imp 19352 92
spec 853 8 1577
subst 371 0 1 1577 1577
mp 19353 19354 19355
mp 337 19349 19356
subst 6674 0 8 19357 6676
mp 117 1577 19358
intro 19359
mp 205 19347 19360
intro 19361
dne 19362
mp 117 1577 19363
intro 19364
subst 6674 0 1 1577 6676
subst 613 1 0 19366 1577
intro 19367
spec 853 0 1577
subst 252 8 1 1577 1577
mp 852 19369 19370
mp 204 19368 19371
mp 117 1577 19372
intro 19373
mp 1029 19365 19374
intro 19375
dne 19376
intro 19377
intro 19378
gen 19379
gen 19380
mp 858 19329 19381
intro 19382
= 0 3972
refl 51
law 19385
subst 19384 51 8 1577 19386
subst 613 51 1 5134 19387
mp 337 1577 19388
intro 19389
gen 19390
mp 851 1577 19391
intro 19392
dne 19393
intro 19394
gen 19395
mp 854 19383 19396
intro 19397
= 9271 20
imp 19399 92
all 19400
imp 19401 92
= 126 161
imp 19403 92
all 19404
imp 19405 92
= 141 159
imp 19407 92
all 19408
imp 19409 92
= 160 8
imp 19411 92
all 19412
imp 19413 92
imp 19414 6642
imp 19410 19415
= 6643 20
imp 19417 92
all 19418
imp 19419 92
imp 121 6647
imp 19420 19421
all 19422
spec 138 20 1577
spec 19423 73 19424
spec 19416 8 19425
= 141 470
imp 19427 92
all 19428
imp 19429 92
imp 267 19430
spec 843 20 1577
spec 19431 0 19432
mp 267 19433 17981
mp 19406 19426 19434
= 161 0
imp 19436 19414
spec 123 73 1577
spec 19437 8 19438
mp 429 19439 1577
mp 19402 19435 19440
intro 19441
* 20 1
mul0 20
law 19444
= 161 319
refl 73
law 19447
subst 19446 0 1 1577 19448
subst 19436 19443 1 19445 19449
= 0 161
subst 19451 73 8 1577 19448
subst 613 73 1 19450 19452
mp 337 1577 19453
intro 19454
mp 205 19442 19455
mp 130 1577 19456
intro 19457
gen 19458
mp 431 1577 19459
intro 19460
dne 19461
intro 19462
intro 19463
gen 19464
gen 19465
mp 848 19398 19466
intro 19467
+ 3617 0
= 19469 72
imp 19470 92
all 19471
imp 19472 92
= 28 3617
imp 19474 92
all 19475
imp 19476 92
= 126 15850
imp 19478 92
all 19479
imp 19480 92
+ 15850 0
= 19482 8
imp 19483 92
all 19484
imp 19485 92
imp 19486 134
imp 19481 19487
= 141 20
imp 19489 92
all 19490
imp 19491 92
imp 121 6642
imp 19492 19493
all 19494
spec 138 8 1577
spec 19495 3597 19496
spec 19488 62 19497
= 8 3597
imp 613 134
spec 123 8 1577
spec 19500 3597 19501
= 0 3617
spec 56 8 1577
refl 3597
law 19505
subst 19503 3597 8 19504 19506
mp 19499 19502 19507
mp 19477 19498 19508
= 28 20
imp 19510 92
all 19511
imp 19512 92
= 126 125
imp 19514 92
all 19515
imp 19516 92
= 19482 161
imp 19518 92
all 19519
imp 19520 92
imp 267 19521
imp 19517 19522
= 141 140
imp 19524 92
all 19525
imp 19526 92
= 160 470
imp 19528 92
all 19529
imp 19530 92
imp 121 19531
imp 19527 19532
all 19533
= 6643 125
imp 19535 92
all 19536
imp 19537 92
= 18752 161
imp 19539 92
all 19540
imp 19541 92
imp 121 19542
imp 19538 19543
all 19544
all 19545
spec 170 8 1577
spec 19546 8 19547
spec 19534 54 19548
spec 19523 0 19549
spec 110 8 1577
mp 19513 19550 19551
mp 267 19552 1577
mp 19473 19509 19553
intro 19554
gen 19555
gen 19556
mp 844 19468 19557
intro 19558
mp 371 15956 1577
mp 252 19560 1577
intro 19561
intro 19562
gen 19563
intro 19564
gen 19565
gen 19566
mp 837 19559 19567
intro 19568
= 439 8
imp 19570 92
all 19571
imp 19572 92
imp 19573 432
imp 1687 19574
spec 702 125 19054
spec 19575 20 19576
mp 375 19577 1577
mp 497 19578 1577
mp 371 15956 19579
mp 252 19580 1577
intro 19581
intro 19582
gen 19583
intro 19584
intro 19585
gen 19586
gen 19587
gen 19588
mp 834 19569 19589
intro 19590
imp 756 252
imp 252 756
imp 19593 92
imp 19592 19594
imp 19121 371
imp 371 19121
imp 19597 92
imp 19596 19598
imp 19599 92
imp 15962 19600
imp 2733 375
imp 375 2733
imp 19603 92
imp 19602 19604
imp 19605 92
imp 802 19606
all 19607
spec 814 8 1577
spec 19608 20 19609
spec 19601 0 19610
mp 818 19611 1577
mp 19592 1577 1577
intro 19613
intro 19614
mp 19595 19612 19615
intro 19616
dne 19617
subst 432 72 891 1618 1577
mp 756 19618 19619
intro 19620
mp 819 1577 19621
= 0 539
refl 72
law 19624
subst 19623 72 891 1618 19625
spec 16403 20 16404
mp 252 19627 1577
subst 432 891 72 19626 19628
intro 19629
mp 820 19622 19630
intro 19631
intro 19632
gen 19633
gen 19634
gen 19635
mp 827 19591 19636
intro 19637
= 62 161
imp 19639 92
all 19640
imp 19641 92
imp 371 779
imp 252 19643
all 19644
imp 19645 92
imp 775 19646
imp 19647 92
imp 19648 92
imp 100 19649
imp 19650 92
= 58 125
imp 19652 92
all 19653
imp 19654 92
imp 375 779
imp 371 19656
all 19657
imp 19658 92
imp 19655 19659
imp 19660 92
imp 19661 92
imp 775 19662
imp 19663 92
= 62 15809
imp 19665 92
all 19666
imp 19667 92
imp 1011 19668
imp 2733 19669
imp 19664 19670
= 58 140
imp 19672 92
all 19673
imp 19674 92
imp 510 779
imp 375 19676
all 19677
imp 19678 92
imp 19675 19679
imp 19680 92
imp 19681 92
imp 19655 19682
imp 19683 92
imp 751 3621
imp 756 19685
imp 19684 19686
all 19687
imp 732 375
imp 510 19689
all 19690
imp 19691 92
imp 723 19692
imp 19693 92
imp 19694 92
imp 727 19695
imp 19696 92
imp 746 756
imp 751 19698
imp 19697 19699
all 19700
all 19701
spec 763 0 1577
spec 762 8 19703
spec 19702 54 19704
spec 19688 20 19705
spec 19671 0 19706
spec 790 0 1577
spec 789 8 19708
mp 802 19709 1577
mp 19651 19707 19710
= 3177 73
spec 19640 20 1577
spec 1616 0 1617
subst 19451 73 3177 19714 19448
mp 19712 19713 19715
intro 19716
mp 19642 19711 19717
mp 806 19718 1577
subst 432 3617 20 18532 19719
intro 19720
mp 807 1577 19721
spec 17479 8 17480
mp 371 19723 1577
intro 19724
mp 808 19722 19725
intro 19726
intro 19727
gen 19728
gen 19729
gen 19730
mp 815 19638 19731
intro 19732
= 472 539
imp 19734 92
all 19735
imp 19736 92
* 125 67
= 19738 72
spec 19735 67 1577
* 140 891
= 19741 0
* 319 8
* 470 20
= 19744 3177
refl 19743
law 19746
subst 19745 319 20 1577 19747
= 0 19744
spec 1669 0 1670
spec 1626 8 19750
subst 19749 19743 19738 19751 19747
subst 19742 19743 72 19748 19752
mp 19739 19740 19753
intro 19754
mp 19737 1577 19755
intro 19756
gen 19757
mp 400 1577 19758
intro 19759
dne 19760
intro 19761
gen 19762
gen 19763
gen 19764
mp 799 19733 19765
intro 19766
spec 100 8 1577
mp 775 1577 19768
mp 100 1577 19324
spec 766 0 1577
spec 765 54 19771
mp 768 19772 19561
intro 19773
intro 19774
gen 19775
mp 782 19770 19776
intro 19777
mp 785 19769 19778
intro 19779
intro 19780
gen 19781
gen 19782
mp 791 19767 19783
intro 19784
spec 95 8 1577
subst 409 8 0 1577 19786
intro 19787
gen 19788
gen 19789
mp 767 19785 19790
intro 19791
* 140 1060
= 62 19793
imp 19794 92
all 19795
imp 19796 92
imp 19797 1508
all 19798
imp 19799 92
imp 1502 19800
imp 19801 92
imp 19802 92
imp 19117 19803
imp 19804 92
imp 19805 92
all 19806
* 436 1079
= 62 19808
imp 19809 92
all 19810
imp 19811 92
imp 19812 376
all 19813
imp 19814 92
imp 252 19815
imp 19816 92
imp 19817 92
imp 19797 19818
imp 19819 92
imp 19820 92
all 19821
imp 19822 92
spec 698 893 1577
spec 19823 898 19824
= 73 2480
imp 19826 92
all 19827
imp 19828 92
= 319 1498
imp 19830 92
all 19831
imp 19832 92
= 319 3422
imp 19834 92
all 19835
imp 19836 92
mp 19802 1577 1577
intro 19838
intro 19839
mp 19804 1577 19840
intro 19841
dne 19842
mp 19799 1577 1577
intro 19844
intro 19845
mp 19801 19843 19846
intro 19847
dne 19848
spec 19798 20 19849
= 742 742
spec 19835 436 1577
refl 742
law 19853
mp 19851 19852 19854
intro 19855
mp 19837 19850 19856
= 747 747
spec 19831 140 1577
refl 747
law 19860
mp 19858 19859 19861
intro 19862
mp 19833 19857 19863
= 319 3099
imp 19865 92
all 19866
imp 19867 92
= 73 3099
imp 19869 92
all 19870
imp 19871 92
imp 409 19063
imp 497 19873
= 439 20
imp 19875 92
all 19876
imp 19877 92
imp 432 19573
imp 19878 19879
all 19880
spec 703 20 1577
spec 19881 8 19882
spec 19874 2480 19883
= 319 1503
imp 19885 92
all 19886
imp 19887 92
= 319 19793
imp 19889 92
all 19890
imp 19891 92
imp 19812 2574
all 19893
imp 19894 92
imp 2568 19895
= 73 19793
imp 19897 92
all 19898
imp 19899 92
imp 19896 92
imp 19901 92
imp 19900 19902
mp 19901 1577 1577
intro 19904
intro 19905
mp 19903 1577 19906
intro 19907
dne 19908
mp 19894 1577 1577
intro 19910
intro 19911
mp 19896 19909 19912
intro 19913
dne 19914
spec 19893 20 19915
mp 19892 19916 1577
mp 19888 19917 1577
mp 401 19884 19918
= 62 3163
imp 19920 92
all 19921
imp 19922 92
spec 15877 140 15881
mp 1847 1577 1577
intro 19925
intro 19926
mp 1849 1577 19927
intro 19928
dne 19929
mp 1844 1577 1577
intro 19931
intro 19932
mp 1846 19930 19933
intro 19934
dne 19935
spec 1843 0 19936
= 1517 19793
imp 19938 92
all 19939
imp 19940 92
spec 15822 728 15834
mp 15814 19942 1577
= 0 470
refl 319
law 19945
subst 19944 319 8 1577 19946
mp 19900 1577 1577
intro 19948
intro 19949
mp 19903 1577 19950
intro 19951
dne 19952
subst 19812 8 319 19947 19953
mp 19941 19943 19954
mp 1265 19937 19955
= 1517 1503
imp 19957 92
all 19958
imp 19959 92
spec 15822 436 15834
mp 15814 19961 1577
mp 2568 1577 1577
intro 19963
intro 19964
mp 19896 19909 19965
intro 19966
dne 19967
subst 2573 8 319 19947 19968
mp 19960 19962 19969
mp 732 19956 19970
mp 510 19924 19971
subst 19923 319 8 1577 19972
mp 19872 19919 19973
mp 19868 1577 19974
intro 19975
gen 19976
mp 408 19864 19977
intro 19978
dne 19979
mp 19829 1577 19980
intro 19981
gen 19982
mp 19807 19825 19983
intro 19984
dne 19985
mp 756 1577 19986
intro 19987
= 0 752
= 1615 1
subst 19990 1 8 17911 5048
refl 891
law 19992
subst 19989 891 1 19991 19993
subst 432 1 891 19994 17831
mp 756 1577 19995
intro 19996
mp 1029 19988 19997
intro 19998
dne 19999
intro 20000
intro 20001
intro 20002
gen 20003
gen 20004
gen 20005
gen 20006
gen 20007
mp 764 19792 20008
intro 20009
spec 399 0 1577
= 140 206
imp 20012 92
all 20013
spec 211 125 1577
mp 15814 20015 1577
= 161 20
* 161 206
= 20018 233
* 159 206
* 125 206
= 20020 20021
= 159 125
imp 20022 20023
* 1300 206
= 20025 234
= 1300 8
imp 20026 20027
all 20028
spec 242 161 1577
spec 20029 20 20030
spec 20024 0 20031
= 1663 319
* 159 436
= 20034 0
* 597 8
* 1216 20
= 20037 0
subst 20038 159 747 2508 1577
* 8 2480
= 0 20037
* 2480 8
* 3099 20
= 20043 0
* 125 893
* 140 742
= 20046 0
* 898 140
spec 1653 140 1654
* 161 140
= 20034 2492
refl 20050
law 20052
subst 20051 161 898 1636 20053
= 0 20034
spec 1665 140 1671
subst 20055 20050 20045 20056 20053
subst 20047 20050 20048 20054 20057
subst 20047 20048 20040 20049 20058
* 125 470
* 140 1087
= 20061 472
refl 20060
law 20063
subst 20062 470 893 2836 20064
spec 3481 8 3482
subst 20044 20060 20045 20065 20066
subst 20044 20045 20040 20059 20067
= 20037 3177
refl 20036
law 20070
subst 20069 597 2480 2516 20071
subst 20038 20042 20040 20068 20072
subst 20041 20036 20040 20073 20071
subst 20035 20048 20040 20049 20054
subst 20035 20040 20036 20074 20075
subst 20035 20036 747 20039 20076
subst 20033 140 206 1577 20077
mp 20019 20032 20078
mp 20017 1577 20079
intro 20080
gen 20081
mp 20014 20016 20082
intro 20083
dne 20084
mp 429 20011 20085
intro 20086
mp 401 1577 20087
intro 20088
gen 20089
mp 708 1577 20090
intro 20091
dne 20092
intro 20093
intro 20094
gen 20095
gen 20096
gen 20097
mp 719 20010 20098
intro 20099
= 2498 159
imp 20101 92
all 20102
imp 20103 92
spec 20102 0 1577
= 20036 0
* 140 161
= 20107 472
refl 1623
law 20109
subst 20108 73 8 1577 20110
* 0 752
= 0 20107
= 20107 0
* 125 3177
* 140 898
= 20116 0
* 0 539
= 3654 62
refl 20118
law 20120
subst 20119 539 752 1646 20121
* 1615 20
* 893 0
* 8 472
= 20124 20125
spec 88 125 3170
spec 20126 20 20127
* 319 20
* 470 125
= 20130 1615
spec 1634 0 1635
refl 20129
law 20133
subst 20131 319 1615 20132 20134
= 0 20130
spec 1626 20 19750
subst 20136 20129 20115 20137 20134
subst 20117 20129 20123 20135 20138
subst 20117 20123 20118 20128 20139
subst 20117 20118 20112 20122 20140
subst 20108 73 3177 19714 20110
subst 20114 20115 20112 20141 20142
subst 20113 1623 20112 20143 20110
= 20042 0
* 20 1615
= 20045 0
* 3177 125
* 898 0
* 8 319
= 20149 20150
spec 88 20 3170
spec 20151 125 20152
* 73 125
= 20050 1613
refl 20154
law 20156
subst 20155 73 3177 19714 20157
= 0 20050
spec 1627 0 1628
spec 1606 125 20160
subst 20159 20154 20146 20161 20157
subst 20147 20154 20148 20158 20162
subst 20147 20148 20112 20153 20163
= 20060 319
refl 1602
law 20166
subst 20165 319 1615 20132 20167
spec 2488 0 2489
subst 20145 1602 20146 20168 20169
subst 20145 20146 20112 20164 20170
= 20036 67
refl 705
law 20173
subst 20172 539 752 1646 20174
subst 20106 1601 20112 20171 20175
subst 20106 20112 1623 20144 20176
subst 20106 1623 161 20111 20177
mp 706 20105 20178
intro 20179
mp 20104 1577 20180
intro 20181
gen 20182
mp 431 1577 20183
intro 20184
dne 20185
intro 20186
gen 20187
gen 20188
gen 20189
mp 713 20100 20190
intro 20191
imp 19204 92
= 439 125
imp 20194 92
all 20195
imp 20196 92
= 1625 20
spec 20195 62 1577
* 436 72
= 20200 0
* 1087 8
= 20202 0
= 20202 67
refl 1517
law 20205
subst 20204 470 125 1577 20206
subst 20203 319 20 1577 20207
= 0 20202
spec 3262 0 3263
subst 20209 1517 1625 20210 20206
subst 20201 1517 20 20208 20211
mp 20198 20199 20212
intro 20213
mp 20197 1577 20214
intro 20215
gen 20216
mp 400 1577 20217
intro 20218
dne 20219
mp 20193 1577 20220
intro 20221
gen 20222
mp 400 1577 20223
intro 20224
dne 20225
intro 20226
intro 20227
gen 20228
gen 20229
gen 20230
mp 704 20192 20231
intro 20232
imp 510 376
all 20234
imp 20235 92
imp 252 20236
imp 20237 92
imp 20238 92
imp 375 20239
imp 20240 92
imp 20241 92
all 20242
imp 20243 92
imp 19517 20244
= 28 140
imp 20246 92
all 20247
imp 20248 92
imp 20249 693
all 20250
spec 696 8 1577
spec 20251 8 20252
spec 20245 0 20253
mp 19513 20254 19551
gen 20255
gen 20256
mp 699 20233 20257
intro 20258
= 28 275
imp 20260 92
all 20261
imp 20262 92
imp 20263 693
all 20264
all 20265
imp 696 20266
all 20267
= 28 1
imp 20269 92
all 20270
imp 20271 92
imp 20272 693
all 20273
all 20274
ind 696
imp 371 253
all 20277
imp 20278 92
imp 95 20279
imp 20280 92
imp 20281 92
imp 252 20282
imp 20283 92
spec 691 0 1577
= 73 20
imp 20286 92
all 20287
imp 20288 92
imp 371 371
imp 252 20290
all 20291
imp 20292 92
imp 20289 20293
imp 20294 92
imp 20295 92
imp 432 20296
imp 20297 92
spec 247 8 1577
mp 20272 20299 1577
subst 338 8 1 20300 17910
spec 261 0 1577
subst 20298 1 8 20301 20302
mp 20284 20285 20303
intro 20304
intro 20305
gen 20306
gen 20307
mp 20275 20276 20308
imp 312 6674
= 320 20
imp 20311 92
all 20312
imp 20313 92
imp 20314 92
imp 297 20315
imp 20316 92
imp 318 20317
imp 20318 92
imp 20310 20319
imp 20320 92
imp 20321 92
all 20322
spec 363 0 1577
spec 362 8 20324
imp 680 92
all 20326
imp 20327 92
imp 527 92
all 20329
= 28 436
imp 20331 92
all 20332
imp 20333 92
imp 20334 693
imp 3853 693
all 20336
spec 20337 0 1577
spec 20335 20 20338
= 10 570
imp 20340 92
all 20341
imp 20342 92
spec 366 0 1577
spec 365 125 20344
= 126 570
imp 20346 92
all 20347
imp 20348 92
imp 6642 199
imp 660 20350
imp 121 3881
imp 1370 20352
all 20353
spec 138 206 1577
spec 20354 20 20355
spec 20351 275 20356
mp 20318 1577 1577
intro 20358
intro 20359
mp 20320 1577 20360
intro 20361
dne 20362
= 1 20
imp 20364 92
= 5 125
imp 20366 92
all 20367
imp 20368 92
spec 17965 20 17966
spec 115 20 1577
mp 20369 20370 20371
subst 204 1 20 1577 6520
mp 312 1577 20373
intro 20374
mp 20365 20372 20375
mp 318 20363 20376
mp 20316 20377 18583
intro 20378
dne 20379
mp 297 20357 20380
mp 20349 20381 1577
mp 20343 20345 20382
mp 3766 20339 20383
imp 732 511
all 20385
imp 20386 92
imp 375 20387
imp 20388 92
imp 20389 92
imp 510 20390
imp 20391 92
imp 20392 92
all 20393
imp 20394 92
spec 20393 0 1577
= 20 125
imp 15815 20397
= 947 140
imp 20399 92
all 20400
imp 20401 92
imp 20402 92
imp 596 20403
imp 20404 92
imp 1299 20405
imp 20406 92
imp 20398 20407
imp 20408 92
imp 732 252
imp 375 20410
all 20411
imp 20412 92
imp 510 20413
imp 20414 92
imp 20415 92
imp 371 20416
imp 20417 92
imp 20418 20392
imp 20409 20419
= 8 140
imp 15823 20421
+ 945 20
= 20423 436
imp 20424 92
all 20425
imp 20426 92
imp 20427 92
imp 3876 20428
imp 20429 92
imp 1295 20430
imp 20431 92
imp 20422 20432
imp 20433 92
imp 1265 252
imp 371 20435
all 20436
imp 20437 92
imp 732 20438
imp 20439 92
imp 20440 92
imp 252 20441
imp 20442 92
imp 1265 20410
all 20444
imp 20445 92
imp 510 20446
imp 20447 92
imp 20448 92
imp 732 20449
imp 20450 92
imp 20443 20451
imp 20434 20452
all 20453
imp 17670 651
= 182 1060
imp 20456 92
all 20457
imp 20458 92
+ 1936 20
= 20460 125
imp 20461 92
all 20462
imp 20463 92
imp 20464 92
imp 20459 20465
imp 20466 92
imp 1957 20467
imp 20468 92
imp 20455 20469
imp 20470 92
imp 1250 252
imp 371 20472
all 20473
imp 20474 92
imp 1265 20475
imp 20476 92
imp 20477 92
imp 252 20478
imp 20479 92
imp 1250 385
all 20481
imp 20482 92
imp 371 20483
imp 20484 92
imp 20485 92
imp 1265 20486
imp 20487 92
imp 20480 20488
imp 20471 20489
all 20490
all 20491
spec 685 125 1577
spec 20492 20 20493
spec 20454 8 20494
spec 20420 0 20495
mp 672 20496 1577
mp 527 20497 1577
mp 680 20396 20498
intro 20499
mp 20395 1577 20500
intro 20501
gen 20502
mp 20330 20384 20503
intro 20504
dne 20505
mp 20328 1577 20506
intro 20507
gen 20508
mp 20323 20325 20509
intro 20510
dne 20511
mp 693 1577 20512
intro 20513
subst 20298 1 8 17911 20302
mp 20284 20285 20515
intro 20516
mp 693 1577 20517
intro 20518
mp 1029 20514 20519
intro 20520
dne 20521
intro 20522
gen 20523
gen 20524
intro 20525
gen 20526
mp 20268 20309 20527
mp 697 20259 20528
intro 20529
imp 510 20410
all 20531
imp 20532 92
imp 510 20533
imp 20534 92
imp 20535 92
imp 375 20536
imp 20537 92
imp 20538 20392
imp 732 376
all 20540
imp 20541 92
imp 252 20542
imp 20543 92
imp 20544 92
imp 510 20545
imp 20546 92
imp 371 20410
all 20548
imp 20549 92
imp 510 20550
imp 20551 92
imp 20552 92
imp 252 20553
imp 20554 92
imp 20547 20555
all 20556
spec 396 20 1577
spec 20557 125 20558
spec 20539 0 20559
+ 140 439
= 448 20561
imp 20562 92
all 20563
imp 20564 92
imp 20565 92
all 20566
imp 20567 92
+ 140 1958
+ 436 945
= 20569 20570
imp 20571 92
all 20572
imp 20573 92
imp 20574 92
all 20575
imp 20576 92
imp 20418 20538
imp 20577 20578
+ 436 1086
+ 125 1936
= 20580 20581
imp 20582 92
all 20583
imp 20584 92
imp 20585 92
all 20586
imp 20587 92
imp 510 20435
all 20589
imp 20590 92
imp 732 20591
imp 20592 92
imp 20593 92
imp 375 20594
imp 20595 92
imp 20596 20443
imp 20588 20597
all 20598
+ 140 1082
+ 125 2953
= 20600 20601
imp 20602 92
all 20603
imp 20604 92
imp 20605 92
all 20606
imp 20607 92
imp 375 20472
all 20609
imp 20610 92
imp 1265 20611
imp 20612 92
imp 20613 92
imp 371 20614
imp 20615 92
imp 20616 20480
imp 20608 20617
all 20618
all 20619
spec 532 125 1577
spec 20620 8 20621
spec 20599 20 20622
spec 20579 0 20623
imp 15815 313
= 18766 140
imp 20626 92
all 20627
imp 20628 92
imp 20629 92
imp 606 20630
imp 20631 92
imp 1299 20632
imp 20633 92
imp 20625 20634
imp 20635 92
+ 20 1958
= 20637 20570
imp 20638 92
all 20639
imp 20640 92
imp 20641 92
all 20642
imp 20643 92
imp 20636 20644
+ 728 319
= 420 20646
imp 20647 92
all 20648
imp 20649 92
imp 20650 92
all 20651
imp 20652 92
imp 18711 20653
all 20654
spec 648 20 1577
spec 20655 125 20656
spec 20645 8 20657
mp 672 20658 1577
mp 20568 20624 20659
mp 527 20660 1577
mp 519 20560 20661
intro 20662
intro 20663
gen 20664
gen 20665
gen 20666
gen 20667
mp 686 20530 20668
intro 20669
imp 9282 92
all 20671
imp 9300 92
all 20673
imp 20674 92
spec 565 20 1577
spec 20675 8 20676
+ 436 472
= 471 20678
imp 20679 92
all 20680
imp 20681 92
imp 20682 92
all 20683
imp 20684 92
spec 20683 0 1577
+ 8 73
+ 125 19443
= 20687 20688
spec 640 1 1577
= 420 0
+ 161 20
= 20692 0
* 125 1
+ 140 20694
= 0 20695
= 20695 0
= 20695 141
refl 20688
law 20699
subst 20698 19443 1 19445 20700
subst 20697 1383 125 5095 20701
subst 20696 20688 125 20702 20700
imp 312 3778
+ 319 20
= 20705 140
imp 20706 92
all 20707
imp 20708 92
imp 20709 92
imp 3806 20710
imp 20711 92
imp 318 20712
imp 20713 92
imp 20704 20714
imp 20715 92
imp 650 337
= 160 436
imp 20718 92
imp 606 20719
imp 20720 92
imp 20721 92
all 20722
imp 20723 92
imp 656 20724
imp 20725 92
imp 20717 20726
imp 20727 92
imp 18744 9272
imp 20728 20729
spec 18780 0 18810
spec 20730 8 20731
mp 9282 20732 1577
mp 20716 20733 1577
subst 20693 125 20688 20703 20734
+ 3177 8
= 0 20692
= 20692 45
refl 348
law 20739
subst 20738 73 3177 19714 20740
subst 20737 348 20736 20741 20740
+ 8 3177
spec 18545 3177 18546
= 420 28
refl 20687
law 20746
subst 20745 73 3177 19714 20747
subst 20691 20743 20736 20744 20748
subst 20691 20736 348 20742 20749
subst 20691 348 20688 20735 20750
mp 20689 20690 20751
intro 20752
mp 642 20686 20753
intro 20754
mp 20685 1577 20755
intro 20756
gen 20757
mp 20672 20677 20758
intro 20759
dne 20760
intro 20761
gen 20762
gen 20763
gen 20764
mp 649 20670 20765
intro 20766
imp 18744 544
imp 18731 20768
imp 656 20769
imp 18777 611
imp 18763 20771
imp 1299 20772
all 20773
imp 18804 92
imp 297 20775
imp 20776 92
imp 18803 20777
imp 18791 20778
imp 318 20779
all 20780
all 20781
spec 630 125 1577
spec 20782 20 20783
spec 20774 8 20784
spec 20770 0 20785
mp 318 20786 20376
mp 551 20787 1577
mp 331 20788 1577
mp 301 20789 18575
intro 20790
dne 20791
mp 299 1577 20792
intro 20793
mp 314 1577 1577
intro 20795
intro 20796
mp 330 1577 20797
intro 20798
dne 20799
mp 312 20800 1577
= 539 0
= 539 3177
subst 20803 20 1 1577 19625
subst 20802 3972 1 5059 20804
subst 18422 72 1 20805 18424
subst 18408 5 0 19005 20806
subst 18408 0 125 20801 20807
mp 299 1577 20808
intro 20809
mp 714 20794 20810
intro 20811
dne 20812
intro 20813
intro 20814
gen 20815
gen 20816
gen 20817
gen 20818
mp 637 20767 20819
intro 20820
mp 548 1577 1577
intro 20822
intro 20823
mp 550 1577 20824
intro 20825
dne 20826
mp 318 20827 1577
= 18407 140
imp 20829 92
imp 660 20830
imp 20831 92
= 661 436
imp 20833 92
all 20834
imp 20835 92
imp 20836 92
imp 660 20837
imp 20838 92
imp 596 20834
imp 20840 92
+ 1216 0
= 20842 728
imp 20843 92
imp 18751 20844
imp 20845 92
imp 651 92
imp 5501 20847
= 182 436
imp 20849 92
all 20850
imp 20851 92
+ 597 8
= 20853 436
imp 20854 92
imp 20852 20855
imp 20856 92
= 592 728
imp 20858 92
all 20859
imp 20860 92
+ 1216 20
= 20862 728
imp 20863 92
imp 20861 20864
imp 20865 92
+ 437 0
= 20867 728
imp 20868 92
imp 18751 20869
imp 20870 92
imp 3825 614
imp 20872 92
imp 20871 20873
imp 20866 20874
= 571 1060
imp 20876 92
all 20877
imp 20878 92
+ 1047 125
= 20880 1060
imp 20881 92
imp 20879 20882
imp 20883 92
= 10 1060
imp 20885 92
all 20886
imp 20887 92
+ 1958 0
= 20889 1060
imp 20890 92
imp 20888 20891
imp 20892 92
imp 5501 92
imp 3838 20894
imp 20895 92
imp 20893 20896
imp 20884 20897
all 20898
= 592 1079
imp 20900 92
all 20901
imp 20902 92
+ 1324 20
= 20904 1079
imp 20905 92
imp 20903 20906
imp 20907 92
= 10 1079
imp 20909 92
all 20910
imp 20911 92
+ 1086 0
= 20913 1079
imp 20914 92
imp 20912 20915
imp 20916 92
imp 11380 614
imp 20918 92
imp 20917 20919
imp 20908 20920
all 20921
all 20922
= 592 1096
imp 20924 92
all 20925
imp 20926 92
* 1079 125
+ 20928 20
= 20929 1096
imp 20930 92
imp 20927 20931
imp 20932 92
= 10 1096
imp 20934 92
all 20935
imp 20936 92
+ 1082 0
= 20938 1096
imp 20939 92
imp 20937 20940
imp 20941 92
imp 20942 616
imp 20933 20943
all 20944
all 20945
all 20946
= 598 1118
imp 20948 92
imp 596 20949
imp 20950 92
= 607 1118
imp 20952 92
imp 606 20953
imp 20954 92
imp 20955 616
imp 20951 20956
all 20957
all 20958
all 20959
all 20960
spec 623 436 1577
spec 20961 140 20962
spec 20947 125 20963
spec 20923 8 20964
spec 20899 0 20965
spec 20875 20 20966
mp 20857 20967 1577
mp 20841 20968 1577
mp 651 1577 1577
intro 20970
intro 20971
mp 20848 20969 20972
intro 20973
dne 20974
subst 20846 8 20 20975 1577
intro 20976
mp 596 1577 1577
mp 20833 20978 1577
intro 20979
mp 20841 20977 20980
mp 602 1577 20981
intro 20982
gen 20983
mp 20835 1577 20984
intro 20985
dne 20986
intro 20987
mp 20836 1577 1577
intro 20989
intro 20990
mp 20838 1577 20991
intro 20992
dne 20993
mp 20836 20988 20994
intro 20995
mp 660 1577 1577
intro 20997
intro 20998
mp 20838 1577 20999
intro 21000
dne 21001
mp 660 20996 21002
intro 21003
imp 650 20421
imp 656 20839
imp 21006 92
imp 21005 21007
mp 21006 1577 1577
intro 21009
intro 21010
mp 21008 1577 21011
intro 21012
dne 21013
mp 656 21014 1577
mp 20839 21004 21015
intro 21016
mp 541 1577 1577
intro 21018
intro 21019
mp 543 1577 21020
intro 21021
dne 21022
mp 541 21017 21023
intro 21024
mp 538 1577 1577
intro 21026
intro 21027
mp 543 1577 21028
intro 21029
dne 21030
mp 538 21025 21031
intro 21032
mp 544 21033 1577
mp 20832 1577 21034
intro 21035
gen 21036
mp 546 20828 21037
intro 21038
dne 21039
intro 21040
intro 21041
intro 21042
gen 21043
gen 21044
gen 21045
gen 21046
mp 631 20821 21047
intro 21048
= 436 206
imp 21050 92
all 21051
spec 268 140 1577
= 263 275
imp 21054 92
all 21055
imp 21056 92
= 263 570
imp 21058 92
all 21059
imp 21060 92
= 571 8
imp 21062 92
all 21063
imp 21064 92
imp 21065 267
imp 21061 21066
spec 19274 181 19275
spec 21067 140 21068
imp 115 273
spec 188 1 1577
spec 21070 20 21071
mp 20369 21072 20371
mp 21057 21069 21073
intro 20978
intro 21075
mp 601 1577 21076
intro 21077
dne 21078
mp 596 21074 21079
mp 1299 21053 21080
= 140 20
imp 612 92
imp 21082 21083
imp 21084 92
= 571 9
imp 21086 92
all 21087
imp 21088 92
* 206 140
+ 21090 125
= 21091 728
imp 21092 92
imp 21089 21093
imp 21094 92
* 206 20
+ 21096 8
= 21097 728
imp 21098 92
imp 186 21099
imp 21100 92
= 11 728
imp 21102 92
all 21103
imp 21104 92
imp 21105 4980
imp 9063 21106
spec 227 140 1577
spec 21107 20 21108
= 592 181
imp 21110 92
all 21111
imp 21112 92
* 9 125
+ 21114 20
= 21115 1060
+ 61 140
= 21117 1060
imp 21118 3766
imp 21116 21119
imp 21113 21120
= 571 275
imp 21122 92
all 21123
imp 21124 92
* 181 8
+ 21126 125
= 21127 1079
* 181 0
+ 21129 436
= 21130 1079
imp 21131 217
imp 21128 21132
imp 21125 21133
all 21134
= 9130 570
imp 21136 92
all 21137
imp 21138 92
+ 18047 140
= 21140 1096
+ 280 20
= 21142 1096
imp 21143 217
imp 21141 21144
imp 21139 21145
all 21146
all 21147
= 578 1118
= 581 1118
imp 21150 217
imp 21149 21151
imp 576 21152
all 21153
all 21154
all 21155
= 578 1129
= 581 1129
imp 21158 217
imp 21157 21159
imp 576 21160
all 21161
all 21162
all 21163
all 21164
spec 590 728 1577
spec 21165 0 21166
spec 21156 8 21167
spec 21148 125 21168
spec 21135 20 21169
spec 21121 140 21170
mp 186 21171 1577
mp 21098 21172 1577
mp 21092 21173 1577
mp 19538 21109 21174
= 9130 181
imp 21176 92
all 21177
imp 21178 92
* 9 436
+ 21180 140
= 21181 1060
+ 61 20
= 21183 1060
imp 21184 21105
imp 21182 21185
imp 21179 21186
= 6699 275
imp 21188 92
all 21189
imp 21190 92
+ 21126 436
= 21192 1079
+ 21129 125
= 21194 1079
imp 21195 217
imp 21193 21196
imp 21191 21197
all 21198
= 6706 570
imp 21200 92
all 21201
imp 21202 92
+ 18047 728
= 21204 1096
imp 21205 21144
imp 21203 21206
all 21207
all 21208
spec 21156 125 21167
spec 21209 8 21210
spec 21199 140 21211
spec 21187 20 21212
mp 21089 21213 1577
mp 21092 21214 1577
mp 21098 21215 1577
mp 9107 21175 21216
mp 21082 1577 21217
+ 21090 8
= 21091 21219
= 17159 45
imp 21221 21082
= 17095 16
imp 21223 3838
all 21224
spec 49 125 1577
spec 21225 8 21226
spec 21222 21090 21227
= 21181 0
= 21115 21183
refl 140
law 21231
subst 18764 140 20 21217 21232
refl 21097
law 21234
subst 21230 20 140 21233 21235
= 0 21115
subst 21237 21097 728 1577 21235
subst 4707 21097 21219 21236 21238
subst 21229 728 21219 21239 1577
mp 21220 21228 21240
mp 612 21218 21241
intro 21242
intro 21243
mp 21098 1577 1577
intro 21245
intro 21246
mp 21100 1577 21247
intro 21248
dne 21249
mp 21098 21244 21250
intro 21251
mp 186 1577 1577
intro 21253
intro 21254
mp 21100 1577 21255
intro 21256
dne 21257
mp 186 21252 21258
intro 21259
+ 1615 20
= 21261 1060
imp 21262 92
imp 3881 21263
imp 21264 92
subst 21265 436 206 1577 1577
mp 21101 21260 21266
intro 21267
mp 21092 1577 1577
intro 21269
intro 21270
mp 21094 1577 21271
intro 21272
dne 21273
mp 21092 21268 21274
intro 21275
mp 21089 1577 1577
intro 21277
intro 21278
mp 21094 1577 21279
intro 21280
dne 21281
mp 21089 21276 21282
intro 21283
+ 2492 140
= 21285 1060
imp 21286 92
imp 18387 21287
imp 21288 92
subst 21289 436 206 1577 1577
mp 21095 21284 21290
mp 21085 1577 21291
intro 21292
gen 21293
mp 21052 21081 21294
intro 21295
dne 21296
intro 21297
intro 21298
gen 21299
gen 21300
gen 21301
gen 21302
gen 21303
gen 21304
mp 624 21049 21305
intro 21306
* 572 20
+ 21308 140
s 21309
+ 21310 0
= 21311 21309
imp 21312 92
all 21313
imp 21314 92
spec 194 578 1577
* 572 8
+ 21317 125
+ 21318 0
= 21319 21309
imp 21320 92
all 21321
imp 21322 92
= 21311 21318
imp 21324 92
all 21325
imp 21326 92
* 6698 125
+ 21328 436
s 21329
+ 21330 0
+ 18305 140
= 21331 21332
imp 21333 92
all 21334
imp 21335 92
+ 21332 0
= 21337 8
imp 21338 92
all 21339
imp 21340 92
= 21331 8
imp 21342 92
all 21343
imp 21344 92
imp 21341 21345
imp 21336 21346
* 6705 140
+ 21348 728
s 21349
+ 21350 0
= 21351 20
imp 21352 92
all 21353
imp 21354 92
= 21351 8
imp 21356 92
all 21357
imp 21358 92
imp 121 21359
imp 21355 21360
all 21361
s 578
spec 138 21363 1577
spec 21362 581 21364
spec 21347 578 21365
+ 21308 572
+ 21367 0
= 21368 21318
imp 21369 92
all 21370
imp 21371 92
= 21311 21367
imp 21373 92
all 21374
imp 21375 92
+ 21328 6698
= 21331 21377
imp 21378 92
all 21379
imp 21380 92
+ 21377 0
= 21382 8
imp 21383 92
all 21384
imp 21385 92
imp 21386 21345
imp 21381 21387
+ 577 570
spec 21362 21389 21364
spec 21388 581 21390
+ 21308 570
+ 21392 0
= 21393 21367
imp 21394 92
all 21395
imp 21396 92
= 21311 21392
imp 21398 92
all 21399
imp 21400 92
+ 21328 572
= 21331 21402
imp 21403 92
all 21404
imp 21405 92
+ 21402 0
= 21407 8
imp 21408 92
all 21409
imp 21410 92
imp 21411 21345
imp 21406 21412
+ 577 275
spec 21362 21414 21364
spec 21413 21389 21415
= 21363 21414
= 21310 0
imp 21418 21345
spec 123 21363 1577
spec 21419 21414 21420
= 0 21392
addS 577 125
law 21423
refl 21414
law 21425
subst 21422 21414 21363 21424 21426
mp 21417 21421 21427
mp 21401 21416 21428
+ 21308 0
= 21430 21308
imp 21431 92
all 21432
imp 21433 92
+ 21328 0
= 21435 21328
imp 21436 92
all 21437
imp 21438 92
+ 21328 8
= 21407 21440
imp 21441 92
all 21442
imp 21443 92
imp 18387 21444
imp 21439 21445
+ 21348 0
= 21447 21348
imp 21448 92
all 21449
imp 21450 92
+ 21348 20
+ 21452 0
+ 21348 8
= 21453 21454
imp 21455 92
all 21456
imp 21457 92
imp 121 21458
imp 21451 21459
all 21460
* 6763 436
+ 21462 0
= 21463 125
imp 21464 92
all 21465
imp 21466 92
+ 21462 20
+ 21468 0
= 21469 148
imp 21470 92
all 21471
imp 21472 92
imp 121 21473
imp 21467 21474
all 21475
all 21476
spec 157 577 1577
spec 21477 577 21478
spec 21461 275 21479
spec 21446 570 21480
spec 110 577 1577
mp 21434 21481 21482
mp 576 21483 1577
mp 21397 21429 21484
mp 21376 21391 21485
+ 21317 0
= 21487 21318
imp 21488 92
all 21489
imp 21490 92
= 21368 21317
imp 21492 92
all 21493
imp 21494 92
= 21382 18305
imp 21496 92
all 21497
imp 21498 92
= 18306 8
imp 21500 92
all 21501
imp 21502 92
imp 21503 21386
imp 21499 21504
+ 21348 6705
+ 21506 0
= 21507 20
imp 21508 92
all 21509
imp 21510 92
= 21507 8
imp 21512 92
all 21513
imp 21514 92
imp 121 21515
imp 21511 21516
all 21517
spec 138 21389 1577
spec 21518 580 21519
spec 21505 581 21520
* 572 181
+ 21522 0
= 21523 21317
imp 21524 92
all 21525
imp 21526 92
= 21368 21522
imp 21528 92
all 21529
imp 21530 92
* 6698 275
= 21382 21532
imp 21533 92
all 21534
imp 21535 92
+ 21532 0
= 21537 8
imp 21538 92
all 21539
imp 21540 92
imp 21541 21386
imp 21536 21542
* 570 9
spec 21518 21544 21519
spec 21543 580 21545
= 21389 21544
= 21367 0
imp 21548 21386
spec 123 21389 1577
spec 21549 21544 21550
= 0 21522
mulS 570 8
law 21553
refl 21544
law 21555
subst 21552 21544 21389 21554 21556
mp 21547 21551 21557
mp 21531 21546 21558
= 9130 572
imp 21560 92
all 21561
imp 21562 92
= 6699 6698
imp 21564 92
all 21565
imp 21566 92
* 6698 8
= 21537 21568
imp 21569 92
all 21570
imp 21571 92
imp 3881 21572
imp 21567 21573
= 6706 6705
imp 21575 92
all 21576
imp 21577 92
* 6705 8
= 18319 21579
imp 21580 92
all 21581
imp 21582 92
imp 121 21583
imp 21578 21584
all 21585
+ 6763 0
= 21587 125
imp 21588 92
all 21589
imp 21590 92
* 6763 20
+ 21592 0
= 21593 161
imp 21594 92
all 21595
imp 21596 92
imp 121 21597
imp 21591 21598
all 21599
all 21600
spec 170 570 1577
spec 21601 570 21602
spec 21586 9 21603
spec 21574 0 21604
spec 110 570 1577
mp 21563 21605 21606
mp 199 21607 1577
mp 21527 21559 21608
mp 21495 21521 21609
= 581 581
spec 21489 20 1577
refl 581
law 21613
mp 21611 21612 21614
intro 21615
mp 21491 21610 21616
mp 21372 21486 21617
mp 21327 21366 21618
= 581 578
= 21318 0
imp 21621 21341
spec 123 581 1577
spec 21622 578 21623
= 0 21309
refl 578
law 21626
subst 21625 578 436 1577 21627
subst 21621 436 578 21628 1577
mp 21620 21624 21629
mp 21323 21619 21630
mp 21315 21316 21631
intro 21632
mp 199 21633 18346
intro 21634
dne 21635
intro 21636
intro 21637
intro 21638
gen 21639
gen 21640
gen 21641
gen 21642
gen 21643
gen 21644
mp 591 21307 21645
intro 21646
imp 6674 92
spec 223 0 1577
spec 222 8 21649
imp 134 92
imp 21651 3886
spec 219 8 1577
spec 21652 0 21653
mp 213 21654 1577
mp 217 21650 21655
spec 19500 0 19501
subst 6674 0 8 1577 6676
mp 117 21657 21658
mp 121 1577 21659
intro 21660
mp 21648 21656 21661
intro 21662
gen 21663
gen 21664
mp 569 21647 21665
intro 21666
= 298 140
imp 21668 92
imp 297 21669
imp 21670 92
imp 21671 92
all 21672
imp 21673 92
imp 21674 92
all 21675
imp 21676 92
imp 267 21677
spec 310 8 1577
spec 21678 0 21679
mp 267 21680 17981
imp 20672 92
imp 650 204
imp 611 92
all 21684
imp 21685 92
imp 656 21686
imp 21687 92
imp 21683 21688
imp 21689 92
imp 21690 92
all 21691
imp 21692 92
spec 21691 8 1577
imp 544 18731
imp 611 18763
all 21696
imp 20777 18791
all 21698
all 21699
spec 555 125 1577
spec 21700 20 21701
spec 21697 8 21702
spec 21695 0 21703
mp 302 21704 1577
mp 551 21694 21705
intro 21706
mp 21693 1577 21707
intro 21708
gen 21709
mp 304 1577 21710
intro 21711
dne 21712
mp 21682 1577 21713
intro 21714
gen 21715
mp 307 21681 21716
intro 21717
dne 21718
mp 564 1577 21719
intro 21720
imp 204 6514
* 8 1
+ 21723 0
= 21724 20
imp 21725 92
imp 347 21726
imp 21727 92
imp 21728 92
all 21729
imp 21730 92
imp 267 21731
imp 21732 92
imp 21722 21733
imp 21734 92
spec 562 1 1577
intro 6520
mp 21722 1577 21737
spec 15838 0 15839
mp 267 21739 1577
mp 5888 21740 19366
intro 21741
dne 21742
intro 21743
mp 21732 21738 21744
intro 21745
mp 21735 21736 21746
intro 21747
mp 564 1577 21748
intro 21749
mp 205 21721 21750
intro 21751
dne 21752
gen 21753
gen 21754
mp 566 21667 21755
intro 21756
spec 15838 20 15839
= 263 181
imp 21759 92
all 21760
imp 21761 92
imp 199 267
imp 21762 21763
spec 19274 206 19275
spec 21764 20 21765
spec 21070 0 21071
mp 115 21767 17976
mp 273 21766 21768
mp 297 21769 18586
mp 318 21758 21770
mp 20364 21771 17928
intro 21772
dne 21773
intro 21774
mp 534 1577 21775
spec 545 0 1577
mp 302 21777 1577
intro 21778
intro 21779
mp 548 21776 21780
intro 21781
intro 21782
gen 21783
gen 21784
gen 21785
gen 21786
mp 556 21757 21787
intro 21788
+ 125 72
+ 1 73
= 21790 21791
imp 21792 92
all 21793
imp 21794 92
imp 21795 92
all 21796
imp 21797 92
spec 434 0 1577
spec 433 8 21799
+ 140 72
= 21801 21791
imp 21802 92
all 21803
imp 21804 92
imp 21805 92
all 21806
imp 21807 92
+ 140 73
= 21790 21809
imp 21810 92
all 21811
imp 21812 92
imp 21813 92
all 21814
imp 21815 92
+ 140 161
+ 436 319
= 21817 21818
imp 21819 92
all 21820
imp 21821 92
imp 21822 92
all 21823
imp 21824 92
+ 436 161
+ 20 319
= 21826 21827
imp 21828 92
all 21829
imp 21830 92
imp 21831 92
all 21832
imp 21833 92
= 21817 21827
imp 21835 92
all 21836
imp 21837 92
imp 21838 92
all 21839
imp 21840 92
imp 21834 21841
imp 21825 21842
+ 436 470
= 21844 482
imp 21845 92
all 21846
imp 21847 92
imp 21848 92
all 21849
imp 21850 92
= 21844 473
imp 21852 92
all 21853
imp 21854 92
imp 21855 92
all 21856
imp 21857 92
imp 480 21858
imp 21851 21859
all 21860
spec 468 0 1577
spec 467 8 21862
spec 21861 20 21863
spec 21843 1 21864
+ 125 73
= 21801 21866
imp 21867 92
all 21868
imp 21869 92
imp 21870 92
all 21871
imp 21872 92
= 420 21818
imp 21874 92
all 21875
imp 21876 92
imp 21877 92
all 21878
imp 21879 92
imp 21834 21880
spec 492 0 1577
spec 491 20 21882
spec 21881 8 21883
+ 436 1958
+ 20 945
= 21885 21886
imp 21887 92
all 21888
imp 21889 92
imp 21890 92
all 21891
imp 21892 92
imp 21893 21834
imp 1687 21894
= 319 728
imp 21896 92
all 21897
imp 21898 92
+ 125 1086
+ 20 1936
= 21900 21901
imp 21902 92
all 21903
imp 21904 92
imp 21905 92
all 21906
imp 21907 92
imp 21908 480
imp 21899 21909
all 21910
spec 502 0 1577
spec 501 125 21912
spec 21911 20 21913
spec 21895 8 21914
mp 516 1577 1577
intro 21916
intro 21917
mp 518 1577 21918
intro 21919
dne 21920
mp 515 21921 1704
intro 21922
dne 21923
mp 375 21915 21924
mp 447 21925 1577
mp 21873 21884 21926
mp 21816 21865 21927
spec 505 0 1577
spec 504 20 21929
mp 518 1577 17820
intro 21931
dne 21932
mp 371 21930 21933
mp 21808 21928 21934
mp 21798 21800 21935
mp 252 1577 21936
mp 375 1577 21924
imp 510 1711
all 21939
imp 21940 92
imp 1687 21941
imp 21942 92
imp 21943 92
imp 877 21944
mp 21943 1577 1577
intro 21946
intro 21947
mp 21945 1577 21948
intro 21949
dne 21950
mp 21940 1577 1577
intro 21952
intro 21953
mp 21942 21951 21954
intro 21955
dne 21956
spec 21939 0 21957
+ 436 72
= 21959 21791
imp 21960 92
all 21961
imp 21962 92
imp 21963 92
all 21964
imp 21965 92
spec 433 125 21799
= 21959 21809
imp 21968 92
all 21969
imp 21970 92
imp 21971 92
all 21972
imp 21973 92
+ 728 161
= 21975 21818
imp 21976 92
all 21977
imp 21978 92
imp 21979 92
all 21980
imp 21981 92
= 21975 21827
imp 21983 92
all 21984
imp 21985 92
imp 21986 92
all 21987
imp 21988 92
imp 21834 21989
imp 21982 21990
+ 1060 470
= 21992 482
imp 21993 92
all 21994
imp 21995 92
imp 21996 92
all 21997
imp 21998 92
= 21992 473
imp 22000 92
all 22001
imp 22002 92
imp 22003 92
all 22004
imp 22005 92
imp 480 22006
imp 21999 22007
all 22008
spec 467 125 21862
spec 22009 20 22010
spec 21991 1 22011
+ 436 73
= 21801 22013
imp 22014 92
all 22015
imp 22016 92
imp 22017 92
all 22018
imp 22019 92
spec 21881 125 21883
= 20580 21901
imp 22022 92
all 22023
imp 22024 92
imp 22025 92
all 22026
imp 22027 92
imp 22028 21834
imp 19047 22029
+ 125 1082
+ 20 2953
= 22031 22032
imp 22033 92
all 22034
imp 22035 92
imp 22036 92
all 22037
imp 22038 92
imp 22039 480
imp 19140 22040
all 22041
spec 501 140 21912
spec 22042 20 22043
spec 22030 125 22044
mp 510 22045 1577
+ 140 945
= 21885 22047
imp 22048 92
all 22049
imp 22050 92
imp 22051 92
all 22052
imp 22053 92
+ 728 1086
= 22055 21901
imp 22056 92
all 22057
imp 22058 92
imp 22059 92
all 22060
imp 22061 92
+ 20 1086
+ 728 1936
= 22063 22064
imp 22065 92
all 22066
imp 22067 92
imp 22068 92
all 22069
imp 22070 92
imp 22062 22071
+ 20 1082
= 22073 20601
imp 22074 92
all 22075
imp 22076 92
imp 22077 92
all 22078
imp 22079 92
imp 22039 22080
all 22081
spec 492 140 1577
spec 22082 125 22083
spec 22072 20 22084
mp 22054 22085 1577
mp 20577 22046 22086
mp 22020 22021 22087
mp 21974 22012 22088
mp 371 21930 1577
mp 21808 22089 22090
mp 21966 21967 22091
mp 375 21958 22092
mp 510 22093 1577
intro 22094
intro 22095
gen 22096
mp 521 21938 22097
intro 22098
mp 524 21937 22099
intro 22100
intro 22101
intro 22102
gen 22103
gen 22104
gen 22105
gen 22106
mp 533 21789 22107
intro 22108
+ 1 472
= 471 22110
imp 22111 92
all 22112
imp 22113 92
imp 22114 92
all 22115
imp 22116 92
+ 20 20694
= 22118 421
imp 22119 92
all 22120
imp 22121 92
spec 22115 1 1577
+ 8 19443
= 22124 21791
spec 22120 0 1577
= 22118 0
+ 1 161
= 0 22128
= 22128 0
+ 1 3177
spec 6 3177 1577
= 22128 5
refl 21791
law 22134
subst 22133 73 3177 19714 22135
subst 22130 22131 3177 22132 22136
subst 22129 21791 3177 22137 22135
subst 19436 3177 21791 22138 19714
subst 613 73 21791 22139 19452
= 22118 28
refl 22124
law 22142
subst 22141 19443 1 19445 22143
subst 22127 5591 8 5593 22144
subst 22127 8 21791 22140 22145
mp 22125 22126 22146
intro 22147
mp 22122 22123 22148
intro 22149
mp 22117 1577 22150
intro 22151
gen 22152
mp 431 1577 22153
intro 22154
dne 22155
intro 22156
gen 22157
gen 22158
mp 506 22109 22159
intro 22160
+ 125 945
= 20569 22162
imp 22163 92
all 22164
imp 22165 92
imp 22166 92
all 22167
imp 22168 92
+ 140 1936
= 20580 22170
imp 22171 92
all 22172
imp 22173 92
imp 22174 92
all 22175
imp 22176 92
+ 728 1082
+ 436 2953
= 22178 22179
imp 22180 92
all 22181
imp 22182 92
imp 22183 92
all 22184
imp 22185 92
* 1060 539
+ 436 22187
= 22188 22170
imp 22189 92
all 22190
imp 22191 92
spec 22184 72 1577
* 728 72
+ 140 22194
* 728 73
+ 125 22196
= 22195 22197
spec 22190 73 1577
= 22188 0
* 1083 8
+ 140 22201
* 1814 20
+ 436 22203
= 22204 0
+ 436 1083
= 22206 0
= 20569 0
+ 125 15825
* 1814 8
+ 140 22210
= 22211 0
+ 3275 125
* 1060 161
+ 140 22214
= 0 22215
= 22215 0
+ 125 3275
spec 18260 3275 18261
= 22215 141
= 22214 0
* 728 3177
* 1060 898
= 22223 0
* 0 1083
* 8 1814
= 22226 62
refl 22225
law 22228
subst 22227 1083 3241 16467 22229
* 2821 20
* 16910 0
* 8 1936
= 22232 22233
spec 88 728 3170
spec 22234 20 22235
* 945 20
* 1086 125
= 22238 1615
refl 22237
law 22240
subst 22239 945 2821 18891 22241
= 0 22238
spec 16805 0 16806
spec 3314 20 22244
subst 22243 22237 22222 22245 22241
subst 22224 22237 22231 22242 22246
subst 22224 22231 22225 22236 22247
subst 22224 22225 3275 22230 22248
= 22214 1936
refl 22196
law 22251
subst 22250 73 3177 19714 22252
subst 22221 22222 3275 22249 22253
refl 22197
law 22255
subst 22220 22196 3275 22254 22256
subst 22217 22218 22213 22219 22257
subst 22216 22197 22213 22258 22256
= 22211 141
= 22210 0
* 3241 0
* 16500 8
= 22263 0
* 20 2821
* 125 16910
= 22266 0
* 3177 728
spec 20151 728 20152
* 73 728
* 161 1060
= 22271 16464
refl 22270
law 22273
subst 22272 73 3177 19714 22274
= 0 22271
spec 1606 728 20160
subst 22276 22270 22265 22277 22274
subst 22267 22270 22268 22275 22278
subst 22267 22268 3275 22269 22279
* 20 945
* 125 1086
= 22282 319
refl 22281
law 22284
subst 22283 945 2821 18891 22285
spec 16789 0 16790
subst 22264 22281 22265 22286 22287
subst 22264 22265 3275 22280 22288
= 22210 67
refl 15825
law 22291
subst 22290 1083 3241 16467 22292
subst 22261 22262 3275 22289 22293
refl 22209
law 22295
subst 22260 15825 3275 22294 22296
subst 22212 22218 22213 22219 22297
subst 22212 22213 22197 22259 22298
+ 140 67
= 20569 22300
= 0 1814
refl 1083
law 22303
subst 22302 1083 436 1577 22304
refl 440
law 22306
subst 22301 436 1083 22305 22307
subst 22208 22209 22197 22299 22308
subst 22207 440 22197 22309 1577
+ 436 3177
= 22204 22311
refl 22202
law 22313
subst 22312 1083 436 1577 22314
subst 22205 438 22197 22310 22315
+ 3242 140
= 0 22204
+ 140 3242
spec 18872 3242 18873
= 22204 6643
= 22203 0
* 3241 8
* 16500 20
= 22324 0
* 20 3065
* 125 18860
= 22327 0
* 891 728
spec 1603 728 1609
* 72 728
* 539 1060
= 22332 16464
refl 22331
law 22334
subst 22333 72 891 1618 22335
= 0 22332
spec 1624 728 1629
subst 22337 22331 22326 22338 22335
subst 22328 22331 22329 22336 22339
subst 22328 22329 3242 22330 22340
* 20 1958
* 125 1767
= 22343 319
spec 16465 8 16466
refl 22342
law 22346
subst 22344 1958 3065 22345 22347
spec 16789 8 16790
subst 22325 22342 22326 22348 22349
subst 22325 22326 3242 22341 22350
= 22203 3177
refl 22201
law 22353
subst 22352 1083 3241 16467 22354
subst 22322 22323 3242 22351 22355
subst 22321 22201 3242 22356 22314
subst 22205 22319 22317 22320 22357
subst 22318 22202 22317 22358 22314
= 22188 6643
= 22187 0
* 1060 752
= 22362 0
* 20 1814
= 22364 73
refl 3293
law 22366
subst 22365 1083 3241 16467 22367
* 3065 20
* 18860 0
* 20 1936
= 22370 22371
spec 1607 728 1608
spec 22372 20 22373
* 1767 125
= 22375 1615
refl 3306
law 22377
subst 22376 1958 3065 22345 22378
= 0 22375
* 1767 0
* 1060 73
= 22381 22382
spec 16805 8 16806
spec 22383 20 22384
subst 22380 3306 3288 22385 22378
subst 22363 3306 22369 22379 22386
subst 22363 22369 3293 22374 22387
subst 22363 3293 3242 22368 22388
= 22187 1936
refl 22194
law 22391
subst 22390 72 891 1618 22392
subst 22361 3288 3242 22389 22393
refl 22195
law 22395
subst 22360 22194 3242 22394 22396
subst 22200 22319 22317 22320 22397
subst 22200 22317 22202 22359 22398
subst 22200 22202 22197 22316 22399
mp 22198 22199 22400
intro 22401
mp 22192 22193 22402
intro 22403
mp 22186 1577 22404
intro 22405
gen 22406
mp 443 1577 22407
intro 22408
dne 22409
mp 22177 1577 22410
intro 22411
gen 22412
mp 446 1577 22413
intro 22414
dne 22415
mp 22169 1577 22416
intro 22417
gen 22418
mp 496 1577 22419
intro 22420
dne 22421
intro 22422
intro 22423
gen 22424
gen 22425
gen 22426
gen 22427
mp 503 22161 22428
intro 22429
spec 20575 0 1577
= 473 471
spec 20563 8 1577
+ 140 1087
= 0 22434
refl 471
law 22436
subst 22435 471 473 1577 22437
mp 22432 22433 22438
intro 22439
mp 20565 22431 22440
intro 22441
mp 20577 1577 22442
intro 22443
gen 22444
mp 476 1577 22445
intro 22446
dne 22447
mp 20568 1577 22448
intro 22449
gen 22450
mp 479 1577 22451
intro 22452
dne 22453
intro 22454
gen 22455
gen 22456
gen 22457
mp 493 22430 22458
intro 22459
= 21885 22162
imp 22461 92
all 22462
imp 22463 92
imp 22464 92
all 22465
imp 22466 92
= 22055 22170
imp 22468 92
all 22469
imp 22470 92
imp 22471 92
all 22472
imp 22473 92
+ 1060 1082
= 22475 22179
imp 22476 92
all 22477
imp 22478 92
imp 22479 92
all 22480
imp 22481 92
+ 1079 16933
+ 728 1124
= 22483 22484
imp 22485 92
all 22486
imp 22487 92
imp 22488 92
all 22489
imp 22490 92
* 1079 146
+ 1060 22492
= 22493 22179
imp 22494 92
all 22495
imp 22496 92
spec 22489 148 1577
* 1060 148
+ 728 22499
* 1060 28
+ 140 22501
= 22500 22502
spec 22495 28 1577
= 22493 0
+ 728 1814
+ 22506 1086
+ 1060 2756
+ 22508 1447
= 22509 0
+ 436 1767
+ 22511 1086
+ 728 20928
+ 22513 1447
= 22514 0
+ 20580 1767
+ 728 1447
+ 22517 20928
= 22518 0
+ 22170 1767
+ 436 1082
+ 22521 20928
= 22522 0
+ 18860 140
+ 16464 22524
* 1079 148
+ 436 22526
= 0 22527
= 22527 0
+ 16464 18860
+ 140 22530
* 125 1079
+ 16897 22532
+ 436 22533
= 22534 0
+ 140 18860
+ 16464 22536
+ 436 22532
+ 16897 22538
+ 16897 0
= 22539 22540
spec 18872 18860 18873
refl 22537
law 22543
subst 22541 22536 22524 22542 22544
+ 436 22540
+ 16897 6643
= 22546 22547
spec 18948 16464 18949
spec 22548 18860 22549
subst 22535 22537 22525 22545 22550
= 22527 6643
= 22526 0
* 1060 45
* 1079 9615
= 22555 0
+ 1936 1767
+ 1082 20928
= 22558 0
+ 16464 1767
+ 16897 20928
= 22561 22540
spec 16923 20 16924
refl 22560
law 22564
subst 22562 1767 18860 22563 22565
+ 0 20928
= 22558 22567
spec 16923 0 16924
refl 22557
law 22570
subst 22568 1936 16464 22569 22571
subst 22559 22560 22530 22566 22572
* 1079 11
+ 1082 2953
= 22574 22575
* 1096 11
+ 16933 1124
= 22577 22578
all 22579
spec 77 1060 1577
spec 22580 0 22581
spec 22576 20 22582
subst 22556 22557 22530 22573 22583
= 22526 2953
spec 18520 0 18521
refl 22501
law 22587
subst 22585 28 45 22586 22588
subst 22553 22554 22530 22584 22589
refl 22502
law 22591
subst 22552 22501 22530 22590 22592
subst 22529 22531 22525 22551 22593
subst 22528 22502 22525 22594 22592
+ 16464 140
+ 22596 18860
+ 16897 436
+ 22598 22532
= 22599 0
+ 22598 0
= 22601 22547
+ 16900 8
+ 22603 0
+ 16900 11
= 22604 22605
all 22606
spec 26 16464 1577
spec 22607 140 22608
spec 22602 18860 22609
subst 22600 22537 22525 22545 22610
+ 22596 1767
+ 22598 20928
= 22613 22601
refl 22612
law 22615
subst 22614 1767 18860 22563 22616
= 22522 22567
= 22521 0
+ 140 16464
spec 18872 16464 18873
= 22521 6643
refl 22170
law 22623
subst 22622 1936 16464 22569 22624
subst 22619 22620 22596 22621 22625
refl 22520
law 22627
subst 22618 22170 22596 22626 22628
subst 22523 22612 22597 22617 22629
subst 22523 22597 22525 22611 22630
subst 22523 22525 22502 22595 22631
= 22518 22567
refl 22516
law 22634
subst 22633 20580 22170 1577 22635
subst 22519 22520 22502 22632 22636
+ 18860 436
+ 16910 22638
= 0 22518
+ 18915 18860
+ 16912 728
+ 22642 22532
= 22643 0
+ 436 18860
+ 16910 22645
+ 728 22532
+ 16912 22647
= 22648 17125
+ 0 728
= 3854 22650
spec 18 436 1577
spec 22651 18860 22652
refl 22646
law 22654
subst 22649 22645 22638 22653 22655
+ 22642 0
+ 16912 3854
= 22657 22658
spec 17091 436 17092
spec 22659 18860 22660
subst 22644 22646 22639 22656 22661
+ 18915 1767
+ 22642 20928
= 22664 22657
refl 22663
law 22666
subst 22665 1767 18860 22563 22667
= 22517 0
+ 436 16910
spec 22651 16910 22652
= 22517 3854
refl 20580
law 22673
subst 22672 1086 16910 16925 22674
subst 22669 22670 18915 22671 22675
subst 22633 20580 18915 22676 22635
subst 22519 22663 22641 22668 22677
subst 22519 22641 22639 22662 22678
subst 22640 22516 22639 22679 22635
+ 22638 16910
+ 22532 728
+ 22682 16912
= 22683 0
+ 18860 18915
+ 22532 17125
+ 22532 0
+ 16912 22687
= 22686 22688
* 140 1096
+ 22690 11
+ 22690 0
+ 8 22692
= 22691 22693
all 22694
spec 37 18860 1577
spec 22695 16910 22696
spec 22689 436 22697
+ 18860 22670
+ 728 16912
+ 22532 22700
= 22701 22687
refl 22699
law 22703
subst 22702 22670 18915 22671 22704
+ 22682 0
+ 22532 3854
= 22706 22707
+ 22690 8
+ 22709 0
= 22710 22691
all 22711
spec 26 18860 1577
spec 22712 436 22713
spec 22708 16910 22714
subst 22684 22699 22685 22705 22715
subst 22684 22685 22639 22698 22716
+ 22638 1086
+ 22682 1447
= 22719 22706
refl 22718
law 22721
subst 22720 1086 16910 16925 22722
= 22514 17109
= 22513 0
= 22513 3854
refl 22511
law 22727
subst 22726 1767 18860 22563 22728
subst 22725 22645 22638 22653 22729
refl 22512
law 22731
subst 22724 22511 22638 22730 22732
subst 22515 22718 22681 22723 22733
subst 22515 22681 22639 22717 22734
subst 22515 22639 22516 22680 22735
subst 22515 22516 22502 22637 22736
= 22509 17109
refl 22507
law 22739
subst 22738 22506 22511 1577 22740
subst 22510 22512 22502 22737 22741
+ 16500 728
+ 16910 22743
= 0 22509
+ 22743 16910
* 140 1079
+ 22747 1060
+ 22748 16912
= 22749 0
+ 16910 728
+ 16500 22751
+ 22747 17125
+ 22747 0
+ 16912 22754
= 22753 22755
* 436 1096
+ 22757 11
+ 22757 0
+ 8 22759
= 22758 22760
all 22761
spec 37 16500 1577
spec 22762 16910 22763
spec 22756 728 22764
+ 728 16910
+ 16500 22766
+ 1060 16912
+ 22747 22768
= 22769 22754
spec 16491 16910 16492
refl 22767
law 22772
subst 22770 22766 22751 22771 22773
+ 22748 0
+ 22747 3859
= 22775 22776
+ 22757 8
+ 22778 0
= 22779 22758
all 22780
spec 26 16500 1577
spec 22781 728 22782
spec 22777 16910 22783
subst 22750 22767 22752 22774 22784
subst 22750 22752 22744 22765 22785
+ 22743 1086
+ 22748 1447
= 22788 22775
refl 22787
law 22790
subst 22789 1086 16910 16925 22791
= 22508 0
+ 728 16500
spec 16491 16500 16492
= 22508 3859
spec 16923 125 16924
refl 22506
law 22798
subst 22796 1814 16500 22797 22799
subst 22793 22794 22743 22795 22800
subst 22738 22506 22743 22801 22740
subst 22510 22787 22746 22792 22802
subst 22510 22746 22744 22786 22803
subst 22745 22507 22744 22804 22740
+ 16910 16500
+ 728 22806
+ 16912 22747
+ 1060 22808
= 22809 0
+ 16910 22794
+ 1060 22747
+ 16912 22812
= 22813 17125
refl 22811
law 22815
subst 22814 22794 22743 22795 22816
+ 1060 17125
+ 16912 3859
= 22818 22819
+ 1079 11
+ 1079 0
+ 8 22822
= 22821 22823
all 22824
spec 37 728 1577
spec 22825 16910 22826
spec 22820 16500 22827
subst 22810 22811 22744 22817 22828
= 22493 3859
= 22492 0
* 1060 9615
* 1079 1382
= 22833 0
+ 1086 1814
+ 1447 2756
= 22836 0
+ 16910 1814
+ 16912 2756
= 22839 17125
refl 22838
law 22841
subst 22840 1814 16500 22797 22842
+ 0 2756
= 22836 22844
refl 22835
law 22846
subst 22845 1086 16910 16925 22847
subst 22837 22838 22806 22843 22848
* 1079 28
+ 1447 2953
= 22850 22851
spec 22580 8 22581
spec 22852 125 22853
subst 22834 22835 22806 22849 22854
= 22492 2953
spec 18260 8 18261
refl 22499
law 22858
subst 22856 148 9615 22857 22859
subst 22831 22832 22806 22855 22860
refl 22500
law 22862
subst 22830 22499 22806 22861 22863
subst 22505 22807 22744 22829 22864
subst 22505 22744 22507 22805 22865
subst 22505 22507 22502 22742 22866
mp 22503 22504 22867
intro 22868
mp 22497 22498 22869
intro 22870
mp 22491 1577 22871
intro 22872
gen 22873
mp 22173 1577 22874
intro 22875
dne 22876
mp 22482 1577 22877
intro 22878
gen 22879
mp 22176 1577 22880
intro 22881
dne 22882
mp 22474 1577 22883
intro 22884
gen 22885
mp 443 1577 22886
intro 22887
dne 22888
mp 22467 1577 22889
intro 22890
gen 22891
mp 446 1577 22892
intro 22893
dne 22894
intro 22895
intro 22896
gen 22897
gen 22898
gen 22899
gen 22900
mp 469 22460 22901
intro 22902
+ 125 159
= 472 22904
imp 22905 92
all 22906
imp 22907 92
= 472 159
imp 22909 92
all 22910
imp 22911 92
= 439 1388
imp 22913 92
all 22914
imp 22915 92
imp 22916 19043
imp 19573 22917
= 945 21
imp 22919 92
all 22920
imp 22921 92
= 945 20
imp 22923 92
all 22924
imp 22925 92
imp 22922 22926
imp 19051 22927
all 22928
spec 418 125 1577
spec 22929 20 22930
spec 22918 161 22931
= 161 161
spec 22910 8 1577
mp 22933 22934 16414
intro 22935
mp 22912 22932 22936
= 319 420
spec 22906 0 1577
= 470 0
= 0 22904
refl 420
law 22942
subst 22941 420 421 1577 22943
+ 1 470
= 0 22945
= 22945 0
+ 1 1615
spec 6 1615 1577
= 22945 5
refl 421
law 22951
subst 22950 319 1615 20132 22952
subst 22947 22948 1615 22949 22953
subst 22946 421 1615 22954 22952
subst 22940 1615 421 22955 20132
subst 22940 421 420 22944 22956
mp 22938 22939 22957
intro 22958
mp 22908 22937 22959
mp 497 1577 22960
intro 22961
gen 22962
mp 424 1577 22963
intro 22964
dne 22965
mp 401 1577 22966
intro 22967
gen 22968
mp 427 1577 22969
intro 22970
dne 22971
intro 22972
gen 22973
gen 22974
mp 435 22903 22975
intro 22976
= 319 11498
imp 22978 92
all 22979
imp 22980 92
= 472 21
imp 22982 92
all 22983
imp 22984 92
imp 22985 19063
imp 20193 22986
= 439 21
imp 22988 92
all 22989
imp 22990 92
imp 22991 19573
imp 19878 22992
all 22993
spec 413 20 1577
spec 22994 0 22995
spec 22987 8 22996
mp 409 22997 1577
spec 18545 0 18546
subst 19063 11 16 22999 1577
mp 22981 22998 23000
intro 23001
intro 23002
gen 23003
gen 23004
gen 23005
mp 419 22977 23006
intro 23007
+ 943 0
= 23009 140
imp 23010 92
all 23011
imp 23012 92
spec 105 140 1577
subst 19051 1 20 17928 23014
intro 23015
= 126 1
imp 23017 92
all 23018
imp 23019 92
spec 247 20 1577
+ 11505 0
= 23022 7592
imp 23023 92
all 23024
imp 23025 92
+ 1388 0
= 23027 5585
imp 23028 92
all 23029
imp 23030 92
= 141 1
imp 23032 92
all 23033
imp 23034 92
imp 23031 23035
+ 1415 0
= 23037 21
imp 23038 92
all 23039
imp 23040 92
imp 23041 19420
all 23042
spec 179 20 1577
spec 23043 1 23044
spec 23036 125 23045
= 23009 7592
imp 23047 92
all 23048
imp 23049 92
= 23022 943
imp 23051 92
all 23052
imp 23053 92
+ 11529 0
= 23055 1055
imp 23056 92
all 23057
imp 23058 92
+ 1055 0
= 23060 8
imp 23061 92
all 23062
imp 23063 92
= 23055 8
imp 23065 92
all 23066
imp 23067 92
imp 23064 23068
imp 23059 23069
+ 11562 0
= 23071 20
imp 23072 92
all 23073
imp 23074 92
= 23071 8
imp 23076 92
all 23077
imp 23078 92
imp 121 23079
imp 23075 23080
all 23081
spec 138 11616 1577
spec 23082 924 23083
spec 23070 1387 23084
= 11616 924
imp 12570 23068
spec 123 11616 1577
spec 23087 924 23088
= 0 943
spec 18260 20 18261
subst 23090 924 11616 23091 19028
mp 23086 23089 23092
mp 23054 23085 23093
= 141 7592
imp 23095 92
all 23096
imp 23097 92
= 23060 436
imp 23099 92
all 23100
imp 23101 92
imp 6647 23064
imp 23102 23103
+ 941 0
= 23105 20
imp 23106 92
all 23107
imp 23108 92
= 23105 8
imp 23110 92
all 23111
imp 23112 92
imp 121 23113
imp 23109 23114
all 23115
spec 138 924 1577
spec 23116 125 23117
spec 23104 1387 23118
mp 23013 23119 1577
= 125 1387
spec 6671 1387 6672
= 0 7592
refl 1387
law 23124
subst 23123 1387 125 5081 23125
mp 23121 23122 23126
mp 23098 23120 23127
mp 23050 23094 23128
mp 23026 23046 23129
mp 23020 23021 23130
mp 312 23016 23131
intro 23132
= 20867 140
imp 23134 92
all 23135
imp 23136 92
= 23009 437
imp 23138 92
all 23139
imp 23140 92
= 23060 1083
imp 23142 92
all 23143
imp 23144 92
+ 1083 0
= 23146 8
imp 23147 92
all 23148
imp 23149 92
imp 23150 23064
imp 23145 23151
spec 23116 472 23117
spec 23152 125 23153
= 924 472
imp 10273 23064
spec 123 924 1577
spec 23156 472 23157
= 0 437
refl 472
law 23160
subst 23159 472 924 1577 23161
mp 23155 23158 23162
mp 23141 23154 23163
= 18752 140
imp 23165 92
all 23166
imp 23167 92
= 20867 1087
imp 23169 92
all 23170
imp 23171 92
= 23146 3429
imp 23173 92
all 23174
imp 23175 92
+ 3429 0
= 23177 8
imp 23178 92
all 23179
imp 23180 92
imp 23181 23150
imp 23176 23182
+ 1814 0
= 23184 20
imp 23185 92
all 23186
imp 23187 92
= 23184 8
imp 23189 92
all 23190
imp 23191 92
imp 121 23192
imp 23188 23193
all 23194
spec 138 472 1577
spec 23195 470 23196
spec 23183 125 23197
= 6643 436
imp 23199 92
all 23200
imp 23201 92
= 3854 728
imp 23203 92
all 23204
imp 23205 92
= 23146 1958
imp 23207 92
all 23208
imp 23209 92
imp 121 23210
imp 23206 23211
= 3859 1060
imp 23213 92
all 23214
imp 23215 92
+ 1767 0
= 23217 1086
imp 23218 92
all 23219
imp 23220 92
imp 121 23221
imp 23216 23222
all 23223
= 22822 125
imp 23225 92
all 23226
imp 23227 92
+ 1447 0
= 23229 161
imp 23230 92
all 23231
imp 23232 92
imp 121 23233
imp 23228 23234
all 23235
all 23236
spec 170 140 1577
spec 23237 140 23238
spec 23224 0 23239
spec 23212 8 23240
spec 110 140 1577
mp 23202 23241 23242
mp 217 23243 21655
mp 23172 23198 23244
= 470 125
= 1087 0
imp 23247 23181
spec 123 470 1577
spec 23248 125 23249
mp 23246 23250 1577
mp 23168 23245 23251
mp 23137 23164 23252
mp 23013 23133 23253
mp 20197 1577 23254
intro 23255
= 945 140
imp 23257 92
all 23258
imp 23259 92
spec 23258 0 1577
= 20561 943
+ 0 1958
= 23263 17159
= 1958 140
imp 23264 23265
+ 0 1767
= 23267 16
= 1767 8
imp 23268 23269
all 23270
spec 49 439 1577
spec 23271 125 23272
spec 23266 140 23273
= 21885 0
+ 3429 1958
= 23276 0
* 728 148
= 23278 0
= 23278 945
refl 19225
law 23281
subst 23280 28 8 1577 23282
subst 23279 437 943 1577 23283
= 0 23278
* 728 126
+ 3429 945
= 23286 23287
* 1060 11
+ 1086 1936
= 23289 23290
all 23291
spec 77 436 1577
spec 23292 20 23293
spec 23288 0 23294
subst 23285 19225 19226 23295 23282
subst 23277 19225 943 23284 23296
= 21885 23263
= 0 3429
refl 1087
law 23300
subst 23299 1087 140 1577 23301
refl 20561
law 23303
subst 23298 140 1087 23302 23304
subst 23275 19226 943 23297 23305
mp 23262 23274 23306
mp 20194 23261 23307
intro 23308
mp 23260 1577 23309
intro 23310
gen 23311
mp 120 1577 23312
intro 23313
dne 23314
mp 20197 1577 23315
intro 23316
mp 213 23256 23317
intro 23318
dne 23319
mp 20197 1577 23320
intro 23321
gen 23322
mp 19200 1577 23323
intro 23324
dne 23325
mp 20193 1577 23326
intro 23327
gen 23328
mp 400 1577 23329
intro 23330
dne 23331
intro 23332
intro 23333
gen 23334
gen 23335
gen 23336
mp 414 23008 23337
intro 23338
mp 381 1577 1577
intro 23340
intro 23341
mp 383 1577 23342
intro 23343
dne 23344
mp 380 23345 17767
intro 23346
dne 23347
mp 252 1577 23348
mp 383 1577 17820
intro 23350
dne 23351
mp 371 1577 23352
mp 884 1577 1577
intro 23354
intro 23355
mp 886 19105 23356
intro 23357
dne 23358
spec 883 0 23359
mp 375 23360 1577
mp 371 23361 1577
intro 23362
intro 23363
gen 23364
mp 387 23353 23365
intro 23366
mp 390 23349 23367
intro 23368
intro 23369
gen 23370
gen 23371
gen 23372
mp 397 23339 23373
intro 23374
+ 18548 0
= 23376 9199
imp 23377 92
all 23378
imp 23379 92
= 23027 21
imp 23381 92
all 23382
imp 23383 92
imp 23384 19492
all 23385
spec 179 8 1577
spec 23386 0 23387
spec 177 54 23388
= 182 9199
imp 23390 92
all 23391
imp 23392 92
= 23376 181
imp 23394 92
all 23395
imp 23396 92
+ 18259 0
= 23398 275
imp 23399 92
all 23400
imp 23401 92
= 23398 8
imp 23403 92
all 23404
imp 23405 92
imp 3881 23406
imp 23402 23407
+ 18263 0
= 23409 20
imp 23410 92
all 23411
imp 23412 92
= 23409 8
imp 23414 92
all 23415
imp 23416 92
imp 121 23417
imp 23413 23418
all 23419
spec 138 9199 1577
spec 23420 9 23421
spec 23408 9196 23422
= 9199 9
imp 18550 23406
spec 123 9199 1577
spec 23425 9 23426
= 0 181
refl 9
law 23429
subst 23428 9 5231 18561 23430
subst 18550 5231 9 23431 18547
mp 23424 23427 23432
mp 23397 23423 23433
= 10 9199
imp 23435 92
all 23436
imp 23437 92
imp 199 3881
imp 21113 23439
= 571 20
imp 23441 92
all 23442
imp 23443 92
imp 121 21065
imp 23444 23445
all 23446
spec 138 9 1577
spec 23447 206 23448
spec 23440 9196 23449
mp 186 23450 1577
= 206 9196
imp 9195 199
spec 123 206 1577
spec 23453 9196 23454
subst 9200 9196 263 9198 9212
subst 9195 263 9196 23456 9214
mp 23452 23455 23457
mp 23438 23451 23458
mp 23393 23434 23459
mp 23380 23389 23460
intro 23461
gen 23462
gen 23463
mp 367 23375 23464
intro 23465
imp 18699 92
imp 18744 92
all 23468
imp 23469 92
spec 23468 0 1577
imp 544 18744
imp 611 18777
all 23473
imp 20777 18803
all 23475
all 23476
spec 335 125 1577
spec 23477 20 23478
spec 23474 8 23479
spec 23472 0 23480
mp 302 23481 1577
mp 331 23471 23482
intro 23483
mp 23470 1577 23484
intro 23485
gen 23486
mp 304 1577 23487
intro 23488
dne 23489
mp 23467 1577 23490
intro 23491
gen 23492
mp 307 21681 23493
intro 23494
dne 23495
mp 362 1577 23496
intro 23497
= 8 8
imp 204 23499
+ 62 20
= 23501 20
imp 23502 92
all 23503
imp 23504 92
imp 23505 92
imp 199 23506
imp 23507 92
imp 267 23508
imp 23509 92
imp 23500 23510
imp 23511 92
spec 360 8 1577
intro 17910
mp 23500 1577 23514
mp 23509 23515 21744
intro 23516
mp 23512 23513 23517
intro 23518
mp 362 1577 23519
intro 23520
mp 205 23498 23521
intro 23522
dne 23523
gen 23524
gen 23525
mp 364 23466 23526
intro 23527
mp 314 1577 21775
mp 297 1577 18586
spec 322 8 1577
mp 299 23531 18578
intro 23532
mp 324 23530 23533
intro 23534
intro 23535
mp 328 23529 23536
intro 23537
intro 23538
gen 23539
gen 23540
gen 23541
gen 23542
mp 336 23528 23543
intro 23544
spec 268 0 1577
mp 267 23546 1577
imp 9278 92
all 23548
imp 23549 92
imp 9296 92
all 23551
imp 23552 92
subst 338 8 206 1577 17910
= 10 181
imp 23555 92
all 23556
imp 23557 92
+ 21129 8
= 23559 140
imp 23560 92
all 23561
imp 23562 92
imp 23563 92
imp 23558 23564
imp 23565 92
imp 23566 92
all 23567
spec 292 0 1577
spec 291 20 23569
+ 18047 0
= 23571 436
imp 23572 92
imp 20343 23573
imp 23574 92
imp 23575 92
all 23576
imp 23577 92
imp 23578 92
all 23579
imp 23580 92
= 10 572
imp 23582 92
all 23583
imp 23584 92
+ 577 0
= 23586 728
imp 23587 92
imp 23585 23588
imp 23589 92
imp 23590 92
all 23591
imp 23592 92
imp 23593 92
all 23594
imp 23595 92
spec 23594 0 1577
= 182 275
imp 23598 92
all 23599
imp 23600 92
imp 23601 23561
imp 23602 92
spec 23576 8 1577
mp 23601 1577 1577
mp 23560 23605 1577
intro 23606
mp 23603 23604 23607
intro 23608
mp 23578 23597 23609
intro 23610
mp 23596 1577 23611
intro 23612
gen 23613
mp 23562 1577 23614
intro 23615
dne 23616
intro 23617
mp 23563 1577 1577
intro 23619
intro 23620
mp 23565 1577 23621
intro 23622
dne 23623
mp 23563 23618 23624
intro 23625
mp 23558 1577 1577
intro 23627
intro 23628
mp 23565 1577 23629
intro 23630
dne 23631
mp 23558 23626 23632
intro 23633
mp 23566 23634 1577
mp 23581 1577 23635
intro 23636
gen 23637
mp 23568 23570 23638
intro 23639
dne 23640
subst 23553 206 8 23554 23641
mp 23550 1577 23642
intro 23643
gen 23644
mp 209 23547 23645
intro 23646
dne 23647
intro 23648
gen 23649
gen 23650
mp 311 23545 23651
intro 23652
= 281 181
imp 23654 92
all 23655
imp 23656 92
imp 23657 92
imp 279 23658
imp 23659 92
imp 23660 92
all 23661
imp 23662 92
imp 291 23663
all 23664
= 23559 1
imp 23666 92
all 23667
imp 23668 92
imp 23669 92
imp 23558 23670
imp 23671 92
imp 23672 92
all 23673
imp 23674 92
ind 291
+ 61 1
= 23677 1
imp 23678 92
all 23679
imp 23680 92
imp 23681 92
imp 273 23682
imp 23683 92
spec 23673 1 1577
spec 273 0 1577
mp 273 1577 23686
* 206 1
+ 23688 1
= 23689 1
spec 23679 1 1577
* 9 1
+ 23692 1
= 23693 0
mul0 206
law 23695
add0 23688
law 23697
subst 23694 23688 1 23696 23698
mp 23690 23691 23699
intro 23700
mp 23681 23687 23701
intro 23702
mp 23684 23685 23703
intro 23704
mp 23675 23676 23705
+ 580 8
= 23707 275
imp 23708 92
all 23709
imp 23710 92
imp 23711 92
imp 20343 23712
imp 23713 92
imp 23714 92
all 23715
imp 23716 92
mp 285 1577 1577
intro 23718
intro 23719
mp 287 1577 23720
intro 23721
dne 23722
* 572 0
+ 23724 8
= 23725 570
imp 23726 92
all 23727
imp 23728 92
imp 23729 92
imp 23585 23730
imp 23731 92
imp 23732 92
all 23733
imp 23734 92
= 9 275
imp 23736 92
s 181
+ 23738 0
= 23739 570
imp 23740 92
all 23741
imp 23742 92
+ 580 181
= 23744 275
imp 23745 92
all 23746
imp 23747 92
imp 23748 92
imp 23743 23749
imp 23750 92
spec 23733 9 1577
= 182 570
imp 23753 92
all 23754
imp 23755 92
imp 4376 92
s 275
+ 23758 0
= 23759 8
imp 23760 92
all 23761
imp 23762 92
imp 23757 23763
imp 3881 23764
spec 223 9 1577
spec 23765 275 23766
mp 23756 23767 1577
mp 23737 23768 1577
mp 23743 1577 23769
+ 280 9
= 23771 181
spec 23746 0 1577
+ 577 181
= 23774 0
s 281
+ 577 20
s 23777
= 23778 206
refl 23776
law 23780
subst 23779 281 20 1577 23781
addS 280 8
law 23783
subst 23775 23776 181 23782 23784
mp 23772 23773 23785
intro 23786
mp 23748 23770 23787
intro 23788
mp 23751 23752 23789
intro 23790
mp 23735 1577 23791
intro 23792
+ 580 1
= 23794 275
imp 23795 92
all 23796
imp 23797 92
imp 23798 92
imp 21061 23799
imp 23800 92
spec 23733 1 1577
spec 273 125 1577
mp 21061 1577 23803
* 275 206
+ 23805 1
= 23806 181
spec 23796 206 1577
+ 21544 1
= 23809 0
+ 280 275
= 21389 0
+ 67 0
+ 67 181
= 23813 23814
= 0 570
subst 23428 9 275 1577 23430
subst 23816 275 9 23817 18432
+ 61 9
refl 23819
law 23820
subst 23815 9 275 23818 23821
subst 23812 23771 181 23785 23822
mulS 275 0
law 23824
add0 23805
law 23826
subst 23810 23805 23811 23825 23827
subst 23810 23811 181 23823 23828
mp 23807 23808 23829
intro 23830
mp 23798 23804 23831
intro 23832
mp 23801 23802 23833
intro 23834
mp 23735 1577 23835
intro 23836
mp 23737 23793 23837
intro 23838
dne 23839
mp 23735 1577 23840
intro 23841
gen 23842
mp 284 23723 23843
intro 23844
dne 23845
intro 23846
mp 279 1577 1577
intro 23848
intro 23849
mp 287 1577 23850
intro 23851
dne 23852
mp 279 23847 23853
mp 23717 1577 23854
intro 23855
gen 23856
mp 290 1577 23857
intro 23858
dne 23859
intro 23860
gen 23861
mp 23665 23706 23862
gen 23863
mp 293 23653 23864
intro 23865
gen 21768
mp 274 23866 23867
intro 23868
spec 211 0 1577
mp 205 23870 21742
intro 23871
gen 23872
mp 269 23869 23873
intro 23874
mp 105 1577 17831
spec 95 0 1577
mp 95 1577 23877
intro 1577
intro 23879
gen 23880
mp 255 23878 23881
intro 23882
mp 258 23876 23883
intro 23884
gen 23885
mp 262 23875 23886
intro 23887
spec 227 0 1577
spec 226 1 23889
mp 246 23890 1577
mp 115 23891 17976
intro 23892
gen 23893
mp 248 23888 23894
intro 23895
imp 130 92
= 234 233
= 233 20021
imp 23899 20397
imp 6657 23900
= 20021 234
imp 23902 612
imp 19492 23903
all 23904
spec 239 8 1577
spec 23905 20 23906
spec 23901 0 23907
imp 6642 92
imp 23909 3766
spec 219 20 1577
spec 23910 8 23911
mp 23897 23912 1577
mp 690 23908 23913
= 0 9283
refl 233
law 23916
subst 23915 233 234 1577 23917
mp 23898 23914 23918
subst 338 8 20 23919 17910
mp 40 1577 23920
intro 23921
= 20021 233
= 125 20
imp 23923 23924
imp 145 23925
* 140 206
= 23927 234
imp 23928 3825
imp 19420 23929
all 23930
spec 239 20 1577
spec 23931 8 23932
spec 23926 0 23933
mp 130 23934 1577
mp 235 23935 1577
mp 40 1577 23936
intro 23937
mp 23897 23922 23938
intro 23939
dne 23940
intro 23941
gen 23942
gen 23943
gen 23944
mp 243 23896 23945
intro 23946
= 9257 1
= 140 141
= 0 7610
refl 1383
law 23951
subst 23950 1383 125 5095 23952
subst 23949 1 0 19366 23953
subst 4975 126 20 1577 23954
intro 23955
= 23813 1
= 18416 1
imp 23958 204
spec 231 67 1577
spec 23959 0 23960
+ 891 8
= 23962 0
* 8 181
= 0 23964
mulS 0 8
law 23966
refl 9257
law 23968
subst 23965 9257 23813 23967 23969
subst 23963 9257 1 1577 23970
mp 23957 23961 23971
mp 204 23956 23972
intro 23973
+ 9283 9257
+ 9283 1
= 23975 23976
+ 0 23964
= 23978 2
= 23964 1
imp 23979 23980
* 20 275
+ 0 23982
= 23983 16
= 23982 8
imp 23984 23985
all 23986
spec 49 9257 1577
spec 23987 1 23988
spec 23981 9283 23989
* 140 181
+ 23991 23964
= 23992 0
* 126 9
* 1388 181
= 23995 0
+ 23991 1
= 0 23997
add0 9283
law 23999
refl 23976
law 24001
subst 23998 23976 9283 24000 24002
= 0 23991
refl 9283
law 24005
subst 24004 9283 981 1577 24006
subst 18515 9283 23976 24003 24007
* 0 181
= 23995 24009
refl 23994
law 24011
subst 24010 126 20 1577 24012
subst 23996 981 23976 24008 24013
+ 898 125
+ 67 24015
+ 0 24016
= 0 23995
* 3950 5231
* 3901 5232
= 24020 0
+ 0 67
+ 24022 24015
+ 8 891
+ 24024 0
+ 8 18416
= 24025 24026
spec 26 0 1577
spec 25 67 24028
spec 24027 24015 24029
* 0 5231
* 125 5231
+ 24031 24032
* 8 5232
* 140 5232
+ 24034 24035
= 24036 0
+ 24022 24032
+ 24024 24035
= 24039 24025
= 24035 0
+ 125 898
spec 18260 898 18261
+ 15850 161
+ 15809 159
= 24045 0
+ 125 161
+ 140 159
= 24048 141
refl 24047
law 24050
subst 24049 161 898 1636 24051
= 24045 18240
refl 24044
law 24054
subst 24053 15850 125 15852 24055
subst 24046 24047 24042 24052 24056
* 140 263
+ 15809 472
= 24058 24059
* 436 11
+ 437 439
= 24061 24062
all 24063
spec 77 125 1577
spec 24064 54 24065
spec 24060 8 24066
subst 24041 24044 24042 24057 24067
subst 24041 24042 24015 24043 24068
refl 24038
law 24070
subst 24040 24032 24015 24069 24071
+ 0 24035
= 24036 24073
= 24034 0
+ 55 67
+ 3597 891
= 24077 18409
spec 56 0 1577
refl 24076
law 24080
subst 24078 55 0 24079 24081
* 8 263
+ 3597 62
= 24083 24084
spec 77 0 1577
spec 76 54 24086
spec 24085 8 24087
subst 24075 24076 24022 24082 24088
refl 24033
law 24090
subst 24074 24031 24022 24089 24091
subst 24037 24038 24023 24072 24092
* 3901 0
+ 62 472
= 24094 24095
spec 83 0 1577
spec 82 125 24097
spec 24096 5231 24098
subst 24021 24033 24023 24093 24099
subst 24021 24023 24017 24030 24100
* 3950 9
* 3901 181
= 24103 24094
refl 24102
law 24105
subst 24104 9 5231 18561 24106
spec 18260 0 18261
subst 24010 126 3950 24108 24012
subst 23996 24102 24019 24107 24109
subst 23996 24019 24017 24101 24110
subst 24018 23994 24017 24111 24012
+ 24015 24022
+ 747 140
+ 24114 24024
= 24115 0
+ 67 125
+ 0 24117
+ 898 24118
+ 891 140
+ 8 24120
+ 747 24121
= 24122 0
+ 898 24117
+ 0 24124
+ 747 24120
+ 8 24126
= 24127 11
+ 747 18416
+ 891 18085
= 24129 24130
+ 1498 11
+ 1498 0
+ 8 24133
= 24132 24134
all 24135
spec 37 898 1577
spec 24136 67 24137
spec 24131 125 24138
refl 24125
law 24140
subst 24128 24124 24016 24139 24141
+ 747 11
+ 8 18085
= 24143 24144
spec 24136 0 24137
spec 24145 24117 24146
subst 24123 24125 24017 24142 24147
+ 125 24022
+ 898 24149
+ 140 24024
+ 747 24151
= 24152 18085
= 24151 0
+ 125 67
+ 0 24155
+ 140 891
+ 8 24157
= 24158 11
spec 18260 67 18261
refl 24156
law 24161
subst 24159 24155 24117 24160 24162
+ 140 11
+ 8 141
= 24164 24165
+ 436 11
+ 8 6643
= 24167 24168
all 24169
spec 37 125 1577
spec 24170 0 24171
spec 24166 67 24172
subst 24154 24156 24118 24163 24173
refl 24150
law 24175
subst 24153 24149 24118 24174 24176
+ 24114 0
+ 747 141
= 24178 24179
+ 1498 8
+ 24181 0
= 24182 24132
all 24183
spec 26 898 1577
spec 24184 125 24185
spec 24180 24022 24186
subst 24116 24150 24119 24177 24187
subst 24116 24119 24017 24148 24188
+ 24015 9257
+ 24114 23964
= 24191 24178
= 23964 0
= 23964 62
subst 24194 9 5231 18561 23969
subst 24193 24031 24022 24089 24195
refl 24190
law 24197
subst 24192 9257 24022 24196 24198
= 23992 23978
= 23991 0
= 23991 472
subst 24202 9 5231 18561 24006
subst 24201 24032 24015 24069 24203
refl 23975
law 24205
subst 24200 9283 24015 24204 24206
subst 23993 24190 24113 24199 24207
subst 23993 24113 24017 24189 24208
subst 23993 24017 23994 24112 24209
subst 23993 23994 23976 24014 24210
mp 23977 23990 24211
mp 23948 23974 24212
mp 23924 1577 24213
intro 24214
gen 24215
mp 129 1577 24216
intro 24217
dne 24218
intro 24219
intro 24220
gen 24221
gen 24222
gen 24223
mp 240 23947 24224
intro 24225
+ 8 206
= 24227 1
= 206 1
imp 24228 24229
imp 230 24230
all 24231
= 2 1
imp 24233 6514
ind 230
mp 24234 24235 21737
= 12 1
nz 11
law 24238
s 21
= 24240 0
+ 20 9
= 0 24242
addS 8 0
law 24244
refl 24227
law 24246
subst 24243 24227 12 24245 24247
subst 24241 24227 1 1577 24248
mp 24237 24239 24249
intro 24250
dne 24251
intro 24252
intro 24253
gen 24254
mp 24232 24236 24255
gen 24256
mp 232 24226 24257
intro 24258
= 182 20
imp 24260 92
all 24261
imp 24262 92
spec 194 8 1577
spec 23447 0 23448
spec 20353 8 24265
imp 614 3881
imp 134 24267
spec 223 8 1577
spec 24268 0 24269
mp 121 24270 1577
mp 200 24271 1577
mp 199 24266 24272
mp 217 24273 1577
mp 24263 24264 24274
intro 24275
dne 24276
intro 24277
intro 24278
gen 24279
gen 24280
mp 228 24259 24281
intro 24282
mp 205 23870 1577
spec 966 0 1577
+ 570 8
= 24286 0
= 0 146
refl 148
law 24289
subst 24288 148 20 1577 24290
subst 313 20 148 24291 17927
= 24286 141
+ 54 3950
+ 125 206
+ 140 9
= 0 24296
= 24296 0
+ 125 263
+ 140 5231
= 24300 0
+ 54 126
+ 54 1388
= 24303 263
refl 24302
law 24305
subst 24304 126 3950 24108 24306
+ 140 263
+ 54 141
= 24308 24309
spec 24170 54 24171
spec 24310 0 24311
subst 24301 24302 24294 24307 24312
= 24296 141
refl 24295
law 24315
subst 24314 206 263 9214 24316
subst 24298 24299 24294 24313 24317
subst 24297 24295 24294 24318 24316
+ 5471 0
+ 18228 8
= 24321 0
+ 18228 0
= 24323 24309
+ 54 11
= 9338 24325
all 24326
spec 26 54 1577
spec 24327 125 24328
spec 24324 0 24329
subst 24322 24302 24294 24307 24330
= 24286 16
refl 592
law 24333
subst 24332 275 5471 18277 24334
subst 24287 24320 24294 24331 24335
subst 24287 24294 24295 24319 24336
subst 24293 206 8 23554 24337
subst 24287 148 20 24292 24338
mp 1367 24285 24339
intro 24340
mp 968 1577 24341
intro 24342
gen 24343
mp 209 24284 24344
intro 24345
dne 24346
mp 1370 1577 24347
intro 24348
= 125 126
= 0 1383
refl 7549
law 24352
subst 24351 7549 20 7551 24353
subst 24350 1 0 19366 24354
subst 5501 28 8 1577 24355
mp 40 1577 24356
intro 24357
dne 24358
mp 1370 1577 24359
intro 24360
mp 205 24349 24361
intro 24362
dne 24363
mp 1370 1577 24364
intro 24365
gen 24366
mp 120 1577 24367
intro 24368
dne 24369
intro 24370
intro 24371
gen 24372
gen 24373
mp 224 24283 24374
intro 24375
= 11 181
imp 24377 92
all 24378
imp 24379 92
imp 991 24380
all 24381
imp 219 24382
all 24383
imp 115 92
imp 24385 246
all 24386
ind 219
mp 115 1577 17976
intro 24389
dne 24390
intro 24391
gen 24392
mp 24387 24388 24393
= 11 570
imp 24395 92
all 24396
imp 24397 92
spec 188 0 1577
spec 187 20 24399
spec 23910 0 1577
imp 6642 21089
spec 188 20 1577
spec 24402 0 24403
mp 134 24404 1577
subst 21065 206 8 23554 24405
mp 1370 1577 24406
intro 24407
mp 21651 24401 24408
mp 3886 24400 24409
subst 24398 206 8 23554 24410
mp 20263 1577 24411
intro 24412
gen 24413
mp 209 24284 24414
intro 24415
dne 24416
mp 24380 1577 24417
intro 24418
= 11 275
imp 24420 92
all 24421
imp 24422 92
spec 115 9 1577
subst 24423 1 0 19366 24424
mp 24380 1577 24425
intro 24426
mp 205 24419 24427
intro 24428
dne 24429
intro 24430
gen 24431
intro 24432
gen 24433
mp 24384 24394 24434
mp 220 24376 24435
intro 24436
imp 24229 92
= 9 206
imp 24439 92
all 24440
imp 24441 92
imp 24438 24442
imp 211 24443
all 24444
imp 6514 92
= 1 206
imp 24447 92
all 24448
imp 24449 92
imp 24446 24450
ind 211
mp 6514 1577 6520
intro 24453
dne 24454
intro 24455
mp 24451 24452 24456
= 206 206
spec 24440 0 1577
mp 24458 24459 9216
intro 24460
intro 24461
intro 24462
gen 24463
mp 24445 24457 24464
mp 212 24437 24465
intro 24466
mp 199 24266 1577
spec 123 0 1577
spec 122 8 24469
subst 338 8 0 1577 17910
mp 6674 24470 24471
mp 217 24468 24472
mp 24263 24264 24473
intro 24474
intro 24475
gen 24476
gen 24477
mp 203 24467 24478
intro 24479
nz 0
law 24481
= 24227 5591
+ 0 9
= 24484 2
= 9 1
imp 24485 24486
+ 0 181
= 24488 16
imp 24489 9900
all 24490
spec 49 206 1577
spec 24491 1 24492
spec 24487 8 24493
= 24242 0
+ 181 8
= 24496 0
= 0 7549
refl 5591
law 24499
subst 24498 5591 8 5593 24500
subst 24497 8 5591 24501 1577
+ 54 16
= 0 24496
+ 5232 8
= 24505 0
+ 54 21
= 24507 263
refl 24325
law 24509
subst 24508 11 16 22999 24510
+ 54 28
= 9353 24512
spec 24327 8 24328
spec 24513 0 24514
subst 24506 24325 24503 24511 24515
= 24496 16
refl 10
law 24518
subst 24517 9 5231 18561 24519
subst 24497 9338 24503 24516 24520
subst 24504 10 24503 24521 24519
+ 8 263
+ 20 5231
= 24524 0
+ 20 263
= 24526 24512
+ 125 11
+ 8 126
= 24528 24529
all 24530
spec 37 8 1577
spec 24531 54 24532
spec 24527 0 24533
subst 24525 24325 24503 24511 24534
= 24242 28
subst 24536 206 263 9214 24247
subst 24495 24523 24503 24535 24537
subst 24495 24503 10 24522 24538
subst 24495 10 5591 24502 24539
mp 24483 24494 24540
mp 24229 24482 24541
mp 92 1577 24542
intro 24543
gen 24544
mp 192 1577 24545
intro 24546
dne 24547
intro 24548
gen 24549
mp 195 24480 24550
intro 24551
spec 21111 0 1577
= 18638 206
= 0 148
refl 28
law 24556
subst 24555 28 8 1577 24557
subst 338 8 28 24558 17910
= 18638 0
+ 54 45
s 28
= 0 18639
= 18639 0
+ 45 54
+ 9615 54
= 24566 0
+ 0 5232
= 24523 24325
spec 37 0 1577
spec 36 54 24570
spec 24569 20 24571
+ 0 18548
+ 8 18259
= 24574 11
spec 18520 54 18521
refl 24573
law 24577
subst 24575 18548 5232 24576 24578
+ 9615 0
= 24580 24529
spec 25 20 24028
spec 24581 54 24582
subst 24567 24573 24568 24579 24583
subst 24567 24568 24561 24572 24584
s 45
= 0 24566
+ 45 1
s 24588
+ 9615 1
s 24590
= 24591 206
add0 45
law 24593
refl 24589
law 24595
subst 24592 24588 45 24594 24596
addS 45 1
law 24598
subst 24567 24589 24586 24597 24599
refl 24565
law 24601
subst 24587 24565 24586 24600 24602
= 18639 206
refl 24562
law 24605
subst 24604 28 45 22586 24606
subst 24564 24586 24565 24603 24607
subst 24564 24565 24561 24585 24608
subst 24563 24562 24561 24609 24606
+ 5471 8
= 24611 0
+ 54 148
= 24613 263
refl 24512
law 24615
subst 24614 28 45 22586 24616
= 24320 24302
spec 24327 20 24328
spec 24618 0 24619
subst 24612 24512 24561 24617 24620
= 18638 16
= 0 18259
= 18259 0
= 1421 206
refl 9347
law 24626
subst 24625 7549 20 7551 24627
addS 20 1
law 24629
subst 24624 9347 181 24628 24630
refl 18548
law 24632
subst 24623 18548 181 24631 24633
subst 4382 18548 5232 24576 24634
refl 182
law 24636
subst 24622 181 5232 24635 24637
subst 24560 9353 24561 24621 24638
subst 24560 24561 24562 24610 24639
subst 24554 28 8 24559 24640
mp 183 24553 24641
intro 24642
mp 21113 1577 24643
intro 24644
gen 24645
mp 120 1577 24646
intro 24647
dne 24648
intro 24649
gen 24650
gen 24651
mp 189 24552 24652
intro 24653
spec 143 0 1577
+ 126 8
= 24656 21
= 23027 126
= 1388 125
imp 24658 24659
+ 8964 0
= 24661 11
= 8964 8
imp 24662 24663
all 24664
spec 43 126 1577
spec 24665 20 24666
spec 24660 8 24667
+ 1388 20
= 24669 0
+ 0 9615
+ 146 8
= 0 24672
= 24672 0
+ 1382 8
= 24675 0
+ 8 3950
spec 24531 0 24532
spec 35 125 24678
+ 20 1388
= 24680 28
refl 24529
law 24682
subst 24681 126 3950 24108 24683
+ 1382 0
+ 20 141
= 24685 24686
= 172 24528
all 24688
spec 26 8 1577
spec 24689 125 24690
spec 24687 0 24691
subst 24676 24529 24677 24684 24692
subst 24676 24677 24671 24679 24693
= 24672 16
refl 172
law 24696
subst 24695 148 9615 22857 24697
subst 24674 24580 24671 24694 24698
subst 24673 172 24671 24699 24697
+ 3950 8
+ 3901 20
= 24702 0
+ 0 148
+ 8 146
= 24705 11
refl 24704
law 24707
subst 24706 148 9615 22857 24708
= 6589 24165
spec 25 125 24028
spec 24710 8 24711
subst 24703 24704 24671 24709 24712
= 24669 45
refl 24656
law 24715
subst 24714 126 3950 24108 24716
subst 24670 24701 24671 24713 24717
subst 24670 24671 172 24700 24718
subst 24670 172 21 1577 24719
mp 24657 24668 24720
mp 127 24655 24721
intro 24722
mp 145 1577 24723
intro 24724
gen 24725
mp 175 1577 24726
intro 24727
dne 24728
intro 24729
gen 24730
gen 24731
gen 24732
mp 180 24654 24733
intro 24734
= 18168 159
imp 24736 92
all 24737
imp 24738 92
= 18180 1300
imp 24740 92
all 24741
imp 24742 92
+ 898 472
+ 1300 24744
= 24745 159
spec 24741 24744 1577
+ 747 67
+ 2819 24748
= 24749 1615
= 0 9607
refl 1415
law 24752
subst 24751 1415 140 1577 24753
subst 18764 140 1415 24754 21232
* 9607 8
+ 747 24756
+ 2819 24757
* 9607 0
= 24758 24759
= 0 1388
refl 126
law 24762
subst 24761 126 20 1577 24763
subst 313 20 126 24764 17927
= 24758 0
+ 898 1498
+ 2492 24767
+ 67 24768
* 1415 126
* 9607 1388
= 0 24771
= 24771 0
* 9593 3950
* 11611 3901
= 24775 0
+ 67 898
+ 2492 1498
+ 24777 24778
+ 891 747
+ 3065 1503
+ 24780 24781
= 24782 0
+ 898 24778
+ 67 24784
+ 747 24781
+ 891 24786
= 24787 18416
+ 747 18889
+ 3065 18085
= 24789 24790
spec 24136 2492 24137
spec 24791 1498 24792
refl 24785
law 24794
subst 24788 24784 24768 24793 24795
+ 24780 0
= 24797 24130
+ 752 8
+ 24799 0
+ 752 11
= 24800 24801
all 24802
spec 26 67 1577
spec 24803 898 24804
spec 24798 24778 24805
subst 24783 24785 24769 24796 24806
* 8 3950
* 436 3950
+ 24808 24809
* 20 3901
* 728 3901
+ 24811 24812
= 24813 0
+ 24777 24809
+ 24780 24812
= 24816 24797
= 24812 0
+ 439 1300
+ 1958 2819
= 24820 0
+ 2492 1300
+ 3065 2819
= 24823 18889
refl 24822
law 24825
subst 24824 1300 1498 2824 24826
+ 0 2819
= 24820 24828
refl 24819
law 24830
subst 24829 439 2492 3068 24831
subst 24821 24822 24778 24827 24832
spec 23292 0 23293
spec 19230 125 24834
subst 24818 24819 24778 24833 24835
refl 24815
law 24837
subst 24817 24809 24778 24836 24838
+ 0 24812
= 24813 24840
= 24811 0
+ 62 898
+ 72 747
= 24844 18086
refl 24843
law 24846
subst 24845 62 67 3180 24847
spec 16389 0 16390
spec 75 125 24849
subst 24842 24843 24777 24848 24850
refl 24810
law 24852
subst 24841 24808 24777 24851 24853
subst 24814 24815 24779 24839 24854
* 11611 0
+ 73 945
= 24856 24857
* 148 0
+ 319 62
= 24859 24860
all 24861
spec 83 8 1577
spec 24862 436 24863
spec 24858 3950 24864
subst 24776 24810 24779 24855 24865
subst 24776 24779 24769 24807 24866
* 9593 126
* 11611 1388
= 24869 24856
refl 24868
law 24871
subst 24870 126 3950 24108 24872
* 0 1388
= 24771 24874
spec 22651 8 22652
refl 24770
law 24877
subst 24875 1415 9593 24876 24878
subst 24773 24868 24774 24873 24879
subst 24773 24774 24769 24867 24880
subst 24772 24770 24769 24881 24878
+ 2492 898
+ 67 24883
+ 1498 24884
+ 3065 747
+ 891 24886
+ 1503 24887
= 24888 0
+ 1498 24883
+ 67 24890
+ 1503 24886
+ 891 24892
= 24893 18416
= 24892 0
+ 1498 898
+ 2492 24896
+ 1503 747
+ 3065 24898
= 24899 18889
+ 1503 0
+ 0 1503
= 24901 24902
spec 18 1498 1577
spec 24903 898 24904
refl 24897
law 24906
subst 24900 24896 24767 24905 24907
+ 1503 18889
+ 3065 24901
= 24909 24910
+ 2569 11
+ 2569 0
+ 8 24913
= 24912 24914
all 24915
spec 37 1498 1577
spec 24916 2492 24917
spec 24911 898 24918
subst 24895 24897 24768 24908 24919
refl 24891
law 24921
subst 24894 24890 24768 24920 24922
+ 1503 18416
+ 891 24901
= 24924 24925
spec 24916 67 24917
spec 24926 24883 24927
subst 24889 24891 24769 24923 24928
* 1415 0
+ 898 24930
+ 1498 24931
+ 1503 24757
= 24933 24901
= 24757 0
+ 67 2492
+ 898 24936
+ 891 3065
+ 747 24938
= 24939 0
+ 898 2492
+ 67 24941
+ 747 3065
+ 891 24943
= 24944 18416
spec 18087 2492 18088
refl 24942
law 24947
subst 24945 24941 24883 24946 24948
spec 24131 2492 24138
subst 24940 24942 24884 24949 24950
= 24757 18085
= 24756 0
* 9593 0
* 11611 8
= 24955 0
+ 62 439
+ 72 1958
= 24958 0
+ 67 439
+ 891 1958
= 24961 18416
refl 24960
law 24963
subst 24962 439 2492 3068 24964
= 24958 23263
refl 24957
law 24967
subst 24966 62 67 3180 24968
subst 24959 24960 24936 24965 24969
spec 24858 0 24864
subst 24956 24957 24936 24970 24971
= 24756 67
refl 24930
law 24974
subst 24973 1415 9593 24876 24975
subst 24953 24954 24936 24972 24976
refl 24931
law 24978
subst 24952 24930 24936 24977 24979
subst 24935 24937 24884 24951 24980
refl 24932
law 24982
subst 24934 24931 24884 24981 24983
+ 0 24757
= 24758 24985
+ 1300 24931
refl 24987
law 24988
subst 24986 1300 1498 2824 24989
subst 24766 24932 24885 24984 24990
subst 24766 24885 24769 24929 24991
subst 24766 24769 24770 24882 24992
subst 24760 126 20 24765 24993
subst 24750 1415 140 24755 24994
mp 24746 24747 24995
intro 24996
mp 24743 1577 24997
intro 24998
gen 24999
mp 129 1577 25000
intro 25001
dne 25002
mp 24739 1577 25003
intro 25004
gen 25005
mp 144 1577 25006
intro 25007
dne 25008
intro 25009
intro 25010
gen 25011
gen 25012
gen 25013
gen 25014
mp 171 24735 25015
intro 25016
+ 1052 0
= 25018 146
imp 25019 92
all 25020
imp 25021 92
+ 1050 0
= 25023 1052
imp 25024 92
all 25025
imp 25026 92
+ 1052 11
= 25028 146
spec 25025 11 1577
+ 1050 21
= 25031 3950
+ 9607 0
= 25031 25033
= 25031 0
+ 8 6715
+ 0 25036
+ 1415 126
+ 9607 1388
= 0 25039
= 25039 0
+ 9593 3950
+ 11611 3901
= 25043 0
+ 0 6715
+ 8 25045
spec 35 6715 24678
+ 436 3950
+ 8 25048
+ 728 3901
+ 20 25050
= 25051 28
= 25050 0
+ 0 1052
+ 8 1050
= 25055 11
spec 22651 125 22652
refl 25054
law 25058
subst 25056 1052 6715 25057 25059
+ 1060 11
+ 8 3859
= 25061 25062
all 25063
spec 37 436 1577
spec 25064 0 25065
spec 18947 125 25066
subst 25053 25054 25045 25060 25067
refl 25049
law 25069
subst 25052 25048 25045 25068 25070
+ 11611 0
+ 20 3854
= 25072 25073
spec 24689 436 24690
spec 25074 3950 25075
subst 25044 25049 25046 25071 25076
subst 25044 25046 25037 25047 25077
+ 9593 126
+ 11611 1388
= 25080 25072
refl 25079
law 25082
subst 25081 126 3950 24108 25083
+ 0 1388
= 25039 25085
refl 25038
law 25087
subst 25086 1415 9593 24876 25088
subst 25041 25079 25042 25084 25089
subst 25041 25042 25037 25078 25090
subst 25040 25038 25037 25091 25088
+ 6715 16
+ 6739 11498
= 25094 0
+ 0 9593
+ 125 25096
+ 140 11612
= 25098 0
+ 125 9593
+ 0 25100
+ 140 11611
+ 8 25102
= 25103 11
+ 140 28
= 25105 24686
spec 24170 8 24171
spec 25106 436 25107
refl 25101
law 25109
subst 25104 25100 25036 25108 25110
spec 24166 9593 24172
subst 25099 25101 25037 25111 25112
+ 436 16
+ 125 25114
+ 728 11498
+ 140 25116
= 25117 141
= 25116 0
+ 0 1415
+ 8 9607
= 25121 11
refl 25120
law 25123
subst 25122 1415 9593 24876 25124
spec 18947 8 25066
subst 25119 25120 25096 25125 25126
refl 25115
law 25128
subst 25118 25114 25096 25127 25129
+ 6739 0
+ 140 3854
= 25131 25132
= 23037 24167
all 25134
spec 26 125 1577
spec 25135 436 25136
spec 25133 16 25137
subst 25095 25115 25097 25130 25138
subst 25095 25097 25037 25113 25139
+ 6715 11
+ 6739 21
= 25142 25131
refl 25141
law 25144
subst 25143 11 16 22999 25145
+ 0 21
= 25031 25147
refl 25028
law 25149
subst 25148 1052 6715 25057 25150
subst 25035 25141 25093 25146 25151
subst 25035 25093 25037 25140 25152
subst 25035 25037 25038 25092 25153
subst 25034 126 20 24765 25154
subst 25032 1415 140 24755 25155
mp 25029 25030 25156
intro 25157
mp 25027 1577 25158
intro 25159
gen 25160
mp 129 1577 25161
intro 25162
dne 25163
mp 25022 1577 25164
intro 25165
gen 25166
mp 144 1577 25167
intro 25168
dne 25169
intro 25170
intro 25171
gen 25172
gen 25173
gen 25174
gen 25175
mp 158 25017 25176
intro 25177
= 24164 20
spec 19536 11 1577
+ 436 21
= 25181 0
= 25181 16
= 0 8964
refl 1388
law 25185
subst 25184 1388 125 1577 25186
subst 6685 125 1388 25187 6687
+ 0 3901
+ 8964 8
= 0 25190
= 25190 0
+ 3917 8
= 25193 0
+ 8 17159
spec 35 140 24678
+ 20 1415
= 25197 28
spec 18872 0 18873
refl 24165
law 25200
subst 25198 141 17159 25199 25201
+ 20 6643
= 6594 25203
spec 24689 140 24690
spec 25204 0 25205
subst 25194 24165 25195 25202 25206
subst 25194 25195 25189 25196 25207
= 25190 16
spec 18872 8 18873
refl 23027
law 25211
subst 25209 1388 3901 25210 25212
subst 25192 6589 25189 25208 25213
subst 25191 23027 25189 25214 25212
+ 140 16
+ 436 11498
= 25217 0
+ 8 8964
= 25219 11
refl 25085
law 25221
subst 25220 1388 3901 25210 25222
spec 18948 0 18949
spec 24169 8 25224
subst 25218 25085 25189 25223 25225
= 25181 6643
refl 24164
law 25228
subst 25227 11 16 22999 25229
subst 25182 25216 25189 25226 25230
subst 25182 25189 23027 25215 25231
subst 25183 1388 125 25188 25232
subst 25182 126 20 24765 25233
mp 25179 25180 25234
intro 25235
mp 19538 1577 25236
intro 25237
gen 25238
mp 129 1577 25239
intro 25240
dne 25241
mp 19492 1577 25242
intro 25243
gen 25244
mp 129 1577 25245
intro 25246
dne 25247
intro 25248
intro 25249
gen 25250
gen 25251
gen 25252
mp 139 25178 25253
intro 25254
spec 119 1 1577
subst 9453 8 0 1577 5593
mp 9449 25256 25257
intro 25258
intro 25259
gen 25260
gen 25261
mp 124 25255 25262
intro 25263
spec 113 0 1577
mp 6 25265 19005
intro 25266
gen 25267
mp 116 25264 25268
intro 25269
spec 108 1 1577
mp 3 25271 4992
intro 25272
gen 25273
mp 111 25270 25274
intro 25275
* 0 1
= 25277 1
spec 103 1 1577
mul0 0
law 25280
mp 25278 25279 25281
intro 25282
gen 25283
mp 106 25276 25284
intro 25285
spec 98 0 1577
mp 59 25287 5070
intro 25288
gen 25289
mp 101 25286 25290
intro 25291
spec 93 54 1577
mp 56 25293 24079
intro 25294
gen 25295
mp 96 25292 25296
intro 25297
* 72 206
* 20 234
= 25299 25300
imp 87 25301
all 25302
* 62 1
* 8 25277
= 25304 25305
ind 87
* 72 1
= 25308 0
= 19443 73
= 0 21723
refl 25277
law 25312
subst 25311 25277 1 25281 25313
refl 21723
law 25315
subst 25310 1 25277 25314 25316
= 0 19443
mul0 8
law 25319
subst 25318 21723 1 25320 25316
subst 5888 21723 25305 25317 25321
mul0 62
law 25323
subst 25309 1 25305 25322 25324
mp 25306 25307 25325
* 539 9
= 25327 0
+ 85 72
* 539 8
+ 25330 539
= 25331 0
+ 86 72
+ 1585 539
= 25334 0
+ 62 8
* 20 25336
+ 72 20
* 125 25338
= 25339 319
= 0 981
mulS 8 0
law 25342
subst 25341 234 25336 25343 9260
refl 25337
law 25345
subst 25340 25336 234 25344 25346
= 0 25339
* 125 298
+ 1585 319
= 25349 25350
spec 17465 62 17466
spec 25351 8 25352
subst 25348 25337 25333 25353 25346
subst 25335 25337 25300 25347 25354
= 25331 18530
refl 25329
law 25357
subst 25356 85 86 1577 25358
subst 25332 25333 25300 25355 25359
mulS 72 0
law 25361
subst 25328 25329 25300 25360 25362
intro 25363
gen 25364
mp 25303 25326 25365
gen 25366
gen 25367
mp 90 25298 25368
intro 25369
* 924 8
= 25371 0
* 0 21
* 8 924
= 25374 0
+ 3177 67
+ 898 891
= 25377 0
+ 73 67
+ 161 891
= 25380 9271
spec 69 0 1577
spec 68 8 25382
refl 25379
law 25384
subst 25381 67 62 25383 25385
= 25377 18409
spec 68 20 25382
refl 25376
law 25389
subst 25387 3177 73 25388 25390
subst 25378 25379 80 25386 25391
* 8 126
+ 898 62
= 25393 25394
spec 76 20 24086
spec 25395 8 25396
subst 25375 25376 80 25392 25397
* 924 0
* 0 924
= 25399 25400
spec 69 21 1577
spec 25401 0 25402
subst 25372 25373 80 25398 25403
gen 25404
gen 25405
gen 25406
mp 84 25370 25407
intro 25408
* 20 24227
+ 72 233
= 25410 25411
imp 75 25412
all 25413
* 8 2
+ 62 21723
= 25415 25416
ind 75
* 20 5591
= 25419 0
= 72 0
+ 62 1
+ 72 1
= 25423 298
refl 25422
law 25425
subst 25424 1 21723 25321 25426
= 0 25423
add0 62
law 25429
subst 25428 25422 62 25430 25426
subst 25421 25422 25416 25427 25431
= 25419 73
refl 25415
law 25434
subst 25433 2 0 4992 25435
subst 25420 62 25416 25432 25436
mp 25417 25418 25437
* 125 24242
= 25439 0
* 20 12
* 125 24240
= 25442 0
+ 71 20
* 125 21
+ 25445 125
= 25446 0
+ 74 20
+ 539 161
+ 25449 125
= 25450 0
+ 73 20
+ 72 25452
+ 161 125
+ 539 25454
= 25455 540
mulS 20 0
law 25457
subst 23915 233 25452 25458 23917
refl 25453
law 25460
subst 25456 25452 233 25459 25461
+ 25449 0
+ 539 9271
= 25463 25464
+ 20853 0
+ 597 11
= 25466 25467
all 25468
spec 26 72 1577
spec 25469 73 25470
spec 25465 20 25471
subst 25451 25453 25411 25462 25472
= 25446 3950
refl 25444
law 25475
subst 25474 71 74 1577 25476
subst 25447 25448 25411 25473 25477
mulS 20 11
law 25479
subst 25443 25444 25411 25478 25480
= 25439 319
refl 25410
law 25483
subst 25482 24227 12 24245 25484
subst 25440 25441 25411 25481 25485
intro 25486
gen 25487
mp 25414 25438 25488
gen 25489
gen 25490
mp 78 25409 25491
intro 25492
* 206 8
= 234 25494
imp 68 25495
all 25496
= 25277 51
ind 68
= 21723 0
subst 19384 51 1 5134 19386
subst 25500 1 51 25501 25281
mp 25498 25499 25502
= 981 0
= 25338 0
+ 67 8
* 9 20
= 0 25507
spec 65 0 1577
spec 64 8 25509
refl 25494
law 25511
subst 25508 25494 25506 25510 25512
= 25338 45
refl 25336
law 25515
subst 25514 62 67 1577 25516
subst 25505 25506 25494 25513 25517
subst 25504 25336 25494 25518 25343
intro 25519
gen 25520
mp 25497 25503 25521
gen 25522
mp 70 25493 25523
intro 25524
* 9 206
+ 234 206
= 25526 25527
imp 64 25528
all 25529
+ 25277 1
= 23688 25531
ind 64
= 23692 0
+ 21723 1
= 0 25535
add0 25277
law 25537
refl 25531
law 25539
subst 25536 25531 25277 25538 25540
subst 5888 25277 25531 25541 25314
subst 25534 1 25531 25542 23696
mp 25532 25533 25543
* 181 9
= 25545 0
+ 21126 181
= 25547 0
+ 63 9
+ 72 8
+ 25550 181
= 25551 0
+ 63 8
s 25553
+ 25550 20
s 25555
= 25556 0
+ 25336 0
s 25558
+ 25338 8
s 25560
= 25561 0
+ 25336 206
+ 25338 9
= 25564 24484
refl 25563
law 25566
subst 25565 25336 234 25344 25567
= 0 25564
addS 25336 0
law 25570
subst 25569 25563 25559 25571 25567
subst 25562 25563 25527 25568 25572
= 25556 206
+ 25550 0
+ 298 8
= 25575 25576
+ 18407 0
+ 540 8
= 25578 25579
all 25580
spec 32 62 1577
spec 25581 0 25582
spec 25577 8 25583
refl 25554
law 25585
subst 25574 25553 25558 25584 25586
subst 25557 25559 25527 25573 25587
addS 63 8
law 25589
subst 25552 25554 25527 25588 25590
= 25547 24488
subst 25592 61 63 1577 23821
subst 25548 25549 25527 25591 25593
mulS 9 0
law 25595
subst 25546 23819 25527 25594 25596
intro 25597
gen 25598
mp 25530 25544 25599
gen 25600
mp 66 25525 25601
intro 25602
imp 59 3762
all 25604
* 54 1
= 25606 1
ind 59
mul0 54
law 25609
mp 25607 25608 25610
= 9421 0
s 4335
s 9402
= 25614 0
s 58
s 3772
= 25617 206
refl 25616
law 25619
subst 25618 58 0 1577 25620
= 25614 206
add0 58
law 25623
refl 25613
law 25625
subst 25622 4335 58 25624 25626
subst 25615 25616 206 25621 25627
addS 58 1
law 25629
subst 25612 25613 206 25628 25630
mulS 54 0
law 25632
subst 9193 4338 206 25631 25633
intro 25634
gen 25635
mp 25605 25611 25636
mp 60 25603 25637
intro 25638
= 3597 0
+ 25277 0
+ 21723 8
= 25642 0
= 25642 16
refl 25641
law 25645
subst 25644 25277 1 25281 25646
subst 25643 5 0 19005 25647
mulS 0 1
law 25649
subst 25640 25641 0 25648 25650
gen 25651
mp 57 25639 25652
intro 25653
* 1 206
= 25655 1
imp 52 25656
all 25657
* 1 1
= 25659 1
ind 52
mul0 1
law 25662
mp 25660 25661 25663
* 1 9
= 25665 0
+ 3972 1
= 25667 0
add0 51
law 25669
subst 25668 51 1 1577 25670
mulS 1 0
law 25672
subst 25666 4664 1 25671 25673
intro 25674
gen 25675
mp 25658 25664 25676
mp 53 25654 25677
intro 25678
= 126 28
imp 25680 23924
= 141 11
imp 25682 3825
all 25683
spec 43 20 1577
spec 25684 8 25685
spec 25681 0 25686
= 148 0
spec 17 8 9197
subst 11178 16 11 25689 1577
subst 25688 45 11 25690 22586
mp 39 25687 25691
intro 25692
gen 25693
gen 25694
gen 25695
mp 50 25679 25696
intro 25697
+ 20 206
= 25699 24227
imp 25700 40
imp 41 25701
all 25702
= 5591 2
imp 25704 117
ind 41
subst 9453 2 0 4992 1577
subst 613 5591 0 25707 24501
intro 25708
mp 25705 25706 25709
= 24562 12
inj 28 11
law 25712
+ 125 9
= 25714 0
subst 25715 24227 12 24245 1577
= 0 25714
addS 20 0
law 25718
refl 25699
law 25720
subst 25717 25699 24562 25719 25721
subst 24564 25699 12 25716 25722
mp 25711 25713 25723
mp 39 1577 25724
intro 25725
intro 25726
gen 25727
mp 25703 25710 25728
gen 25729
gen 25730
mp 44 25698 25731
intro 25732
+ 125 21
= 25734 0
= 6599 0
+ 11498 0
+ 11616 0
+ 20 126
= 25738 25739
spec 24689 20 24690
spec 25740 0 25741
= 6599 16
spec 18520 8 18521
refl 22
law 25745
subst 25743 21 11498 25744 25746
subst 25736 25737 34 25742 25747
= 0 6599
+ 125 28
= 6658 25750
= 23027 24164
all 25752
spec 26 20 1577
spec 25753 8 25754
spec 25751 0 25755
subst 25749 22 23 25756 25746
subst 25735 22 34 25748 25757
gen 25758
gen 25759
gen 25760
mp 38 25733 25761
intro 25762
+ 20 16
+ 148 20
= 0 25765
spec 25753 0 25754
spec 24688 8 25767
refl 29
law 25769
subst 25766 29 25764 25768 25770
= 25734 126
refl 23
law 25773
subst 25772 11 16 22999 25774
subst 25735 25764 29 25771 25775
subst 25736 23 29 25776 25756
gen 25777
gen 25778
gen 25779
mp 33 25763 25780
intro 25781
+ 21 206
+ 20 24227
= 25783 25784
imp 24 25785
all 25786
+ 11 1
+ 8 2
= 25788 25789
ind 24
+ 21 1
= 25792 0
= 21 28
= 0 5591
refl 2
law 25796
subst 25795 2 0 4992 25797
refl 11
law 25799
subst 25794 0 2 25798 25800
add0 11
law 25802
subst 25793 11 25789 25801 25803
mp 25790 25791 25804
+ 924 9
= 25806 0
s 22
s 6599
= 25809 0
s 23
s 25734
= 25812 0
+ 20 12
+ 125 24240
= 25815 126
refl 25814
law 25817
subst 25816 12 24227 24248 25818
= 0 25815
addS 20 11
law 25821
subst 25820 25814 25811 25822 25818
subst 25813 25814 25784 25819 25823
= 25809 206
refl 25808
law 25826
subst 25825 22 23 1577 25827
subst 25810 25811 25784 25824 25828
addS 21 0
law 25830
subst 25807 25808 25784 25829 25831
intro 25832
gen 25833
mp 25787 25805 25834
gen 25835
gen 25836
mp 27 25782 25837
intro 25838
+ 206 8
= 24227 25840
imp 17 25841
all 25842
= 2 5
ind 17
= 0 5585
refl 5
law 25847
subst 25846 5 0 19005 25848
subst 9449 0 5 25849 4992
mp 25844 25845 25850
s 16
= 0 6779
spec 14 0 1577
spec 13 8 25854
refl 25840
law 25856
subst 25853 25840 25852 25855 25857
= 24240 206
refl 12
law 25860
subst 25859 11 16 1577 25861
subst 24241 25852 25840 25858 25862
subst 24495 12 25840 25863 24245
intro 25864
gen 25865
mp 25843 25851 25866
gen 25867
mp 19 25839 25868
intro 25869
+ 9 206
s 24227
= 25871 25872
imp 13 25873
all 25874
+ 206 1
= 25876 9202
ind 13
+ 9 1
= 25879 0
subst 24439 0 2 25798 9216
add0 206
law 25882
subst 25880 206 9202 25881 25883
mp 25877 25878 25884
+ 181 9
= 25886 0
s 10
s 24496
= 25889 0
s 12
s 24240
= 25892 206
refl 25891
law 25894
subst 25893 12 24227 24248 25895
= 25889 206
refl 25888
law 25898
subst 25897 10 12 1577 25899
subst 25890 25891 25872 25896 25900
addS 9 0
law 25902
subst 25887 25888 25872 25901 25903
intro 25904
gen 25905
mp 25875 25885 25906
gen 25907
mp 15 25870 25908
intro 25909
+ 1 206
= 25911 206
imp 6 25912
all 25913
ind 6
mp 4186 25915 4998
+ 1 9
= 25917 0
s 5
s 5585
= 25920 206
refl 25919
law 25922
subst 25921 5 0 1577 25923
addS 1 0
law 25925
subst 25918 25919 206 25924 25926
intro 25927
gen 25928
mp 25914 25916 25929
mp 7 25910 25930
intro 25931
gen 4992
mp 4 25932 25933"
open RatCFPriorPeanis.ReplayBlock
theorem goalOk : allowed RatCFPriorPeanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take RatCFPriorPeanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take RatCFPriorPeanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take RatCFPriorPeanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take RatCFPriorPeanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take RatCFPriorPeanis.Theory.pa part3.rest 8
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take RatCFPriorPeanis.Theory.pa part4.rest 15
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take RatCFPriorPeanis.Theory.pa part5.rest 17
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take RatCFPriorPeanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take RatCFPriorPeanis.Theory.pa part7.rest 2
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take RatCFPriorPeanis.Theory.pa part8.rest 5
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done RatCFPriorPeanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : RatCFPriorPeanis.accept RatCFPriorPeanis.Theory.pa target certificate := 
  finish RatCFPriorPeanis.Theory.pa target certificate goalOk
    (link RatCFPriorPeanis.Theory.pa target (start certificate) 24 result0
    (link RatCFPriorPeanis.Theory.pa target part0.rest 11 result1
    (link RatCFPriorPeanis.Theory.pa target part1.rest 12 result2
    (link RatCFPriorPeanis.Theory.pa target part2.rest 7 result3
    (link RatCFPriorPeanis.Theory.pa target part3.rest 8 result4
    (link RatCFPriorPeanis.Theory.pa target part4.rest 15 result5
    (link RatCFPriorPeanis.Theory.pa target part5.rest 17 result6
    (link RatCFPriorPeanis.Theory.pa target part6.rest 6 result7
    (link RatCFPriorPeanis.Theory.pa target part7.rest 2 result8
    (link RatCFPriorPeanis.Theory.pa target part8.rest 5 result9 bodyOk))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((((n0 * n10) + (n2 * n9)) + n5) = (((n1 * n10) + (n3 * n9)) + n4)) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = (n0 + n1)) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = n6) → False)) → False) → (n12 = (Nat.succ 0))))) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = (n2 + n3)) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = n7) → False)) → False) → (n12 = (Nat.succ 0))))) → (((((∀ n12 : Nat, (((n8 * n12) = n6) → False)) → False) → (((((∀ n12 : Nat, (((n8 * n12) = n7) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = n6) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = n7) → False)) → False) → ((∀ n13 : Nat, (((n12 * n13) = n8) → False)) → False)))) → False)) → False) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n8) → False)) → False) → (((n8 * n9) = n6) → (((n8 * n10) = n7) → (((((∀ n12 : Nat, (((n11 * n12) = (n4 + n5)) → False)) → False) → (((((∀ n12 : Nat, (((n11 * n12) = n8) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = (n4 + n5)) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = n8) → False)) → False) → ((∀ n13 : Nat, (((n12 * n13) = n11) → False)) → False)))) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, (((n11 * n12) = (n4 + n5)) → False)) → False) → (((((∀ n12 : Nat, (((n11 * n12) = (n9 * n7)) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = (n4 + n5)) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = (n9 * n7)) → False)) → False) → ((∀ n13 : Nat, (((n12 * n13) = n11) → False)) → False)))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((n8 * n11) * n12) = (n8 * (n4 + n5))) → False)) → False) → (((((∀ n12 : Nat, ((((n8 * n11) * n12) = (n8 * (n9 * n7))) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = (n8 * (n4 + n5))) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = (n8 * (n9 * n7))) → False)) → False) → ((∀ n13 : Nat, (((n12 * n13) = (n8 * n11)) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))))))))) → ((((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n0) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n2) → False)) → False) → (n10 = (Nat.succ 0))))) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n1) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n3) → False)) → False) → (n10 = (Nat.succ 0))))) → (((((∀ n10 : Nat, (((n4 * n10) = n0) → False)) → False) → (((((∀ n10 : Nat, (((n4 * n10) = n3) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n0) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n3) → False)) → False) → ((∀ n11 : Nat, (((n10 * n11) = n4) → False)) → False)))) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((n5 * n10) = n1) → False)) → False) → (((((∀ n10 : Nat, (((n5 * n10) = n2) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n1) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n2) → False)) → False) → ((∀ n11 : Nat, (((n10 * n11) = n5) → False)) → False)))) → False)) → False) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n4) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n5) → False)) → False) → (((n4 * n6) = n0) → (((n5 * n7) = n1) → (((n5 * n8) = n2) → (((n4 * n9) = n3) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = (n6 * n7)) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = (n8 * n9)) → False)) → False) → (n10 = (Nat.succ 0))))) → (((((∀ n10 : Nat, ((((n4 * n5) * n10) = (n0 * n1)) → False)) → False) → (((((∀ n10 : Nat, ((((n4 * n5) * n10) = (n2 * n3)) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = (n0 * n1)) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = (n2 * n3)) → False)) → False) → ((∀ n11 : Nat, (((n10 * n11) = (n4 * n5)) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False))))))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n1 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → ((((n1 * n2) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((n1 = (Nat.succ 0)) → (n2 = n0)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ (n0 * n2)) + n3) = (n1 * n2)) → False)) → False)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ ((n2 + n0) + (n1 + 0))) + n4) = ((0 + n1) + (n0 + n3))) → False)) → False)))))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n4 + (n1 + n2)) = (n5 + (n0 + n3))) → (((∀ n7 : Nat, ((((Nat.succ (n0 + n3)) + n7) = (n1 + (n2 + n6))) → False)) → False) → ((∀ n7 : Nat, ((((Nat.succ (n4 + 0)) + n7) = (n5 + n6)) → False)) → False)))))))))) → False)) → False) → False)) → False) :=
  RatCFPriorPeanis.export_negative verified RatCFPriorPeanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((((n0 * n10) + (n2 * n9)) + n5) = (((n1 * n10) + (n3 * n9)) + n4)) → ((∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = (n0 + n1))) → ((∃ n13 : Nat, ((n12 * n13) = n6)) → (n12 = (Nat.succ 0))))) → ((∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = (n2 + n3))) → ((∃ n13 : Nat, ((n12 * n13) = n7)) → (n12 = (Nat.succ 0))))) → (((∃ n12 : Nat, ((n8 * n12) = n6)) ∧ ((∃ n12 : Nat, ((n8 * n12) = n7)) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = n6)) → ((∃ n13 : Nat, ((n12 * n13) = n7)) → (∃ n13 : Nat, ((n12 * n13) = n8))))))) → ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n8)) → (((n8 * n9) = n6) → (((n8 * n10) = n7) → (((∃ n12 : Nat, ((n11 * n12) = (n4 + n5))) ∧ ((∃ n12 : Nat, ((n11 * n12) = n8)) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = (n4 + n5))) → ((∃ n13 : Nat, ((n12 * n13) = n8)) → (∃ n13 : Nat, ((n12 * n13) = n11))))))) → (((∃ n12 : Nat, ((n11 * n12) = (n4 + n5))) ∧ ((∃ n12 : Nat, ((n11 * n12) = (n9 * n7))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = (n4 + n5))) → ((∃ n13 : Nat, ((n12 * n13) = (n9 * n7))) → (∃ n13 : Nat, ((n12 * n13) = n11))))))) ∧ ((∃ n12 : Nat, (((n8 * n11) * n12) = (n8 * (n4 + n5)))) ∧ ((∃ n12 : Nat, (((n8 * n11) * n12) = (n8 * (n9 * n7)))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = (n8 * (n4 + n5)))) → ((∃ n13 : Nat, ((n12 * n13) = (n8 * (n9 * n7)))) → (∃ n13 : Nat, ((n12 * n13) = (n8 * n11)))))))))))))))))))))))))))))))) ∧ (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n0)) → ((∃ n11 : Nat, ((n10 * n11) = n2)) → (n10 = (Nat.succ 0))))) → ((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n1)) → ((∃ n11 : Nat, ((n10 * n11) = n3)) → (n10 = (Nat.succ 0))))) → (((∃ n10 : Nat, ((n4 * n10) = n0)) ∧ ((∃ n10 : Nat, ((n4 * n10) = n3)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n0)) → ((∃ n11 : Nat, ((n10 * n11) = n3)) → (∃ n11 : Nat, ((n10 * n11) = n4))))))) → (((∃ n10 : Nat, ((n5 * n10) = n1)) ∧ ((∃ n10 : Nat, ((n5 * n10) = n2)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n1)) → ((∃ n11 : Nat, ((n10 * n11) = n2)) → (∃ n11 : Nat, ((n10 * n11) = n5))))))) → ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n4)) → ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n5)) → (((n4 * n6) = n0) → (((n5 * n7) = n1) → (((n5 * n8) = n2) → (((n4 * n9) = n3) → ((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = (n6 * n7))) → ((∃ n11 : Nat, ((n10 * n11) = (n8 * n9))) → (n10 = (Nat.succ 0))))) ∧ ((∃ n10 : Nat, (((n4 * n5) * n10) = (n0 * n1))) ∧ ((∃ n10 : Nat, (((n4 * n5) * n10) = (n2 * n3))) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = (n0 * n1))) → ((∃ n11 : Nat, ((n10 * n11) = (n2 * n3))) → (∃ n11 : Nat, ((n10 * n11) = (n4 * n5))))))))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n1 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (((n1 * n2) + n3) = n0))))) → ((n1 = (Nat.succ 0)) → (n2 = n0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) → (∃ n3 : Nat, (((Nat.succ (n0 * n2)) + n3) = (n1 * n2)))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n3)) → (∃ n4 : Nat, (((Nat.succ ((n2 + n0) + (n1 + 0))) + n4) = ((0 + n1) + (n0 + n3)))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n4 + (n1 + n2)) = (n5 + (n0 + n3))) → ((∃ n7 : Nat, (((Nat.succ (n0 + n3)) + n7) = (n1 + (n2 + n6)))) → (∃ n7 : Nat, (((Nat.succ (n4 + 0)) + n7) = (n5 + n6)))))))))))))) :=
  RatCFPriorPeanis.export_correct verified RatCFPriorPeanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end RatCFPriorReplay

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace RatCFPriorReplay
open RatCFPriorPeanis

theorem paProof :
    target.scoped 0 0 ∧ target.firstOrder ∧ Derives .pa [] target :=
  (accept_iff (m := .pa) (p := target)).mp ⟨certificate, verified⟩

theorem paSound (ρ : Env) : Holds ρ target :=
  accept_sound verified ρ

theorem paConsistent : ¬ Derives .pa [] .bot :=
  consistent .pa

#print axioms verified
#print axioms paProof
#print axioms paSound
#print axioms paConsistent

open Lean in
run_cmd do
  for n in [``verified, ``paProof, ``paSound, ``paConsistent] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"

end RatCFPriorReplay
