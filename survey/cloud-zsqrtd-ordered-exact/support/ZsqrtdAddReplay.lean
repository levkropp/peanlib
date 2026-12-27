-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact ZsqrtdAddReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace ZsqrtdAddPA.Peanis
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

end ZsqrtdAddPA.Peanis



namespace ZsqrtdAddPA.Peanis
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

end ZsqrtdAddPA.Peanis



namespace ZsqrtdAddPA.Peanis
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

end ZsqrtdAddPA.Peanis



namespace ZsqrtdAddPA.Peanis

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

end ZsqrtdAddPA.Peanis



namespace ZsqrtdAddPA.Peanis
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

end ZsqrtdAddPA.Peanis



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace ZsqrtdAddPA.Peanis.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``ZsqrtdAddPA.Peanis.Term.var
  | "z" => some ``ZsqrtdAddPA.Peanis.Term.zero
  | "s" => some ``ZsqrtdAddPA.Peanis.Term.succ
  | "+" => some ``ZsqrtdAddPA.Peanis.Term.add
  | "*" => some ``ZsqrtdAddPA.Peanis.Term.mul
  | "bot" => some ``ZsqrtdAddPA.Peanis.Form.bot
  | "=" => some ``ZsqrtdAddPA.Peanis.Form.eq
  | "in" => some ``ZsqrtdAddPA.Peanis.Form.mem
  | "imp" => some ``ZsqrtdAddPA.Peanis.Form.imp
  | "all" => some ``ZsqrtdAddPA.Peanis.Form.allN
  | "allS" => some ``ZsqrtdAddPA.Peanis.Form.allS
  | "refl" => some ``ZsqrtdAddPA.Peanis.Law.refl
  | "inj" => some ``ZsqrtdAddPA.Peanis.Law.injective
  | "nz" => some ``ZsqrtdAddPA.Peanis.Law.nonzero
  | "add0" => some ``ZsqrtdAddPA.Peanis.Law.addZero
  | "addS" => some ``ZsqrtdAddPA.Peanis.Law.addSucc
  | "mul0" => some ``ZsqrtdAddPA.Peanis.Law.mulZero
  | "mulS" => some ``ZsqrtdAddPA.Peanis.Law.mulSucc
  | "?" => some ``ZsqrtdAddPA.Peanis.Proof.hole
  | "hyp" => some ``ZsqrtdAddPA.Peanis.Proof.hyp
  | "law" => some ``ZsqrtdAddPA.Peanis.Proof.law
  | "intro" => some ``ZsqrtdAddPA.Peanis.Proof.intro
  | "mp" => some ``ZsqrtdAddPA.Peanis.Proof.app
  | "dne" => some ``ZsqrtdAddPA.Peanis.Proof.dne
  | "gen" => some ``ZsqrtdAddPA.Peanis.Proof.genN
  | "genS" => some ``ZsqrtdAddPA.Peanis.Proof.genS
  | "spec" => some ``ZsqrtdAddPA.Peanis.Proof.specN
  | "specS" => some ``ZsqrtdAddPA.Peanis.Proof.specS
  | "subst" => some ``ZsqrtdAddPA.Peanis.Proof.subst
  | "ind" => some ``ZsqrtdAddPA.Peanis.Proof.ind
  | "comp" => some ``ZsqrtdAddPA.Peanis.Proof.comp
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

elab "zsqrtd_add_pa_table% " table:str : term => readTable constructorName table.getString

end ZsqrtdAddPA.Peanis.Export



namespace ZsqrtdAddPA.PeanisMeta.Direct
open ZsqrtdAddPA.Peanis Lean
set_option maxRecDepth 16384
set_option genInjectivity false

-- Only data constructors are recognized, never arbitrary computation/evaluation.
inductive Tag where
  | termVar | termZero | termSucc | termAdd | termMul
  | formBot | formEq | formMem | formImp | formAllN | formAllS
  | lawRefl | lawInjective | lawNonzero | lawAddZero | lawAddSucc | lawMulZero | lawMulSucc
  | proofHole | proofHyp | proofLaw | proofIntro | proofApp | proofDne | proofGenN | proofGenS
  | proofSpecN | proofSpecS | proofSubst | proofInd | proofComp
  deriving DecidableEq, Repr
def tagOf (n : Name) : Option Tag :=
  [(``Term.var,.termVar),(``Term.zero,.termZero),(``Term.succ,.termSucc),(``Term.add,.termAdd),(``Term.mul,.termMul),
    (``Form.bot,.formBot),(``Form.eq,.formEq),(``Form.mem,.formMem),(``Form.imp,.formImp),(``Form.allN,.formAllN),(``Form.allS,.formAllS),
    (``Law.refl,.lawRefl),(``Law.injective,.lawInjective),(``Law.nonzero,.lawNonzero),(``Law.addZero,.lawAddZero),(``Law.addSucc,.lawAddSucc),(``Law.mulZero,.lawMulZero),(``Law.mulSucc,.lawMulSucc),
    (``Proof.hole,.proofHole),(``Proof.hyp,.proofHyp),(``Proof.law,.proofLaw),(``Proof.intro,.proofIntro),(``Proof.app,.proofApp),(``Proof.dne,.proofDne),(``Proof.genN,.proofGenN),(``Proof.genS,.proofGenS),(``Proof.specN,.proofSpecN),(``Proof.specS,.proofSpecS),(``Proof.subst,.proofSubst),(``Proof.ind,.proofInd),(``Proof.comp,.proofComp)]
    |>.findSome? fun (k,t) => if k == n then some t else none

def arity : Tag → Nat
  | .termZero | .formBot | .proofHole | .proofHyp => 0
  | .termVar | .termSucc | .formAllN | .formAllS | .lawRefl | .lawNonzero
  | .lawAddZero | .lawMulZero | .proofLaw | .proofIntro | .proofDne | .proofGenN
  | .proofGenS | .proofInd | .proofComp => 1
  | .termAdd | .termMul | .formEq | .formMem | .formImp | .lawInjective
  | .lawAddSucc | .lawMulSucc => 2
  | .proofApp | .proofSpecN | .proofSpecS => 3
  | .proofSubst => 5

inductive Value where
  | nat (n : Nat)
  | term (t : ZsqrtdAddPA.Peanis.Term)
  | form (p : Form)
  | law (l : Law)
  | proof (d : Proof)
  | pending (t : Tag) (args : List Value)

def construct : Tag → List Value → Option Value
  | .termVar,[.nat n] => some (.term (.var n))
  | .termZero,[] => some (.term .zero)
  | .termSucc,[.term a] => some (.term (.succ a))
  | .termAdd,[.term a,.term b] => some (.term (.add a b))
  | .termMul,[.term a,.term b] => some (.term (.mul a b))
  | .formBot,[] => some (.form .bot)
  | .formEq,[.term a,.term b] => some (.form (.eq a b))
  | .formMem,[.term a,.nat i] => some (.form (.mem a i))
  | .formImp,[.form a,.form b] => some (.form (.imp a b))
  | .formAllN,[.form p] => some (.form (.allN p))
  | .formAllS,[.form p] => some (.form (.allS p))
  | .lawRefl,[.term a] => some (.law (.refl a))
  | .lawInjective,[.term a,.term b] => some (.law (.injective a b))
  | .lawNonzero,[.term a] => some (.law (.nonzero a))
  | .lawAddZero,[.term a] => some (.law (.addZero a))
  | .lawAddSucc,[.term a,.term b] => some (.law (.addSucc a b))
  | .lawMulZero,[.term a] => some (.law (.mulZero a))
  | .lawMulSucc,[.term a,.term b] => some (.law (.mulSucc a b))
  | .proofHole,[] => some (.proof .hole)
  | .proofHyp,[] => some (.proof .hyp)
  | .proofLaw,[.law l] => some (.proof (.law l))
  | .proofIntro,[.proof d] => some (.proof (.intro d))
  | .proofApp,[.form a,.proof f,.proof x] => some (.proof (.app a f x))
  | .proofDne,[.proof d] => some (.proof (.dne d))
  | .proofGenN,[.proof d] => some (.proof (.genN d))
  | .proofGenS,[.proof d] => some (.proof (.genS d))
  | .proofSpecN,[.form p,.term t,.proof d] => some (.proof (.specN p t d))
  | .proofSpecS,[.form p,.nat i,.proof d] => some (.proof (.specS p i d))
  | .proofSubst,[.form p,.term a,.term b,.proof e,.proof d] => some (.proof (.subst p a b e d))
  | .proofInd,[.form p] => some (.proof (.ind p))
  | .proofComp,[.form p] => some (.proof (.comp p))
  | _,_ => none

def makeConst (t : Tag) : Option Value :=
  if arity t == 0 then construct t [] else some (.pending t [])

def apply : Value → Value → Option Value
  | .pending t as,a =>
    let args := as ++ [a]
    if args.length < arity t then some (.pending t args)
    else if args.length == arity t then construct t args else none
  | _,_ => none


abbrev DecodeM := StateM (Std.HashMap Expr (Option Value))

def decodeExpr : Expr → DecodeM (Option Value)
  | e => do
    let cache ← get
    if let some v := cache[e]? then return v
    let v ← match _he : e with
      | .const n us => pure (if us.isEmpty then (tagOf n).bind makeConst else none)
      | .app f a =>
        let fv ← decodeExpr f
        let av ← decodeExpr a
        pure (do apply (← fv) (← av))
      | .lit (.natVal n) => pure (some (.nat n))
      | _ => pure none
    modify (·.insert e v)
    return v
termination_by e => sizeOf e
decreasing_by
  all_goals
    simp_wf
    change _ < sizeOf e
    rw [_he]
    simp
    omega

def decode (e : Expr) : Option Value := (decodeExpr e).run' {}

def c (n : Name) (us : List Level := []) : Expr := .const n us
def a (n : Name) (xs : Array Expr) (us : List Level := []) : Expr := mkAppN (c n us) xs
def pa : Expr := c ``Theory.pa
def qNil : Expr := a ``List.nil #[c ``Form] [.zero]
def reflTrue : Expr := a ``Eq.refl #[c ``Bool,c ``Bool.true] [.succ .zero]
def deriveType (g p : Expr) : Expr := a ``Derives #[pa,g,p]

-- The emitter is an untrusted proof-term producer. Only the stock kernel
-- declaration gate below grants theorem acceptance.
abbrev M := StateT (Std.HashMap Expr Expr) Option

def intern (e : Expr) : M Expr := do
  let s ← get
  match s[e]? with
  | some old => return old
  | none => set (s.insert e e); return e

def cM (n : Name) (us : List Level := []) : M Expr := intern (.const n us)
def aM (n : Name) (xs : Array Expr) (us : List Level := []) : M Expr := do
  let f ← cM n us
  xs.foldlM (fun f x => intern (.app f x)) f
def natM (n : Nat) : M Expr := intern (.lit (.natVal n))

def termM : ZsqrtdAddPA.Peanis.Term → M Expr
  | .var n => do aM ``ZsqrtdAddPA.Peanis.Term.var #[← natM n]
  | .zero => cM ``ZsqrtdAddPA.Peanis.Term.zero
  | .succ x => do aM ``ZsqrtdAddPA.Peanis.Term.succ #[← termM x]
  | .add x y => do aM ``ZsqrtdAddPA.Peanis.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``ZsqrtdAddPA.Peanis.Term.mul #[← termM x,← termM y]
def formM : Form → M Expr
  | .bot => cM ``Form.bot
  | .eq x y => do aM ``Form.eq #[← termM x,← termM y]
  | .mem x i => do aM ``Form.mem #[← termM x,← natM i]
  | .imp p q => do aM ``Form.imp #[← formM p,← formM q]
  | .allN p => do aM ``Form.allN #[← formM p]
  | .allS p => do aM ``Form.allS #[← formM p]
def lawM : Law → M Expr
  | .refl t => do aM ``Law.refl #[← termM t]
  | .injective x y => do aM ``Law.injective #[← termM x,← termM y]
  | .nonzero t => do aM ``Law.nonzero #[← termM t]
  | .addZero t => do aM ``Law.addZero #[← termM t]
  | .addSucc x y => do aM ``Law.addSucc #[← termM x,← termM y]
  | .mulZero t => do aM ``Law.mulZero #[← termM t]
  | .mulSucc x y => do aM ``Law.mulSucc #[← termM x,← termM y]

/-- Reify every certificate constructor exactly, using the same shared
expression representation as the direct emitter. -/
def proofM : Proof → M Expr
  | .hole => cM ``Proof.hole
  | .hyp => cM ``Proof.hyp
  | .law l => do aM ``Proof.law #[← lawM l]
  | .intro d => do aM ``Proof.intro #[← proofM d]
  | .app q f x => do aM ``Proof.app #[← formM q,← proofM f,← proofM x]
  | .dne d => do aM ``Proof.dne #[← proofM d]
  | .genN d => do aM ``Proof.genN #[← proofM d]
  | .genS d => do aM ``Proof.genS #[← proofM d]
  | .specN p t d => do aM ``Proof.specN #[← formM p,← termM t,← proofM d]
  | .specS p i d => do aM ``Proof.specS #[← formM p,← natM i,← proofM d]
  | .subst p a b e d => do aM ``Proof.subst #[← formM p,← termM a,← termM b,← proofM e,← proofM d]
  | .ind p => do aM ``Proof.ind #[← formM p]
  | .comp p => do aM ``Proof.comp #[← formM p]

def reifyInputs (p : Form) (d : Proof) : Option (Expr × Expr) := do
  let act : M (Expr × Expr) := do
    let pe ← formM p
    let de ← proofM d
    return (pe,de)
  let (pair,_) ← act.run {}
  return pair
/-- Keep exact contexts and all tail expressions shared. Membership traversal
never reconstructs lists or formula quotation. -/
structure Ctx where
  forms : List Form
  cells : List (Form × Expr × Expr)
  expr : Expr

def nilM : M Ctx := do
  let e ← aM ``List.nil #[← cM ``Form] [.zero]
  return ⟨[],[],e⟩
def consM (p : Form) (pe : Expr) (g : Ctx) : M Ctx := do
  let e ← aM ``List.cons #[← cM ``Form,pe,g.expr] [.zero]
  return ⟨p::g.forms,(p,pe,g.expr)::g.cells,e⟩
def ctxM : List Form → M Ctx
  | [] => nilM
  | p::ps => do consM p (← formM p) (← ctxM ps)

def memberM (p : Form) (pe : Expr) : List (Form × Expr × Expr) → M Expr
  | [] => failure
  | (q,qe,tail)::qs => do
    if p == q then
      aM ``List.Mem.head #[← cM ``Form,pe,tail] [.zero]
    else
      aM ``List.Mem.tail #[← cM ``Form,pe,qe,tail,← memberM p pe qs] [.zero]

def emitM (g : Ctx) (p : Form) (pe : Expr) :
    Proof → M Expr
  | .hole => failure
  | .hyp => do aM ``Derives.hyp #[pa,g.expr,pe,← memberM p pe g.cells]
  | .law l => do
    if p == l.claim then aM ``Derives.law #[pa,g.expr,← lawM l] else failure
  | .intro d => do
    let .imp q r := p | failure
    if !(Theory.pa.permits q) then failure else do
      let qe ← formM q
      let re ← formM r
      let h ← emitM (← consM q qe g) r re d
      aM ``Derives.intro #[pa,qe,g.expr,re,reflTrue,h]
  | .app q f x => do
    if !(Theory.pa.permits q) then failure else do
      let qe ← formM q
      let hf ← emitM g (.imp q p) (← aM ``Form.imp #[qe,pe]) f
      let hx ← emitM g q qe x
      aM ``Derives.app #[pa,qe,g.expr,pe,reflTrue,hf,hx]
  | .dne d => do
    let q := p.neg.neg
    let h ← emitM g q (← formM q) d
    aM ``Derives.dne #[pa,g.expr,pe,h]
  | .genN d => do
    let .allN q := p | failure
    let qg := g.forms.map Form.upN
    let qe ← formM q
    let h ← emitM (← ctxM qg) q qe d
    aM ``Derives.genN #[pa,qe,g.expr,h]
  | .genS _ => failure
  | .specN q t d => do
    if !(Theory.pa.permits q) || p != q.atN t then failure else do
      let qe ← formM q
      let h ← emitM g (.allN q) (← aM ``Form.allN #[qe]) d
      aM ``Derives.specN #[pa,qe,g.expr,← termM t,reflTrue,h]
  | .specS .. => failure
  | .subst q x y e d => do
    if !(Theory.pa.permits q) || p != q.atN y then failure else do
      let eq := Form.eq x y
      let src := q.atN x
      let h₁ ← emitM g eq (← aM ``Form.eq #[← termM x,← termM y]) e
      let h₂ ← emitM g src (← formM src) d
      aM ``Derives.subst #[pa,g.expr,← termM x,← termM y,← formM q,reflTrue,h₁,h₂]
  | .ind q => do
    if Theory.pa.permits q && q.arith && p == q.inductionAx then
      aM ``Derives.ind #[pa,g.expr,← formM q,reflTrue,reflTrue]
    else failure
  | .comp _ => failure

def run (p : Form) (d : Proof) : Option ((Expr × Expr) × Nat) := do
  let action : M (Expr × Expr) := do
    let pe ← formM p
    let g ← nilM
    let pr ← emitM g p pe d
    return (deriveType g.expr pe,pr)
  let (res,cache) ← action.run {}
  return (res,cache.size)

def readDataDef (env : Environment) (n ty : Name) : Except String (Expr × Value) := do
  let some (.defnInfo d) := env.find? n | throw s!"missing data definition {n}"
  if !d.levelParams.isEmpty || d.type != .const ty [] || d.safety != .safe then
    throw s!"not a safe monomorphic data definition {n}"
  let some v := decode d.value | throw s!"unsupported constructor data {n}"
  return (d.value,v)

/-- Build a closed direct PA proof for precisely the actual elaborated target
definition. Stock Kernel.isDefEq compares emitter type to actual target,
then official addDecl checks emitted proof value. The zero-axiom audit is
separate. No compiled Boolean result is used as a proof. -/
def install (target cert theoremName : Name) : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let .ok (rawTarget,.form p) := readDataDef env target ``Form | throwError "direct verifier: malformed target data"
  let .ok (rawCert,.proof d) := readDataDef env cert ``Proof | throwError "direct verifier: malformed proof data"
  let some (targetData,certData) := reifyInputs p d | throwError "direct verifier: could not reify exact inputs"
  unless targetData == rawTarget && certData == rawCert do
    throwError "direct verifier: data roundtrip mismatch"
  let some ((ty,value),_) := run p d | throwError "direct verifier: no PA derivation"
  let expected := deriveType qNil (.const target [])
  let .ok true := Kernel.isDefEq env {} ty expected | throwError "direct verifier: exact target type mismatch"
  Elab.Command.liftCoreM <| addDecl (.thmDecl {name:=theoremName,levelParams:=[],type:=expected,value:=value})
  unless (← collectAxioms theoremName).isEmpty do throwError "direct verifier: unexpected proof axiom"

end ZsqrtdAddPA.PeanisMeta.Direct

open ZsqrtdAddPA.Peanis Lean
namespace ZsqrtdAddPA.PeanisMeta.Checked
open ZsqrtdAddPA.PeanisMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (ZsqrtdAddPA.Peanis.decHyp p g) h

theorem lawOk (g : List Form) (l : Law) : check .pa g l.claim (.law l) = true := by
  unfold check
  exact decide_eq_true rfl

theorem introOk (g : List Form) (q p : Form) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa (q :: g) p d = true) :
    check .pa g (.imp q p) (.intro d) = true := both hq h

theorem appOk (g : List Form) (q p : Form) (f x : Proof)
    (hq : Theory.pa.permits q = true) (hf : check .pa g (.imp q p) f = true)
    (hx : check .pa g q x = true) :
    check .pa g p (.app q f x) = true := both (both hq hf) hx

theorem dneOk (g : List Form) (p : Form) (d : Proof)
    (h : check .pa g p.neg.neg d = true) : check .pa g p (.dne d) = true := h

theorem genOk (g : List Form) (p : Form) (d : Proof)
    (h : check .pa (g.map Form.upN) p d = true) : check .pa g (.allN p) (.genN d) = true := h

theorem specOk (g : List Form) (q : Form) (t : ZsqrtdAddPA.Peanis.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : ZsqrtdAddPA.Peanis.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end ZsqrtdAddPA.PeanisMeta.Checked

namespace ZsqrtdAddPA.PeanisMeta.Checked
open ZsqrtdAddPA.Peanis Lean Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

/-- The certificate-specific checker proof producer. Returns the exact
constructor certificate alongside a proof of check pa g p cert = true. -/
def emit (g : Ctx) (p : Form) (pe : Expr) : Proof → M (Expr × Expr)
  | .hole => failure
  | .hyp => do
    let d ← cM ``Proof.hyp
    let h ← aM ``hypOk #[g.expr,pe,← memberM p pe g.cells]
    pure (d,h)
  | .law l => do
    if p != l.claim then failure else
      let le ← lawM l
      pure (← aM ``Proof.law #[le],← aM ``lawOk #[g.expr,le])
  | .intro d => do
    let .imp q r := p | failure
    if !(Theory.pa.permits q) then failure else
      let qe ← formM q
      let re ← formM r
      let (de,h) ← emit (← consM q qe g) r re d
      pure (← aM ``Proof.intro #[de],← aM ``introOk #[g.expr,qe,re,de,reflTrue,h])
  | .app q f x => do
    if !(Theory.pa.permits q) then failure else
      let qe ← formM q
      let (fe,hf) ← emit g (.imp q p) (← aM ``Form.imp #[qe,pe]) f
      let (xe,hx) ← emit g q qe x
      pure (← aM ``Proof.app #[qe,fe,xe],← aM ``appOk #[g.expr,qe,pe,fe,xe,reflTrue,hf,hx])
  | .dne d => do
    let q := p.neg.neg
    let (de,h) ← emit g q (← formM q) d
    pure (← aM ``Proof.dne #[de],← aM ``dneOk #[g.expr,pe,de,h])
  | .genN d => do
    let .allN q := p | failure
    let qe ← formM q
    let (de,h) ← emit (← ctxM (g.forms.map Form.upN)) q qe d
    pure (← aM ``Proof.genN #[de],← aM ``genOk #[g.expr,qe,de,h])
  | .genS _ => failure
  | .specN q t d => do
    if !(Theory.pa.permits q) || p != q.atN t then failure else
      let qe ← formM q
      let te ← termM t
      let (de,h) ← emit g (.allN q) (← aM ``Form.allN #[qe]) d
      pure (← aM ``Proof.specN #[qe,te,de],← aM ``specOk #[g.expr,qe,te,de,reflTrue,h])
  | .specS .. => failure
  | .subst q x y e d => do
    if !(Theory.pa.permits q) || p != q.atN y then failure else
      let qe ← formM q
      let xe ← termM x
      let ye ← termM y
      let (ee,he) ← emit g (.eq x y) (← aM ``Form.eq #[xe,ye]) e
      let src := q.atN x
      let (de,hd) ← emit g src (← formM src) d
      pure (← aM ``Proof.subst #[qe,xe,ye,ee,de],← aM ``substOk #[g.expr,qe,xe,ye,ee,de,reflTrue,he,hd])
  | .ind q => do
    if Theory.pa.permits q && q.arith && p == q.inductionAx then
      let qe ← formM q
      pure (← aM ``Proof.ind #[qe],← aM ``indOk #[g.expr,qe,reflTrue,reflTrue])
    else failure
  | .comp _ => failure

def checkedType (p d : Expr) : Expr :=
  a ``Eq #[c ``Bool, a ``accept #[pa,p,d],c ``Bool.true] [.succ .zero]

def run (p : Form) (d : Proof) : Option ((Expr × Expr × Expr) × Nat) := do
  if !(p.scoped 0 0) || !(Theory.pa.permits p) then failure else
    let action : M (Expr × Expr × Expr) := do
      let pe ← formM p
      let (de,h) ← emit (← nilM) p pe d
      return (pe,de,← aM ``acceptOk #[pe,de,reflTrue,reflTrue,h])
    let (res,cache) ← action.run {}
    return (res,cache.size)

def install (target cert theoremName : Name) : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let .ok (rawTarget,.form p) := Direct.readDataDef env target ``Form | throwError "malformed target data"
  let .ok (rawCert,.proof d) := Direct.readDataDef env cert ``Proof | throwError "malformed cert data"
  let some ((te,de,value),_) := run p d | throwError "no certificate-specific proof"
  unless te == rawTarget && de == rawCert do throwError "exact constructor-data mismatch"
  let expected := checkedType (.const target []) (.const cert [])
  let ty := checkedType te de
  let .ok true := Kernel.isDefEq env {} ty expected | throwError "certificate-specific type mismatch"
  Elab.Command.liftCoreM <| addDecl (.thmDecl {name:=theoremName,levelParams:=[],type:=expected,value:=value})
  unless (← collectAxioms theoremName).isEmpty do throwError "unexpected proof axiom"
end ZsqrtdAddPA.PeanisMeta.Checked



namespace ZsqrtdAddReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : ZsqrtdAddPA.Peanis.Form :=
  zsqrtd_add_pa_table% "v n11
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
v n5
v n4
* 13 14
= 15 3
= 1 3
bot
imp 17 18
= 6 3
imp 19 20
s 3
* 22 0
* 23 0
v n0
+ 24 25
v n13
* 27 1
* 28 1
= 26 29
imp 30 18
all 31
imp 32 18
imp 19 33
imp 20 18
* 27 5
* 36 5
+ 37 25
v n12
* 22 39
* 40 39
= 38 41
imp 42 18
all 43
imp 44 18
imp 35 45
imp 46 18
imp 34 47
imp 48 18
imp 49 18
imp 21 50
imp 51 18
= 10 3
imp 53 18
= 14 3
imp 54 55
* 22 9
* 57 9
+ 58 25
* 27 10
* 60 10
= 59 61
imp 62 18
all 63
imp 64 18
imp 54 65
imp 55 18
* 27 13
* 68 13
+ 69 25
* 22 6
* 71 6
= 70 72
imp 73 18
all 74
imp 75 18
imp 67 76
imp 77 18
imp 66 78
imp 79 18
imp 80 18
imp 56 81
imp 82 18
v n3
v n2
* 84 85
= 86 3
v n1
* 88 25
= 89 3
+ 0 9
+ 91 85
+ 1 10
+ 93 84
= 92 94
+ 5 13
+ 96 25
+ 6 14
+ 98 88
= 97 99
= 85 3
imp 101 18
= 25 3
imp 102 103
* 22 84
* 105 84
+ 106 25
* 27 85
* 108 85
= 107 109
imp 110 18
all 111
imp 112 18
imp 102 113
imp 103 18
* 27 88
* 116 88
+ 117 25
* 22 14
* 119 14
= 118 120
imp 121 18
all 122
imp 123 18
imp 115 124
imp 125 18
imp 114 126
imp 127 18
imp 128 18
imp 104 129
imp 130 18
imp 100 131
imp 95 132
imp 90 133
imp 87 134
imp 83 135
imp 52 136
imp 16 137
imp 12 138
imp 8 139
imp 4 140
all 141
all 142
all 143
all 144
all 145
all 146
all 147
all 148
all 149
all 150
all 151
all 152
all 153"
noncomputable def certificate : ZsqrtdAddPA.Peanis.Proof :=
  zsqrtd_add_pa_table% "z
v n0
+ 0 1
= 2 1
all 3
v n1
s 5
+ 6 1
+ 5 1
s 8
= 7 9
all 10
all 11
+ 1 5
= 8 13
all 14
all 15
v n2
+ 17 5
+ 18 1
+ 17 8
= 19 20
all 21
all 22
all 23
+ 17 1
+ 25 5
= 19 26
all 27
all 28
all 29
+ 5 25
= 20 31
all 32
all 33
all 34
= 25 8
= 17 5
imp 36 37
all 38
all 39
all 40
+ 1 17
= 42 13
imp 43 37
all 44
all 45
all 46
* 0 1
= 48 0
all 49
s 0
* 1 51
= 52 1
all 53
* 51 1
= 55 1
all 56
* 6 1
* 5 1
+ 59 1
= 58 60
all 61
all 62
* 1 5
= 59 64
all 65
all 66
* 17 8
* 17 5
* 17 1
+ 69 70
= 68 71
all 72
all 73
all 74
* 18 1
+ 70 59
= 76 77
all 78
all 79
all 80
* 69 1
* 17 59
= 82 83
all 84
all 85
all 86
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
s 17
+ 159 1
= 160 6
imp 161 89
all 162
imp 163 89
imp 108 164
all 165
all 166
= 7 5
imp 168 89
all 169
imp 170 89
imp 171 89
all 172
= 160 5
imp 174 89
all 175
imp 176 89
imp 104 89
imp 177 178
all 179
all 180
= 1 0
imp 182 89
s 1
= 5 184
imp 185 89
all 186
imp 187 89
imp 183 188
all 189
imp 108 89
= 8 17
imp 192 89
all 193
imp 194 89
imp 191 195
all 196
all 197
imp 178 177
imp 108 199
all 200
all 201
+ 51 1
= 203 17
imp 204 89
all 205
imp 206 89
= 203 5
imp 208 89
all 209
imp 210 89
= 203 69
imp 212 89
all 213
imp 214 89
imp 211 215
imp 207 216
all 217
all 218
= 59 0
= 5 0
imp 221 89
imp 222 182
imp 220 223
all 224
all 225
imp 183 221
imp 220 227
all 228
all 229
= 113 18
= 17 113
imp 221 232
imp 231 233
all 234
all 235
all 236
all 237
= 112 18
imp 182 239
imp 231 240
all 241
all 242
all 243
all 244
+ 0 5
= 25 246
= 5 17
imp 248 89
imp 182 249
imp 250 89
imp 247 251
imp 220 252
all 253
all 254
all 255
= 25 127
imp 257 89
all 258
imp 259 89
v n6
* 261 127
* 262 127
+ 263 1
v n5
* 265 112
* 266 112
= 264 267
imp 268 89
all 269
imp 270 89
* 261 17
* 272 17
+ 273 1
* 265 5
* 275 5
= 274 276
imp 277 89
all 278
imp 279 89
imp 271 280
imp 121 281
imp 260 282
all 283
all 284
all 285
all 286
all 287
all 288
* 112 17
= 290 0
+ 261 17
+ 265 112
= 292 293
= 128 246
* 51 261
* 296 261
+ 297 1
v n8
* 299 265
* 300 265
= 298 301
imp 302 89
all 303
imp 304 89
= 17 0
imp 306 89
imp 307 182
* 51 112
* 309 112
+ 310 1
* 299 17
* 312 17
= 311 313
imp 314 89
all 315
imp 316 89
imp 307 317
* 299 5
* 319 5
+ 320 1
* 51 127
* 322 127
= 321 323
imp 324 89
all 325
imp 326 89
imp 183 327
imp 328 89
imp 318 329
imp 330 89
imp 331 89
imp 308 332
imp 333 89
imp 305 334
imp 295 335
imp 294 336
imp 220 337
imp 291 338
all 339
all 340
all 341
all 342
all 343
all 344
all 345
all 346
= 7 17
imp 348 89
all 349
imp 350 89
imp 191 351
all 352
all 353
imp 177 89
imp 355 195
all 356
all 357
* 5 5
s 359
+ 360 1
* 6 6
= 361 362
imp 363 89
all 364
imp 365 89
all 366
* 17 17
+ 368 1
= 369 359
imp 370 89
all 371
imp 372 89
imp 373 108
all 374
all 375
* 261 146
+ 377 1
* 265 148
= 378 379
imp 380 89
all 381
imp 382 89
imp 280 383
imp 271 384
all 385
all 386
all 387
all 388
all 389
all 390
* 261 133
* 392 133
+ 393 1
* 265 135
* 395 135
= 394 396
imp 397 89
all 398
imp 399 89
imp 280 400
imp 271 401
all 402
all 403
all 404
all 405
all 406
all 407
= 0 0
imp 222 409
* 51 17
* 411 17
+ 412 1
* 148 5
= 413 414
imp 415 89
all 416
imp 417 89
imp 222 418
imp 409 89
* 112 0
* 421 0
+ 422 1
* 51 0
* 424 0
= 423 425
imp 426 89
all 427
imp 428 89
imp 420 429
imp 430 89
imp 419 431
imp 432 89
imp 433 89
imp 410 434
imp 435 89
imp 436 418
all 437
all 438
all 439
v n7
= 441 0
imp 442 89
imp 443 409
* 51 299
* 445 299
+ 446 1
v n9
* 448 441
* 449 441
= 447 450
imp 451 89
all 452
imp 453 89
imp 443 454
* 448 0
* 456 0
+ 457 1
= 458 425
imp 459 89
all 460
imp 461 89
imp 420 462
imp 463 89
imp 455 464
imp 465 89
imp 466 89
imp 444 467
imp 468 89
= 265 0
imp 470 89
imp 471 409
* 448 265
* 473 265
= 298 474
imp 475 89
all 476
imp 477 89
imp 471 478
imp 479 464
imp 480 89
imp 481 89
imp 472 482
imp 483 89
+ 0 0
+ 485 17
+ 441 265
+ 487 112
= 486 488
+ 261 127
+ 490 1
+ 485 5
= 491 492
* 448 17
* 494 17
= 311 495
imp 496 89
all 497
imp 498 89
imp 307 499
* 448 5
* 501 5
+ 502 1
= 503 323
imp 504 89
all 505
imp 506 89
imp 183 507
imp 508 89
imp 500 509
imp 510 89
imp 511 89
imp 308 512
imp 513 89
imp 493 514
imp 489 515
imp 220 516
imp 291 517
imp 484 518
imp 469 519
all 520
all 521
all 522
all 523
all 524
all 525
all 526
all 527
all 528
* 441 265
* 530 265
+ 531 1
= 532 297
imp 533 89
all 534
imp 535 89
+ 323 1
* 441 112
* 538 112
= 537 539
imp 540 89
all 541
imp 542 89
+ 265 5
= 112 544
= 127 25
imp 222 89
imp 546 547
imp 545 548
imp 543 549
imp 536 550
all 551
all 552
all 553
all 554
all 555
all 556
all 557
+ 450 1
= 559 446
imp 560 89
all 561
imp 562 89
+ 441 17
= 564 293
+ 261 5
= 128 566
imp 567 308
imp 565 568
imp 220 569
imp 291 570
imp 478 571
imp 563 572
all 573
all 574
all 575
all 576
all 577
all 578
all 579
all 580
all 581
s 127
+ 583 1
= 584 112
imp 585 89
all 586
imp 587 89
s 133
+ 589 1
= 590 135
imp 591 89
all 592
imp 593 89
imp 108 594
imp 588 595
all 596
all 597
all 598
all 599
+ 267 1
= 601 263
imp 602 89
all 603
imp 604 89
imp 400 280
imp 605 606
all 607
all 608
all 609
all 610
all 611
all 612
imp 567 514
imp 565 614
imp 220 615
imp 291 616
imp 478 617
imp 563 618
all 619
all 620
all 621
all 622
all 623
all 624
all 625
all 626
all 627
imp 420 182
+ 425 1
= 630 422
imp 631 89
all 632
imp 633 89
imp 420 634
+ 414 1
= 636 412
imp 637 89
all 638
imp 639 89
imp 183 640
imp 641 89
imp 635 642
imp 643 89
imp 644 89
imp 629 645
imp 646 89
imp 647 640
all 648
all 649
all 650
= 127 0
imp 420 652
= 630 457
imp 654 89
all 655
imp 656 89
imp 420 657
imp 652 89
+ 474 1
= 660 297
imp 661 89
all 662
imp 663 89
imp 659 664
imp 665 89
imp 658 666
imp 667 89
imp 668 89
imp 653 669
imp 670 89
+ 0 265
+ 672 17
+ 441 0
+ 674 112
= 673 675
+ 261 0
+ 677 1
+ 0 127
+ 679 5
= 678 680
imp 681 514
imp 676 682
imp 220 683
imp 291 684
imp 671 685
imp 469 686
all 687
all 688
all 689
all 690
all 691
all 692
all 693
all 694
all 695
imp 420 409
= 630 474
imp 698 89
all 699
imp 700 89
imp 420 701
= 458 297
imp 703 89
all 704
imp 705 89
imp 420 706
imp 707 89
imp 702 708
imp 709 89
imp 710 89
imp 697 711
imp 712 89
imp 676 515
imp 220 714
imp 291 715
imp 713 716
imp 469 717
all 718
all 719
all 720
all 721
all 722
all 723
all 724
all 725
all 726
= 261 0
imp 420 728
imp 728 89
imp 730 563
imp 731 89
imp 658 732
imp 733 89
imp 734 89
imp 729 735
imp 736 89
+ 674 17
+ 672 112
= 738 739
+ 679 1
+ 677 5
= 741 742
imp 743 514
imp 740 744
imp 220 745
imp 291 746
imp 484 747
imp 737 748
all 749
all 750
all 751
all 752
all 753
all 754
all 755
all 756
all 757
+ 0 112
= 292 759
= 128 544
* 299 261
* 762 261
+ 763 1
* 51 441
* 765 441
= 764 766
imp 767 89
all 768
imp 769 89
imp 770 334
imp 761 771
imp 760 772
imp 220 773
imp 291 774
all 775
all 776
all 777
all 778
all 779
all 780
all 781
all 782
+ 487 17
+ 485 112
= 784 785
+ 485 1
+ 490 5
= 787 788
imp 789 514
imp 786 790
imp 220 791
imp 291 792
imp 671 793
imp 737 794
all 795
all 796
all 797
all 798
all 799
all 800
all 801
all 802
all 803
imp 786 744
imp 220 805
imp 291 806
imp 713 807
imp 737 808
all 809
all 810
all 811
all 812
all 813
all 814
all 815
all 816
all 817
= 630 450
imp 819 89
all 820
imp 821 89
imp 420 822
= 458 446
imp 824 89
all 825
imp 826 89
imp 420 827
imp 828 89
imp 823 829
imp 830 89
imp 831 89
imp 697 832
imp 833 89
imp 740 515
imp 220 835
imp 291 836
imp 484 837
imp 834 838
all 839
all 840
all 841
all 842
all 843
all 844
all 845
all 846
all 847
imp 786 682
imp 220 849
imp 291 850
imp 671 851
imp 834 852
all 853
all 854
all 855
all 856
all 857
all 858
all 859
all 860
all 861
+ 265 17
= 863 759
* 441 17
* 865 17
= 311 866
imp 867 89
all 868
imp 869 89
imp 307 870
* 441 5
* 872 5
+ 873 1
= 874 323
imp 875 89
all 876
imp 877 89
imp 183 878
imp 879 89
imp 871 880
imp 881 89
imp 882 89
imp 308 883
imp 884 89
imp 295 885
imp 864 886
imp 220 887
imp 291 888
all 889
all 890
all 891
all 892
all 893
all 894
all 895
imp 786 515
imp 220 897
imp 291 898
imp 713 899
imp 834 900
all 901
all 902
all 903
all 904
all 905
all 906
all 907
all 908
all 909
v n10
= 911 0
imp 912 89
v n13
* 914 17
* 915 17
= 311 916
imp 917 89
all 918
imp 919 89
imp 307 920
* 914 5
* 922 5
+ 923 1
= 924 323
imp 925 89
all 926
imp 927 89
imp 183 928
imp 929 89
imp 921 930
imp 931 89
imp 932 89
imp 308 933
imp 934 89
hyp
= 299 0
v n11
= 938 0
imp 913 409
* 51 938
* 941 938
+ 942 1
* 914 911
* 944 911
= 943 945
imp 946 89
all 947
imp 948 89
imp 913 949
* 914 0
* 951 0
+ 952 1
= 953 425
imp 954 89
all 955
imp 956 89
imp 420 957
imp 958 89
imp 950 959
imp 960 89
imp 961 89
imp 940 962
imp 963 89
imp 730 409
+ 766 1
* 914 261
* 967 261
= 966 968
imp 969 89
all 970
imp 971 89
imp 730 972
imp 973 959
imp 974 89
imp 975 89
imp 965 976
imp 977 89
+ 911 261
+ 979 112
= 486 980
+ 448 265
+ 982 1
= 983 492
imp 939 89
imp 985 409
v n12
* 51 987
* 988 987
+ 989 1
v n14
* 991 938
* 992 938
= 990 993
imp 994 89
all 995
imp 996 89
imp 985 997
* 991 0
* 999 0
+ 1000 1
= 1001 425
imp 1002 89
all 1003
imp 1004 89
imp 420 1005
imp 1006 89
imp 998 1007
imp 1008 89
imp 1009 89
imp 986 1010
imp 1011 89
* 991 441
* 1013 441
= 447 1014
imp 1015 89
all 1016
imp 1017 89
imp 443 1018
imp 1019 1007
imp 1020 89
imp 1021 89
imp 444 1022
imp 1023 89
* 127 112
= 1025 0
= 70 0
+ 938 441
+ 1028 127
= 785 1029
+ 979 1
= 1031 486
= 112 0
imp 1033 89
imp 1034 182
* 991 112
* 1036 112
= 537 1037
imp 1038 89
all 1039
imp 1040 89
imp 1034 1041
* 991 5
* 1043 5
+ 1044 1
* 51 265
* 1046 265
= 1045 1047
imp 1048 89
all 1049
imp 1050 89
imp 183 1051
imp 1052 89
imp 1042 1053
imp 1054 89
imp 1055 89
imp 1035 1056
imp 1057 89
imp 1032 1058
imp 1030 1059
imp 1027 1060
imp 1026 1061
imp 1024 1062
imp 1012 1063
= 987 0
imp 1065 89
imp 1066 409
* 51 914
* 1068 914
+ 1069 1
v n15
* 1071 987
* 1072 987
= 1070 1073
imp 1074 89
all 1075
imp 1076 89
imp 1066 1077
* 1071 0
* 1079 0
+ 1080 1
= 1081 425
imp 1082 89
all 1083
imp 1084 89
imp 420 1085
imp 1086 89
imp 1078 1087
imp 1088 89
imp 1089 89
imp 1067 1090
imp 1091 89
imp 937 89
imp 1093 409
* 51 448
* 1095 448
+ 1096 1
* 1071 299
* 1098 299
= 1097 1099
imp 1100 89
all 1101
imp 1102 89
imp 1093 1103
imp 1104 1087
imp 1105 89
imp 1106 89
imp 1094 1107
imp 1108 89
* 265 127
= 1110 0
+ 485 127
+ 987 299
+ 1113 265
= 1112 1114
+ 1028 1
= 1116 492
imp 659 182
+ 1047 1
* 1071 17
* 1120 17
= 1119 1121
imp 1122 89
all 1123
imp 1124 89
imp 659 1125
* 1071 5
* 1127 5
+ 1128 1
= 1129 297
imp 1130 89
all 1131
imp 1132 89
imp 183 1133
imp 1134 89
imp 1126 1135
imp 1136 89
imp 1137 89
imp 1118 1138
imp 1139 89
imp 1117 1140
imp 1115 1141
imp 220 1142
imp 1111 1143
imp 1109 1144
imp 1092 1145
all 1146
= 914 0
imp 1148 89
imp 1149 409
* 51 991
* 1151 991
+ 1152 1
v n16
* 1154 914
* 1155 914
= 1153 1156
imp 1157 89
all 1158
imp 1159 89
imp 1149 1160
* 1154 0
* 1162 0
+ 1163 1
= 1164 425
imp 1165 89
all 1166
imp 1167 89
imp 420 1168
imp 1169 89
imp 1161 1170
imp 1171 89
imp 1172 89
imp 1150 1173
imp 1174 89
= 448 0
imp 1176 89
imp 1177 409
* 51 911
* 1179 911
+ 1180 1
* 1154 448
* 1182 448
= 1181 1183
imp 1184 89
all 1185
imp 1186 89
imp 1177 1187
imp 1188 1170
imp 1189 89
imp 1190 89
imp 1178 1191
imp 1192 89
= 272 0
+ 914 448
+ 1195 261
= 486 1196
+ 1113 1
= 1198 492
* 1154 17
* 1200 17
= 311 1201
imp 1202 89
all 1203
imp 1204 89
imp 307 1205
* 1154 5
* 1207 5
+ 1208 1
= 1209 766
imp 1210 89
all 1211
imp 1212 89
imp 183 1213
imp 1214 89
imp 1206 1215
imp 1216 89
imp 1217 89
imp 308 1218
imp 1219 89
imp 1199 1220
imp 1197 1221
imp 220 1222
imp 1194 1223
imp 1193 1224
imp 1175 1225
all 1226
all 1227
= 991 0
imp 1229 89
imp 1230 409
* 51 1071
* 1232 1071
+ 1233 1
v n17
* 1235 991
* 1236 991
= 1234 1237
imp 1238 89
all 1239
imp 1240 89
imp 1230 1241
* 1235 0
* 1243 0
+ 1244 1
= 1245 425
imp 1246 89
all 1247
imp 1248 89
imp 420 1249
imp 1250 89
imp 1242 1251
imp 1252 89
imp 1253 89
imp 1231 1254
imp 1255 89
* 1235 911
* 1257 911
= 943 1258
imp 1259 89
all 1260
imp 1261 89
imp 913 1262
imp 1263 1251
imp 1264 89
imp 1265 89
imp 940 1266
imp 1267 89
+ 991 911
+ 1269 112
= 486 1270
+ 1195 1
= 1272 492
* 1235 17
* 1274 17
= 311 1275
imp 1276 89
all 1277
imp 1278 89
imp 307 1279
* 1235 5
* 1281 5
+ 1282 1
= 1283 323
imp 1284 89
all 1285
imp 1286 89
imp 183 1287
imp 1288 89
imp 1280 1289
imp 1290 89
imp 1291 89
imp 308 1292
imp 1293 89
imp 1273 1294
imp 1271 1295
imp 220 1296
imp 291 1297
imp 1268 1298
imp 1256 1299
all 1300
all 1301
all 1302
= 1071 0
imp 1304 89
imp 1305 409
* 51 1154
* 1307 1154
+ 1308 1
v n18
* 1310 1071
* 1311 1071
= 1309 1312
imp 1313 89
all 1314
imp 1315 89
imp 1305 1316
* 1310 0
* 1318 0
+ 1319 1
= 1320 425
imp 1321 89
all 1322
imp 1323 89
imp 420 1324
imp 1325 89
imp 1317 1326
imp 1327 89
imp 1328 89
imp 1306 1329
imp 1330 89
* 1310 265
* 1332 265
= 990 1333
imp 1334 89
all 1335
imp 1336 89
imp 985 1337
imp 1338 1326
imp 1339 89
imp 1340 89
imp 986 1341
imp 1342 89
+ 1071 938
+ 1344 112
= 486 1345
+ 991 127
+ 1347 1
= 1348 492
* 1310 17
* 1350 17
= 311 1351
imp 1352 89
all 1353
imp 1354 89
imp 307 1355
* 1310 5
* 1357 5
+ 1358 1
= 1359 323
imp 1360 89
all 1361
imp 1362 89
imp 183 1363
imp 1364 89
imp 1356 1365
imp 1366 89
imp 1367 89
imp 308 1368
imp 1369 89
imp 1349 1370
imp 1346 1371
imp 220 1372
imp 291 1373
imp 1343 1374
imp 1331 1375
all 1376
all 1377
all 1378
all 1379
= 1154 0
imp 1381 89
imp 1382 409
* 51 1235
* 1384 1235
+ 1385 1
v n19
* 1387 1154
* 1388 1154
= 1386 1389
imp 1390 89
all 1391
imp 1392 89
imp 1382 1393
* 1387 0
* 1395 0
+ 1396 1
= 1397 425
imp 1398 89
all 1399
imp 1400 89
imp 420 1401
imp 1402 89
imp 1394 1403
imp 1404 89
imp 1405 89
imp 1383 1406
imp 1407 89
* 1387 265
* 1409 265
= 298 1410
imp 1411 89
all 1412
imp 1413 89
imp 471 1414
imp 1415 1403
imp 1416 89
imp 1417 89
imp 472 1418
imp 1419 89
+ 1154 265
+ 1421 112
= 486 1422
+ 1071 127
+ 1424 1
= 1425 492
* 1387 17
* 1427 17
= 311 1428
imp 1429 89
all 1430
imp 1431 89
imp 307 1432
* 1387 5
* 1434 5
+ 1435 1
= 1436 323
imp 1437 89
all 1438
imp 1439 89
imp 183 1440
imp 1441 89
imp 1433 1442
imp 1443 89
imp 1444 89
imp 308 1445
imp 1446 89
imp 1426 1447
imp 1423 1448
imp 220 1449
imp 291 1450
imp 1420 1451
imp 1408 1452
all 1453
all 1454
all 1455
all 1456
all 1457
= 1235 0
imp 1459 89
imp 1460 409
* 51 1310
* 1462 1310
+ 1463 1
v n20
* 1465 441
* 1466 441
= 1464 1467
imp 1468 89
all 1469
imp 1470 89
imp 1460 1471
* 1465 0
* 1473 0
+ 1474 1
= 1475 425
imp 1476 89
all 1477
imp 1478 89
imp 420 1479
imp 1480 89
imp 1472 1481
imp 1482 89
imp 1483 89
imp 1461 1484
imp 1485 89
* 1465 265
* 1487 265
= 298 1488
imp 1489 89
all 1490
imp 1491 89
imp 471 1492
imp 1493 1481
imp 1494 89
imp 1495 89
imp 472 1496
imp 1497 89
+ 1235 265
+ 1499 112
= 486 1500
* 1465 17
* 1502 17
= 311 1503
imp 1504 89
all 1505
imp 1506 89
imp 307 1507
* 1465 5
* 1509 5
+ 1510 1
= 1511 323
imp 1512 89
all 1513
imp 1514 89
imp 183 1515
imp 1516 89
imp 1508 1517
imp 1518 89
imp 1519 89
imp 308 1520
imp 1521 89
imp 493 1522
imp 1501 1523
imp 220 1524
imp 291 1525
imp 1498 1526
imp 1486 1527
all 1528
all 1529
all 1530
all 1531
all 1532
all 1533
v n21
* 1535 441
* 1536 441
= 447 1537
imp 1538 89
all 1539
imp 1540 89
imp 443 1541
* 1535 0
* 1543 0
+ 1544 1
= 1545 425
imp 1546 89
all 1547
imp 1548 89
imp 420 1549
imp 1550 89
imp 1542 1551
imp 1552 89
imp 1553 89
imp 444 1554
imp 1555 89
* 1535 265
* 1557 265
= 298 1558
imp 1559 89
all 1560
imp 1561 89
imp 471 1562
imp 1563 1551
imp 1564 89
imp 1565 89
imp 472 1566
imp 1567 89
* 1535 17
* 1569 17
= 311 1570
imp 1571 89
all 1572
imp 1573 89
imp 307 1574
* 1535 5
* 1576 5
+ 1577 1
= 1578 323
imp 1579 89
all 1580
imp 1581 89
imp 183 1582
imp 1583 89
imp 1575 1584
imp 1585 89
imp 1586 89
imp 308 1587
imp 1588 89
imp 493 1589
imp 489 1590
imp 220 1591
imp 291 1592
imp 1568 1593
imp 1556 1594
all 1595
all 1596
all 1597
all 1598
all 1599
all 1600
all 1601
spec 528 987 936
spec 1602 911 1603
spec 1534 448 1604
spec 1458 261 1605
spec 1380 265 1606
spec 1303 112 1607
spec 1228 17 1608
spec 1147 5 1609
spec 1064 1 1610
mp 964 1611 936
mp 978 1612 936
mp 291 1613 936
mp 220 1614 936
mp 981 1615 936
mp 984 1616 936
intro 1617
+ 979 5
+ 2 17
= 1619 1620
= 1619 673
+ 1 265
+ 1623 17
= 1619 1624
+ 982 17
= 1619 1626
subst 1627 938 0 936 936
subst 1625 299 0 936 1628
subst 1622 441 0 936 1629
subst 1621 127 0 936 1630
mp 984 1618 1631
intro 1632
+ 2 112
= 1634 1029
+ 0 299
+ 1636 112
= 1637 1029
+ 1 299
+ 1639 112
= 1640 1029
subst 1641 938 0 936 936
subst 1638 299 0 936 1642
subst 1635 441 0 936 1643
subst 1030 127 0 936 1644
mp 981 1633 1645
intro 1646
imp 443 182
= 1045 425
imp 1649 89
all 1650
imp 1651 89
imp 183 1652
imp 1653 89
imp 1019 1654
imp 1655 89
imp 1656 89
imp 1648 1657
imp 1658 89
imp 443 470
* 991 261
* 1661 261
+ 1662 1
* 51 5
* 1664 5
= 1663 1665
imp 1666 89
all 1667
imp 1668 89
imp 471 1669
imp 1670 89
imp 1019 1671
imp 1672 89
imp 1673 89
imp 1660 1674
imp 1675 89
= 1663 1096
imp 1677 89
all 1678
imp 1679 89
imp 471 1680
imp 1681 89
imp 1019 1682
imp 1683 89
imp 1684 89
imp 1660 1685
imp 1686 89
subst 1687 938 0 936 936
subst 1687 299 0 936 1688
subst 1676 441 0 936 1689
subst 1659 127 0 936 1690
mp 978 1647 1691
intro 1692
imp 985 182
imp 998 1654
imp 1695 89
imp 1696 89
imp 1694 1697
imp 1698 89
imp 985 1176
* 991 911
* 1701 911
+ 1702 1
= 1703 1665
imp 1704 89
all 1705
imp 1706 89
imp 1177 1707
imp 1708 89
imp 998 1709
imp 1710 89
imp 1711 89
imp 1700 1712
imp 1713 89
subst 1714 938 0 936 936
subst 1699 299 0 936 1715
subst 1012 441 0 936 1716
subst 1012 127 0 936 1717
mp 964 1693 1718
intro 1719
* 441 261
= 1721 0
* 299 1
= 1723 0
imp 183 937
imp 1724 1725
spec 229 441 936
spec 1726 261 1727
mp 1722 1728 936
mp 730 1729 936
mp 442 1720 1730
intro 1731
imp 730 652
* 914 265
* 1734 265
+ 1735 1
= 1736 446
imp 1737 89
all 1738
imp 1739 89
imp 659 1740
imp 1741 89
imp 973 1742
imp 1743 89
imp 1744 89
imp 1733 1745
mp 1733 936 936
intro 1747
intro 1748
mp 1746 936 1749
intro 1750
dne 1751
mp 730 1752 936
mp 652 1732 1753
mp 935 936 1754
intro 1755
= 630 952
imp 1757 89
all 1758
imp 1759 89
imp 420 1760
imp 1761 1742
imp 1762 89
imp 1763 89
imp 653 1764
imp 1765 89
+ 0 441
+ 1767 17
+ 911 0
+ 1769 112
= 1768 1770
+ 448 0
+ 1772 1
= 1773 680
imp 420 470
= 630 1000
imp 1776 89
all 1777
imp 1778 89
imp 420 1779
imp 1780 1682
imp 1781 89
imp 1782 89
imp 1775 1783
imp 1784 89
+ 938 0
+ 1786 127
= 1637 1787
+ 1769 1
= 1789 673
imp 1790 1058
imp 1788 1791
imp 1027 1792
imp 1026 1793
imp 1785 1794
imp 1012 1795
= 630 1080
imp 1797 89
all 1798
imp 1799 89
imp 420 1800
* 1071 441
* 1802 441
+ 1803 1
= 1804 1180
imp 1805 89
all 1806
imp 1807 89
imp 730 1808
imp 1809 89
imp 1801 1810
imp 1811 89
imp 1812 89
imp 729 1813
imp 1814 89
+ 0 448
+ 1816 127
+ 987 0
+ 1818 265
= 1817 1819
+ 1786 1
+ 0 261
+ 1822 5
= 1821 1823
imp 1824 1140
imp 1820 1825
imp 220 1826
imp 1111 1827
imp 1815 1828
imp 1092 1829
all 1830
imp 420 442
= 630 1163
imp 1833 89
all 1834
imp 1835 89
imp 420 1836
* 1154 299
* 1838 299
+ 1839 1
= 1840 942
imp 1841 89
all 1842
imp 1843 89
imp 443 1844
imp 1845 89
imp 1837 1846
imp 1847 89
imp 1848 89
imp 1832 1849
imp 1850 89
+ 0 911
+ 1852 17
+ 914 0
+ 1854 261
= 1853 1855
+ 1818 1
+ 1767 5
= 1857 1858
imp 1859 1220
imp 1856 1860
imp 220 1861
imp 1194 1862
imp 1851 1863
imp 1175 1864
all 1865
all 1866
imp 420 937
= 630 1244
imp 1869 89
all 1870
imp 1871 89
imp 420 1872
* 1235 448
* 1874 448
+ 1875 1
= 1876 989
imp 1877 89
all 1878
imp 1879 89
imp 1093 1880
imp 1881 89
imp 1873 1882
imp 1883 89
imp 1884 89
imp 1868 1885
imp 1886 89
+ 0 938
+ 1888 17
+ 991 0
+ 1890 112
= 1889 1891
+ 1854 1
+ 1636 5
= 1893 1894
imp 1895 1294
imp 1892 1896
imp 220 1897
imp 291 1898
imp 1887 1899
imp 1256 1900
all 1901
all 1902
all 1903
= 630 1319
imp 1905 89
all 1906
imp 1907 89
imp 420 1908
+ 1333 1
= 1910 1069
imp 1911 89
all 1912
imp 1913 89
imp 659 1914
imp 1915 89
imp 1909 1916
imp 1917 89
imp 1918 89
imp 653 1919
imp 1920 89
+ 0 987
+ 1922 17
+ 1071 0
+ 1924 112
= 1923 1925
+ 1890 1
= 1927 680
imp 1928 1370
imp 1926 1929
imp 220 1930
imp 291 1931
imp 1921 1932
imp 1331 1933
all 1934
all 1935
all 1936
all 1937
= 630 1396
imp 1939 89
all 1940
imp 1941 89
imp 420 1942
+ 1410 1
= 1944 297
imp 1945 89
all 1946
imp 1947 89
imp 659 1948
imp 1949 89
imp 1943 1950
imp 1951 89
imp 1952 89
imp 653 1953
imp 1954 89
+ 1154 0
+ 1956 112
= 673 1957
+ 1924 1
= 1959 680
imp 1960 1447
imp 1958 1961
imp 220 1962
imp 291 1963
imp 1955 1964
imp 1408 1965
all 1966
all 1967
all 1968
all 1969
all 1970
= 630 1474
imp 1972 89
all 1973
imp 1974 89
imp 420 1975
+ 1488 1
= 1977 297
imp 1978 89
all 1979
imp 1980 89
imp 659 1981
imp 1982 89
imp 1976 1983
imp 1984 89
imp 1985 89
imp 653 1986
imp 1987 89
+ 1235 0
+ 1989 112
= 673 1990
imp 681 1522
imp 1991 1992
imp 220 1993
imp 291 1994
imp 1988 1995
imp 1486 1996
all 1997
all 1998
all 1999
all 2000
all 2001
all 2002
= 630 1544
imp 2004 89
all 2005
imp 2006 89
imp 420 2007
+ 1558 1
= 2009 297
imp 2010 89
all 2011
imp 2012 89
imp 659 2013
imp 2014 89
imp 2008 2015
imp 2016 89
imp 2017 89
imp 653 2018
imp 2019 89
imp 681 1589
imp 676 2021
imp 220 2022
imp 291 2023
imp 2020 2024
imp 1556 2025
all 2026
all 2027
all 2028
all 2029
all 2030
all 2031
all 2032
spec 695 987 936
spec 2033 911 2034
spec 2003 448 2035
spec 1971 441 2036
spec 1938 127 2037
spec 1904 112 2038
spec 1867 17 2039
spec 1831 5 2040
spec 1796 1 2041
mp 964 2042 936
mp 1766 2043 936
mp 291 2044 936
mp 220 2045 936
mp 1771 2046 936
mp 1774 2047 936
intro 2048
+ 911 1
+ 2050 5
= 2051 673
subst 1622 261 0 936 1629
subst 2052 265 0 936 2053
mp 1774 2049 2054
intro 2055
+ 938 1
+ 2057 127
= 1637 2058
subst 2059 261 0 936 1643
subst 1788 265 0 936 2060
mp 1771 2056 2061
intro 2062
= 630 1044
imp 2064 89
all 2065
imp 2066 89
imp 420 2067
imp 2068 1682
imp 2069 89
imp 2070 89
imp 1775 2071
imp 2072 89
imp 183 470
+ 1665 1
= 2075 1014
imp 2076 89
all 2077
imp 2078 89
imp 183 2079
imp 2080 1682
imp 2081 89
imp 2082 89
imp 2074 2083
imp 2084 89
subst 2085 261 0 936 1689
subst 2073 265 0 936 2086
mp 1766 2063 2087
intro 2088
subst 1012 261 0 936 1716
subst 1012 265 0 936 2090
mp 964 2089 2091
intro 2092
* 261 1
= 2094 0
imp 183 728
imp 2095 2096
spec 229 265 936
spec 2097 127 2098
mp 1111 2099 936
mp 659 2100 936
mp 470 2093 2101
mp 935 936 2102
intro 2103
= 630 968
imp 2105 89
all 2106
imp 2107 89
imp 420 2108
= 953 446
imp 2110 89
all 2111
imp 2112 89
imp 420 2113
imp 2114 89
imp 2109 2115
imp 2116 89
imp 2117 89
imp 697 2118
imp 2119 89
= 630 1014
imp 2121 89
all 2122
imp 2123 89
imp 420 2124
= 1001 1096
imp 2126 89
all 2127
imp 2128 89
imp 420 2129
imp 2130 89
imp 2125 2131
imp 2132 89
imp 2133 89
imp 697 2134
imp 2135 89
imp 1788 1059
imp 1027 2137
imp 1026 2138
imp 2136 2139
imp 1012 2140
= 630 1099
imp 2142 89
all 2143
imp 2144 89
imp 420 2145
= 1081 1180
imp 2147 89
all 2148
imp 2149 89
imp 420 2150
imp 2151 89
imp 2146 2152
imp 2153 89
imp 2154 89
imp 697 2155
imp 2156 89
imp 1820 1141
imp 220 2158
imp 1111 2159
imp 2157 2160
imp 1092 2161
all 2162
= 630 1183
imp 2164 89
all 2165
imp 2166 89
imp 420 2167
= 1164 942
imp 2169 89
all 2170
imp 2171 89
imp 420 2172
imp 2173 89
imp 2168 2174
imp 2175 89
imp 2176 89
imp 697 2177
imp 2178 89
imp 1856 1221
imp 220 2180
imp 1194 2181
imp 2179 2182
imp 1175 2183
all 2184
all 2185
= 630 1258
imp 2187 89
all 2188
imp 2189 89
imp 420 2190
= 1245 989
imp 2192 89
all 2193
imp 2194 89
imp 420 2195
imp 2196 89
imp 2191 2197
imp 2198 89
imp 2199 89
imp 697 2200
imp 2201 89
imp 1892 1295
imp 220 2203
imp 291 2204
imp 2202 2205
imp 1256 2206
all 2207
all 2208
all 2209
= 630 1333
imp 2211 89
all 2212
imp 2213 89
imp 420 2214
= 1320 1069
imp 2216 89
all 2217
imp 2218 89
imp 420 2219
imp 2220 89
imp 2215 2221
imp 2222 89
imp 2223 89
imp 697 2224
imp 2225 89
imp 1926 1371
imp 220 2227
imp 291 2228
imp 2226 2229
imp 1331 2230
all 2231
all 2232
all 2233
all 2234
= 630 1410
imp 2236 89
all 2237
imp 2238 89
imp 420 2239
= 1397 297
imp 2241 89
all 2242
imp 2243 89
imp 420 2244
imp 2245 89
imp 2240 2246
imp 2247 89
imp 2248 89
imp 697 2249
imp 2250 89
imp 1958 1448
imp 220 2252
imp 291 2253
imp 2251 2254
imp 1408 2255
all 2256
all 2257
all 2258
all 2259
all 2260
= 630 1488
imp 2262 89
all 2263
imp 2264 89
imp 420 2265
= 1475 297
imp 2267 89
all 2268
imp 2269 89
imp 420 2270
imp 2271 89
imp 2266 2272
imp 2273 89
imp 2274 89
imp 697 2275
imp 2276 89
imp 1991 1523
imp 220 2278
imp 291 2279
imp 2277 2280
imp 1486 2281
all 2282
all 2283
all 2284
all 2285
all 2286
all 2287
= 630 1558
imp 2289 89
all 2290
imp 2291 89
imp 420 2292
= 1545 297
imp 2294 89
all 2295
imp 2296 89
imp 420 2297
imp 2298 89
imp 2293 2299
imp 2300 89
imp 2301 89
imp 697 2302
imp 2303 89
imp 676 1590
imp 220 2305
imp 291 2306
imp 2304 2307
imp 1556 2308
all 2309
all 2310
all 2311
all 2312
all 2313
all 2314
all 2315
spec 726 987 936
spec 2316 911 2317
spec 2288 448 2318
spec 2261 441 2319
spec 2235 265 2320
spec 2210 112 2321
spec 2186 17 2322
spec 2163 5 2323
spec 2141 1 2324
mp 964 2325 936
mp 2120 2326 936
mp 291 2327 936
mp 220 2328 936
mp 1771 2329 936
mp 984 2330 936
intro 2331
subst 1621 127 0 936 2053
mp 984 2332 2333
intro 2334
subst 1788 127 0 936 2060
mp 1771 2335 2336
intro 2337
= 1045 1096
imp 2339 89
all 2340
imp 2341 89
imp 183 2342
imp 2343 89
imp 2125 2344
imp 2345 89
imp 2346 89
imp 629 2347
imp 2348 89
subst 2349 127 0 936 2086
mp 2120 2338 2350
intro 2351
subst 1012 127 0 936 2090
mp 964 2352 2353
mp 935 936 2354
intro 2355
mp 659 2104 2356
intro 2357
dne 2358
mp 935 936 2359
intro 2360
mp 730 1756 2361
intro 2362
dne 2363
intro 2364
* 938 911
= 2366 0
* 987 1
= 2368 0
imp 183 1065
imp 2369 2370
spec 229 938 936
spec 2371 911 2372
mp 2367 2373 936
mp 913 2374 936
mp 939 2365 2375
intro 2376
imp 913 937
* 914 448
* 2379 448
+ 2380 1
= 2381 989
imp 2382 89
all 2383
imp 2384 89
imp 1093 2385
imp 2386 89
imp 950 2387
imp 2388 89
imp 2389 89
imp 2378 2390
mp 2378 936 936
intro 2392
intro 2393
mp 2391 936 2394
intro 2395
dne 2396
mp 913 2397 936
mp 937 2377 2398
mp 935 936 2399
intro 2400
imp 1761 2387
imp 2402 89
imp 2403 89
imp 1868 2404
imp 2405 89
+ 1786 17
+ 1822 112
= 2407 2408
+ 672 1
+ 299 0
+ 2411 5
= 2410 2412
imp 420 1176
= 1703 1069
imp 2415 89
all 2416
imp 2417 89
imp 1177 2418
imp 2419 89
imp 1780 2420
imp 2421 89
imp 2422 89
imp 2414 2423
imp 2424 89
+ 1818 112
+ 1767 127
= 2426 2427
+ 1822 1
+ 1772 17
= 2429 2430
imp 2431 1058
imp 2428 2432
imp 1027 2433
imp 1026 2434
imp 1024 2435
imp 2425 2436
imp 420 912
* 1071 938
* 2439 938
+ 2440 1
= 2441 1152
imp 2442 89
all 2443
imp 2444 89
imp 913 2445
imp 2446 89
imp 1801 2447
imp 2448 89
imp 2449 89
imp 2438 2450
imp 2451 89
+ 1854 127
+ 1636 265
= 2453 2454
+ 1767 1
+ 1769 5
= 2456 2457
imp 2458 1140
imp 2455 2459
imp 220 2460
imp 1111 2461
imp 1109 2462
imp 2452 2463
all 2464
imp 420 939
* 1154 987
* 2467 987
+ 2468 1
= 2469 1233
imp 2470 89
all 2471
imp 2472 89
imp 985 2473
imp 2474 89
imp 1837 2475
imp 2476 89
imp 2477 89
imp 2466 2478
imp 2479 89
+ 1890 17
+ 1816 261
= 2481 2482
+ 1636 1
+ 1786 5
= 2484 2485
imp 2486 1220
imp 2483 2487
imp 220 2488
imp 1194 2489
imp 1193 2490
imp 2480 2491
all 2492
all 2493
imp 420 1065
* 1235 914
* 2496 914
+ 2497 1
= 2498 1308
imp 2499 89
all 2500
imp 2501 89
imp 1066 2502
imp 2503 89
imp 1873 2504
imp 2505 89
imp 2506 89
imp 2495 2507
imp 2508 89
+ 1924 17
+ 1852 112
= 2510 2511
+ 1816 1
+ 1818 5
= 2513 2514
imp 2515 1294
imp 2512 2516
imp 220 2517
imp 291 2518
imp 1268 2519
imp 2509 2520
all 2521
all 2522
all 2523
imp 420 1148
* 1310 991
* 2526 991
+ 2527 1
= 2528 1385
imp 2529 89
all 2530
imp 2531 89
imp 1149 2532
imp 2533 89
imp 1909 2534
imp 2535 89
imp 2536 89
imp 2525 2537
imp 2538 89
+ 1956 17
+ 1888 112
= 2540 2541
+ 1854 5
= 741 2543
imp 2544 1370
imp 2542 2545
imp 220 2546
imp 291 2547
imp 1343 2548
imp 2539 2549
all 2550
all 2551
all 2552
all 2553
imp 420 1229
* 1387 1071
* 2556 1071
+ 2557 1
= 2558 1463
imp 2559 89
all 2560
imp 2561 89
imp 1230 2562
imp 2563 89
imp 1943 2564
imp 2565 89
imp 2566 89
imp 2555 2567
imp 2568 89
+ 1989 17
= 2570 739
+ 1890 5
= 741 2572
imp 2573 1447
imp 2571 2574
imp 220 2575
imp 291 2576
imp 1420 2577
imp 2569 2578
all 2579
all 2580
all 2581
all 2582
all 2583
+ 1467 1
* 51 1387
* 2586 1387
= 2585 2587
imp 2588 89
all 2589
imp 2590 89
imp 730 2591
imp 2592 89
imp 1976 2593
imp 2594 89
imp 2595 89
imp 729 2596
imp 2597 89
+ 1310 0
+ 2599 17
= 2600 739
imp 743 1522
imp 2601 2602
imp 220 2603
imp 291 2604
imp 1498 2605
imp 2598 2606
all 2607
all 2608
all 2609
all 2610
all 2611
all 2612
+ 1537 1
= 2614 446
imp 2615 89
all 2616
imp 2617 89
imp 730 2618
imp 2619 89
imp 2008 2620
imp 2621 89
imp 2622 89
imp 729 2623
imp 2624 89
imp 743 1589
imp 740 2626
imp 220 2627
imp 291 2628
imp 1568 2629
imp 2625 2630
all 2631
all 2632
all 2633
all 2634
all 2635
all 2636
all 2637
spec 757 987 936
spec 2638 938 2639
spec 2613 299 2640
spec 2584 261 2641
spec 2554 265 2642
spec 2524 112 2643
spec 2494 17 2644
spec 2465 5 2645
spec 2437 1 2646
mp 2406 2647 936
mp 978 2648 936
mp 291 2649 936
mp 220 2650 936
mp 2409 2651 936
mp 2413 2652 936
intro 2653
+ 448 1
+ 2655 17
= 1823 2656
= 1823 1626
+ 1 261
+ 2659 5
= 2660 1626
subst 1627 911 0 936 936
subst 2661 448 0 936 2662
subst 2658 441 0 936 2663
subst 2657 127 0 936 2664
mp 2413 2654 2665
intro 2666
+ 987 1
+ 2668 112
= 2669 2427
+ 1113 112
= 2671 2427
+ 1 441
+ 2673 127
= 2671 2674
subst 2675 911 0 936 936
subst 2672 448 0 936 2676
subst 2670 441 0 936 2677
subst 2428 127 0 936 2678
mp 2409 2667 2679
intro 2680
subst 1687 911 0 936 936
subst 1687 448 0 936 2682
subst 1676 441 0 936 2683
subst 1659 127 0 936 2684
mp 978 2681 2685
intro 2686
imp 2068 2420
imp 2688 89
imp 2689 89
imp 2414 2690
imp 2691 89
imp 183 1176
= 2075 993
imp 2694 89
all 2695
imp 2696 89
imp 183 2697
imp 2698 2420
imp 2699 89
imp 2700 89
imp 2693 2701
imp 2702 89
subst 2703 911 0 936 936
subst 2692 448 0 936 2704
subst 2425 441 0 936 2705
subst 2425 127 0 936 2706
mp 2406 2687 2707
intro 2708
mp 442 2709 1730
intro 2710
mp 652 2711 1753
mp 935 936 2712
intro 2713
+ 1028 17
= 2715 785
+ 299 127
+ 2717 5
= 787 2718
= 2671 1112
= 787 1626
imp 2721 1058
imp 2720 2722
imp 1027 2723
imp 1026 2724
imp 1785 2725
imp 2425 2726
+ 1195 127
+ 485 265
= 2728 2729
= 787 1619
imp 2731 1140
imp 2730 2732
imp 220 2733
imp 1111 2734
imp 1815 2735
imp 2452 2736
all 2737
+ 1269 17
+ 485 261
= 2739 2740
+ 1028 5
= 787 2742
imp 2743 1220
imp 2741 2744
imp 220 2745
imp 1194 2746
imp 1851 2747
imp 2480 2748
all 2749
all 2750
+ 1344 17
= 2752 785
+ 1113 5
= 787 2754
imp 2755 1294
imp 2753 2756
imp 220 2757
imp 291 2758
imp 1887 2759
imp 2509 2760
all 2761
all 2762
all 2763
+ 1154 987
+ 2765 17
= 2766 785
+ 914 127
+ 2768 5
= 787 2769
imp 2770 1370
imp 2767 2771
imp 220 2772
imp 291 2773
imp 1921 2774
imp 2539 2775
all 2776
all 2777
all 2778
all 2779
+ 1499 17
= 2781 785
+ 1347 5
= 787 2783
imp 2784 1447
imp 2782 2785
imp 220 2786
imp 291 2787
imp 1955 2788
imp 2569 2789
all 2790
all 2791
all 2792
all 2793
all 2794
+ 1310 265
+ 2796 17
= 2797 785
imp 789 1522
imp 2798 2799
imp 220 2800
imp 291 2801
imp 1988 2802
imp 2598 2803
all 2804
all 2805
all 2806
all 2807
all 2808
all 2809
imp 789 1589
imp 786 2811
imp 220 2812
imp 291 2813
imp 2020 2814
imp 2625 2815
all 2816
all 2817
all 2818
all 2819
all 2820
all 2821
all 2822
spec 803 987 936
spec 2823 938 2824
spec 2810 299 2825
spec 2795 441 2826
spec 2780 127 2827
spec 2764 112 2828
spec 2751 17 2829
spec 2738 5 2830
spec 2727 1 2831
mp 2406 2832 936
mp 1766 2833 936
mp 291 2834 936
mp 220 2835 936
mp 2716 2836 936
mp 2719 2837 936
intro 2838
+ 2 5
= 2840 1626
subst 2658 261 0 936 2663
subst 2841 265 0 936 2842
mp 2719 2839 2843
intro 2844
+ 2 127
= 2671 2846
subst 2847 261 0 936 2677
subst 2720 265 0 936 2848
mp 2716 2845 2849
intro 2850
subst 2085 261 0 936 2683
subst 2073 265 0 936 2852
mp 1766 2851 2853
intro 2854
subst 2425 261 0 936 2705
subst 2425 265 0 936 2856
mp 2406 2855 2857
intro 2858
mp 470 2859 2101
mp 935 936 2860
intro 2861
imp 2720 2432
imp 1027 2863
imp 1026 2864
imp 2136 2865
imp 2425 2866
imp 2730 2459
imp 220 2868
imp 1111 2869
imp 2157 2870
imp 2452 2871
all 2872
imp 2741 2487
imp 220 2874
imp 1194 2875
imp 2179 2876
imp 2480 2877
all 2878
all 2879
imp 2753 2516
imp 220 2881
imp 291 2882
imp 2202 2883
imp 2509 2884
all 2885
all 2886
all 2887
imp 2767 2545
imp 220 2889
imp 291 2890
imp 2226 2891
imp 2539 2892
all 2893
all 2894
all 2895
all 2896
imp 2782 2574
imp 220 2898
imp 291 2899
imp 2251 2900
imp 2569 2901
all 2902
all 2903
all 2904
all 2905
all 2906
imp 2798 2602
imp 220 2908
imp 291 2909
imp 2277 2910
imp 2598 2911
all 2912
all 2913
all 2914
all 2915
all 2916
all 2917
imp 786 2626
imp 220 2919
imp 291 2920
imp 2304 2921
imp 2625 2922
all 2923
all 2924
all 2925
all 2926
all 2927
all 2928
all 2929
spec 817 987 936
spec 2930 938 2931
spec 2918 299 2932
spec 2907 441 2933
spec 2897 265 2934
spec 2888 112 2935
spec 2880 17 2936
spec 2873 5 2937
spec 2867 1 2938
mp 2406 2939 936
mp 2120 2940 936
mp 291 2941 936
mp 220 2942 936
mp 2716 2943 936
mp 2413 2944 936
intro 2945
subst 2657 127 0 936 2842
mp 2413 2946 2947
intro 2948
subst 2720 127 0 936 2848
mp 2716 2949 2950
intro 2951
subst 2349 127 0 936 2852
mp 2120 2952 2953
intro 2954
subst 2425 127 0 936 2856
mp 2406 2955 2956
mp 935 936 2957
intro 2958
mp 659 2862 2959
intro 2960
dne 2961
mp 935 936 2962
intro 2963
mp 730 2714 2964
intro 2965
dne 2966
intro 2967
* 448 299
= 2969 0
* 911 1
= 2971 0
imp 183 912
imp 2972 2973
spec 229 448 936
spec 2974 299 2975
mp 2970 2976 936
mp 1093 2977 936
mp 1176 2968 2978
mp 935 936 2979
intro 2980
= 630 945
imp 2982 89
all 2983
imp 2984 89
imp 420 2985
= 953 989
imp 2987 89
all 2988
imp 2989 89
imp 420 2990
imp 2991 89
imp 2986 2992
imp 2993 89
imp 2994 89
imp 697 2995
imp 2996 89
= 630 993
imp 2998 89
all 2999
imp 3000 89
imp 420 3001
= 1001 1069
imp 3003 89
all 3004
imp 3005 89
imp 420 3006
imp 3007 89
imp 3002 3008
imp 3009 89
imp 3010 89
imp 697 3011
imp 3012 89
imp 2428 1059
imp 1027 3014
imp 1026 3015
imp 1024 3016
imp 3013 3017
= 630 1073
imp 3019 89
all 3020
imp 3021 89
imp 420 3022
= 1081 1152
imp 3024 89
all 3025
imp 3026 89
imp 420 3027
imp 3028 89
imp 3023 3029
imp 3030 89
imp 3031 89
imp 697 3032
imp 3033 89
imp 2455 1141
imp 220 3035
imp 1111 3036
imp 1109 3037
imp 3034 3038
all 3039
= 630 1156
imp 3041 89
all 3042
imp 3043 89
imp 420 3044
= 1164 1233
imp 3046 89
all 3047
imp 3048 89
imp 420 3049
imp 3050 89
imp 3045 3051
imp 3052 89
imp 3053 89
imp 697 3054
imp 3055 89
imp 2483 1221
imp 220 3057
imp 1194 3058
imp 1193 3059
imp 3056 3060
all 3061
all 3062
= 630 1237
imp 3064 89
all 3065
imp 3066 89
imp 420 3067
= 1245 1308
imp 3069 89
all 3070
imp 3071 89
imp 420 3072
imp 3073 89
imp 3068 3074
imp 3075 89
imp 3076 89
imp 697 3077
imp 3078 89
imp 2512 1295
imp 220 3080
imp 291 3081
imp 1268 3082
imp 3079 3083
all 3084
all 3085
all 3086
= 630 1312
imp 3088 89
all 3089
imp 3090 89
imp 420 3091
= 1320 1385
imp 3093 89
all 3094
imp 3095 89
imp 420 3096
imp 3097 89
imp 3092 3098
imp 3099 89
imp 3100 89
imp 697 3101
imp 3102 89
imp 2542 1371
imp 220 3104
imp 291 3105
imp 1343 3106
imp 3103 3107
all 3108
all 3109
all 3110
all 3111
= 630 1389
imp 3113 89
all 3114
imp 3115 89
imp 420 3116
= 1397 1463
imp 3118 89
all 3119
imp 3120 89
imp 420 3121
imp 3122 89
imp 3117 3123
imp 3124 89
imp 3125 89
imp 697 3126
imp 3127 89
imp 2571 1448
imp 220 3129
imp 291 3130
imp 1420 3131
imp 3128 3132
all 3133
all 3134
all 3135
all 3136
all 3137
= 630 1467
imp 3139 89
all 3140
imp 3141 89
imp 420 3142
= 1475 2587
imp 3144 89
all 3145
imp 3146 89
imp 420 3147
imp 3148 89
imp 3143 3149
imp 3150 89
imp 3151 89
imp 697 3152
imp 3153 89
imp 2601 1523
imp 220 3155
imp 291 3156
imp 1498 3157
imp 3154 3158
all 3159
all 3160
all 3161
all 3162
all 3163
all 3164
= 630 1537
imp 3166 89
all 3167
imp 3168 89
imp 420 3169
= 1545 446
imp 3171 89
all 3172
imp 3173 89
imp 420 3174
imp 3175 89
imp 3170 3176
imp 3177 89
imp 3178 89
imp 697 3179
imp 3180 89
imp 740 1590
imp 220 3182
imp 291 3183
imp 1568 3184
imp 3181 3185
all 3186
all 3187
all 3188
all 3189
all 3190
all 3191
all 3192
spec 847 987 936
spec 3193 938 3194
spec 3165 448 3195
spec 3138 261 3196
spec 3112 265 3197
spec 3087 112 3198
spec 3063 17 3199
spec 3040 5 3200
spec 3018 1 3201
mp 2997 3202 936
mp 978 3203 936
mp 291 3204 936
mp 220 3205 936
mp 2409 3206 936
mp 984 3207 936
intro 3208
subst 1625 299 0 936 2662
subst 1622 441 0 936 3210
subst 1621 127 0 936 3211
mp 984 3209 3212
intro 3213
subst 2672 299 0 936 2676
subst 2670 441 0 936 3215
subst 2428 127 0 936 3216
mp 2409 3214 3217
intro 3218
subst 1687 299 0 936 2682
subst 1676 441 0 936 3220
subst 1659 127 0 936 3221
mp 978 3219 3222
intro 3223
= 1045 1069
imp 3225 89
all 3226
imp 3227 89
imp 183 3228
imp 3229 89
imp 3002 3230
imp 3231 89
imp 3232 89
imp 629 3233
imp 3234 89
subst 3235 299 0 936 2704
subst 3013 441 0 936 3236
subst 3013 127 0 936 3237
mp 2997 3224 3238
intro 3239
mp 442 3240 1730
intro 3241
mp 652 3242 1753
mp 935 936 3243
intro 3244
imp 2720 1791
imp 1027 3246
imp 1026 3247
imp 1785 3248
imp 3013 3249
imp 2730 1825
imp 220 3251
imp 1111 3252
imp 1815 3253
imp 3034 3254
all 3255
imp 2741 1860
imp 220 3257
imp 1194 3258
imp 1851 3259
imp 3056 3260
all 3261
all 3262
imp 2753 1896
imp 220 3264
imp 291 3265
imp 1887 3266
imp 3079 3267
all 3268
all 3269
all 3270
imp 2767 1929
imp 220 3272
imp 291 3273
imp 1921 3274
imp 3103 3275
all 3276
all 3277
all 3278
all 3279
imp 2782 1961
imp 220 3281
imp 291 3282
imp 1955 3283
imp 3128 3284
all 3285
all 3286
all 3287
all 3288
all 3289
imp 2798 1992
imp 220 3291
imp 291 3292
imp 1988 3293
imp 3154 3294
all 3295
all 3296
all 3297
all 3298
all 3299
all 3300
imp 786 2021
imp 220 3302
imp 291 3303
imp 2020 3304
imp 3181 3305
all 3306
all 3307
all 3308
all 3309
all 3310
all 3311
all 3312
spec 861 987 936
spec 3313 938 3314
spec 3301 448 3315
spec 3290 441 3316
spec 3280 127 3317
spec 3271 112 3318
spec 3263 17 3319
spec 3256 5 3320
spec 3250 1 3321
mp 2997 3322 936
mp 1766 3323 936
mp 291 3324 936
mp 220 3325 936
mp 2716 3326 936
mp 1774 3327 936
intro 3328
subst 1622 261 0 936 3210
subst 2052 265 0 936 3330
mp 1774 3329 3331
intro 3332
subst 2847 261 0 936 3215
subst 2720 265 0 936 3334
mp 2716 3333 3335
intro 3336
subst 2085 261 0 936 3220
subst 2073 265 0 936 3338
mp 1766 3337 3339
intro 3340
subst 3013 261 0 936 3236
subst 3013 265 0 936 3342
mp 2997 3341 3343
intro 3344
mp 470 3345 2101
mp 935 936 3346
intro 3347
imp 2720 1059
imp 1027 3349
imp 1026 3350
imp 2136 3351
imp 3013 3352
imp 2730 1141
imp 220 3354
imp 1111 3355
imp 2157 3356
imp 3034 3357
all 3358
imp 2741 1221
imp 220 3360
imp 1194 3361
imp 2179 3362
imp 3056 3363
all 3364
all 3365
imp 2753 1295
imp 220 3367
imp 291 3368
imp 2202 3369
imp 3079 3370
all 3371
all 3372
all 3373
imp 2767 1371
imp 220 3375
imp 291 3376
imp 2226 3377
imp 3103 3378
all 3379
all 3380
all 3381
all 3382
imp 2782 1448
imp 220 3384
imp 291 3385
imp 2251 3386
imp 3128 3387
all 3388
all 3389
all 3390
all 3391
all 3392
imp 2798 1523
imp 220 3394
imp 291 3395
imp 2277 3396
imp 3154 3397
all 3398
all 3399
all 3400
all 3401
all 3402
all 3403
imp 786 1590
imp 220 3405
imp 291 3406
imp 2304 3407
imp 3181 3408
all 3409
all 3410
all 3411
all 3412
all 3413
all 3414
all 3415
spec 909 987 936
spec 3416 938 3417
spec 3404 448 3418
spec 3393 441 3419
spec 3383 265 3420
spec 3374 112 3421
spec 3366 17 3422
spec 3359 5 3423
spec 3353 1 3424
mp 2997 3425 936
mp 2120 3426 936
mp 291 3427 936
mp 220 3428 936
mp 2716 3429 936
mp 984 3430 936
intro 3431
subst 1621 127 0 936 3330
mp 984 3432 3433
intro 3434
subst 2720 127 0 936 3334
mp 2716 3435 3436
intro 3437
subst 2349 127 0 936 3338
mp 2120 3438 3439
intro 3440
subst 3013 127 0 936 3342
mp 2997 3441 3442
mp 935 936 3443
intro 3444
mp 659 3348 3445
intro 3446
dne 3447
mp 935 936 3448
intro 3449
mp 730 3245 3450
intro 3451
dne 3452
mp 935 936 3453
intro 3454
mp 1093 2981 3455
intro 3456
dne 3457
mp 935 936 3458
intro 3459
mp 913 2401 3460
intro 3461
dne 3462
intro 3463
intro 3464
intro 3465
intro 3466
intro 3467
intro 3468
intro 3469
intro 3470
intro 3471
intro 3472
gen 3473
gen 3474
gen 3475
gen 3476
gen 3477
gen 3478
gen 3479
gen 3480
gen 3481
gen 3482
gen 3483
gen 3484
gen 3485
intro 3486
= 491 246
= 784 759
+ 299 261
+ 3490 112
= 3491 679
+ 487 1
+ 0 17
= 3493 3494
* 911 112
* 3496 112
= 537 3497
imp 3498 89
all 3499
imp 3500 89
imp 1034 3501
* 911 5
* 3503 5
+ 3504 1
= 3505 1047
imp 3506 89
all 3507
imp 3508 89
imp 183 3509
imp 3510 89
imp 3502 3511
imp 3512 89
imp 3513 89
imp 1035 3514
imp 3515 89
imp 3495 3516
imp 3492 3517
imp 1027 3518
imp 1026 3519
+ 448 441
+ 3521 127
= 3522 672
+ 3490 1
= 3524 246
* 938 17
* 3526 17
= 1119 3527
imp 3528 89
all 3529
imp 3530 89
imp 659 3531
* 938 5
* 3533 5
+ 3534 1
= 3535 297
imp 3536 89
all 3537
imp 3538 89
imp 183 3539
imp 3540 89
imp 3532 3541
imp 3542 89
imp 3543 89
imp 1118 3544
imp 3545 89
imp 3525 3546
imp 3523 3547
imp 220 3548
imp 1111 3549
all 3550
+ 911 299
+ 3552 17
= 3553 1822
+ 3521 1
= 3555 246
* 987 17
* 3557 17
= 311 3558
imp 3559 89
all 3560
imp 3561 89
imp 307 3562
* 987 5
* 3564 5
+ 3565 1
= 3566 766
imp 3567 89
all 3568
imp 3569 89
imp 183 3570
imp 3571 89
imp 3563 3572
imp 3573 89
imp 3574 89
imp 308 3575
imp 3576 89
imp 3556 3577
imp 3554 3578
imp 220 3579
imp 1194 3580
all 3581
all 3582
+ 938 448
+ 3584 17
= 3585 759
+ 3552 1
= 3587 246
imp 3588 935
imp 3586 3589
imp 220 3590
imp 291 3591
all 3592
all 3593
all 3594
+ 987 911
+ 3596 17
= 3597 759
* 991 17
* 3599 17
= 311 3600
imp 3601 89
all 3602
imp 3603 89
imp 307 3604
= 1045 323
imp 3606 89
all 3607
imp 3608 89
imp 183 3609
imp 3610 89
imp 3605 3611
imp 3612 89
imp 3613 89
imp 308 3614
imp 3615 89
imp 295 3616
imp 3598 3617
imp 220 3618
imp 291 3619
all 3620
all 3621
all 3622
all 3623
= 311 1121
imp 3625 89
all 3626
imp 3627 89
imp 307 3628
= 1129 323
imp 3630 89
all 3631
imp 3632 89
imp 183 3633
imp 3634 89
imp 3629 3635
imp 3636 89
imp 3637 89
imp 308 3638
imp 3639 89
imp 295 3640
imp 864 3641
imp 220 3642
imp 291 3643
all 3644
all 3645
all 3646
all 3647
all 3648
spec 895 299 936
spec 3649 487 3650
spec 3624 490 3651
spec 3595 112 3652
spec 3583 17 3653
spec 3551 5 3654
spec 3520 1 3655
mp 291 3656 936
mp 220 3657 936
+ 1 127
= 3491 3659
add0 0
law 3661
+ 1 112
= 3663 1112
refl 487
law 3665
subst 3664 487 487 3666 936
subst 3660 485 0 3662 3667
mp 3489 3658 3668
+ 487 5
= 3670 42
= 13 486
refl 490
law 3673
subst 3672 490 490 3674 936
subst 3671 485 0 3662 3675
mp 3488 3669 3676
intro 3677
intro 3678
intro 3679
intro 3680
intro 3681
intro 3682
gen 3683
gen 3684
gen 3685
gen 3686
gen 3687
gen 3688
gen 3689
gen 3690
gen 3691
mp 910 3487 3692
intro 3693
= 112 265
imp 3695 89
imp 306 3696
imp 3697 89
= 5 127
imp 3699 89
imp 182 3700
imp 3701 89
intro 936
mp 308 936 3703
mp 306 936 936
intro 3705
dne 3706
intro 3707
mp 871 936 3708
mp 182 936 936
intro 3710
dne 3711
intro 3712
mp 879 3709 3713
intro 3714
mp 882 3704 3715
intro 3716
intro 3717
mp 3699 936 936
intro 3719
intro 3720
mp 3701 936 3721
intro 3722
dne 3723
mp 3699 3718 3724
intro 3725
intro 3711
mp 3701 936 3727
intro 3728
dne 3729
mp 182 3726 3730
intro 3731
+ 265 1
= 3733 3494
= 17 265
imp 3735 89
imp 182 3736
imp 3737 89
imp 3734 3738
imp 1027 3739
+ 261 1
= 3741 246
= 5 261
imp 3743 89
imp 182 3744
imp 3745 89
imp 3742 3746
imp 220 3747
all 3748
spec 255 127 936
spec 3749 5 3750
spec 3740 1 3751
mp 220 3752 936
mp 295 3753 936
mp 3702 3732 3754
intro 3755
mp 3695 936 936
intro 3757
intro 3758
mp 3697 936 3759
intro 3760
dne 3761
mp 3695 3756 3762
intro 3763
intro 3706
mp 3697 936 3765
intro 3766
dne 3767
mp 306 3764 3768
intro 3769
* 127 1
= 3771 0
= 3741 679
= 127 261
imp 3774 89
imp 182 3775
imp 3776 89
imp 3773 3777
imp 3772 3778
+ 441 1
= 3780 246
= 5 441
imp 3782 89
imp 182 3783
imp 3784 89
imp 3781 3785
imp 220 3786
all 3787
spec 255 265 936
spec 3788 112 3789
spec 3779 17 3790
mp 291 3791 936
mp 864 3792 936
mp 3698 3770 3793
intro 3794
intro 3795
intro 3796
intro 3797
gen 3798
gen 3799
gen 3800
gen 3801
gen 3802
gen 3803
gen 3804
mp 896 3694 3805
intro 3806
* 51 3490
* 3808 3490
= 660 3809
imp 3810 89
all 3811
imp 3812 89
+ 127 5
= 3741 3814
= 3780 863
* 911 261
* 3817 261
+ 3818 1
* 51 3521
* 3820 3521
= 3819 3821
imp 3822 89
all 3823
imp 3824 89
imp 3825 3516
imp 3816 3826
imp 3492 3827
imp 1027 3828
imp 1026 3829
+ 299 1
= 3831 566
* 938 441
* 3833 441
+ 3834 1
* 51 3552
* 3836 3552
= 3835 3837
imp 3838 89
all 3839
imp 3840 89
imp 3841 3546
imp 3832 3842
imp 3523 3843
imp 220 3844
imp 1111 3845
all 3846
+ 441 5
= 2655 3848
* 987 299
* 3850 299
+ 3851 1
* 51 3584
* 3853 3584
= 3852 3854
imp 3855 89
all 3856
imp 3857 89
imp 3858 3577
imp 3849 3859
imp 3554 3860
imp 220 3861
imp 1194 3862
all 3863
all 3864
+ 299 5
= 2050 3866
* 51 3596
* 3868 3596
= 2381 3869
imp 3870 89
all 3871
imp 3872 89
imp 3873 935
imp 3867 3874
imp 3586 3875
imp 220 3876
imp 291 3877
all 3878
all 3879
all 3880
+ 448 5
= 128 3882
+ 914 938
* 51 3884
* 3885 3884
= 1703 3886
imp 3887 89
all 3888
imp 3889 89
imp 3890 3616
imp 3883 3891
imp 3598 3892
imp 220 3893
imp 291 3894
all 3895
all 3896
all 3897
all 3898
+ 3884 17
= 3900 759
* 1071 261
* 3902 261
+ 3903 1
+ 991 987
* 51 3905
* 3906 3905
= 3904 3907
imp 3908 89
all 3909
imp 3910 89
imp 3911 3640
imp 761 3912
imp 3901 3913
imp 220 3914
imp 291 3915
all 3916
all 3917
all 3918
all 3919
all 3920
* 1154 261
* 3922 261
+ 3923 1
= 3924 766
imp 3925 89
all 3926
imp 3927 89
= 1209 323
imp 3929 89
all 3930
imp 3931 89
imp 183 3932
imp 3933 89
imp 1206 3934
imp 3935 89
imp 3936 89
imp 308 3937
imp 3938 89
imp 3928 3939
imp 761 3940
imp 760 3941
imp 220 3942
imp 291 3943
all 3944
all 3945
all 3946
all 3947
all 3948
all 3949
spec 782 299 936
spec 3950 487 3951
spec 3921 127 3952
spec 3899 261 3953
spec 3881 112 3954
spec 3865 17 3955
spec 3847 5 3956
spec 3830 1 3957
mp 291 3958 936
mp 220 3959 936
mp 3489 3960 3668
= 3848 42
spec 3 127 936
= 13 673
add0 261
law 3965
subst 3964 677 261 3966 936
subst 3962 679 127 3963 3967
mp 3815 3961 3968
= 3741 3490
imp 3970 89
all 3971
imp 3972 89
= 3733 265
imp 3974 89
all 3975
imp 3976 89
= 3741 261
imp 3978 89
all 3979
imp 3980 89
= 3780 5
imp 3982 89
all 3983
imp 3984 89
= 3819 766
imp 3986 89
all 3987
imp 3988 89
= 3819 1665
imp 3990 89
all 3991
imp 3992 89
imp 3989 3993
imp 3985 3994
imp 3981 3995
= 25 441
imp 3997 89
all 3998
imp 3999 89
= 3831 5
imp 4001 89
all 4002
imp 4003 89
= 3835 446
imp 4005 89
all 4006
imp 4007 89
+ 3527 1
= 4009 1665
imp 4010 89
all 4011
imp 4012 89
imp 4008 4013
imp 4004 4014
imp 4000 4015
all 4016
= 25 299
imp 4018 89
all 4019
imp 4020 89
= 3852 310
imp 4022 89
all 4023
imp 4024 89
+ 3558 1
= 4026 1665
imp 4027 89
all 4028
imp 4029 89
imp 4025 4030
imp 121 4031
imp 4021 4032
all 4033
all 4034
* 914 127
* 4036 127
+ 4037 1
= 4038 310
imp 4039 89
all 4040
imp 4041 89
+ 916 1
= 4043 1665
imp 4044 89
all 4045
imp 4046 89
imp 4042 4047
imp 121 4048
imp 260 4049
all 4050
all 4051
all 4052
* 991 127
* 4054 127
+ 4055 1
= 4056 267
imp 4057 89
all 4058
imp 4059 89
+ 3600 1
= 4061 276
imp 4062 89
all 4063
imp 4064 89
imp 4060 4065
imp 121 4066
imp 260 4067
all 4068
all 4069
all 4070
all 4071
spec 288 299 936
spec 4072 51 4073
spec 4053 127 4074
spec 4035 265 4075
spec 4017 127 4076
spec 3996 487 4077
spec 92 127 936
mp 3977 4078 4079
= 2429 3490
imp 4081 89
all 4082
imp 4083 89
= 3741 1822
imp 4085 89
all 4086
imp 4087 89
= 3780 1767
imp 4089 89
all 4090
imp 4091 89
= 2456 5
imp 4093 89
all 4094
imp 4095 89
imp 4096 3985
imp 4092 4097
= 3831 17
imp 4099 89
all 4100
imp 4101 89
imp 108 4004
imp 4102 4103
all 4104
spec 125 265 936
spec 4105 672 4106
spec 4098 487 4107
= 265 672
= 261 1
imp 4110 3985
spec 110 265 936
spec 4111 672 4112
= 1 1822
spec 3 265 936
refl 672
law 4116
subst 4114 672 265 4115 4117
mp 4109 4113 4118
mp 4088 4108 4119
= 3524 3490
imp 4121 89
all 4122
imp 4123 89
= 2456 3521
imp 4125 89
all 4126
imp 4127 89
= 3555 5
imp 4129 89
all 4130
imp 4131 89
imp 4132 4096
imp 4128 4133
= 2484 17
imp 4135 89
all 4136
imp 4137 89
= 2484 5
imp 4139 89
all 4140
imp 4141 89
imp 108 4142
imp 4138 4143
all 4144
spec 125 672 936
spec 4145 487 4146
spec 4134 487 4147
= 2 299
imp 4149 89
all 4150
imp 4151 89
= 2 448
imp 4153 89
all 4154
imp 4155 89
= 2456 3882
imp 4157 89
all 4158
imp 4159 89
imp 3985 4160
imp 4156 4161
= 2 911
imp 4163 89
all 4164
imp 4165 89
+ 3494 1
+ 911 5
= 4167 4168
imp 4169 89
all 4170
imp 4171 89
imp 108 4172
imp 4166 4173
all 4174
= 2 112
imp 4176 89
all 4177
imp 4178 89
= 4167 135
imp 4180 89
all 4181
imp 4182 89
imp 108 4183
imp 4179 4184
all 4185
all 4186
spec 144 0 936
spec 4187 441 4188
spec 4175 265 4189
spec 4162 265 4190
spec 97 441 936
mp 4152 4191 4192
spec 92 265 936
mp 3981 4193 4194
mp 4084 4148 4195
= 487 487
= 3490 1
imp 4198 4132
spec 110 487 936
spec 4199 487 4200
mp 4197 4201 3666
mp 4124 4196 4202
mp 4084 4120 4203
mp 3973 4080 4204
* 911 0
* 4206 0
= 630 4207
imp 4208 89
all 4209
imp 4210 89
imp 420 4211
= 3505 766
imp 4213 89
all 4214
imp 4215 89
imp 183 4216
imp 4217 89
imp 4212 4218
imp 4219 89
imp 4220 89
imp 629 4221
imp 4222 89
imp 4223 4216
* 938 0
* 4225 0
= 630 4226
imp 4227 89
all 4228
imp 4229 89
imp 420 4230
= 3535 412
imp 4232 89
all 4233
imp 4234 89
imp 183 4235
imp 4236 89
imp 4231 4237
imp 4238 89
imp 4239 89
imp 629 4240
imp 4241 89
imp 4242 4235
all 4243
spec 650 299 936
spec 4244 265 4245
spec 4224 127 4246
mp 671 4247 936
mp 664 4205 4248
mp 3813 3969 4249
intro 4250
intro 4251
intro 4252
intro 4253
intro 4254
intro 4255
gen 4256
gen 4257
gen 4258
gen 4259
gen 4260
gen 4261
gen 4262
gen 4263
gen 4264
mp 862 3807 4265
intro 4266
* 448 487
* 4268 487
= 298 4269
imp 4270 89
all 4271
imp 4272 89
+ 299 112
= 4274 490
* 911 3490
* 4276 3490
= 966 4277
imp 4278 89
all 4279
imp 4280 89
imp 4281 3516
imp 3495 4282
imp 4275 4283
imp 1027 4284
imp 1026 4285
+ 448 127
= 4287 487
* 938 3521
* 4289 3521
= 447 4290
imp 4291 89
all 4292
imp 4293 89
imp 4294 3546
imp 3525 4295
imp 4288 4296
imp 220 4297
imp 1111 4298
all 4299
+ 911 17
= 4301 3490
* 987 3552
* 4303 3552
= 1097 4304
imp 4305 89
all 4306
imp 4307 89
imp 4308 3577
imp 3556 4309
imp 4302 4310
imp 220 4311
imp 1194 4312
all 4313
all 4314
+ 938 17
+ 448 112
= 4316 4317
* 914 3584
* 4319 3584
= 1181 4320
imp 4321 89
all 4322
imp 4323 89
imp 4324 935
imp 3588 4325
imp 4318 4326
imp 220 4327
imp 291 4328
all 4329
all 4330
all 4331
+ 987 17
+ 911 112
= 4333 4334
* 991 265
* 4336 265
= 943 4337
imp 4338 89
all 4339
imp 4340 89
imp 4341 3616
imp 295 4342
imp 4335 4343
imp 220 4344
imp 291 4345
all 4346
all 4347
all 4348
all 4349
+ 914 17
= 4351 293
* 1071 265
* 4353 265
= 298 4354
imp 4355 89
all 4356
imp 4357 89
imp 4358 3640
imp 295 4359
imp 4352 4360
imp 220 4361
imp 291 4362
all 4363
all 4364
all 4365
all 4366
all 4367
* 1154 265
* 4369 265
= 298 4370
imp 4371 89
all 4372
imp 4373 89
imp 4374 3939
imp 295 4375
imp 294 4376
imp 220 4377
imp 291 4378
all 4379
all 4380
all 4381
all 4382
all 4383
all 4384
spec 346 299 936
spec 4385 441 4386
spec 4368 265 4387
spec 4350 490 4388
spec 4332 112 4389
spec 4315 17 4390
spec 4300 5 4391
spec 4286 1 4392
mp 291 4393 936
mp 220 4394 936
= 4274 3659
+ 1822 127
= 3663 4397
add0 441
law 4399
subst 4398 674 441 4400 936
subst 4396 672 265 4115 4401
mp 565 4395 4402
mp 3488 4403 3676
= 3733 487
imp 4405 89
all 4406
imp 4407 89
= 3780 441
imp 4409 89
all 4410
imp 4411 89
= 3741 5
imp 4413 89
all 4414
imp 4415 89
= 966 3818
imp 4417 89
all 4418
imp 4419 89
= 966 3504
imp 4421 89
all 4422
imp 4423 89
imp 4420 4424
imp 4416 4425
imp 4412 4426
= 447 3834
imp 4428 89
all 4429
imp 4430 89
= 413 3534
imp 4432 89
all 4433
imp 4434 89
imp 4431 4435
imp 3985 4436
imp 4021 4437
all 4438
= 25 448
imp 4440 89
all 4441
imp 4442 89
* 987 112
* 4444 112
= 1097 4445
imp 4446 89
all 4447
imp 4448 89
= 413 3565
imp 4450 89
all 4451
imp 4452 89
imp 4449 4453
imp 121 4454
imp 4443 4455
all 4456
all 4457
* 914 112
* 4459 112
= 537 4460
imp 4461 89
all 4462
imp 4463 89
= 413 923
imp 4465 89
all 4466
imp 4467 89
imp 4464 4468
imp 121 4469
imp 260 4470
all 4471
all 4472
all 4473
= 537 267
imp 4475 89
all 4476
imp 4477 89
= 413 276
imp 4479 89
all 4480
imp 4481 89
imp 4478 4482
imp 121 4483
imp 260 4484
all 4485
all 4486
all 4487
all 4488
spec 288 51 936
spec 4489 299 4490
spec 4474 265 4491
spec 4458 127 4492
spec 4439 265 4493
spec 4427 490 4494
mp 3981 4495 4194
= 2410 487
imp 4497 89
all 4498
imp 4499 89
= 3733 672
imp 4501 89
all 4502
imp 4503 89
= 2429 5
imp 4505 89
all 4506
imp 4507 89
imp 4508 4416
imp 4088 4509
= 3780 17
imp 4511 89
all 4512
imp 4513 89
imp 108 3985
imp 4514 4515
all 4516
spec 125 127 936
spec 4517 679 4518
spec 4510 490 4519
= 127 679
= 265 1
imp 4522 4416
spec 110 127 936
spec 4523 679 4524
= 1 672
refl 679
law 4527
subst 4526 679 127 3963 4528
mp 4521 4525 4529
mp 4504 4520 4530
= 3493 487
imp 4532 89
all 4533
imp 4534 89
= 3524 5
imp 4536 89
all 4537
imp 4538 89
imp 4539 4508
imp 4084 4540
= 2456 17
imp 4542 89
all 4543
imp 4544 89
imp 108 4096
imp 4545 4546
all 4547
spec 125 679 936
spec 4548 490 4549
spec 4541 490 4550
= 2 441
imp 4552 89
all 4553
imp 4554 89
= 2429 3866
imp 4556 89
all 4557
imp 4558 89
imp 4416 4559
imp 4152 4560
= 4167 3882
imp 4562 89
all 4563
imp 4564 89
imp 108 4565
imp 4156 4566
all 4567
spec 4187 261 4188
spec 4568 127 4569
spec 4561 127 4570
spec 97 261 936
mp 4555 4571 4572
mp 3977 4573 4079
mp 4500 4551 4574
= 490 490
= 487 1
imp 4577 4539
spec 110 490 936
spec 4578 490 4579
mp 4576 4580 3674
mp 4535 4575 4581
mp 4500 4531 4582
mp 4408 4496 4583
imp 730 4424
+ 4207 1
= 4586 425
imp 4587 89
all 4588
imp 4589 89
imp 420 4590
imp 4591 89
imp 4585 4592
imp 4593 89
imp 4594 89
imp 965 4595
imp 4596 89
imp 4597 4424
imp 222 4435
+ 4226 1
= 4600 425
imp 4601 89
all 4602
imp 4603 89
imp 420 4604
imp 4605 89
imp 4599 4606
imp 4607 89
imp 4608 89
imp 410 4609
imp 4610 89
imp 4611 4435
all 4612
spec 439 299 936
spec 4613 265 4614
spec 4598 127 4615
mp 484 4616 936
mp 478 4584 4617
mp 4273 4404 4618
intro 4619
intro 4620
intro 4621
intro 4622
intro 4623
intro 4624
gen 4625
gen 4626
gen 4627
gen 4628
gen 4629
gen 4630
gen 4631
gen 4632
gen 4633
mp 848 4267 4634
intro 4635
= 559 3809
imp 4637 89
all 4638
imp 4639 89
= 3733 564
* 911 299
* 4642 299
+ 4643 1
= 4644 3821
imp 4645 89
all 4646
imp 4647 89
imp 4648 3516
imp 4641 4649
imp 3492 4650
imp 1027 4651
imp 1026 4652
= 3741 3866
* 938 448
* 4655 448
+ 4656 1
= 4657 3837
imp 4658 89
all 4659
imp 4660 89
imp 4661 3546
imp 4654 4662
imp 3523 4663
imp 220 4664
imp 1111 4665
all 4666
= 3780 3882
* 987 911
* 4669 911
+ 4670 1
= 4671 3854
imp 4672 89
all 4673
imp 4674 89
imp 4675 3577
imp 4668 4676
imp 3554 4677
imp 220 4678
imp 1194 4679
all 4680
all 4681
= 3831 4168
* 914 938
* 4684 938
+ 4685 1
= 4686 3869
imp 4687 89
all 4688
imp 4689 89
imp 4690 935
imp 4683 4691
imp 3586 4692
imp 220 4693
imp 291 4694
all 4695
all 4696
all 4697
+ 938 5
= 128 4699
* 991 987
* 4701 987
+ 4702 1
= 4703 3886
imp 4704 89
all 4705
imp 4706 89
imp 4707 3616
imp 4700 4708
imp 3598 4709
imp 220 4710
imp 291 4711
all 4712
all 4713
all 4714
all 4715
spec 3921 261 3952
spec 4716 127 4717
spec 4698 112 4718
spec 4682 17 4719
spec 4667 5 4720
spec 4653 1 4721
mp 291 4722 936
mp 220 4723 936
mp 3489 4724 3668
= 544 42
= 13 738
subst 4727 679 127 3963 936
subst 4726 677 261 3966 4728
mp 567 4725 4729
= 3831 3490
imp 4731 89
all 4732
imp 4733 89
= 3831 299
imp 4735 89
all 4736
imp 4737 89
= 2655 5
imp 4739 89
all 4740
imp 4741 89
= 4644 1096
imp 4743 89
all 4744
imp 4745 89
= 4644 1665
imp 4747 89
all 4748
imp 4749 89
imp 4746 4750
imp 4742 4751
imp 4738 4752
= 2050 5
imp 4754 89
all 4755
imp 4756 89
= 4657 1180
imp 4758 89
all 4759
imp 4760 89
imp 4761 4013
imp 4757 4762
imp 4443 4763
all 4764
= 25 911
imp 4766 89
all 4767
imp 4768 89
= 4671 310
imp 4770 89
all 4771
imp 4772 89
imp 4773 4030
imp 121 4774
imp 4769 4775
all 4776
all 4777
spec 4053 261 4074
spec 4778 441 4779
spec 4765 261 4780
spec 4753 487 4781
spec 92 261 936
mp 4412 4782 4783
+ 2411 1
= 4785 3490
imp 4786 89
all 4787
imp 4788 89
= 3831 2411
imp 4790 89
all 4791
imp 4792 89
= 2655 1772
imp 4794 89
all 4795
imp 4796 89
= 1773 5
imp 4798 89
all 4799
imp 4800 89
imp 4801 4742
imp 4797 4802
= 2050 17
imp 4804 89
all 4805
imp 4806 89
imp 108 4757
imp 4807 4808
all 4809
spec 125 441 936
spec 4810 674 4811
spec 4803 487 4812
= 441 674
= 299 1
imp 4815 4742
spec 110 441 936
spec 4816 674 4817
= 1 2411
refl 674
law 4820
subst 4819 674 441 4400 4821
mp 4814 4818 4822
mp 4793 4813 4823
= 1773 3521
imp 4825 89
all 4826
imp 4827 89
imp 4132 4801
imp 4828 4829
= 1789 17
imp 4831 89
all 4832
imp 4833 89
= 1789 5
imp 4835 89
all 4836
imp 4837 89
imp 108 4838
imp 4834 4839
all 4840
spec 125 674 936
spec 4841 487 4842
spec 4830 487 4843
= 2 261
imp 4845 89
all 4846
imp 4847 89
= 2655 448
imp 4849 89
all 4850
imp 4851 89
= 1773 3882
imp 4853 89
all 4854
imp 4855 89
imp 97 4856
imp 4852 4857
= 2050 911
imp 4859 89
all 4860
imp 4861 89
+ 4301 1
= 4863 4168
imp 4864 89
all 4865
imp 4866 89
imp 108 4867
imp 4862 4868
all 4869
= 2057 112
imp 4871 89
all 4872
imp 4873 89
+ 4316 1
= 4875 135
imp 4876 89
all 4877
imp 4878 89
imp 108 4879
imp 4874 4880
all 4881
all 4882
spec 144 441 936
spec 4883 441 4884
spec 4870 0 4885
spec 4858 265 4886
spec 92 441 936
mp 4738 4887 4888
spec 97 265 936
mp 4848 4889 4890
mp 4789 4844 4891
mp 4124 4892 4202
mp 4789 4824 4893
mp 4734 4784 4894
= 3505 1096
imp 4896 89
all 4897
imp 4898 89
imp 183 4899
imp 4900 89
imp 4212 4901
imp 4902 89
imp 4903 89
imp 629 4904
imp 4905 89
imp 4906 4899
spec 4244 441 4245
spec 4907 261 4908
mp 737 4909 936
mp 563 4895 4910
mp 4640 4730 4911
intro 4912
intro 4913
intro 4914
intro 4915
intro 4916
intro 4917
gen 4918
gen 4919
gen 4920
gen 4921
gen 4922
gen 4923
gen 4924
gen 4925
gen 4926
mp 818 4636 4927
intro 4928
+ 4269 1
= 4930 3809
imp 4931 89
all 4932
imp 4933 89
= 2 788
= 2 784
+ 4277 1
= 4937 3821
imp 4938 89
all 4939
imp 4940 89
imp 4941 3516
imp 4936 4942
imp 3492 4943
imp 1027 4944
imp 1026 4945
+ 3490 5
= 2 4947
+ 4290 1
= 4949 3837
imp 4950 89
all 4951
imp 4952 89
imp 4953 3546
imp 4948 4954
imp 3523 4955
imp 220 4956
imp 1111 4957
all 4958
+ 3521 5
= 2 4960
+ 4304 1
= 4962 3854
imp 4963 89
all 4964
imp 4965 89
imp 4966 3577
imp 4961 4967
imp 3554 4968
imp 220 4969
imp 1194 4970
all 4971
all 4972
+ 3552 5
= 2 4974
+ 4320 1
= 4976 3869
imp 4977 89
all 4978
imp 4979 89
imp 4980 935
imp 4975 4981
imp 3586 4982
imp 220 4983
imp 291 4984
all 4985
all 4986
all 4987
+ 3584 5
= 128 4989
* 991 3596
* 4991 3596
+ 4992 1
= 4993 3886
imp 4994 89
all 4995
imp 4996 89
imp 4997 3616
imp 4990 4998
imp 3598 4999
imp 220 5000
imp 291 5001
all 5002
all 5003
all 5004
all 5005
spec 3921 490 3952
spec 5006 0 5007
spec 4988 112 5008
spec 4973 17 5009
spec 4959 5 5010
spec 4946 1 5011
mp 291 5012 936
mp 220 5013 936
mp 3489 5014 3668
= 246 42
= 13 784
subst 5017 485 0 3662 936
subst 5016 490 490 3674 5018
mp 4935 5015 5019
* 51 3882
* 5021 3882
= 4937 5022
imp 5023 89
all 5024
imp 5025 89
imp 3993 5026
imp 4746 5027
+ 448 17
* 938 5029
* 5030 5029
+ 5031 1
* 51 4168
* 5033 4168
= 5032 5034
imp 5035 89
all 5036
imp 5037 89
imp 4013 5038
imp 4761 5039
all 5040
* 987 4301
* 5042 4301
+ 5043 1
* 51 135
* 5045 135
= 5044 5046
imp 5047 89
all 5048
imp 5049 89
imp 4030 5050
imp 4773 5051
all 5052
all 5053
* 914 133
* 5055 133
+ 5056 1
= 5057 5046
imp 5058 89
all 5059
imp 5060 89
imp 4047 5061
imp 4042 5062
all 5063
all 5064
all 5065
* 991 133
* 5067 133
+ 5068 1
= 5069 396
imp 5070 89
all 5071
imp 5072 89
imp 4065 5073
imp 4060 5074
all 5075
all 5076
all 5077
all 5078
spec 407 299 936
spec 5079 51 5080
spec 5066 261 5081
spec 5054 441 5082
spec 5041 127 5083
spec 5028 265 5084
mp 563 5085 4910
mp 664 5086 4248
mp 4934 5020 5087
intro 5088
intro 5089
intro 5090
intro 5091
intro 5092
intro 5093
gen 5094
gen 5095
gen 5096
gen 5097
gen 5098
gen 5099
gen 5100
gen 5101
gen 5102
mp 804 4929 5103
intro 5104
= 112 261
imp 5106 89
imp 306 5107
imp 5108 89
mp 308 936 3708
mp 318 936 3708
= 265 128
= 3780 127
imp 5113 89
all 5114
imp 5115 89
= 8 261
imp 5117 89
all 5118
imp 5119 89
+ 495 1
= 5121 1665
imp 5122 89
all 5123
imp 5124 89
imp 563 5125
imp 4004 5126
imp 4000 5127
* 911 17
* 5129 17
+ 5130 1
= 5131 1665
imp 5132 89
all 5133
imp 5134 89
imp 4746 5135
imp 4742 5136
imp 4021 5137
all 5138
= 4657 310
imp 5140 89
all 5141
imp 5142 89
imp 5143 4013
imp 121 5144
imp 4443 5145
all 5146
all 5147
* 987 127
* 5149 127
+ 5150 1
= 5151 310
imp 5152 89
all 5153
imp 5154 89
imp 5155 4030
imp 121 5156
imp 260 5157
all 5158
all 5159
all 5160
= 4038 267
imp 5162 89
all 5163
imp 5164 89
= 4043 276
imp 5166 89
all 5167
imp 5168 89
imp 5165 5169
imp 121 5170
imp 260 5171
all 5172
all 5173
all 5174
all 5175
spec 288 441 936
spec 5176 51 5177
spec 5161 265 5178
spec 5148 261 5179
spec 5139 1 5180
spec 5128 112 5181
+ 246 1
= 5183 261
imp 5184 89
all 5185
imp 5186 89
= 8 246
imp 5188 89
all 5189
imp 5190 89
= 25 3494
imp 5192 89
all 5193
imp 5194 89
= 4167 5
imp 5196 89
all 5197
imp 5198 89
imp 5199 108
imp 5195 5200
spec 125 1 936
spec 124 2 5202
spec 5201 265 5203
= 1 2
spec 110 1 936
spec 109 2 5206
= 1 246
spec 3 1 936
refl 2
law 5210
subst 5208 2 1 5209 5211
mp 5205 5207 5212
mp 5191 5204 5213
+ 544 1
= 5215 261
imp 5216 89
all 5217
imp 5218 89
= 5183 544
imp 5220 89
all 5221
imp 5222 89
= 4167 292
imp 5224 89
all 5225
imp 5226 89
+ 292 1
= 5228 5
imp 5229 89
all 5230
imp 5231 89
imp 5232 5199
imp 5227 5233
+ 759 1
= 5235 17
imp 5236 89
all 5237
imp 5238 89
= 5235 5
imp 5240 89
all 5241
imp 5242 89
imp 108 5243
imp 5239 5244
all 5245
spec 125 2 936
spec 5246 128 5247
spec 5234 265 5248
= 2 265
imp 5250 89
all 5251
imp 5252 89
= 4167 566
imp 5254 89
all 5255
imp 5256 89
imp 108 5257
imp 4848 5258
= 4167 3848
imp 5260 89
all 5261
imp 5262 89
imp 108 5263
imp 4555 5264
all 5265
spec 4187 127 4188
spec 5266 1 5267
spec 5259 1 5268
spec 97 127 936
mp 5253 5269 5270
spec 92 1 936
mp 92 5271 5272
mp 5223 5249 5273
= 128 265
= 544 1
imp 5276 5232
spec 110 128 936
spec 5277 265 5278
= 1 261
refl 265
law 5281
subst 5280 265 128 936 5282
mp 5275 5279 5283
mp 5219 5274 5284
mp 5187 5214 5285
mp 5120 5182 5286
= 261 112
= 441 1
imp 5289 4004
spec 110 261 936
spec 5290 112 5291
= 1 127
refl 112
law 5294
subst 5293 112 261 936 5295
mp 5288 5292 5296
mp 5116 5287 5297
mp 770 5298 936
intro 5299
= 3733 292
= 261 3733
imp 306 5302
imp 5301 5303
= 3741 3848
= 441 3741
imp 221 5306
imp 5305 5307
all 5308
= 3780 18
= 17 3780
imp 221 5311
imp 5310 5312
all 5313
all 5314
spec 237 127 936
spec 5315 265 5316
spec 5309 5 5317
spec 5304 1 5318
mp 761 5319 936
mp 221 5320 936
mp 5112 5300 5321
intro 5322
imp 183 306
imp 1027 5324
spec 229 5 936
spec 5325 1 5326
mp 220 5327 936
mp 183 5328 936
mp 221 5323 5329
intro 5330
mp 328 5111 5331
intro 5332
mp 331 5110 5333
intro 5334
intro 5335
mp 5106 936 936
intro 5337
intro 5338
mp 5108 936 5339
intro 5340
dne 5341
mp 5106 5336 5342
intro 5343
mp 5108 936 3765
intro 5345
dne 5346
mp 306 5344 5347
intro 5348
= 3780 679
= 127 441
imp 5351 89
imp 182 5352
imp 5353 89
imp 5350 5354
imp 3772 5355
= 3831 246
= 5 299
imp 5358 89
imp 182 5359
imp 5360 89
imp 5357 5361
imp 220 5362
all 5363
spec 255 261 936
spec 5364 112 5365
spec 5356 17 5366
mp 291 5367 936
mp 760 5368 936
mp 5109 5349 5369
intro 5370
intro 5371
intro 5372
intro 5373
intro 5374
gen 5375
gen 5376
gen 5377
gen 5378
gen 5379
gen 5380
gen 5381
gen 5382
mp 783 5105 5383
intro 5384
imp 4641 3516
imp 4275 5386
imp 1027 5387
imp 1026 5388
imp 4420 5389
imp 4746 5390
imp 4654 3546
imp 4288 5392
imp 220 5393
imp 1111 5394
imp 4431 5395
imp 4761 5396
all 5397
= 4671 942
imp 5399 89
all 5400
imp 5401 89
= 1097 3851
imp 5403 89
all 5404
imp 5405 89
imp 4668 3577
imp 4302 5407
imp 220 5408
imp 1194 5409
imp 5406 5410
imp 5402 5411
all 5412
all 5413
= 4686 989
imp 5415 89
all 5416
imp 5417 89
= 1181 2380
imp 5419 89
all 5420
imp 5421 89
imp 4683 935
imp 4318 5423
imp 220 5424
imp 291 5425
imp 5422 5426
imp 5418 5427
all 5428
all 5429
all 5430
= 4703 1069
imp 5432 89
all 5433
imp 5434 89
imp 4700 3616
imp 4335 5436
imp 220 5437
imp 291 5438
imp 4341 5439
imp 5435 5440
all 5441
all 5442
all 5443
all 5444
* 1071 914
* 5446 914
+ 5447 1
= 5448 1152
imp 5449 89
all 5450
imp 5451 89
+ 987 5
= 128 5453
imp 5454 3640
imp 4352 5455
imp 220 5456
imp 291 5457
imp 4358 5458
imp 5452 5459
all 5460
all 5461
all 5462
all 5463
all 5464
* 1154 441
* 5466 441
+ 5467 1
= 5468 1233
imp 5469 89
all 5470
imp 5471 89
+ 991 17
= 5473 293
imp 567 3939
imp 5474 5475
imp 220 5476
imp 291 5477
imp 4374 5478
imp 5472 5479
all 5480
all 5481
all 5482
all 5483
all 5484
all 5485
* 1235 441
* 5487 441
+ 5488 1
= 5489 446
imp 5490 89
all 5491
imp 5492 89
* 1235 265
* 5494 265
= 298 5495
imp 5496 89
all 5497
imp 5498 89
imp 567 1294
imp 565 5500
imp 220 5501
imp 291 5502
imp 5499 5503
imp 5493 5504
all 5505
all 5506
all 5507
all 5508
all 5509
all 5510
all 5511
spec 627 299 936
spec 5512 441 5513
spec 5486 261 5514
spec 5465 265 5515
spec 5445 127 5516
spec 5431 112 5517
spec 5414 17 5518
spec 5398 5 5519
spec 5391 1 5520
mp 563 5521 4910
mp 478 5522 4617
mp 291 5523 936
mp 220 5524 936
mp 565 5525 4402
mp 567 5526 4729
intro 5527
intro 5528
intro 5529
intro 5530
intro 5531
intro 5532
gen 5533
gen 5534
gen 5535
gen 5536
gen 5537
gen 5538
gen 5539
gen 5540
gen 5541
mp 758 5385 5542
intro 5543
= 447 4269
imp 5545 89
all 5546
imp 5547 89
+ 441 112
= 863 5549
+ 261 112
= 5551 2717
= 1097 4277
imp 5553 89
all 5554
imp 5555 89
imp 5556 3516
imp 3495 5557
imp 5552 5558
imp 1027 5559
imp 1026 5560
+ 441 127
= 5562 982
= 1181 4290
imp 5564 89
all 5565
imp 5566 89
imp 5567 3546
imp 3525 5568
imp 5563 5569
imp 220 5570
imp 1111 5571
all 5572
+ 299 17
= 5574 979
= 943 4304
imp 5576 89
all 5577
imp 5578 89
imp 5579 3577
imp 3556 5580
imp 5575 5581
imp 220 5582
imp 1194 5583
all 5584
all 5585
+ 938 112
= 5029 5587
= 990 4320
imp 5589 89
all 5590
imp 5591 89
imp 5592 935
imp 3588 5593
imp 5588 5594
imp 220 5595
imp 291 5596
all 5597
all 5598
all 5599
+ 987 112
= 4301 5601
= 1070 4337
imp 5603 89
all 5604
imp 5605 89
imp 5606 3616
imp 295 5607
imp 5602 5608
imp 220 5609
imp 291 5610
all 5611
all 5612
all 5613
all 5614
= 4316 293
imp 5616 4360
imp 220 5617
imp 291 5618
all 5619
all 5620
all 5621
all 5622
all 5623
spec 4385 265 4386
spec 5624 441 5625
spec 5615 490 5626
spec 5600 112 5627
spec 5586 17 5628
spec 5573 5 5629
spec 5561 1 5630
mp 291 5631 936
mp 220 5632 936
= 5551 3659
+ 2411 127
= 3663 5635
subst 5636 672 265 4115 936
subst 5634 674 441 4400 5637
mp 5550 5633 5638
mp 3488 5639 3676
= 3780 487
imp 5641 89
all 5642
imp 5643 89
= 1097 4643
imp 5645 89
all 5646
imp 5647 89
= 1097 3504
imp 5649 89
all 5650
imp 5651 89
imp 5648 5652
imp 4004 5653
imp 4852 5654
= 1181 4656
imp 5656 89
all 5657
imp 5658 89
imp 5659 4435
imp 4742 5660
imp 4769 5661
all 5662
= 25 938
imp 5664 89
all 5665
imp 5666 89
= 943 4445
imp 5668 89
all 5669
imp 5670 89
imp 5671 4453
imp 121 5672
imp 5667 5673
all 5674
all 5675
spec 4474 441 4491
spec 5676 261 5677
spec 5663 441 5678
spec 5655 490 5679
mp 4738 5680 4888
+ 674 1
= 5682 487
imp 5683 89
all 5684
imp 5685 89
= 3780 674
imp 5687 89
all 5688
imp 5689 89
= 4785 5
imp 5691 89
all 5692
imp 5693 89
imp 5694 4004
imp 4793 5695
= 2655 17
imp 5697 89
all 5698
imp 5699 89
imp 108 4742
imp 5700 5701
all 5702
spec 125 261 936
spec 5703 677 5704
spec 5696 490 5705
= 261 677
spec 5290 677 5291
= 1 674
refl 677
law 5710
subst 5709 677 261 3966 5711
mp 5707 5708 5712
mp 5690 5706 5713
imp 4539 5694
imp 4789 5715
= 1773 17
imp 5717 89
all 5718
imp 5719 89
imp 108 4801
imp 5720 5721
all 5722
spec 125 677 936
spec 5723 490 5724
spec 5716 490 5725
= 4785 3866
imp 5727 89
all 5728
imp 5729 89
imp 97 5730
imp 4738 5731
+ 5029 1
= 5733 3882
imp 5734 89
all 5735
imp 5736 89
imp 108 5737
imp 4852 5738
all 5739
= 2050 112
imp 5741 89
all 5742
imp 5743 89
= 4863 135
imp 5745 89
all 5746
imp 5747 89
imp 108 5748
imp 5744 5749
all 5750
all 5751
spec 144 261 936
spec 5752 261 5753
spec 5740 0 5754
spec 5732 127 5755
mp 4412 5756 4783
mp 5253 5757 5270
mp 5686 5726 5758
mp 4535 5759 4581
mp 5686 5714 5760
mp 5644 5681 5761
imp 1093 5652
imp 5763 4592
imp 5764 89
imp 5765 89
imp 1094 5766
imp 5767 89
imp 5768 5652
spec 4613 441 4614
spec 5769 261 5770
mp 469 5771 936
mp 454 5762 5772
mp 5548 5640 5773
intro 5774
intro 5775
intro 5776
intro 5777
intro 5778
intro 5779
gen 5780
gen 5781
gen 5782
gen 5783
gen 5784
gen 5785
gen 5786
gen 5787
gen 5788
mp 727 5544 5789
intro 5790
imp 3816 3516
imp 5552 5792
imp 1027 5793
imp 1026 5794
imp 5648 5795
imp 3989 5796
imp 3832 3546
imp 5563 5798
imp 220 5799
imp 1111 5800
imp 5659 5801
imp 4008 5802
all 5803
= 3852 1096
imp 5805 89
all 5806
imp 5807 89
= 943 4670
imp 5809 89
all 5810
imp 5811 89
imp 3849 3577
imp 5575 5813
imp 220 5814
imp 1194 5815
imp 5812 5816
imp 5808 5817
all 5818
all 5819
= 2381 1180
imp 5821 89
all 5822
imp 5823 89
= 990 4685
imp 5825 89
all 5826
imp 5827 89
imp 3867 935
imp 5588 5829
imp 220 5830
imp 291 5831
imp 5828 5832
imp 5824 5833
all 5834
all 5835
all 5836
= 1703 942
imp 5838 89
all 5839
imp 5840 89
imp 3883 3616
imp 5602 5842
imp 220 5843
imp 291 5844
imp 5606 5845
imp 5841 5846
all 5847
all 5848
all 5849
all 5850
= 2441 989
imp 5852 89
all 5853
imp 5854 89
= 128 4168
imp 5856 3640
imp 5616 5857
imp 220 5858
imp 291 5859
imp 4358 5860
imp 5855 5861
all 5862
all 5863
all 5864
all 5865
all 5866
= 5468 1069
imp 5868 89
all 5869
imp 5870 89
= 4333 293
imp 5872 5475
imp 220 5873
imp 291 5874
imp 4374 5875
imp 5871 5876
all 5877
all 5878
all 5879
all 5880
all 5881
all 5882
spec 5512 265 5513
spec 5883 127 5884
spec 5867 441 5885
spec 5851 261 5886
spec 5837 112 5887
spec 5820 17 5888
spec 5804 5 5889
spec 5797 1 5890
mp 664 5891 4248
mp 454 5892 5772
mp 291 5893 936
mp 220 5894 936
mp 5550 5895 5638
mp 3815 5896 3968
intro 5897
intro 5898
intro 5899
intro 5900
intro 5901
intro 5902
gen 5903
gen 5904
gen 5905
gen 5906
gen 5907
gen 5908
gen 5909
gen 5910
gen 5911
mp 696 5791 5912
intro 5913
mp 183 936 936
mp 640 936 5915
intro 5916
* 127 5
* 5918 5
+ 5919 1
= 5920 310
imp 5921 89
all 5922
imp 5923 89
= 1 5
refl 1
law 5926
subst 5925 1 0 936 5927
= 8 310
imp 5929 89
all 5930
imp 5931 89
* 17 0
* 5933 0
= 1 422
= 422 1
* 0 0
mul0 0
law 5938
* 1 0
= 422 5940
mul0 17
law 5942
refl 5934
law 5944
subst 5941 5933 0 5943 5945
subst 5936 5937 0 5939 5946
subst 5935 5934 0 5947 5945
spec 97 1665 936
subst 5932 0 5934 5948 5949
subst 5924 0 1 5928 5950
mp 640 936 5951
intro 5952
mp 183 5917 5953
intro 5954
dne 5955
intro 5956
mp 641 936 936
intro 5958
intro 5959
mp 643 936 5960
intro 5961
dne 5962
mp 641 5957 5963
intro 5964
mp 635 936 936
intro 5966
intro 5967
mp 643 936 5968
intro 5969
dne 5970
mp 635 5965 5971
intro 5972
mp 644 936 936
intro 5974
intro 5975
mp 646 936 5976
intro 5977
dne 5978
mp 644 5973 5979
intro 5980
mp 629 936 936
intro 5982
intro 5983
mp 646 936 5984
intro 5985
dne 5986
mp 629 5981 5987
intro 5988
mp 647 5989 936
intro 5990
gen 5991
gen 5992
gen 5993
mp 651 5914 5994
intro 5995
imp 4641 1035
imp 4275 5997
imp 1027 5998
imp 1026 5999
imp 4420 6000
imp 4746 6001
imp 4654 1118
imp 4288 6003
imp 220 6004
imp 1111 6005
imp 4431 6006
imp 4761 6007
all 6008
imp 4668 308
imp 4302 6010
imp 220 6011
imp 1194 6012
imp 5406 6013
imp 5402 6014
all 6015
all 6016
imp 4683 308
imp 4318 6018
imp 220 6019
imp 291 6020
imp 5422 6021
imp 5418 6022
all 6023
all 6024
all 6025
imp 4700 308
imp 4335 6027
imp 220 6028
imp 291 6029
imp 4341 6030
imp 5435 6031
all 6032
all 6033
all 6034
all 6035
imp 5454 308
imp 4352 6037
imp 220 6038
imp 291 6039
imp 4358 6040
imp 5452 6041
all 6042
all 6043
all 6044
all 6045
all 6046
imp 5474 568
imp 220 6048
imp 291 6049
imp 4374 6050
imp 5472 6051
all 6052
all 6053
all 6054
all 6055
all 6056
all 6057
imp 5499 571
imp 5493 6059
all 6060
all 6061
all 6062
all 6063
all 6064
all 6065
all 6066
spec 581 299 936
spec 6067 441 6068
spec 6058 261 6069
spec 6047 265 6070
spec 6036 127 6071
spec 6026 112 6072
spec 6017 17 6073
spec 6009 5 6074
spec 6002 1 6075
mp 563 6076 936
mp 478 6077 936
mp 291 6078 936
mp 220 6079 936
mp 565 6080 936
mp 567 6081 936
mp 307 6082 936
intro 6083
mp 308 936 6084
= 265 564
= 127 566
* 51 4274
* 6088 4274
+ 6089 1
* 448 564
* 6091 564
= 6090 6092
imp 6093 89
all 6094
imp 6095 89
* 51 4287
* 6097 4287
+ 6098 1
* 911 3866
* 6100 3866
= 6099 6101
imp 6102 89
all 6103
imp 6104 89
= 537 3504
imp 6106 89
all 6107
imp 6108 89
imp 6105 6109
imp 4746 6110
* 51 4301
* 6112 4301
+ 6113 1
* 938 3882
* 6115 3882
= 6114 6116
imp 6117 89
all 6118
imp 6119 89
imp 6120 4435
imp 4761 6121
all 6122
+ 4445 1
= 6124 942
imp 6125 89
all 6126
imp 6127 89
* 51 4316
* 6129 4316
+ 6130 1
* 987 135
* 6132 135
= 6131 6133
imp 6134 89
all 6135
imp 6136 89
imp 6137 4453
imp 6128 6138
all 6139
all 6140
+ 4460 1
= 6142 323
imp 6143 89
all 6144
imp 6145 89
* 51 133
* 6147 133
+ 6148 1
* 914 135
* 6150 135
= 6149 6151
imp 6152 89
all 6153
imp 6154 89
imp 6155 4468
imp 6146 6156
all 6157
all 6158
all 6159
= 601 323
imp 6161 89
all 6162
imp 6163 89
= 6149 396
imp 6165 89
all 6166
imp 6167 89
imp 6168 4482
imp 6164 6169
all 6170
all 6171
all 6172
all 6173
spec 612 51 936
spec 6174 299 6175
spec 6160 441 6176
spec 6141 261 6177
spec 6123 17 6178
spec 6111 5 6179
mp 563 6180 936
= 6099 3504
imp 6182 89
all 6183
imp 6184 89
= 2075 3818
imp 6186 89
all 6187
imp 6188 89
subst 6189 265 564 936 936
subst 6185 127 566 936 6190
mp 6096 6181 6191
intro 6192
imp 182 6086
imp 4641 6194
= 261 3866
imp 182 6196
imp 4654 6197
all 6198
= 441 18
imp 182 6200
imp 5310 6201
all 6202
all 6203
spec 244 127 936
spec 6204 261 6205
spec 6199 5 6206
spec 6195 1 6207
mp 567 6208 936
mp 182 6209 936
mp 6087 6193 6210
intro 6211
= 3831 490
= 261 3831
imp 652 6214
imp 6213 6215
= 441 2655
imp 221 6217
imp 3849 6218
all 6219
= 2050 18
= 17 2050
imp 221 6222
imp 6221 6223
all 6224
all 6225
spec 237 441 936
spec 6226 265 6227
spec 6220 112 6228
spec 6216 17 6229
mp 565 6230 936
mp 1033 6231 936
mp 6086 6212 6232
intro 6233
mp 182 6234 6083
intro 6235
imp 183 652
imp 3772 6237
spec 229 112 936
spec 6238 17 6239
mp 291 6240 936
mp 307 6241 936
mp 1033 6236 6242
intro 6243
mp 500 936 6244
= 441 293
= 261 128
* 448 544
* 6248 544
+ 6249 1
* 51 490
* 6251 490
= 6250 6252
imp 6253 89
all 6254
imp 6255 89
* 911 292
* 6257 292
+ 6258 1
* 51 3848
* 6260 3848
= 6259 6261
imp 6262 89
all 6263
imp 6264 89
imp 6265 5135
imp 4420 6266
* 938 564
* 6268 564
+ 6269 1
* 51 3866
* 6271 3866
= 6270 6272
imp 6273 89
all 6274
imp 6275 89
imp 6276 4013
imp 4431 6277
all 6278
= 311 3851
imp 6280 89
all 6281
imp 6282 89
* 987 5574
* 6284 5574
+ 6285 1
= 6286 5046
imp 6287 89
all 6288
imp 6289 89
imp 6290 4030
imp 6283 6291
all 6292
all 6293
= 311 4037
imp 6295 89
all 6296
imp 6297 89
imp 5061 4047
imp 6298 6299
all 6300
all 6301
all 6302
= 601 4055
imp 6304 89
all 6305
imp 6306 89
imp 5073 4065
imp 6307 6308
all 6309
all 6310
all 6311
all 6312
spec 612 299 936
spec 6313 51 6314
spec 6303 127 6315
spec 6294 265 6316
spec 6279 1 6317
spec 6267 112 6318
mp 478 6319 936
= 6259 1665
imp 6321 89
all 6322
imp 6323 89
subst 4899 261 128 936 936
subst 6324 441 293 936 6325
mp 6256 6320 6326
intro 6327
= 441 3733
imp 306 6329
imp 4641 6330
= 299 3741
imp 221 6332
imp 4654 6333
all 6334
spec 5315 261 5316
spec 6335 5 6336
spec 6331 1 6337
mp 567 6338 936
mp 221 6339 936
mp 6247 6328 6340
intro 6341
= 299 490
imp 182 6343
imp 6213 6344
= 448 3848
imp 182 6346
imp 3849 6347
all 6348
= 911 18
imp 182 6350
imp 6221 6351
all 6352
all 6353
spec 244 441 936
spec 6354 265 6355
spec 6349 112 6356
spec 6345 17 6357
mp 565 6358 936
mp 306 6359 936
mp 6246 6342 6360
intro 6361
mp 182 936 6083
intro 6363
dne 6364
mp 306 6362 6365
intro 6366
mp 221 6367 5329
intro 6368
mp 508 6245 6369
intro 6370
mp 511 6085 6371
intro 6372
intro 6373
intro 6374
intro 6375
intro 6376
intro 6377
intro 6378
gen 6379
gen 6380
gen 6381
gen 6382
gen 6383
gen 6384
gen 6385
gen 6386
gen 6387
mp 628 5996 6388
intro 6389
s 276
+ 6391 1
= 6392 273
imp 6393 89
all 6394
imp 6395 89
imp 6396 89
s 273
+ 6398 1
= 6399 5
imp 6400 89
all 6401
imp 6402 89
imp 6403 89
= 8 273
imp 6405 89
all 6406
imp 6407 89
imp 6404 6408
* 3771 1
spec 357 6410 936
spec 6409 276 6411
s 396
+ 6413 1
= 6414 396
imp 6415 89
all 6416
imp 6417 89
* 127 25
* 6419 25
spec 172 6420 936
= 6414 393
imp 6422 89
all 6423
imp 6424 89
s 393
+ 6426 1
* 441 293
* 6428 293
= 6427 6429
imp 6430 89
all 6431
imp 6432 89
+ 6429 1
= 6434 5
imp 6435 89
all 6436
imp 6437 89
= 6427 5
imp 6439 89
all 6440
imp 6441 89
imp 6438 6442
imp 6433 6443
s 6429
+ 6445 1
= 6446 17
imp 6447 89
all 6448
imp 6449 89
= 6446 5
imp 6451 89
all 6452
imp 6453 89
imp 108 6454
imp 6450 6455
all 6456
s 6420
spec 125 6458 936
spec 6457 396 6459
spec 6444 6420 6460
+ 276 267
s 51
* 6463 379
+ 6462 6464
s 6465
+ 6466 1
= 6467 393
imp 6468 89
all 6469
imp 6470 89
= 6414 6466
imp 6472 89
all 6473
imp 6474 89
+ 273 263
* 6463 377
+ 6476 6477
s 6478
= 6427 6479
imp 6480 89
all 6481
imp 6482 89
+ 6479 1
= 6484 5
imp 6485 89
all 6486
imp 6487 89
imp 6488 6442
imp 6483 6489
* 146 17
+ 6410 6491
* 127 70
* 6463 6493
+ 6492 6494
s 6495
spec 6457 6496 6459
spec 6490 396 6497
= 6458 6496
= 6413 1
imp 6500 6442
spec 110 6458 936
spec 6501 6496 6502
* 1 127
* 1 6504
* 17 127
* 1 6506
* 17 6506
+ 6507 6508
+ 6507 6509
+ 6505 6510
+ 51 6511
= 1 6466
= 6466 1
+ 6511 51
* 5 265
* 5 6516
* 112 265
* 5 6518
* 112 6518
+ 6519 6520
+ 6519 6521
+ 6517 6522
+ 6523 51
= 6524 1
+ 51 6510
+ 6505 6526
+ 6517 203
+ 6517 1
+ 51 6529
= 6528 6530
* 17 261
* 17 6532
+ 6533 8
+ 6533 1
+ 5 6535
= 6534 6536
all 6537
spec 34 6505 936
spec 6538 51 6539
spec 6531 6510 6540
+ 6510 51
+ 6505 6542
+ 6522 51
+ 6517 6544
= 6545 6529
= 6544 1
+ 51 6509
+ 6507 6548
+ 6519 203
+ 6519 1
+ 51 6551
= 6550 6552
* 127 261
* 17 6554
+ 6555 8
+ 6555 1
+ 5 6557
= 6556 6558
all 6559
spec 34 6507 936
spec 6560 51 6561
spec 6553 6509 6562
+ 6509 51
+ 6507 6564
+ 6521 51
+ 6519 6566
= 6567 6551
= 6566 1
+ 51 6508
+ 6507 6570
spec 6553 6508 6562
+ 6508 51
+ 6507 6573
+ 6520 51
+ 6519 6575
= 6576 6551
+ 6520 1
+ 1 6520
= 6578 6579
spec 15 6508 936
spec 6580 51 6581
refl 6574
law 6583
subst 6577 6573 6570 6582 6584
+ 6521 1
+ 6519 6578
= 6586 6587
+ 6555 5
+ 6589 1
= 6590 6556
all 6591
spec 23 6507 936
spec 6592 6508 6593
spec 6588 51 6594
subst 6569 6574 6571 6585 6595
subst 6569 6571 6548 6572 6596
refl 6565
law 6598
subst 6568 6564 6548 6597 6599
+ 6522 1
+ 6519 6586
= 6601 6602
spec 6592 6509 6593
spec 6603 51 6604
subst 6547 6565 6549 6600 6605
subst 6547 6549 6526 6563 6606
refl 6543
law 6608
subst 6546 6542 6526 6607 6609
+ 6523 1
+ 6517 6601
= 6611 6612
+ 6533 5
+ 6614 1
= 6615 6534
all 6616
spec 23 6505 936
spec 6617 6510 6618
spec 6613 51 6619
subst 6525 6543 6527 6610 6620
subst 6525 6527 6512 6541 6621
s 6511
= 1 6524
+ 6511 0
s 6625
+ 6523 0
s 6627
= 6628 184
add0 6511
law 6630
refl 6626
law 6632
subst 6629 6625 6511 6631 6633
addS 6511 0
law 6635
subst 6525 6626 6623 6634 6636
refl 6515
law 6638
subst 6624 6515 6623 6637 6639
= 6466 184
= 6465 1
+ 6505 6508
+ 6507 6507
+ 6643 6644
+ 6517 6520
+ 6519 6519
+ 6646 6647
= 6648 1
+ 6508 6644
+ 6505 6650
+ 6520 6647
+ 6517 6652
= 6653 6529
= 6652 1
+ 6508 6507
+ 6507 6656
+ 6520 6519
+ 6519 6658
= 6659 6551
spec 6580 6507 6581
refl 6657
law 6662
subst 6660 6656 6509 6661 6663
+ 6520 6551
= 6665 6587
* 127 6554
+ 6667 8
+ 6667 1
+ 5 6669
= 6668 6670
all 6671
spec 34 6508 936
spec 6672 6507 6673
spec 6666 6507 6674
subst 6655 6657 6510 6664 6675
refl 6651
law 6677
subst 6654 6650 6510 6676 6678
+ 6646 1
+ 6517 6578
= 6680 6681
spec 6617 6508 6618
spec 6682 6644 6683
subst 6649 6651 6511 6679 6684
+ 6643 6494
+ 6646 6464
= 6687 6680
= 6464 1
+ 51 51
* 6690 6507
* 6690 6519
= 6692 1
* 51 6507
+ 6694 6694
* 51 6519
+ 6696 6696
= 6697 1
+ 6507 6694
+ 6519 6696
= 6700 6551
spec 56 6507 936
refl 6699
law 6703
subst 6701 6694 6507 6702 6704
+ 1 6696
= 6697 6706
refl 6695
law 6708
subst 6707 6694 6507 6702 6709
subst 6698 6699 6644 6705 6710
* 6690 1
+ 55 55
= 6712 6713
+ 51 5
* 6715 1
+ 55 59
= 6716 6717
all 6718
spec 80 51 936
spec 6719 51 6720
spec 6714 6507 6721
subst 6693 6695 6644 6711 6722
* 6690 6493
* 6690 379
= 6725 6712
= 379 1
* 1 17
* 127 6728
* 5 112
* 265 6730
= 6731 1
* 1 146
* 5 266
= 6734 59
* 265 1
* 1 265
= 6736 6737
spec 66 127 936
spec 6738 17 6739
refl 6733
law 6741
subst 6735 146 6506 6740 6742
* 6504 17
* 6516 1
* 5 6736
= 6745 6746
spec 86 1 936
spec 85 127 6748
spec 6747 17 6749
* 3771 17
* 275 112
* 1 112
= 6752 6753
spec 6738 1 6739
refl 6751
law 6756
subst 6754 3771 6504 6755 6757
= 1 6752
* 275 1
* 265 59
= 6760 6761
* 261 5
* 6763 1
* 261 59
= 6764 6765
all 6766
spec 86 127 936
spec 6767 1 6768
spec 6762 17 6769
subst 6759 6751 6729 6770 6757
subst 6732 6751 6744 6758 6771
subst 6732 6744 6733 6750 6772
subst 6732 6733 6507 6743 6773
= 379 6736
* 112 1
= 6776 6753
spec 66 17 936
spec 6777 1 6778
refl 6493
law 6780
subst 6775 70 6728 6779 6781
subst 6727 6729 6507 6774 6782
refl 6724
law 6784
subst 6726 6493 6507 6783 6785
* 1 379
= 6464 6787
= 1 6690
= 6690 1
+ 51 0
s 6791
= 6792 184
add0 51
law 6794
refl 6792
law 6796
subst 6793 6791 51 6795 6797
addS 51 0
law 6799
subst 6790 6792 6463 6798 6800
refl 6690
law 6802
subst 6789 6690 6463 6801 6803
refl 6494
law 6805
subst 6788 6463 6690 6804 6806
subst 6689 6724 6691 6786 6807
subst 6689 6691 6644 6723 6808
refl 6686
law 6810
subst 6688 6494 6644 6809 6811
+ 1 6464
= 6465 6813
= 6462 1
+ 6505 6491
+ 6517 267
= 6817 6529
= 267 1
* 6506 17
* 6518 112
= 6821 1
* 17 146
* 112 266
= 6824 6776
refl 6823
law 6826
subst 6825 146 6506 6740 6827
* 6518 1
* 112 6736
= 6829 6830
* 5918 1
* 127 59
= 6832 6833
all 6834
spec 86 17 936
spec 6835 127 6836
spec 6831 17 6837
subst 6822 6823 6508 6828 6838
= 267 6753
refl 6491
law 6841
subst 6840 146 6506 6740 6842
subst 6819 6820 6508 6839 6843
refl 6816
law 6845
subst 6818 6491 6508 6844 6846
+ 1 267
= 6462 6848
= 276 1
* 6504 1
* 6516 5
= 6852 1
* 1 3771
* 5 275
= 6855 59
refl 6854
law 6857
subst 6856 3771 6504 6755 6858
spec 6747 1 6749
subst 6853 6854 6505 6859 6860
= 276 64
refl 6410
law 6863
subst 6862 3771 6504 6755 6864
subst 6850 6851 6505 6861 6865
refl 6492
law 6867
subst 6849 6410 6505 6866 6868
subst 6815 6816 6643 6847 6869
refl 6495
law 6871
subst 6814 6492 6643 6870 6872
subst 6642 6686 6645 6812 6873
subst 6642 6645 6511 6685 6874
refl 6496
law 6876
subst 6641 6495 6511 6875 6877
subst 6514 6623 6515 6640 6878
subst 6514 6515 6512 6622 6879
subst 6513 6496 6512 6880 6877
= 6413 184
= 396 1
+ 6504 6506
* 6884 42
+ 6516 6518
+ 5 112
* 6886 6887
= 6888 1
+ 6505 6507
+ 6890 6509
+ 6517 6519
+ 6892 1
+ 6517 6551
= 6893 6894
spec 6617 6507 6618
spec 6895 6509 6896
* 6504 42
* 6506 42
+ 6898 6899
* 6516 6887
* 6518 6887
+ 6901 6902
= 6903 1
+ 6890 6899
+ 6892 6902
= 6906 6893
= 6902 1
* 6506 1
+ 6909 6820
* 6518 5
+ 6911 6821
= 6912 1
+ 6507 6820
+ 6519 6821
= 6915 6551
refl 6914
law 6917
subst 6916 6820 6508 6839 6918
+ 1 6821
= 6912 6920
= 6911 1
* 17 6504
* 112 6516
= 6924 1
* 6728 127
* 6730 1
* 5 6776
= 6927 6928
spec 85 17 6748
spec 6929 127 6930
* 70 127
* 148 265
= 6933 6737
refl 6932
law 6935
subst 6934 70 6728 6779 6936
= 1 6933
* 148 1
* 112 59
= 6939 6940
spec 6835 1 6836
spec 6941 127 6942
subst 6938 6932 6923 6943 6936
subst 6925 6932 6926 6937 6944
subst 6925 6926 6507 6931 6945
* 17 3771
* 112 275
= 6948 6776
refl 6947
law 6950
subst 6949 3771 6504 6755 6951
spec 6831 1 6837
subst 6922 6947 6923 6952 6953
subst 6922 6923 6507 6946 6954
refl 6910
law 6956
subst 6921 6909 6507 6955 6957
subst 6913 6914 6509 6919 6958
* 6518 8
+ 6911 6829
= 6960 6961
* 6554 8
* 6554 5
* 6554 1
+ 6964 6965
= 6963 6966
all 6967
spec 74 6506 936
spec 6968 1 6969
spec 6962 17 6970
subst 6908 6910 6509 6959 6971
refl 6905
law 6973
subst 6907 6899 6509 6972 6974
+ 1 6902
= 6903 6976
= 6901 1
+ 6851 6744
* 6516 112
+ 6852 6980
= 6981 1
+ 6505 6744
+ 6517 6980
= 6984 6529
= 6980 1
subst 6986 6733 6507 6743 6750
refl 6983
law 6988
subst 6985 6744 6507 6987 6989
+ 1 6980
= 6981 6991
refl 6979
law 6993
subst 6992 6851 6505 6861 6994
subst 6982 6983 6890 6990 6995
* 6516 8
+ 6852 6745
= 6997 6998
* 6532 8
* 6532 5
* 6532 1
+ 7001 7002
= 7000 7003
all 7004
spec 74 6504 936
spec 7005 1 7006
spec 6999 17 7007
subst 6978 6979 6890 6996 7008
refl 6900
law 7010
subst 6977 6898 6890 7009 7011
subst 6904 6905 6891 6975 7012
* 6886 1
+ 6745 6829
= 7014 7015
+ 6532 5
* 7017 1
+ 7002 59
= 7018 7019
all 7020
spec 80 6504 936
spec 7021 6506 7022
spec 7016 42 7023
subst 6889 6900 6891 7013 7024
subst 6889 6891 6511 6897 7025
* 6884 25
* 6886 135
= 7028 7014
= 113 3663
spec 15 17 936
spec 7030 1 7031
refl 7027
law 7033
subst 7029 25 42 7032 7034
* 1 135
= 396 7036
= 395 1
* 127 42
* 265 6887
= 7040 1
+ 3771 146
+ 275 266
= 7043 1
+ 6504 146
+ 6516 266
+ 6516 1
= 7046 7047
refl 7045
law 7049
subst 7048 146 6506 6740 7050
+ 1 266
= 7043 7052
refl 7042
law 7054
subst 7053 3771 6504 6755 7055
subst 7044 7045 6884 7051 7056
* 265 8
+ 275 6736
= 7058 7059
* 261 8
+ 6763 2094
= 7061 7062
all 7063
spec 74 127 936
spec 7064 1 7065
spec 7060 17 7066
subst 7041 7042 6884 7057 7067
= 395 6736
refl 6419
law 7070
subst 7069 25 42 7032 7071
subst 7038 7039 6884 7068 7072
refl 6420
law 7074
subst 7037 6419 6884 7073 7075
subst 6883 7027 6885 7035 7076
subst 6883 6885 6511 7026 7077
refl 6458
law 7079
subst 6882 6420 6511 7078 7080
subst 6500 6623 6515 6640 7081
subst 6500 6515 6512 6622 7082
subst 6500 6512 6496 6881 7083
mp 6499 6503 7084
mp 6475 6498 7085
+ 6478 1
= 7087 393
imp 7088 89
all 7089
imp 7090 89
= 6467 6478
imp 7092 89
all 7093
imp 7094 89
+ 539 531
* 441 266
* 6463 7097
+ 7096 7098
= 6484 7099
imp 7100 89
all 7101
imp 7102 89
+ 7099 1
= 7104 5
imp 7105 89
all 7106
imp 7107 89
imp 7108 6488
imp 7103 7109
s 7099
+ 7111 1
= 7112 17
imp 7113 89
all 7114
imp 7115 89
= 7112 5
imp 7117 89
all 7118
imp 7119 89
imp 108 7120
imp 7116 7121
all 7122
spec 125 6496 936
spec 7123 6465 7124
spec 7110 396 7125
+ 6464 1
= 7127 6477
imp 7128 89
all 7129
imp 7130 89
s 6462
+ 7132 1
= 7133 6476
imp 7134 89
all 7135
imp 7136 89
s 6476
+ 7138 1
= 7139 7096
imp 7140 89
all 7141
imp 7142 89
+ 6477 1
= 7144 5
imp 7145 89
all 7146
imp 7147 89
+ 7096 5
= 6484 7149
imp 7150 89
all 7151
imp 7152 89
imp 7148 7153
imp 7143 7154
s 7096
+ 7156 1
* 299 127
* 7158 127
+ 7159 763
= 7157 7160
imp 7161 89
all 7162
imp 7163 89
+ 7096 17
s 7165
+ 7166 1
+ 7160 5
= 7167 7168
imp 7169 89
all 7170
imp 7171 89
imp 108 7172
imp 7164 7173
all 7174
s 7160
+ 7176 1
= 7177 112
imp 7178 89
all 7179
imp 7180 89
+ 7160 17
s 7182
+ 7183 1
= 7184 135
imp 7185 89
all 7186
imp 7187 89
imp 108 7188
imp 7181 7189
all 7190
all 7191
spec 599 6492 936
spec 7192 6462 7193
spec 7175 6494 7194
spec 7155 6464 7195
= 6399 539
imp 7197 89
all 7198
imp 7199 89
= 264 5
imp 7201 89
all 7202
imp 7203 89
+ 539 5
= 7139 7205
imp 7206 89
all 7207
imp 7208 89
imp 7204 7209
imp 7200 7210
s 539
+ 7212 1
= 7213 7159
imp 7214 89
all 7215
imp 7216 89
+ 539 17
s 7218
+ 7219 1
+ 7159 5
= 7220 7221
imp 7222 89
all 7223
imp 7224 89
imp 108 7225
imp 7217 7226
all 7227
s 7159
+ 7229 1
= 7230 112
imp 7231 89
all 7232
imp 7233 89
+ 7159 17
s 7235
+ 7236 1
= 7237 135
imp 7238 89
all 7239
imp 7240 89
imp 108 7241
imp 7234 7242
all 7243
all 7244
spec 599 6410 936
spec 7245 276 7246
spec 7228 6491 7247
spec 7211 267 7248
mp 6396 7249 936
mp 605 7250 936
mp 7137 7196 7251
+ 379 1
= 7253 377
imp 7254 89
all 7255
imp 7256 89
+ 6463 1
= 7258 6463
imp 7259 89
all 7260
imp 7261 89
= 378 5
imp 7263 89
all 7264
imp 7265 89
* 6463 5
= 7144 7267
imp 7268 89
all 7269
imp 7270 89
imp 7266 7271
imp 7262 7272
* 6463 17
+ 7274 1
= 7275 7267
imp 7276 89
all 7277
imp 7278 89
imp 108 7279
imp 7262 7280
all 7281
= 7258 112
imp 7283 89
all 7284
imp 7285 89
= 7275 148
imp 7287 89
all 7288
imp 7289 89
imp 108 7290
imp 7286 7291
all 7292
all 7293
spec 157 6463 936
spec 7294 6463 7295
spec 7282 6493 7296
spec 7273 379 7297
spec 92 6463 936
mp 7262 7298 7299
+ 276 1
= 7301 273
imp 7302 89
all 7303
imp 7304 89
= 264 531
imp 7306 89
all 7307
imp 7308 89
= 274 873
imp 7310 89
all 7311
imp 7312 89
* 441 275
= 378 7314
imp 7315 89
all 7316
imp 7317 89
imp 7313 7318
imp 7309 7319
= 532 763
imp 7321 89
all 7322
imp 7323 89
+ 866 1
= 7325 320
imp 7326 89
all 7327
imp 7328 89
* 265 17
* 441 7330
+ 7331 1
* 299 6763
= 7332 7333
imp 7334 89
all 7335
imp 7336 89
imp 7329 7337
imp 7324 7338
all 7339
* 448 112
* 7341 112
= 764 7342
imp 7343 89
all 7344
imp 7345 89
+ 313 1
= 7347 502
imp 7348 89
all 7349
imp 7350 89
* 299 272
+ 7352 1
* 448 148
= 7353 7354
imp 7355 89
all 7356
imp 7357 89
imp 7351 7358
imp 7346 7359
all 7360
all 7361
* 448 127
* 7363 127
+ 7364 1
= 7365 3497
imp 7366 89
all 7367
imp 7368 89
= 5121 3504
imp 7370 89
all 7371
imp 7372 89
* 448 146
+ 7374 1
* 911 148
= 7375 7376
imp 7377 89
all 7378
imp 7379 89
imp 7373 7380
imp 7369 7381
all 7382
all 7383
all 7384
* 911 127
* 7386 127
+ 7387 1
= 7388 267
imp 7389 89
all 7390
imp 7391 89
= 5131 276
imp 7393 89
all 7394
imp 7395 89
* 911 146
+ 7397 1
= 7398 379
imp 7399 89
all 7400
imp 7401 89
imp 7396 7402
imp 7392 7403
all 7404
all 7405
all 7406
all 7407
spec 390 127 936
spec 7408 265 7409
spec 7385 17 7410
spec 7362 112 7411
spec 7340 1 7412
spec 7320 5 7413
mp 605 7414 936
= 7301 6391
imp 7416 89
all 7417
imp 7418 89
= 274 6398
imp 7420 89
all 7421
imp 7422 89
= 274 5
imp 7424 89
all 7425
imp 7426 89
imp 6403 7427
imp 7423 7428
+ 539 1
= 7430 17
imp 7431 89
all 7432
imp 7433 89
= 7430 5
imp 7435 89
all 7436
imp 7437 89
imp 108 7438
imp 7434 7439
all 7440
s 6410
spec 125 6410 936
spec 7441 7442 7443
spec 7429 276 7444
spec 102 6410 936
mp 7419 7445 7446
mp 6396 7447 936
mp 7305 7415 7448
mp 7257 7300 7449
mp 7131 7252 7450
mp 7095 7126 7451
= 6465 396
= 6478 1
imp 7454 7108
spec 110 6465 936
spec 7455 396 7456
= 1 393
= 393 1
+ 6532 6554
+ 17 127
* 7460 7461
= 7462 1
+ 6892 6521
+ 6533 6555
+ 7465 1
+ 6533 6557
= 7466 7467
* 112 441
* 112 7469
+ 7470 5
+ 7471 1
+ 7470 8
= 7472 7473
all 7474
spec 23 6517 936
spec 7475 6519 7476
spec 7468 6521 7477
* 6532 7461
* 6554 7461
+ 7479 7480
= 7481 1
+ 7465 7480
= 7483 7466
= 7480 1
* 6554 17
* 6554 127
+ 7486 7487
= 7488 1
+ 6555 7487
= 7490 6557
= 7487 1
* 127 262
= 7493 3771
* 1 261
= 2094 7495
spec 66 265 936
spec 7496 112 7497
refl 6824
law 7499
subst 7494 266 6518 7498 7500
* 127 2094
= 6965 7502
all 6762
spec 86 112 936
spec 7504 265 7505
spec 7503 112 7506
subst 7492 6824 6520 7501 7507
refl 6915
law 7509
subst 7491 6821 6520 7508 7510
+ 1 7487
= 7488 7512
= 7486 1
* 127 6532
= 7515 1
* 6730 265
= 6909 6947
all 6941
spec 86 5 936
spec 7519 112 7520
spec 7518 265 7521
* 146 261
= 7523 7495
= 3771 6504
spec 66 112 936
spec 7525 5 7526
refl 6933
law 7528
subst 7524 148 6730 7527 7529
= 1 7523
* 146 1
= 7532 6493
spec 7504 5 7505
spec 7533 265 7534
subst 7531 6933 6924 7535 7529
subst 7516 6933 7517 7530 7536
subst 7516 7517 6519 7522 7537
* 127 272
= 7539 3771
spec 7496 5 7497
refl 6948
law 7542
subst 7540 275 6516 7541 7543
spec 7503 5 7506
subst 7514 6948 6924 7544 7545
subst 7514 6924 6519 7538 7546
refl 6912
law 7548
subst 7513 6911 6519 7547 7549
subst 7489 6915 6521 7511 7550
* 6554 25
+ 7486 6965
= 7552 7553
* 265 441
* 7555 8
* 7555 5
* 7555 1
+ 7557 7558
= 7556 7559
all 7560
spec 74 6518 936
spec 7561 5 7562
spec 7554 112 7563
subst 7485 6912 6521 7551 7564
refl 6906
law 7566
subst 7484 6902 6521 7565 7567
+ 1 7480
= 7481 7569
= 7479 1
* 6532 17
* 6532 127
+ 7572 7573
= 7574 1
+ 6533 7573
= 7576 6535
= 7573 1
* 17 262
= 7579 70
refl 6734
law 7581
subst 7580 266 6518 7498 7582
* 17 2094
= 7002 7584
spec 7519 265 7520
spec 7585 112 7586
subst 7578 6734 6519 7583 7587
refl 6984
law 7589
subst 7577 6980 6519 7588 7590
+ 1 7573
= 7574 7592
= 7572 1
* 17 272
= 7595 70
refl 6855
law 7597
subst 7596 275 6516 7541 7598
spec 7585 5 7586
subst 7594 6855 6517 7599 7600
refl 6981
law 7602
subst 7593 6852 6517 7601 7603
subst 7575 6984 6892 7591 7604
* 6532 25
+ 7572 7002
= 7606 7607
* 7469 8
* 7469 5
* 7469 1
+ 7610 7611
= 7609 7612
all 7613
spec 74 6516 936
spec 7614 5 7615
spec 7608 112 7616
subst 7571 6981 6892 7605 7617
refl 6903
law 7619
subst 7570 6901 6892 7618 7620
subst 7482 6906 7464 7568 7621
* 7460 1
+ 7002 6965
= 7623 7624
+ 7469 5
* 7626 1
+ 7611 59
= 7627 7628
all 7629
spec 80 6516 936
spec 7630 6518 7631
spec 7625 6887 7632
subst 7463 6903 7464 7622 7633
subst 7463 7464 6523 7478 7634
* 7460 133
= 7636 7623
= 128 3659
spec 15 112 936
spec 7638 5 7639
refl 7028
law 7641
subst 7637 135 6887 7640 7642
* 1 133
= 393 7644
= 392 1
* 261 7461
= 7647 1
+ 272 262
= 7649 1
+ 6532 262
+ 6532 1
= 7651 7652
refl 7046
law 7654
subst 7653 266 6518 7498 7655
+ 1 262
= 7649 7657
refl 7043
law 7659
subst 7658 275 6516 7541 7660
subst 7650 7046 6886 7656 7661
* 261 25
+ 272 2094
= 7663 7664
* 441 8
* 441 1
+ 872 7667
= 7666 7668
all 7669
spec 74 265 936
spec 7670 5 7671
spec 7665 112 7672
subst 7648 7043 6886 7662 7673
= 392 2094
refl 395
law 7676
subst 7675 135 6887 7640 7677
subst 7646 7040 6886 7674 7678
refl 396
law 7680
subst 7645 395 6886 7679 7681
subst 7459 7028 6888 7643 7682
subst 7459 6888 6523 7635 7683
subst 7458 396 6523 7684 7681
+ 6533 6667
+ 6555 6555
+ 7686 7687
= 7688 1
+ 6667 7687
+ 6533 7690
= 7691 6535
= 7690 1
+ 6667 6555
+ 6555 7694
= 7695 6557
+ 1 6667
= 6669 7697
spec 15 6520 936
spec 7698 6519 7699
refl 6659
law 7701
subst 7696 6658 6521 7700 7702
+ 6667 6557
+ 6555 6669
= 7704 7705
* 265 7555
+ 7707 8
+ 7707 1
+ 5 7709
= 7708 7710
all 7711
spec 34 6520 936
spec 7712 6519 7713
spec 7706 6519 7714
subst 7693 6659 6522 7703 7715
refl 6653
law 7717
subst 7692 6652 6522 7716 7718
+ 7686 1
+ 6533 6669
= 7720 7721
spec 7475 6520 7476
spec 7722 6647 7723
subst 7689 6653 6523 7719 7724
+ 7686 6477
= 7726 7720
= 6477 1
* 6690 6555
= 7729 1
* 51 6555
+ 7731 7731
= 7732 1
+ 6555 7731
= 7734 6557
spec 56 6519 936
refl 6700
law 7737
subst 7735 6696 6519 7736 7738
+ 1 7731
= 7732 7740
refl 6697
law 7742
subst 7741 6696 6519 7736 7743
subst 7733 6700 6647 7739 7744
spec 6714 6519 6721
subst 7730 6697 6647 7745 7746
* 6690 377
= 7748 6712
= 377 1
* 261 6506
= 7751 1
* 272 127
= 7753 6504
refl 6752
law 7755
subst 7754 275 6516 7541 7756
= 1 7753
* 272 1
* 261 70
= 7759 7760
* 872 1
* 441 59
= 7762 7763
all 7764
spec 86 265 936
spec 7765 5 7766
spec 7761 112 7767
subst 7758 6752 6731 7768 7756
subst 7752 6752 6980 7757 7769
subst 7752 6980 6734 7587 7770
subst 7752 6734 6519 7583 7771
= 377 2094
refl 379
law 7774
subst 7773 148 6730 7527 7775
subst 7750 6731 6519 7772 7776
refl 6725
law 7778
subst 7749 379 6519 7777 7779
* 1 377
= 6477 7781
refl 6464
law 7783
subst 7782 6463 6690 6804 7784
subst 7728 6725 6692 7780 7785
subst 7728 6692 6647 7747 7786
refl 6687
law 7788
subst 7727 6464 6647 7787 7789
+ 1 6477
= 6478 7791
= 6476 1
+ 6533 263
= 7794 6535
= 263 1
= 263 6504
refl 267
law 7798
subst 7797 266 6518 7498 7799
subst 7796 6821 6520 7508 7800
refl 6817
law 7802
subst 7795 267 6520 7801 7803
+ 1 263
= 6476 7805
= 273 1
= 273 6728
refl 276
law 7809
subst 7808 275 6516 7541 7810
subst 7807 6852 6517 7601 7811
refl 6462
law 7813
subst 7806 276 6517 7812 7814
subst 7793 6817 6646 7804 7815
refl 6465
law 7817
subst 7792 6462 6646 7816 7818
subst 7454 6687 6648 7790 7819
subst 7454 6648 6523 7725 7820
subst 7454 6523 396 7685 7821
mp 7453 7457 7822
mp 7091 7452 7823
mp 6471 7086 7824
mp 6425 6461 7825
mp 400 7826 936
mp 6418 6421 7827
intro 7828
mp 6397 6412 7829
intro 7830
intro 7831
gen 7832
gen 7833
gen 7834
gen 7835
gen 7836
gen 7837
mp 613 6390 7838
intro 7839
+ 583 17
+ 7841 1
= 7842 135
imp 7843 89
all 7844
imp 7845 89
= 590 7841
imp 7847 89
all 7848
imp 7849 89
s 293
+ 7851 1
s 265
+ 7853 112
= 7852 7854
imp 7855 89
all 7856
imp 7857 89
+ 7854 1
= 7859 5
imp 7860 89
all 7861
imp 7862 89
= 7852 5
imp 7864 89
all 7865
imp 7866 89
imp 7863 7867
imp 7858 7868
s 490
+ 7870 1
= 7871 17
imp 7872 89
all 7873
imp 7874 89
= 7871 5
imp 7876 89
all 7877
imp 7878 89
imp 108 7879
imp 7875 7880
all 7881
s 112
+ 7883 5
s 135
spec 125 7885 936
spec 7882 7884 7886
spec 7869 25 7887
= 7885 7884
= 589 1
imp 7890 7867
spec 110 7885 936
spec 7891 7884 7892
= 1 7841
s 128
= 584 7895
spec 11 112 936
spec 7896 5 7897
refl 7884
law 7899
subst 7894 7884 7885 7898 7900
mp 7889 7893 7901
mp 7850 7888 7902
+ 7853 1
= 7904 127
imp 7905 89
all 7906
imp 7907 89
= 7859 3814
imp 7909 89
all 7910
imp 7911 89
imp 121 7912
imp 7908 7913
s 261
+ 7915 1
= 7916 265
imp 7917 89
all 7918
imp 7919 89
+ 7915 17
+ 7921 1
= 7922 544
imp 7923 89
all 7924
imp 7925 89
imp 108 7926
imp 7920 7927
all 7928
s 441
+ 7930 1
= 7931 112
imp 7932 89
all 7933
imp 7934 89
+ 7930 17
+ 7936 1
= 7937 135
imp 7938 89
all 7939
imp 7940 89
imp 108 7941
imp 7935 7942
all 7943
all 7944
spec 144 7883 936
spec 7945 17 7946
spec 7929 5 7947
spec 7914 1 7948
mp 588 7949 936
mp 108 7950 936
mp 7846 7903 7951
intro 7952
intro 7953
gen 7954
gen 7955
gen 7956
gen 7957
mp 600 7840 7958
intro 7959
= 261 4274
imp 1034 89
imp 6329 7962
imp 7961 7963
imp 4420 7964
imp 4746 7965
= 441 3882
imp 6332 547
imp 7967 7968
imp 4431 7969
imp 4761 7970
all 7971
= 299 4168
= 448 25
imp 7974 547
imp 7973 7975
imp 4449 7976
imp 5402 7977
all 7978
all 7979
= 112 4699
= 911 25
imp 7982 547
imp 7981 7983
imp 4464 7984
imp 5418 7985
all 7986
all 7987
all 7988
+ 4337 1
= 7990 1069
imp 7991 89
all 7992
imp 7993 89
= 112 5453
imp 7995 548
imp 1041 7996
imp 7994 7997
all 7998
all 7999
all 8000
all 8001
+ 4354 1
= 8003 297
imp 8004 89
all 8005
imp 8006 89
* 1071 112
* 8008 112
= 537 8009
imp 8010 89
all 8011
imp 8012 89
imp 8013 549
imp 8007 8014
all 8015
all 8016
all 8017
all 8018
all 8019
spec 557 299 936
spec 8020 441 8021
spec 8002 261 8022
spec 7989 265 8023
spec 7980 127 8024
spec 7972 17 8025
spec 7966 1 8026
mp 563 8027 936
mp 478 8028 936
mp 6086 8029 936
mp 6247 8030 936
mp 307 8031 936
intro 8032
mp 6247 8033 6340
intro 8034
mp 6086 8035 6232
intro 8036
mp 221 8037 5329
intro 8038
mp 1033 8039 6242
intro 8040
dne 8041
intro 8042
intro 8043
intro 8044
intro 8045
intro 8046
intro 8047
intro 8048
gen 8049
gen 8050
gen 8051
gen 8052
gen 8053
gen 8054
gen 8055
gen 8056
gen 8057
mp 582 7960 8058
intro 8059
* 261 261
s 8061
+ 8062 1
= 8063 8061
imp 8064 89
all 8065
imp 8066 89
* 265 265
spec 172 8068 936
* 127 127
+ 8070 1
= 8071 8061
imp 8072 89
all 8073
imp 8074 89
= 8063 8070
imp 8076 89
all 8077
imp 8078 89
* 441 441
s 8080
+ 8081 1
= 8082 8068
imp 8083 89
all 8084
imp 8085 89
+ 8068 1
= 8087 5
imp 8088 89
all 8089
imp 8090 89
= 8082 5
imp 8092 89
all 8093
imp 8094 89
imp 8091 8095
imp 8086 8096
* 299 299
s 8098
+ 8099 1
= 8100 17
imp 8101 89
all 8102
imp 8103 89
= 8100 5
imp 8105 89
all 8106
imp 8107 89
imp 108 8108
imp 8104 8109
all 8110
* 112 112
s 8068
spec 125 8113 936
spec 8111 8112 8114
spec 8097 8068 8115
* 7915 7915
+ 8117 1
= 8118 8070
imp 8119 89
all 8120
imp 8121 89
= 8063 8117
imp 8123 89
all 8124
imp 8125 89
* 7930 7930
= 8082 8127
imp 8128 89
all 8129
imp 8130 89
+ 8127 1
= 8132 5
imp 8133 89
all 8134
imp 8135 89
imp 8136 8095
imp 8131 8137
* 7853 7853
spec 8111 8139 8114
spec 8138 8112 8140
spec 366 265 936
mp 8126 8141 8142
= 7916 127
imp 8144 89
all 8145
imp 8146 89
= 7931 265
imp 8148 89
all 8149
imp 8150 89
= 7931 5
imp 8152 89
all 8153
imp 8154 89
= 8132 275
imp 8156 89
all 8157
imp 8158 89
imp 8155 8159
imp 8151 8160
s 299
+ 8162 1
= 8163 261
imp 8164 89
all 8165
imp 8166 89
* 8162 17
+ 8168 1
= 8169 6763
imp 8170 89
all 8171
imp 8172 89
imp 108 8173
imp 8167 8174
all 8175
s 448
+ 8177 1
= 8178 112
imp 8179 89
all 8180
imp 8181 89
* 8177 17
+ 8183 1
= 8184 148
imp 8185 89
all 8186
imp 8187 89
imp 108 8188
imp 8182 8189
all 8190
all 8191
spec 157 7853 936
spec 8192 112 8193
spec 8176 7853 8194
spec 8161 112 8195
+ 261 51
+ 8197 1
= 8198 127
imp 8199 89
all 8200
imp 8201 89
= 7916 8197
imp 8203 89
all 8204
imp 8205 89
+ 441 51
= 7931 8207
imp 8208 89
all 8209
imp 8210 89
+ 8207 1
= 8212 5
imp 8213 89
all 8214
imp 8215 89
imp 8216 8155
imp 8211 8217
= 8163 17
imp 8219 89
all 8220
imp 8221 89
= 8163 5
imp 8223 89
all 8224
imp 8225 89
imp 108 8226
imp 8222 8227
all 8228
+ 265 51
spec 125 7853 936
spec 8229 8230 8231
spec 8218 112 8232
= 7853 8230
= 7915 1
imp 8235 8155
spec 110 7853 936
spec 8236 8230 8237
+ 51 265
= 1 8197
= 3741 2659
spec 15 265 936
spec 8241 51 8242
refl 8230
law 8244
subst 8240 8230 8239 8243 8245
= 8197 1
+ 265 0
s 8248
s 677
= 8250 184
add0 265
law 8252
refl 8249
law 8254
subst 8251 8248 265 8253 8255
addS 265 0
law 8257
subst 8247 8249 7853 8256 8258
subst 8240 8230 7853 8259 8245
subst 8235 8230 8239 8243 8260
subst 8235 8239 8230 8246 8261
mp 8234 8238 8262
mp 8206 8233 8263
= 5228 127
imp 8265 89
all 8266
imp 8267 89
= 8198 292
imp 8269 89
all 8270
imp 8271 89
= 8212 5549
imp 8273 89
all 8274
imp 8275 89
+ 5549 1
= 8277 5
imp 8278 89
all 8279
imp 8280 89
imp 8281 8216
imp 8276 8282
+ 299 51
+ 8284 1
= 8285 17
imp 8286 89
all 8287
imp 8288 89
= 8285 5
imp 8290 89
all 8291
imp 8292 89
imp 108 8293
imp 8289 8294
all 8295
spec 125 8230 936
spec 8296 544 8297
spec 8283 112 8298
= 8212 3848
imp 8300 89
all 8301
imp 8302 89
imp 211 8303
imp 4412 8304
+ 5574 1
= 8306 3866
imp 8307 89
all 8308
imp 8309 89
imp 108 8310
imp 4738 8311
all 8312
= 2655 112
imp 8314 89
all 8315
imp 8316 89
= 5733 135
imp 8318 89
all 8319
imp 8320 89
imp 108 8321
imp 8317 8322
all 8323
all 8324
spec 144 265 936
spec 8325 265 8326
spec 8313 51 8327
spec 8305 5 8328
mp 3981 8329 4194
= 0 5
imp 8331 89
= 2 17
imp 8333 89
all 8334
imp 8335 89
= 0 1
imp 8337 89
imp 8338 211
imp 97 8339
spec 201 0 936
spec 8340 5 8341
spec 97 5 936
mp 8336 8342 8343
refl 0
law 8345
subst 182 0 5 936 8346
mp 221 936 8347
intro 8348
mp 8332 8344 8349
mp 207 8330 8350
mp 8272 8299 8351
= 544 112
= 292 1
imp 8354 8281
spec 110 544 936
spec 8355 112 8356
subst 5293 112 544 936 5295
mp 8353 8357 8358
mp 8268 8352 8359
mp 8202 8264 8360
mp 8147 8196 8361
mp 8147 8362 8361
mp 8122 8143 8363
mp 8079 8116 8364
= 7430 8061
imp 8366 89
all 8367
imp 8368 89
= 8071 539
imp 8370 89
all 8371
imp 8372 89
= 8087 7159
imp 8374 89
all 8375
imp 8376 89
+ 7159 1
= 8378 5
imp 8379 89
all 8380
imp 8381 89
imp 8382 8091
imp 8377 8383
+ 8061 1
= 8385 17
imp 8386 89
all 8387
imp 8388 89
= 8385 5
imp 8390 89
all 8391
imp 8392 89
imp 108 8393
imp 8389 8394
all 8395
spec 125 8112 936
spec 8396 273 8397
spec 8384 8068 8398
= 8071 323
imp 8400 89
all 8401
imp 8402 89
= 8087 1047
imp 8404 89
all 8405
imp 8406 89
= 1119 5
imp 8408 89
all 8409
imp 8410 89
imp 8411 8091
imp 8407 8412
spec 8396 310 8397
spec 8413 273 8414
= 8112 310
= 8070 1
imp 8417 8091
spec 110 8112 936
spec 8418 310 8419
= 1 323
= 323 6504
spec 56 112 936
refl 310
law 8424
subst 8422 309 112 8423 8425
subst 8421 310 8112 8426 8425
mp 8416 8420 8427
mp 8403 8415 8428
= 7430 539
imp 8430 89
all 8431
imp 8432 89
= 1119 7159
imp 8434 89
all 8435
imp 8436 89
imp 8382 8411
imp 8437 8438
= 298 17
imp 8440 89
all 8441
imp 8442 89
= 298 5
imp 8444 89
all 8445
imp 8446 89
imp 108 8447
imp 8443 8448
all 8449
spec 125 310 936
spec 8450 273 8451
spec 8439 273 8452
mp 543 8453 936
= 273 273
= 539 1
imp 8456 8382
spec 110 273 936
spec 8457 273 8458
refl 273
law 8460
mp 8455 8459 8461
mp 8433 8454 8462
mp 543 8429 8463
mp 8373 8399 8464
= 532 8061
imp 8466 89
all 8467
imp 8468 89
= 7430 531
imp 8470 89
all 8471
imp 8472 89
= 8378 763
imp 8474 89
all 8475
imp 8476 89
= 764 5
imp 8478 89
all 8479
imp 8480 89
imp 8481 8382
imp 8477 8482
= 660 17
imp 8484 89
all 8485
imp 8486 89
= 660 5
imp 8488 89
all 8489
imp 8490 89
imp 108 8491
imp 8487 8492
all 8493
spec 125 273 936
spec 8494 263 8495
spec 8483 8068 8496
= 113 265
imp 8498 89
all 8499
imp 8500 89
+ 538 1
= 8502 530
imp 8503 89
all 8504
imp 8505 89
+ 7158 1
= 8507 762
imp 8508 89
all 8509
imp 8510 89
= 128 5
imp 8512 89
all 8513
imp 8514 89
* 762 5
= 8378 8516
imp 8517 89
all 8518
imp 8519 89
imp 8515 8520
imp 8511 8521
+ 473 1
= 8523 449
imp 8524 89
all 8525
imp 8526 89
* 473 17
+ 8528 1
* 449 5
= 8529 8530
imp 8531 89
all 8532
imp 8533 89
imp 108 8534
imp 8527 8535
all 8536
+ 3817 1
= 8538 112
imp 8539 89
all 8540
imp 8541 89
* 3817 17
+ 8543 1
= 8544 148
imp 8545 89
all 8546
imp 8547 89
imp 108 8548
imp 8542 8549
all 8550
all 8551
spec 157 272 936
spec 8552 262 8553
spec 8537 17 8554
spec 8522 127 8555
= 8507 319
imp 8557 89
all 8558
imp 8559 89
imp 8515 8560
imp 4738 8561
+ 494 1
= 8563 501
imp 8564 89
all 8565
imp 8566 89
imp 108 8567
imp 4852 8568
all 8569
+ 5129 1
= 8571 148
imp 8572 89
all 8573
imp 8574 89
imp 108 8575
imp 5744 8576
all 8577
all 8578
spec 157 261 936
spec 8579 261 8580
spec 8570 17 8581
spec 8562 127 8582
mp 4412 8583 4783
+ 112 0
+ 8585 1
= 8586 265
imp 8587 89
all 8588
imp 8589 89
= 113 8585
imp 8591 89
all 8592
imp 8593 89
+ 127 0
= 128 8595
imp 8596 89
all 8597
imp 8598 89
+ 8595 1
= 8600 5
imp 8601 89
all 8602
imp 8603 89
imp 8604 8515
imp 8599 8605
= 3733 17
imp 8607 89
all 8608
imp 8609 89
= 3733 5
imp 8611 89
all 8612
imp 8613 89
imp 108 8614
imp 8610 8615
all 8616
+ 17 0
spec 125 17 936
spec 8617 8618 8619
spec 8606 127 8620
= 17 8618
= 112 1
imp 8623 8515
spec 110 17 936
spec 8624 8618 8625
= 1 8585
add0 17
law 8628
refl 8618
law 8630
subst 8627 8618 17 8629 8631
mp 8622 8626 8632
mp 8594 8621 8633
+ 135 1
= 8635 265
imp 8636 89
all 8637
imp 8638 89
= 8586 135
imp 8640 89
all 8641
imp 8642 89
= 8600 133
imp 8644 89
all 8645
imp 8646 89
= 134 5
imp 8648 89
all 8649
imp 8650 89
imp 8651 8604
imp 8647 8652
+ 8248 1
= 8654 17
imp 8655 89
all 8656
imp 8657 89
= 8654 5
imp 8659 89
all 8660
imp 8661 89
imp 108 8662
imp 8658 8663
all 8664
spec 125 8618 936
spec 8665 25 8666
spec 8653 127 8667
= 113 112
imp 8669 89
all 8670
imp 8671 89
= 128 127
imp 8673 89
all 8674
imp 8675 89
= 8600 3814
imp 8677 89
all 8678
imp 8679 89
imp 97 8680
imp 8676 8681
+ 863 1
= 8683 544
imp 8684 89
all 8685
imp 8686 89
imp 108 8687
imp 3977 8688
all 8689
= 3741 112
imp 8691 89
all 8692
imp 8693 89
= 5228 135
imp 8695 89
all 8696
imp 8697 89
imp 108 8698
imp 8694 8699
all 8700
all 8701
spec 144 17 936
spec 8702 17 8703
spec 8690 0 8704
spec 8682 1 8705
spec 92 17 936
mp 8672 8706 8707
spec 97 1 936
mp 97 8708 8709
mp 8643 8668 8710
= 135 1
imp 8712 8651
spec 110 25 936
spec 8713 127 8714
= 1 265
refl 127
law 8717
subst 8716 127 25 936 8718
mp 257 8715 8719
mp 8639 8711 8720
mp 8590 8634 8721
mp 8501 8584 8722
mp 8506 8556 8723
mp 8501 8724 8722
mp 8473 8497 8725
= 532 531
imp 8727 89
all 8728
imp 8729 89
= 764 763
imp 8731 89
all 8732
imp 8733 89
imp 8481 8481
imp 8734 8735
= 559 17
imp 8737 89
all 8738
imp 8739 89
= 559 5
imp 8741 89
all 8742
imp 8743 89
imp 108 8744
imp 8740 8745
all 8746
spec 125 263 936
spec 8747 263 8748
spec 8736 8068 8749
= 263 263
= 531 1
imp 8752 8481
spec 110 263 936
spec 8753 263 8754
refl 263
law 8756
mp 8751 8755 8757
mp 8730 8750 8758
= 298 8061
imp 8760 89
all 8761
imp 8762 89
= 966 5
imp 8764 89
all 8765
imp 8766 89
imp 8767 8481
imp 770 8768
spec 8747 1047 8748
spec 8769 8068 8770
mp 536 8771 936
= 1047 8068
= 297 1
imp 8774 8767
spec 110 1047 936
spec 8775 8068 8776
= 297 7495
spec 56 265 936
refl 1047
law 8780
subst 8778 1046 265 8779 8781
mp 8773 8777 8782
mp 8763 8772 8783
mp 8469 8759 8784
mp 8469 8726 8785
mp 8369 8465 8786
mp 8075 8365 8787
mp 8067 8069 8788
intro 8789
intro 8790
intro 8791
intro 8792
intro 8793
gen 8794
gen 8795
gen 8796
gen 8797
gen 8798
gen 8799
gen 8800
mp 558 8060 8801
intro 8802
+ 3809 1
= 8804 4269
imp 8805 89
all 8806
imp 8807 89
= 3494 488
+ 3490 127
= 759 8810
+ 3821 1
= 8812 4277
imp 8813 89
all 8814
imp 8815 89
imp 8816 3516
imp 3495 8817
imp 8811 8818
imp 1027 8819
imp 1026 8820
+ 3521 265
= 679 8822
+ 3837 1
= 8824 4290
imp 8825 89
all 8826
imp 8827 89
imp 8828 3546
imp 3525 8829
imp 8823 8830
imp 220 8831
imp 1111 8832
all 8833
+ 3552 261
= 3494 8835
+ 3854 1
= 8837 4304
imp 8838 89
all 8839
imp 8840 89
imp 8841 3577
imp 3556 8842
imp 8836 8843
imp 220 8844
imp 1194 8845
all 8846
all 8847
+ 3584 112
= 3494 8849
+ 3869 1
= 8851 4320
imp 8852 89
all 8853
imp 8854 89
imp 8855 935
imp 3588 8856
imp 8850 8857
imp 220 8858
imp 291 8859
all 8860
all 8861
all 8862
+ 3596 112
= 3494 8864
+ 3886 1
= 8866 4337
imp 8867 89
all 8868
imp 8869 89
imp 8870 3616
imp 295 8871
imp 8865 8872
imp 220 8873
imp 291 8874
all 8875
all 8876
all 8877
all 8878
= 3494 293
imp 8880 4360
imp 220 8881
imp 291 8882
all 8883
all 8884
all 8885
all 8886
all 8887
spec 4385 0 4386
spec 8888 487 8889
spec 8879 490 8890
spec 8863 112 8891
spec 8848 17 8892
spec 8834 5 8893
spec 8821 1 8894
mp 291 8895 936
mp 220 8896 936
= 759 3659
= 3663 8810
subst 8899 485 0 3662 936
subst 8898 487 487 3666 8900
mp 8809 8897 8901
mp 3488 8902 3676
= 8812 6101
imp 8904 89
all 8905
imp 8906 89
imp 4424 8907
imp 5648 8908
imp 4435 6120
imp 5659 8910
all 8911
imp 4453 6137
imp 5671 8913
all 8914
all 8915
imp 4468 6155
imp 4464 8917
all 8918
all 8919
all 8920
imp 4482 6168
imp 4478 8922
all 8923
all 8924
all 8925
all 8926
spec 407 51 936
spec 8927 299 8928
spec 8921 441 8929
spec 8916 261 8930
spec 8912 265 8931
spec 8909 127 8932
mp 454 8933 5772
mp 478 8934 4617
mp 8808 8903 8935
intro 8936
intro 8937
intro 8938
intro 8939
intro 8940
intro 8941
gen 8942
gen 8943
gen 8944
gen 8945
gen 8946
gen 8947
gen 8948
gen 8949
gen 8950
mp 529 8803 8951
intro 8952
mp 222 936 936
mp 418 936 8954
intro 8955
= 2075 6491
imp 8957 89
all 8958
imp 8959 89
= 1 17
refl 5
law 8962
subst 8961 5 0 936 8963
= 8 6491
imp 8965 89
all 8966
imp 8967 89
= 1 425
= 425 1
= 425 5940
mul0 51
law 8972
refl 425
law 8974
subst 8971 424 0 8973 8975
subst 8970 5937 0 5939 8976
subst 8969 425 0 8977 8975
* 70 1
spec 97 8979 936
subst 8968 0 425 8978 8980
subst 8960 0 5 8964 8981
mp 418 936 8982
intro 8983
mp 222 8956 8984
intro 8985
dne 8986
intro 8987
mp 430 936 936
intro 8989
intro 8990
mp 432 936 8991
intro 8992
dne 8993
mp 430 8988 8994
intro 8995
mp 419 936 936
intro 8997
intro 8998
mp 432 936 8999
intro 9000
dne 9001
mp 419 8996 9002
intro 9003
mp 433 936 936
intro 9005
intro 9006
mp 435 936 9007
intro 9008
dne 9009
mp 433 9004 9010
intro 9011
mp 410 936 936
intro 9013
intro 9014
mp 435 936 9015
intro 9016
dne 9017
mp 410 9012 9018
intro 9019
mp 436 9020 936
intro 9021
gen 9022
gen 9023
gen 9024
mp 440 8953 9025
intro 9026
+ 263 273
+ 9028 6477
+ 9029 1
= 9030 396
imp 9031 89
all 9032
imp 9033 89
= 394 9029
imp 9035 89
all 9036
imp 9037 89
+ 531 539
+ 9039 7098
= 6434 9040
imp 9041 89
all 9042
imp 9043 89
+ 9040 1
= 9045 5
imp 9046 89
all 9047
imp 9048 89
imp 9049 6438
imp 9044 9050
* 299 490
* 9052 490
+ 9053 1
= 9054 17
imp 9055 89
all 9056
imp 9057 89
= 9054 5
imp 9059 89
all 9060
imp 9061 89
imp 108 9062
imp 9058 9063
all 9064
+ 267 276
+ 9066 6464
spec 125 396 936
spec 9065 9067 9068
spec 9051 6420 9069
= 396 9067
imp 7459 6438
spec 110 396 936
spec 9072 9067 9073
= 1 9029
= 9029 1
= 9029 7791
= 9028 1
+ 6520 6517
spec 7698 6517 7699
+ 6520 276
+ 6667 273
= 9082 6669
refl 9081
law 9084
subst 9083 276 6517 7812 9085
+ 1 273
= 9028 9087
refl 9066
law 9089
subst 9088 267 6520 7801 9090
subst 9078 9081 9079 9086 9091
subst 9078 9079 6646 9080 9092
refl 9067
law 9094
subst 9077 9066 6646 9093 9095
subst 9076 6687 6648 7790 9096
subst 9076 6648 6523 7725 9097
subst 9075 9067 6523 9098 9095
subst 7459 6523 9067 9099 7684
mp 9071 9074 9100
mp 9038 9070 9101
+ 9067 1
= 9103 396
imp 9104 89
all 9105
imp 9106 89
= 9030 9067
imp 9108 89
all 9109
imp 9110 89
= 9045 9029
imp 9112 89
all 9113
imp 9114 89
= 9030 5
imp 9116 89
all 9117
imp 9118 89
imp 9119 9049
imp 9115 9120
+ 763 7159
* 299 262
* 6463 9123
+ 9122 9124
+ 9125 1
= 9126 17
imp 9127 89
all 9128
imp 9129 89
= 9126 5
imp 9131 89
all 9132
imp 9133 89
imp 108 9134
imp 9130 9135
all 9136
+ 6491 6410
+ 9138 6494
spec 125 9067 936
spec 9137 9139 9140
spec 9121 6420 9141
= 7144 6464
imp 9143 89
all 9144
imp 9145 89
+ 9028 1
= 9147 9066
imp 9148 89
all 9149
imp 9150 89
+ 9039 1
= 9152 9028
imp 9153 89
all 9154
imp 9155 89
+ 7098 1
= 9157 5
imp 9158 89
all 9159
imp 9160 89
+ 9028 5
= 9045 9162
imp 9163 89
all 9164
imp 9165 89
imp 9161 9166
imp 9156 9167
+ 9122 1
= 9169 9039
imp 9170 89
all 9171
imp 9172 89
+ 9122 17
+ 9174 1
+ 9039 5
= 9175 9176
imp 9177 89
all 9178
imp 9179 89
imp 108 9180
imp 9173 9181
all 9182
+ 450 474
+ 9184 1
= 9185 112
imp 9186 89
all 9187
imp 9188 89
+ 9184 17
+ 9190 1
= 9191 135
imp 9192 89
all 9193
imp 9194 89
imp 108 9195
imp 9189 9196
all 9197
all 9198
spec 144 9066 936
spec 9199 9138 9200
spec 9183 6464 9201
spec 9168 6494 9202
= 532 263
imp 9204 89
all 9205
imp 9206 89
+ 263 5
= 9152 9208
imp 9209 89
all 9210
imp 9211 89
imp 7438 9212
imp 9207 9213
= 764 531
imp 9215 89
all 9216
imp 9217 89
+ 763 17
+ 9219 1
+ 531 5
= 9220 9221
imp 9222 89
all 9223
imp 9224 89
imp 108 9225
imp 9218 9226
all 9227
= 559 112
imp 9229 89
all 9230
imp 9231 89
+ 450 17
+ 9233 1
= 9234 135
imp 9235 89
all 9236
imp 9237 89
imp 108 9238
imp 9232 9239
all 9240
all 9241
spec 144 267 936
spec 9242 6491 9243
spec 9228 276 9244
spec 9214 6410 9245
mp 271 9246 936
mp 280 9247 936
mp 9151 9203 9248
+ 7097 1
= 9250 5
imp 9251 89
all 9252
imp 9253 89
= 9157 7267
imp 9255 89
all 9256
imp 9257 89
imp 9254 9258
imp 7262 9259
spec 7282 379 7296
spec 9260 6493 9261
mp 7262 9262 7299
* 6763 5
= 7430 9264
imp 9265 89
all 9266
imp 9267 89
* 261 5918
= 9250 9269
imp 9270 89
all 9271
imp 9272 89
imp 9268 9273
imp 9207 9274
= 7347 873
imp 9276 89
all 9277
imp 9278 89
= 7353 7314
imp 9280 89
all 9281
imp 9282 89
imp 9279 9283
imp 9218 9284
all 9285
* 299 112
* 9287 112
= 559 9288
imp 9289 89
all 9290
imp 9291 89
= 5121 320
imp 9293 89
all 9294
imp 9295 89
* 448 865
+ 9297 1
* 299 148
= 9298 9299
imp 9300 89
all 9301
imp 9302 89
imp 9296 9303
imp 9292 9304
all 9305
all 9306
= 7388 7342
imp 9308 89
all 9309
imp 9310 89
= 5131 502
imp 9312 89
all 9313
imp 9314 89
= 7398 7354
imp 9316 89
all 9317
imp 9318 89
imp 9315 9319
imp 9311 9320
all 9321
all 9322
all 9323
* 938 127
* 9325 127
+ 9326 1
= 9327 267
imp 9328 89
all 9329
imp 9330 89
= 4009 276
imp 9332 89
all 9333
imp 9334 89
* 938 146
+ 9336 1
= 9337 379
imp 9338 89
all 9339
imp 9340 89
imp 9335 9341
imp 9331 9342
all 9343
all 9344
all 9345
all 9346
spec 390 265 936
spec 9347 127 9348
spec 9324 112 9349
spec 9307 17 9350
spec 9286 5 9351
spec 9275 1 9352
mp 271 9353 936
mp 280 9354 936
mp 383 9263 9355
mp 9146 9249 9356
mp 9111 9142 9357
= 9139 6420
= 9067 1
imp 9360 9119
spec 110 9139 936
spec 9361 6420 9362
= 1 396
subst 9364 6420 6511 7078 7075
= 9067 6813
= 9066 1
+ 6508 6505
spec 6580 6505 6581
+ 6508 6410
= 9081 6578
refl 9370
law 9372
subst 9371 6410 6505 6866 9373
+ 1 276
= 9066 9375
refl 9138
law 9377
subst 9376 6491 6508 6844 9378
subst 9367 9370 9368 9374 9379
subst 9367 9368 6643 9369 9380
refl 9139
law 9382
subst 9366 9138 6643 9381 9383
subst 9360 6686 6645 6812 9384
subst 9360 6645 6511 6685 9385
subst 9360 6511 6420 9365 9386
mp 9359 9363 9387
mp 9107 9358 9388
mp 9034 9102 9389
intro 9390
intro 9391
gen 9392
gen 9393
gen 9394
gen 9395
gen 9396
gen 9397
mp 408 9027 9398
intro 9399
* 377 377
+ 9401 1
* 379 379
= 9402 9403
imp 9404 89
all 9405
imp 9406 89
* 7097 7097
+ 9408 1
= 9409 359
imp 9410 89
all 9411
imp 9412 89
imp 9413 9254
spec 375 379 936
spec 9414 6493 9415
* 263 273
+ 9417 1
= 9418 9403
imp 9419 89
all 9420
imp 9421 89
= 9402 9417
imp 9423 89
all 9424
imp 9425 89
* 531 539
= 9409 9427
imp 9428 89
all 9429
imp 9430 89
+ 9427 1
= 9432 5
imp 9433 89
all 9434
imp 9435 89
= 9409 5
imp 9437 89
all 9438
imp 9439 89
imp 9436 9440
imp 9431 9441
* 6493 6493
* 9123 9123
+ 9444 1
= 9445 17
imp 9446 89
all 9447
imp 9448 89
= 9445 5
imp 9450 89
all 9451
imp 9452 89
imp 108 9453
imp 9449 9454
all 9455
* 267 276
spec 125 9403 936
spec 9456 9457 9458
spec 9442 9443 9459
= 9403 9457
= 9401 1
imp 9462 9440
spec 110 9403 936
spec 9463 9457 9464
* 112 8068
* 112 9466
* 5 9467
* 5 9468
= 1 9417
= 9417 1
* 6520 6517
* 6667 6533
= 9473 1
* 5 9466
* 5 9475
* 112 9476
* 127 8061
* 17 9478
* 17 9479
* 127 9480
= 9481 1
* 112 9475
* 5 9483
* 127 9479
* 17 9485
= 9486 70
= 9485 1
* 6730 9466
spec 7518 9466 7521
* 148 9466
* 146 9478
* 1 9478
= 9492 9493
refl 9491
law 9495
subst 9494 148 6730 7527 9496
= 1 9492
spec 7533 9466 7534
subst 9498 9491 9483 9499 9496
subst 9488 9491 9489 9497 9500
subst 9488 9489 9468 9490 9501
refl 9484
law 9503
subst 9487 9483 9468 9502 9504
* 6730 9475
spec 7518 9475 7521
* 148 9475
* 146 9479
* 1 9479
= 9509 9510
refl 9508
law 9512
subst 9511 148 6730 7527 9513
= 1 9509
spec 7533 9475 7534
subst 9515 9508 9477 9516 9513
subst 9482 9508 9506 9514 9517
subst 9482 9506 9484 9507 9518
subst 9482 9484 9469 9505 9519
* 6518 6517
* 112 9521
* 6554 6533
* 127 9523
= 9524 3771
= 9523 1
* 5 8068
* 5 9527
* 112 9528
* 17 8061
* 17 9530
* 127 9531
= 9532 1
* 112 9527
* 5 9534
* 127 9530
* 17 9536
= 9537 70
= 9536 1
* 6730 8068
spec 7518 8068 7521
* 148 8068
* 146 8061
* 1 8061
= 9543 9544
refl 9542
law 9546
subst 9545 148 6730 7527 9547
= 1 9543
spec 7533 8068 7534
subst 9549 9542 9534 9550 9547
subst 9539 9542 9540 9548 9551
subst 9539 9540 9475 9541 9552
refl 9535
law 9554
subst 9538 9534 9475 9553 9555
* 6730 9527
spec 7518 9527 7521
* 148 9527
* 146 9530
* 1 9530
= 9560 9561
refl 9559
law 9563
subst 9562 148 6730 7527 9564
= 1 9560
spec 7533 9527 7534
subst 9566 9559 9529 9567 9564
subst 9533 9559 9557 9565 9568
subst 9533 9557 9535 9558 9569
subst 9533 9535 9476 9556 9570
* 265 6517
* 112 9572
* 261 6533
* 127 9574
= 9575 3771
= 9574 1
* 265 6516
* 5 9578
* 261 6532
* 17 9580
= 9581 70
= 9580 1
* 6516 265
spec 7585 265 7586
* 275 265
* 272 261
= 9587 7495
refl 9586
law 9589
subst 9588 275 6516 7541 9590
= 1 9587
spec 7761 265 7767
subst 9592 9586 9578 9593 9590
subst 9583 9586 9584 9591 9594
subst 9583 9584 9527 9585 9595
refl 9579
law 9597
subst 9582 9578 9527 9596 9598
* 6516 6516
spec 7585 6516 7586
* 275 6516
* 272 6532
* 1 6532
= 9603 9604
refl 9602
law 9606
subst 9605 275 6516 7541 9607
= 1 9603
spec 7761 6516 7767
subst 9609 9602 9572 9610 9607
subst 9577 9602 9600 9608 9611
subst 9577 9600 9579 9601 9612
subst 9577 9579 9528 9599 9613
refl 9573
law 9615
subst 9576 9572 9528 9614 9616
spec 7503 6517 7506
subst 9526 9573 9529 9617 9618
subst 9526 9529 9476 9571 9619
refl 9522
law 9621
subst 9525 9521 9476 9620 9622
* 6667 1
* 127 6965
= 9624 9625
spec 7504 6518 7505
spec 9626 6517 9627
subst 9474 9522 9477 9623 9628
subst 9474 9477 9469 9520 9629
* 6520 276
* 6667 273
= 9632 9624
refl 9631
law 9634
subst 9633 276 6517 7812 9635
* 1 273
= 9417 9637
refl 9457
law 9639
subst 9638 267 6520 7801 9640
subst 9471 9631 9472 9636 9641
subst 9471 9472 9469 9630 9642
subst 9470 9457 9469 9643 9640
* 6519 6519
* 6555 6555
= 9646 1
* 6518 6519
* 5 9648
* 6554 6555
* 17 9650
= 9651 70
= 9650 1
* 265 6519
* 112 9654
* 261 6555
* 127 9656
= 9657 3771
= 9656 1
* 265 6518
* 5 9660
* 261 6554
* 17 9662
= 9663 70
= 9662 1
* 6518 265
spec 7503 265 7506
* 266 265
* 262 261
= 9669 7495
refl 9668
law 9671
subst 9670 266 6518 7498 9672
= 1 9669
* 262 1
* 261 3771
= 9675 9676
spec 7765 112 7766
spec 9677 265 9678
subst 9674 9668 9660 9679 9672
subst 9665 9668 9666 9673 9680
subst 9665 9666 9466 9667 9681
refl 9661
law 9683
subst 9664 9660 9466 9682 9684
* 6516 6518
spec 7585 6518 7586
* 275 6518
* 272 6554
* 1 6554
= 9689 9690
refl 9688
law 9692
subst 9691 275 6516 7541 9693
= 1 9689
spec 7761 6518 7767
subst 9695 9688 9654 9696 9693
subst 9659 9688 9686 9694 9697
subst 9659 9686 9661 9687 9698
subst 9659 9661 9475 9685 9699
refl 9655
law 9701
subst 9658 9654 9475 9700 9702
spec 7503 6519 7506
subst 9653 9655 9483 9703 9704
subst 9653 9483 9468 9502 9705
refl 9649
law 9707
subst 9652 9648 9468 9706 9708
* 6555 1
* 17 6965
= 9710 9711
spec 7519 6518 7520
spec 9712 6519 9713
subst 9647 9649 9469 9709 9714
* 6519 379
* 6555 377
= 9717 9710
refl 9716
law 9719
subst 9718 379 6519 7777 9720
= 9401 7781
refl 9403
law 9723
subst 9722 379 6519 7777 9724
subst 9462 9716 9645 9721 9725
subst 9462 9645 9469 9715 9726
subst 9462 9469 9457 9644 9727
mp 9461 9465 9728
mp 9426 9460 9729
+ 9457 1
= 9731 9403
imp 9732 89
all 9733
imp 9734 89
= 9418 9457
imp 9736 89
all 9737
imp 9738 89
= 9432 9417
imp 9740 89
all 9741
imp 9742 89
= 9418 5
imp 9744 89
all 9745
imp 9746 89
imp 9747 9436
imp 9743 9748
* 763 7159
+ 9750 1
= 9751 17
imp 9752 89
all 9753
imp 9754 89
= 9751 5
imp 9756 89
all 9757
imp 9758 89
imp 108 9759
imp 9755 9760
all 9761
* 6491 6410
spec 125 9457 936
spec 9762 9763 9764
spec 9749 9443 9765
* 263 5
= 9432 9767
imp 9768 89
all 9769
imp 9770 89
imp 7438 9771
imp 9207 9772
* 763 17
+ 9774 1
* 531 5
= 9775 9776
imp 9777 89
all 9778
imp 9779 89
imp 108 9780
imp 9218 9781
all 9782
* 450 17
+ 9784 1
= 9785 148
imp 9786 89
all 9787
imp 9788 89
imp 108 9789
imp 9232 9790
all 9791
all 9792
spec 157 267 936
spec 9793 6491 9794
spec 9783 276 9795
spec 9773 6410 9796
mp 271 9797 936
mp 280 9798 936
mp 9739 9766 9799
= 9763 9443
= 9457 1
imp 9802 9747
spec 110 9763 936
spec 9803 9443 9804
* 17 8070
* 17 9806
* 1 9807
* 1 9808
= 1 9403
= 9403 1
* 6507 6507
= 9645 1
* 6506 6507
* 1 9814
= 9649 59
= 9648 1
* 1 9806
* 17 9818
= 9483 1
* 6728 9806
spec 6929 9806 6930
* 70 9806
* 1 9466
= 9491 9824
refl 9823
law 9826
subst 9825 70 6728 6779 9827
= 1 9491
spec 6941 9806 6942
subst 9829 9823 9819 9830 9827
subst 9820 9823 9821 9828 9831
subst 9820 9821 9808 9822 9832
* 127 6507
* 17 9834
= 9655 6776
= 9654 1
* 127 6506
* 1 9838
= 9661 59
= 9660 1
* 6506 127
spec 6831 127 6837
* 146 127
= 9668 6737
refl 9844
law 9846
subst 9845 146 6506 6740 9847
= 1 9668
* 266 1
* 265 6776
= 9850 9851
spec 6767 17 6768
spec 9852 127 9853
subst 9849 9844 9838 9854 9847
subst 9841 9844 9842 9848 9855
subst 9841 9842 9806 9843 9856
refl 9839
law 9858
subst 9840 9838 9806 9857 9859
* 6504 6506
spec 6747 6506 6749
* 3771 6506
* 1 6518
= 9688 9864
refl 9863
law 9866
subst 9865 3771 6504 6755 9867
= 1 9688
spec 6762 6506 6769
subst 9869 9863 9834 9870 9867
subst 9837 9863 9861 9868 9871
subst 9837 9861 9839 9862 9872
subst 9837 9839 9818 9860 9873
refl 9835
law 9875
subst 9836 9834 9818 9874 9876
spec 6831 6507 6837
subst 9817 9835 9819 9877 9878
subst 9817 9819 9808 9833 9879
refl 9815
law 9881
subst 9816 9814 9808 9880 9882
* 6519 1
* 5 6829
= 9884 9885
spec 85 6506 6748
spec 9886 6507 9887
subst 9813 9815 9809 9883 9888
* 6507 6493
= 9716 9884
refl 9890
law 9892
subst 9891 6493 6507 6783 9893
= 9403 6787
refl 9443
law 9896
subst 9895 6493 6507 6783 9897
subst 9811 9890 9812 9894 9898
subst 9811 9812 9809 9889 9899
subst 9810 9443 9809 9900 9897
* 6508 6505
= 9472 1
* 1 9818
* 17 9904
= 9477 1
* 1 9819
= 9484 59
refl 9907
law 9909
subst 9908 9819 9808 9833 9910
* 6728 9818
spec 6929 9818 6930
* 70 9818
* 1 9475
= 9508 9915
refl 9914
law 9917
subst 9916 70 6728 6779 9918
= 1 9508
spec 6941 9818 6942
subst 9920 9914 9905 9921 9918
subst 9906 9914 9912 9919 9922
subst 9906 9912 9907 9913 9923
subst 9906 9907 9809 9911 9924
* 6506 6505
* 17 9926
= 9522 6776
= 9521 1
* 1 8070
* 1 9930
* 17 9931
= 9529 1
* 17 9930
* 1 9934
= 9535 59
= 9534 1
* 6728 8070
spec 6929 8070 6930
* 70 8070
* 1 8068
= 9542 9941
refl 9940
law 9943
subst 9942 70 6728 6779 9944
= 1 9542
spec 6941 8070 6942
subst 9946 9940 9934 9947 9944
subst 9937 9940 9938 9945 9948
subst 9937 9938 9818 9939 9949
refl 9935
law 9951
subst 9936 9934 9818 9950 9952
* 6728 9930
spec 6929 9930 6930
* 70 9930
* 1 9527
= 9559 9957
refl 9956
law 9959
subst 9958 70 6728 6779 9960
= 1 9559
spec 6941 9930 6942
subst 9962 9956 9932 9963 9960
subst 9933 9956 9954 9961 9964
subst 9933 9954 9935 9955 9965
subst 9933 9935 9904 9953 9966
* 127 6505
* 17 9968
= 9573 6776
= 9572 1
* 127 6504
* 1 9972
= 9579 59
= 9578 1
* 6504 127
spec 6747 127 6749
* 3771 127
= 9586 6737
refl 9978
law 9980
subst 9979 3771 6504 6755 9981
= 1 9586
spec 6762 127 6769
subst 9983 9978 9972 9984 9981
subst 9975 9978 9976 9982 9985
subst 9975 9976 9930 9977 9986
refl 9973
law 9988
subst 9974 9972 9930 9987 9989
* 6504 6504
spec 6747 6504 6749
* 3771 6504
* 1 6516
= 9602 9994
refl 9993
law 9996
subst 9995 3771 6504 6755 9997
= 1 9602
spec 6762 6504 6769
subst 9999 9993 9968 10000 9997
subst 9971 9993 9991 9998 10001
subst 9971 9991 9973 9992 10002
subst 9971 9973 9931 9990 10003
refl 9969
law 10005
subst 9970 9968 9931 10004 10006
spec 6831 6505 6837
subst 9929 9969 9932 10007 10008
subst 9929 9932 9904 9967 10009
refl 9927
law 10011
subst 9928 9926 9904 10010 10012
* 6520 1
* 112 6829
= 10014 10015
spec 6835 6506 6836
spec 10016 6505 10017
subst 9903 9927 9905 10013 10018
subst 9903 9905 9809 9925 10019
* 6508 6410
= 9631 10014
refl 10021
law 10023
subst 10022 6410 6505 6866 10024
* 1 276
= 9457 10026
refl 9763
law 10028
subst 10027 6491 6508 6844 10029
subst 9802 10021 9902 10025 10030
subst 9802 9902 9809 10020 10031
subst 9802 9809 9443 9901 10032
mp 9801 9805 10033
mp 9735 9800 10034
mp 9422 9730 10035
mp 9407 9416 10036
intro 10037
intro 10038
gen 10039
gen 10040
gen 10041
gen 10042
gen 10043
gen 10044
mp 391 9400 10045
intro 10046
imp 351 89
spec 357 1 936
spec 356 5 10049
= 361 359
imp 10051 89
all 10052
imp 10053 89
* 1 1
spec 172 10055 936
= 361 368
imp 10057 89
all 10058
imp 10059 89
s 368
+ 10061 1
= 10062 8112
imp 10063 89
all 10064
imp 10065 89
+ 8112 1
= 10067 5
imp 10068 89
all 10069
imp 10070 89
= 10062 5
imp 10072 89
all 10073
imp 10074 89
imp 10071 10075
imp 10066 10076
s 8112
+ 10078 1
= 10079 17
imp 10080 89
all 10081
imp 10082 89
= 10079 5
imp 10084 89
all 10085
imp 10086 89
imp 108 10087
imp 10083 10088
all 10089
s 10055
spec 125 10091 936
spec 10090 359 10092
spec 10077 10055 10093
+ 362 1
= 10095 368
imp 10096 89
all 10097
imp 10098 89
* 159 159
= 10062 10100
imp 10101 89
all 10102
imp 10103 89
+ 10100 1
= 10105 5
imp 10106 89
all 10107
imp 10108 89
imp 10109 10075
imp 10104 10110
* 184 184
spec 10090 10112 10092
spec 10111 359 10113
spec 366 1 936
mp 366 10114 10115
= 160 112
imp 10117 89
all 10118
imp 10119 89
= 10105 148
imp 10121 89
all 10122
imp 10123 89
imp 177 10124
imp 10120 10125
+ 7883 1
= 10127 127
imp 10128 89
all 10129
imp 10130 89
* 7883 17
+ 10132 1
= 10133 5918
imp 10134 89
all 10135
imp 10136 89
imp 108 10137
imp 10131 10138
all 10139
* 583 17
+ 10141 1
= 10142 148
imp 10143 89
all 10144
imp 10145 89
imp 108 10146
imp 588 10147
all 10148
all 10149
spec 157 184 936
spec 10150 5 10151
spec 10140 184 10152
spec 10126 5 10153
mp 351 10154 936
mp 351 10155 936
mp 10099 10116 10156
mp 10060 10094 10157
mp 373 10158 936
mp 10054 10056 10159
intro 10160
mp 10048 10050 10161
intro 10162
gen 10163
gen 10164
mp 376 10047 10165
intro 10166
+ 1 1
+ 10091 10168
= 10169 10112
spec 364 10168 936
+ 5 5
+ 360 10172
= 10173 1
+ 1 10055
+ 1 10175
+ 51 10176
= 1 362
= 362 1
* 203 203
* 6715 6715
= 10181 1
+ 203 10175
+ 6715 1
+ 51 8
= 10184 10185
all 10186
spec 23 51 936
spec 10187 1 10188
spec 10186 10175 10189
* 51 203
* 1 203
+ 10191 10192
* 51 6715
* 5 6715
+ 10194 10195
= 10196 1
+ 203 10192
+ 6715 10195
= 10199 10184
= 10195 1
+ 52 10055
* 5 51
+ 10203 359
+ 1 359
= 10204 10205
spec 53 1 936
refl 10202
law 10208
subst 10206 52 1 10207 10209
* 5 203
+ 10203 59
= 10211 10212
spec 74 1 936
spec 73 51 10214
spec 10213 1 10215
subst 10201 10202 10175 10210 10216
refl 10198
law 10218
subst 10200 10192 10175 10217 10219
+ 1 10195
= 10196 10221
= 10194 1
* 51 51
+ 10224 55
+ 10224 1664
= 10226 1
+ 51 55
+ 51 1664
= 10229 203
spec 56 1 936
refl 10228
law 10232
subst 10230 55 1 10231 10233
+ 1 1664
= 10226 10235
spec 56 51 936
refl 10225
law 10238
subst 10236 10224 51 10237 10239
subst 10227 10228 203 10234 10240
= 10191 10225
* 51 8
+ 1664 55
= 10243 10244
all 10245
spec 74 51 936
spec 10246 51 10247
spec 10242 1 10248
subst 10223 10225 203 10241 10249
refl 10193
law 10251
subst 10222 10191 203 10250 10252
subst 10197 10198 10183 10220 10253
spec 6719 1 6720
spec 6718 203 10255
subst 10182 10193 10183 10254 10256
subst 10182 10183 10177 10190 10257
* 203 184
* 6715 6
= 10260 6716
= 6 1
+ 1 51
spec 15 1 936
spec 14 51 10264
+ 5 51
= 1 10266
= 10266 1
+ 1 0
s 10269
+ 5 0
s 10271
= 10272 184
add0 1
law 10274
refl 10270
law 10276
subst 10273 10269 1 10275 10277
addS 1 0
law 10279
subst 10268 10270 184 10278 10280
refl 10263
law 10282
subst 10267 10263 184 10281 10283
subst 10262 10263 203 10265 10284
refl 10259
law 10286
subst 10261 184 203 10285 10287
* 1 6
= 362 10289
refl 10112
law 10291
subst 10290 184 203 10285 10292
subst 10179 10259 10180 10288 10293
subst 10179 10180 10177 10258 10294
subst 10178 10112 10177 10295 10292
+ 51 10055
+ 10297 10168
+ 51 359
+ 10299 10172
= 10300 1
+ 10055 10168
+ 51 10302
+ 359 10172
+ 51 10304
= 10305 203
= 10304 1
+ 10055 1
+ 1 10308
+ 359 5
+ 5 10310
= 10311 8
+ 359 1
= 10313 10205
spec 15 10055 936
spec 10314 1 10315
refl 10309
law 10317
subst 10312 10308 10175 10316 10318
+ 359 8
+ 5 10313
= 10320 10321
+ 368 8
+ 5 369
= 10323 10324
all 10325
spec 34 10055 936
spec 10326 1 10327
spec 10322 1 10328
subst 10307 10309 10176 10319 10329
refl 10303
law 10331
subst 10306 10302 10176 10330 10332
+ 10299 1
+ 51 10313
= 10334 10335
spec 10187 10055 10188
spec 10336 10168 10337
subst 10301 10303 10177 10333 10338
+ 1 10172
= 10173 10340
= 360 1
+ 10055 51
spec 10314 51 10315
+ 359 51
= 1 10345
= 10345 1
+ 10055 0
s 10348
+ 359 0
s 10350
= 10351 184
add0 10055
law 10353
refl 10349
law 10355
subst 10352 10348 10055 10354 10356
addS 10055 0
law 10358
subst 10347 10349 10091 10357 10359
refl 10343
law 10361
subst 10346 10343 10091 10360 10362
subst 10342 10343 10297 10344 10363
refl 10169
law 10365
subst 10341 10091 10297 10364 10366
subst 10174 10298 10177 10339 10367
subst 10174 10177 10112 10296 10368
mp 10170 10171 10369
intro 10370
gen 10371
mp 367 10167 10372
intro 10373
imp 195 89
spec 353 1 936
spec 352 5 10376
mp 10375 10377 936
mp 177 936 10378
intro 10379
dne 10380
intro 10381
gen 10382
gen 10383
mp 358 10374 10384
intro 10385
imp 5925 89
spec 201 1 936
spec 200 5 10388
imp 121 89
= 8 112
imp 10391 89
all 10392
imp 10393 89
imp 10390 10394
spec 197 5 936
spec 10395 1 10396
mp 191 10397 936
mp 195 10389 10398
= 17 1
imp 10400 121
spec 110 5 936
spec 10401 1 10402
subst 5925 1 5 936 5927
mp 104 10403 10404
mp 108 936 10405
intro 10406
mp 10387 10399 10407
intro 10408
gen 10409
gen 10410
mp 354 10386 10411
intro 10412
= 265 292
= 113 261
imp 10415 89
all 10416
imp 10417 89
= 128 441
imp 10419 89
all 10420
imp 10421 89
* 448 261
* 10423 261
= 966 10424
imp 10425 89
all 10426
imp 10427 89
= 537 502
imp 10429 89
all 10430
imp 10431 89
imp 10428 10432
imp 4416 10433
imp 10422 10434
* 911 441
* 10436 441
= 447 10437
imp 10438 89
all 10439
imp 10440 89
= 413 3504
imp 10442 89
all 10443
imp 10444 89
imp 10441 10445
imp 3985 10446
imp 4021 10447
all 10448
* 938 112
* 10450 112
= 1097 10451
imp 10452 89
all 10453
imp 10454 89
imp 10455 4435
imp 121 10456
imp 4443 10457
all 10458
all 10459
= 537 4445
imp 10461 89
all 10462
imp 10463 89
imp 10464 4453
imp 121 10465
imp 260 10466
all 10467
all 10468
all 10469
spec 4489 441 4490
spec 10470 265 10471
spec 10460 127 10472
spec 10449 17 10473
spec 10435 5 10474
= 5235 261
imp 10476 89
all 10477
imp 10478 89
= 113 759
imp 10480 89
all 10481
imp 10482 89
= 128 679
imp 10484 89
all 10485
imp 10486 89
= 741 5
imp 10488 89
all 10489
imp 10490 89
imp 10491 8515
imp 10487 10492
spec 8617 3494 8619
spec 10493 265 10494
= 17 3494
spec 8624 3494 8625
= 1 759
spec 3 17 936
refl 3494
law 10500
subst 10498 3494 17 10499 10501
mp 10496 10497 10502
mp 10483 10495 10503
= 8277 261
imp 10505 89
all 10506
imp 10507 89
= 5235 5549
imp 10509 89
all 10510
imp 10511 89
= 741 2717
imp 10513 89
all 10514
imp 10515 89
+ 2717 1
= 10517 5
imp 10518 89
all 10519
imp 10520 89
imp 10521 10491
imp 10516 10522
= 2410 17
imp 10524 89
all 10525
imp 10526 89
= 2410 5
imp 10528 89
all 10529
imp 10530 89
imp 108 10531
imp 10527 10532
all 10533
spec 125 3494 936
spec 10534 292 10535
spec 10523 265 10536
= 741 3866
imp 10538 89
all 10539
imp 10540 89
imp 8515 10541
imp 4152 10542
spec 4568 17 4569
spec 10543 17 10544
mp 4555 10545 4572
mp 8672 10546 8707
mp 10512 10537 10547
= 292 265
= 5549 1
imp 10550 10521
spec 110 292 936
spec 10551 265 10552
subst 5280 265 292 936 5282
mp 10549 10553 10554
mp 10508 10548 10555
mp 10479 10504 10556
mp 10418 10475 10557
= 127 5
spec 4523 5 4524
subst 8961 5 127 936 8963
mp 10559 10560 10561
mp 8610 10558 10562
mp 305 10563 936
intro 10564
= 3780 490
= 261 3780
imp 652 10567
imp 10566 10568
= 3831 3848
= 441 3831
imp 221 10571
imp 10570 10572
all 10573
= 2655 18
= 17 2655
imp 221 10576
imp 10575 10577
all 10578
all 10579
spec 237 261 936
spec 10580 265 10581
spec 10574 112 10582
spec 10569 17 10583
mp 294 10584 936
mp 1033 10585 936
mp 10414 10565 10586
intro 10587
mp 1033 10588 6242
intro 10589
mp 318 936 10590
mp 328 10591 3713
intro 10592
mp 331 3704 10593
intro 10594
intro 10595
mp 3699 10596 3724
intro 10597
mp 182 10598 3730
intro 10599
mp 3702 10600 3754
intro 10601
intro 10602
intro 10603
intro 10604
intro 10605
gen 10606
gen 10607
gen 10608
gen 10609
gen 10610
gen 10611
gen 10612
gen 10613
mp 347 10413 10614
intro 10615
= 264 276
imp 10617 89
all 10618
imp 10619 89
= 274 263
imp 10621 89
all 10622
imp 10623 89
= 532 5
imp 10625 89
all 10626
imp 10627 89
imp 10628 7438
imp 8473 10629
= 8378 17
imp 10631 89
all 10632
imp 10633 89
imp 108 8382
imp 10634 10635
all 10636
spec 125 276 936
spec 10637 267 10638
spec 10630 6410 10639
+ 272 1
= 10641 262
imp 10642 89
all 10643
imp 10644 89
* 530 5
= 7430 10646
imp 10647 89
all 10648
imp 10649 89
imp 121 10650
imp 8506 10651
* 7158 17
+ 10653 1
= 10654 8516
imp 10655 89
all 10656
imp 10657 89
imp 108 10658
imp 8511 10659
all 10660
= 8523 112
imp 10662 89
all 10663
imp 10664 89
= 8529 148
imp 10666 89
all 10667
imp 10668 89
imp 108 10669
imp 10665 10670
all 10671
all 10672
spec 157 275 936
spec 10673 266 10674
spec 10661 5 10675
spec 10652 112 10676
= 8502 872
imp 10678 89
all 10679
imp 10680 89
imp 121 10681
imp 4412 10682
+ 312 1
= 10684 319
imp 10685 89
all 10686
imp 10687 89
imp 108 10688
imp 4738 10689
all 10690
= 8563 148
imp 10692 89
all 10693
imp 10694 89
imp 108 10695
imp 8317 10696
all 10697
all 10698
spec 157 265 936
spec 10699 265 10700
spec 10691 5 10701
spec 10683 112 10702
mp 3981 10703 4194
mp 260 10704 936
mp 10645 10677 10705
mp 260 10706 936
mp 10624 10640 10707
= 601 276
imp 10709 89
all 10710
imp 10711 89
imp 7204 10628
imp 9207 10713
= 764 17
imp 10715 89
all 10716
imp 10717 89
imp 108 8481
imp 10718 10719
all 10720
spec 125 267 936
spec 10721 6491 10722
spec 10714 6410 10723
mp 271 10724 936
+ 266 1
= 10726 275
imp 10727 89
all 10728
imp 10729 89
+ 262 1
= 10731 272
imp 10732 89
all 10733
imp 10734 89
* 272 5
= 264 10736
imp 10737 89
all 10738
imp 10739 89
imp 8515 10740
imp 10735 10741
+ 530 1
= 10743 538
imp 10744 89
all 10745
imp 10746 89
* 530 17
+ 10748 1
* 538 5
= 10749 10750
imp 10751 89
all 10752
imp 10753 89
imp 108 10754
imp 10747 10755
all 10756
+ 762 1
= 10758 112
imp 10759 89
all 10760
imp 10761 89
* 762 17
+ 10763 1
= 10764 148
imp 10765 89
all 10766
imp 10767 89
imp 108 10768
imp 10762 10769
all 10770
all 10771
spec 157 146 936
spec 10772 3771 10773
spec 10757 17 10774
spec 10742 1 10775
= 10731 6763
imp 10777 89
all 10778
imp 10779 89
imp 8515 10780
imp 3981 10781
+ 865 1
= 10783 872
imp 10784 89
all 10785
imp 10786 89
imp 108 10787
imp 4412 10788
all 10789
= 3831 112
imp 10791 89
all 10792
imp 10793 89
= 10684 148
imp 10795 89
all 10796
imp 10797 89
imp 108 10798
imp 10794 10799
all 10800
all 10801
spec 157 127 936
spec 10802 127 10803
spec 10790 17 10804
spec 10782 1 10805
mp 3977 10806 4079
mp 121 10807 936
mp 10730 10776 10808
mp 121 10809 936
mp 10712 10725 10810
mp 10620 10708 10811
intro 10812
intro 10813
intro 10814
gen 10815
gen 10816
gen 10817
gen 10818
gen 10819
gen 10820
mp 289 10616 10821
intro 10822
= 1 112
= 113 3494
= 112 3494
imp 182 10826
imp 10825 10827
= 127 246
imp 182 10829
imp 295 10830
all 10831
= 3733 18
= 265 18
imp 182 10834
imp 10833 10835
all 10836
all 10837
spec 244 17 936
spec 10838 0 10839
spec 10832 5 10840
spec 10828 1 10841
mp 247 10842 936
mp 182 10843 936
refl 17
law 10845
subst 10824 17 246 10844 10846
= 1 3494
spec 3 5 936
refl 246
law 10850
subst 10848 246 5 10849 10851
subst 10400 246 17 10847 10852
mp 248 3710 10853
intro 10854
intro 10855
= 0 25
= 203 0
imp 10858 89
all 10859
imp 10860 89
spec 172 0 936
= 8 0
imp 10863 89
all 10864
imp 10865 89
imp 108 211
imp 207 10867
all 10868
spec 125 51 936
spec 10869 1 10870
spec 10868 0 10871
spec 8340 1 8341
mp 97 10873 8709
subst 182 0 1 936 8346
mp 182 936 10875
intro 10876
mp 8338 10874 10877
mp 211 10872 10878
= 5183 0
imp 10880 89
all 10881
imp 10882 89
spec 5201 0 5203
mp 5191 10884 5213
= 8635 0
imp 10886 89
all 10887
imp 10888 89
= 5183 135
imp 10890 89
all 10891
imp 10892 89
= 4167 133
imp 10894 89
all 10895
imp 10896 89
imp 8651 5199
imp 10897 10898
spec 5246 25 5247
spec 10899 0 10900
= 2 127
imp 10902 89
all 10903
imp 10904 89
= 4167 3814
imp 10906 89
all 10907
imp 10908 89
imp 108 10909
imp 10905 10910
= 4167 544
imp 10912 89
all 10913
imp 10914 89
imp 108 10915
imp 5253 10916
all 10917
spec 4187 17 4188
spec 10918 1 10919
spec 10911 1 10920
spec 97 17 936
mp 4179 10921 10922
mp 92 10923 5272
mp 10893 10901 10924
= 25 0
spec 8713 0 8714
subst 182 0 25 936 8346
mp 10926 10927 10928
mp 10889 10925 10929
mp 10883 10885 10930
mp 10866 10879 10931
mp 10861 10862 10932
intro 10933
= 0 113
imp 306 10935
imp 10825 10936
= 0 128
imp 221 10938
imp 295 10939
all 10940
= 17 3733
imp 221 10942
imp 10833 10943
all 10944
all 10945
spec 237 17 936
spec 10946 0 10947
spec 10941 5 10948
spec 10937 1 10949
mp 247 10950 936
mp 221 10951 936
mp 10857 10934 10952
intro 10953
mp 221 10954 5329
intro 10955
dne 10956
mp 182 10856 10957
intro 10958
intro 10959
gen 10960
gen 10961
gen 10962
mp 256 10823 10963
intro 10964
= 127 1
+ 112 17
= 128 10967
subst 10968 1 0 936 936
= 1 8595
add0 112
law 10971
refl 8585
law 10973
subst 10970 8585 112 10972 10974
subst 10966 8585 18 10969 10975
intro 10976
intro 10977
gen 10978
gen 10979
gen 10980
gen 10981
mp 245 10965 10982
intro 10983
= 1 3814
= 3814 113
subst 10986 5 0 936 936
refl 113
law 10988
subst 10985 113 8618 10987 10989
subst 8623 8618 113 10990 8632
intro 10991
intro 10992
gen 10993
gen 10994
gen 10995
gen 10996
mp 238 10984 10997
intro 10998
imp 1027 308
spec 225 5 936
spec 11000 1 11001
mp 220 11002 936
mp 222 11003 936
mp 182 936 11004
intro 11005
dne 11006
intro 11007
intro 11008
gen 11009
gen 11010
mp 230 10999 11011
intro 11012
= 0 59
imp 211 8338
spec 180 0 936
spec 11015 59 11016
= 203 112
imp 11018 89
all 11019
imp 11020 89
= 203 148
imp 11022 89
all 11023
imp 11024 89
imp 211 11025
imp 11021 11026
spec 218 5 936
spec 11027 1 11028
mp 207 11029 8350
mp 211 11030 10878
mp 215 11017 11031
= 1 69
refl 59
law 11034
subst 11033 59 0 936 11035
mp 11014 11032 11036
intro 11037
dne 11038
mp 182 936 11039
intro 11040
mp 221 936 936
intro 11042
dne 11043
mp 182 936 11044
intro 11045
mp 222 11041 11046
intro 11047
dne 11048
intro 11049
intro 11050
gen 11051
gen 11052
mp 226 11013 11053
intro 11054
+ 10224 1
= 11056 69
imp 11057 89
all 11058
imp 11059 89
= 203 10224
imp 11061 89
all 11062
imp 11063 89
= 11056 5
imp 11065 89
all 11066
imp 11067 89
imp 11068 211
imp 11064 11069
spec 10869 10224 10870
spec 11070 59 11071
= 51 10224
= 51 1
imp 11074 211
spec 110 51 936
spec 11075 10224 11076
= 1 10224
refl 10224
law 11079
subst 11078 10224 51 10237 11080
mp 11073 11077 11081
mp 11064 11072 11082
= 11056 148
imp 11084 89
all 11085
imp 11086 89
imp 211 11087
imp 11021 11088
= 203 127
imp 11090 89
all 11091
imp 11092 89
+ 411 1
= 11094 5918
imp 11095 89
all 11096
imp 11097 89
imp 108 11098
imp 11093 11099
all 11100
= 11094 148
imp 11102 89
all 11103
imp 11104 89
imp 108 11105
imp 11021 11106
all 11107
all 11108
spec 157 51 936
spec 11109 5 11110
spec 11101 51 11111
spec 11089 1 11112
mp 207 11113 936
mp 211 11114 936
mp 11060 11083 11115
intro 11116
intro 11117
gen 11118
gen 11119
mp 219 11055 11120
intro 11121
= 10127 17
imp 11123 89
all 11124
imp 11125 89
spec 189 1 936
mp 183 11127 936
spec 586 1 936
+ 583 5
= 11130 1
= 1 133
refl 135
law 11133
subst 11132 135 17 936 11134
subst 10824 17 135 11135 10846
= 11130 128
subst 8961 5 184 936 8963
+ 51 3663
+ 112 184
+ 127 6
= 1 11141
= 11141 1
+ 112 203
+ 127 6715
= 11145 1
+ 51 113
+ 51 3814
= 11148 203
spec 7638 1 7639
refl 11147
law 11151
subst 11149 113 3663 11150 11152
+ 127 203
+ 51 128
= 11154 11155
+ 265 8
+ 5 3733
= 11157 11158
all 11159
spec 34 112 936
spec 11160 51 11161
spec 11156 1 11162
subst 11146 11147 11139 11153 11163
= 11141 128
refl 11140
law 11166
subst 11165 184 203 10285 11167
subst 11143 11144 11139 11164 11168
subst 11142 11140 11139 11169 11167
+ 51 112
+ 11171 1
+ 51 127
+ 11173 5
= 11174 1
+ 11173 1
= 11176 11155
spec 10187 112 10188
spec 11177 1 11178
subst 11175 11147 11139 11153 11179
= 11130 13
= 583 1
+ 112 51
spec 7638 51 7639
+ 127 51
= 1 11185
= 11185 1
s 8585
s 8595
= 11189 184
refl 11188
law 11191
subst 11190 8585 112 10972 11192
addS 112 0
law 11194
subst 11187 11188 7883 11193 11195
refl 11183
law 11197
subst 11186 11183 7883 11196 11198
subst 11182 11183 11171 11184 11199
refl 10127
law 11201
subst 11181 7883 11171 11200 11202
subst 11131 11172 11139 11180 11203
subst 11131 11139 11140 11170 11204
subst 11137 184 5 11138 11205
subst 11131 135 17 11136 11206
mp 11123 11129 11207
intro 11208
mp 588 936 11209
intro 11210
gen 11211
mp 187 11128 11212
intro 11213
dne 11214
mp 11126 936 11215
intro 11216
= 112 113
subst 11218 0 1 5928 8632
subst 8623 25 5 936 11219
mp 37 936 11220
intro 11221
dne 11222
mp 11126 936 11223
intro 11224
mp 183 11217 11225
intro 11226
dne 11227
mp 11126 936 11228
intro 11229
gen 11230
mp 107 936 11231
intro 11232
dne 11233
intro 11234
intro 11235
gen 11236
gen 11237
mp 202 11122 11238
intro 11239
= 8 159
imp 11241 89
all 11242
imp 11243 89
imp 355 11244
all 11245
imp 197 11246
all 11247
imp 97 89
imp 11249 10866
all 11250
ind 197
mp 97 936 8709
intro 11253
dne 11254
intro 11255
gen 11256
mp 11251 11252 11257
= 25 7883
imp 11259 89
all 11260
imp 11261 89
= 8 583
imp 11263 89
all 11264
imp 11265 89
spec 166 1 936
spec 165 17 11267
imp 8515 89
= 8 127
imp 11270 89
all 11271
imp 11272 89
imp 11269 11273
spec 11274 1 936
= 584 5
imp 11276 89
all 11277
imp 11278 89
= 584 6
imp 11280 89
all 11281
imp 11282 89
imp 8515 11283
spec 166 17 936
spec 11284 1 11285
mp 121 11286 936
subst 11279 184 5 11138 11287
mp 11126 936 11288
intro 11289
mp 10390 11275 11290
mp 10394 11268 11291
subst 11266 184 5 11138 11292
mp 11262 936 11293
intro 11294
gen 11295
mp 187 11128 11296
intro 11297
dne 11298
mp 11244 936 11299
intro 11300
= 8 7883
imp 11302 89
all 11303
imp 11304 89
spec 97 6 936
subst 11305 0 1 5928 11306
mp 11244 936 11307
intro 11308
mp 183 11301 11309
intro 11310
dne 11311
intro 11312
gen 11313
intro 11314
gen 11315
mp 11248 11258 11316
mp 198 11240 11317
intro 11318
= 184 0
imp 11320 89
= 6 184
imp 11322 89
all 11323
imp 11324 89
imp 11321 11325
imp 189 11326
all 11327
= 0 184
imp 11329 89
all 11330
imp 11331 89
imp 420 11332
ind 189
mp 409 936 8346
intro 11335
dne 11336
intro 11337
mp 11333 11334 11338
= 184 184
spec 11323 1 936
refl 184
law 11342
mp 11340 11341 11343
intro 11344
intro 11345
intro 11346
gen 11347
mp 11328 11339 11348
mp 190 11319 11349
intro 11350
= 160 17
imp 11352 89
all 11353
imp 11354 89
spec 172 5 936
= 10127 5
imp 11357 89
all 11358
imp 11359 89
imp 108 11360
imp 11126 11361
= 584 17
imp 11363 89
all 11364
imp 11365 89
imp 108 11279
imp 11366 11367
all 11368
spec 125 6 936
spec 11369 1 11370
spec 11362 5 11371
mp 177 11372 936
spec 109 5 5206
subst 8961 5 1 936 8963
mp 5925 11374 11375
mp 195 11373 11376
mp 11355 11356 11377
intro 11378
intro 11379
gen 11380
gen 11381
mp 181 11351 11382
intro 11383
nz 1
law 11385
+ 5 184
= 11387 10271
+ 1 6
= 11389 10269
= 6 0
imp 11390 11391
+ 1 159
= 11393 13
= 159 5
imp 11394 11395
all 11396
spec 46 184 936
spec 11397 0 11398
spec 11392 5 11399
+ 17 6
= 11401 1
+ 159 5
= 11403 1
= 1 8618
add0 5
law 11406
refl 10271
law 11408
subst 11405 10271 5 11407 11409
subst 11404 5 10271 11410 936
+ 51 13
= 1 11403
+ 51 17
+ 11414 5
= 11415 1
+ 51 18
= 11417 203
= 25 42
spec 15 5 936
spec 11419 1 11420
refl 10185
law 11422
subst 11418 8 13 11421 11423
+ 11414 1
+ 51 25
= 11425 11426
spec 10187 5 10188
spec 11427 1 11428
subst 11416 10185 11412 11424 11429
= 11403 13
= 159 1
spec 11419 51 11420
+ 17 51
= 1 11434
= 11434 1
s 8618
= 11437 184
refl 10272
law 11439
subst 11438 10271 5 11407 11440
addS 5 0
law 11442
subst 11436 10272 6 11441 11443
refl 10266
law 11445
subst 11435 10266 6 11444 11446
subst 11432 10266 6715 11433 11447
refl 7
law 11449
subst 11431 6 6715 11448 11450
subst 11404 10184 11412 11430 11451
subst 11413 7 11412 11452 11450
+ 5 203
+ 17 6715
= 11455 1
+ 17 203
= 11457 11426
+ 112 8
+ 5 113
= 11459 11460
all 11461
spec 34 5 936
spec 11462 51 11463
spec 11458 1 11464
subst 11456 10185 11412 11424 11465
= 11401 25
refl 11387
law 11468
subst 11467 184 203 10285 11469
subst 11402 11454 11412 11466 11470
subst 11402 11412 7 11453 11471
subst 11402 7 10271 11411 11472
mp 11388 11400 11473
mp 11320 11386 11474
mp 89 936 11475
intro 11476
gen 11477
mp 170 936 11478
intro 11479
dne 11480
intro 11481
gen 11482
mp 173 11384 11483
intro 11484
= 10127 159
imp 11486 89
all 11487
imp 11488 89
spec 11487 1 936
= 7884 184
= 1 135
refl 25
law 11493
subst 11492 25 5 936 11494
subst 8961 5 25 11495 8963
= 7884 1
+ 51 42
s 25
= 1 7885
= 7885 1
+ 42 51
+ 6887 51
= 11503 1
+ 1 11414
= 11454 10185
spec 34 1 936
spec 33 51 11507
spec 11506 17 11508
+ 1 11434
+ 5 11183
= 11511 8
spec 7030 51 7031
refl 11510
law 11514
subst 11512 11434 11414 11513 11515
+ 6887 1
= 11517 11460
spec 23 1 936
spec 22 17 11519
spec 11518 51 11520
subst 11504 11510 11505 11516 11521
subst 11504 11505 11498 11509 11522
s 42
= 1 11503
+ 42 0
s 11526
+ 6887 0
s 11528
= 11529 184
add0 42
law 11531
refl 11527
law 11533
subst 11530 11526 42 11532 11534
addS 42 0
law 11536
subst 11504 11527 11524 11535 11537
refl 11502
law 11539
subst 11525 11502 11524 11538 11540
= 7885 184
refl 11499
law 11543
subst 11542 25 42 7032 11544
subst 11501 11524 11502 11541 11545
subst 11501 11502 11498 11523 11546
subst 11500 11499 11498 11547 11544
+ 11171 5
= 11549 1
+ 51 135
= 11551 203
refl 11426
law 11553
subst 11552 25 42 7032 11554
= 11172 11147
spec 10187 17 10188
spec 11556 1 11557
subst 11550 11426 11498 11555 11558
= 7884 13
= 7883 1
= 1 11183
= 11183 1
= 11188 184
refl 11437
law 11565
subst 11564 8618 17 8629 11566
addS 17 0
law 11568
subst 11563 11437 159 11567 11569
refl 11434
law 11571
subst 11562 11434 159 11570 11572
subst 11561 11434 11414 11513 11573
refl 160
law 11575
subst 11560 159 11414 11574 11576
subst 11497 11425 11498 11559 11577
subst 11497 11498 11499 11548 11578
subst 11491 25 5 11496 11579
mp 161 11490 11580
intro 11581
mp 11489 936 11582
intro 11583
gen 11584
mp 107 936 11585
intro 11586
dne 11587
intro 11588
gen 11589
gen 11590
mp 167 11485 11591
intro 11592
= 10726 146
imp 11594 89
all 11595
imp 11596 89
= 10731 266
imp 11598 89
all 11599
imp 11600 89
+ 6730 3771
+ 266 11602
= 11603 146
spec 11599 11602 936
+ 6506 64
+ 262 11606
= 11607 6753
= 1 292
refl 544
law 11610
subst 11609 544 127 936 11611
subst 8716 127 544 11612 8718
* 292 5
+ 6506 11614
+ 262 11615
* 292 1
= 11616 11617
subst 10985 113 17 936 10989
subst 10824 17 113 11619 10846
= 11616 1
+ 6730 6518
+ 6737 11622
+ 64 11623
* 544 113
* 292 3814
= 1 11626
= 11626 1
+ 5 265
* 11629 3663
+ 17 261
+ 5 127
* 11631 11632
= 11633 1
+ 64 6730
+ 6737 6518
+ 11635 11636
* 5 17
+ 11638 6506
* 5 261
+ 11640 6554
+ 11639 11641
= 11642 1
+ 6730 11636
+ 64 11644
+ 6506 11641
+ 11638 11646
+ 11638 1
= 11647 11648
+ 11640 1
+ 6506 11650
+ 6506 1
+ 11640 11652
= 11651 11653
+ 6518 8
+ 6518 1
+ 5 11656
= 11655 11657
all 11658
spec 34 6730 936
spec 11659 6737 11660
spec 11654 6518 11661
refl 11645
law 11663
subst 11649 11644 11623 11662 11664
+ 11639 1
+ 11638 11652
= 11666 11667
* 17 112
+ 11669 5
+ 11670 1
+ 11669 8
= 11671 11672
all 11673
spec 23 64 936
spec 11674 6730 11675
spec 11668 11636 11676
subst 11643 11645 11624 11665 11677
* 5 3663
* 265 3663
+ 11679 11680
* 17 11632
* 261 11632
+ 11682 11683
= 11684 1
+ 11635 11680
+ 11639 11683
= 11687 11666
= 11683 1
+ 6736 266
+ 6763 262
= 11691 1
+ 6737 266
+ 11640 262
= 11694 11650
refl 11693
law 11696
subst 11695 266 6518 7498 11697
= 11691 7657
spec 7496 1 7497
refl 11690
law 11701
subst 11699 6736 6737 11700 11702
subst 11692 11693 11636 11698 11703
spec 7670 1 7671
spec 7063 112 11705
subst 11689 11690 11636 11704 11706
refl 11686
law 11708
subst 11688 11680 11636 11707 11709
+ 1 11683
= 11684 11711
= 11682 1
+ 59 6730
+ 69 6506
+ 1 6506
= 11715 11716
= 70 6728
spec 66 5 936
spec 11718 1 11719
refl 11714
law 11721
subst 11717 59 64 11720 11722
* 112 8
+ 148 6776
= 11724 11725
all 11726
spec 74 5 936
spec 11727 1 11728
spec 72 112 11729
subst 11713 11714 11635 11723 11730
refl 11681
law 11732
subst 11712 11679 11635 11731 11733
subst 11685 11686 11637 11710 11734
* 11631 1
+ 70 2094
= 11736 11737
* 135 1
+ 6776 59
= 11739 11740
all 11741
spec 80 5 936
spec 11742 265 11743
spec 11738 3663 11744
subst 11634 11681 11637 11735 11745
subst 11634 11637 11624 11678 11746
* 11629 113
* 11631 3814
= 11749 11736
refl 11748
law 11751
subst 11750 113 3663 11150 11752
* 1 3814
= 11626 11754
spec 8241 5 8242
refl 11625
law 11757
subst 11755 544 11629 11756 11758
subst 11628 11748 11630 11753 11759
subst 11628 11630 11624 11747 11760
subst 11627 11625 11624 11761 11758
+ 6737 6730
+ 64 11763
+ 6518 11764
+ 11640 6506
+ 11638 11766
+ 6554 11767
= 11768 1
+ 6518 11763
+ 64 11770
+ 6554 11766
+ 11638 11772
= 11773 11648
= 11772 1
+ 6518 6730
+ 6737 11776
+ 6554 6506
+ 11640 11778
= 11779 11650
+ 6554 1
+ 1 6554
= 11781 11782
spec 15 6518 936
spec 11783 6730 11784
refl 11777
law 11786
subst 11780 11776 11622 11785 11787
+ 6554 11650
+ 11640 11781
= 11789 11790
+ 7555 8
+ 7555 1
+ 5 11793
= 11792 11794
all 11795
spec 34 6518 936
spec 11796 6737 11797
spec 11791 6730 11798
subst 11775 11777 11623 11788 11799
refl 11771
law 11801
subst 11774 11770 11623 11800 11802
+ 6554 11648
+ 11638 11781
= 11804 11805
spec 11796 64 11797
spec 11806 11763 11807
subst 11769 11771 11624 11803 11808
* 544 1
+ 6730 11810
+ 6518 11811
+ 6554 11615
= 11813 11781
= 11615 1
+ 64 6737
+ 6730 11816
+ 11638 11640
+ 6506 11818
= 11819 1
+ 6730 6737
+ 64 11821
+ 6506 11640
+ 11638 11823
= 11824 11648
= 11652 11716
spec 15 6730 936
spec 11826 6737 11827
refl 11822
law 11829
subst 11825 11821 11763 11828 11830
+ 6506 11648
= 11832 11667
spec 11659 64 11660
spec 11833 6737 11834
subst 11820 11822 11764 11831 11835
= 11615 11652
= 11614 1
* 11629 1
* 11631 5
= 11840 1
+ 59 6736
+ 69 6763
= 11843 1
+ 64 6736
+ 11638 6763
= 11846 11648
refl 11845
law 11848
subst 11847 6736 6737 11700 11849
+ 1 6763
= 11843 11851
refl 11842
law 11853
subst 11852 59 64 11720 11854
subst 11844 11845 11816 11850 11855
spec 11738 1 11744
subst 11841 11842 11816 11856 11857
= 11614 64
refl 11810
law 11860
subst 11859 544 11629 11756 11861
subst 11838 11839 11816 11858 11862
refl 11811
law 11864
subst 11837 11810 11816 11863 11865
subst 11815 11817 11764 11836 11866
refl 11812
law 11868
subst 11814 11811 11764 11867 11869
+ 1 11615
= 11616 11871
+ 266 11811
refl 11873
law 11874
subst 11872 266 6518 7498 11875
subst 11621 11812 11765 11870 11876
subst 11621 11765 11624 11809 11877
subst 11621 11624 11625 11762 11878
subst 11618 113 17 11620 11879
subst 11608 544 127 11613 11880
mp 11604 11605 11881
intro 11882
mp 11601 936 11883
intro 11884
gen 11885
mp 116 936 11886
intro 11887
dne 11888
mp 11597 936 11889
intro 11890
gen 11891
mp 131 936 11892
intro 11893
dne 11894
intro 11895
intro 11896
gen 11897
gen 11898
gen 11899
gen 11900
mp 158 11593 11901
intro 11902
+ 293 1
= 11904 133
imp 11905 89
all 11906
imp 11907 89
= 491 293
imp 11909 89
all 11910
imp 11911 89
+ 293 8
= 11913 133
spec 11910 8 936
+ 490 18
= 11916 3663
= 11916 5228
= 11916 1
+ 112 265
+ 5 11920
+ 1 11921
+ 544 113
+ 292 3814
= 1 11924
= 11924 1
+ 11629 3663
+ 11631 11632
= 11928 1
+ 1 11920
+ 5 11930
spec 11462 1 11463
spec 32 11920 11932
+ 265 3663
+ 5 11934
+ 261 11632
+ 17 11936
= 11937 25
= 11936 1
+ 1 293
+ 5 490
= 11941 8
spec 8241 112 8242
refl 11940
law 11944
subst 11942 293 11920 11943 11945
+ 261 8
+ 5 3741
= 11947 11948
+ 441 8
+ 5 3780
= 11950 11951
all 11952
spec 34 265 936
spec 11953 1 11954
spec 11949 112 11955
subst 11939 11940 11930 11946 11956
refl 11935
law 11958
subst 11938 11934 11930 11957 11959
+ 11631 1
+ 17 3741
= 11961 11962
= 8635 11459
all 11964
spec 23 5 936
spec 11965 265 11966
spec 11963 3663 11967
subst 11929 11935 11931 11960 11968
subst 11929 11931 11922 11933 11969
+ 11629 113
+ 11631 3814
= 11972 11961
refl 11971
law 11974
subst 11973 113 3663 11150 11975
+ 1 3814
= 11924 11977
refl 11923
law 11979
subst 11978 544 11629 11756 11980
subst 11926 11971 11927 11976 11981
subst 11926 11927 11922 11970 11982
subst 11925 11923 11922 11983 11980
+ 11920 13
+ 127 261
+ 5 17
+ 11986 11987
= 11988 1
+ 1 11629
+ 112 11990
+ 5 11631
+ 127 11992
= 11993 1
+ 112 11629
+ 1 11995
+ 127 11631
+ 5 11997
= 11998 8
+ 127 25
+ 17 128
= 12000 12001
spec 11160 5 11161
spec 12002 265 12003
refl 11996
law 12005
subst 11999 11995 11921 12004 12006
+ 127 8
+ 5 128
= 12008 12009
spec 11160 1 11161
spec 12010 11629 12011
subst 11994 11996 11922 12007 12012
+ 265 13
+ 112 12014
+ 261 11987
+ 127 12016
= 12017 128
= 12016 1
+ 1 544
+ 5 292
= 12021 8
refl 12020
law 12023
subst 12022 544 11629 11756 12024
spec 11949 5 11955
subst 12019 12020 11990 12025 12026
refl 12015
law 12028
subst 12018 12014 11990 12027 12029
+ 11986 1
+ 127 3741
= 12031 12032
= 5215 11157
all 12034
spec 23 112 936
spec 12035 265 12036
spec 12033 13 12037
subst 11989 12015 11991 12030 12038
subst 11989 11991 11922 12013 12039
+ 11920 8
+ 11986 18
= 12042 12031
refl 12041
law 12044
subst 12043 8 13 11421 12045
+ 1 18
= 11916 12047
refl 11913
law 12049
subst 12048 293 11920 11943 12050
subst 11919 12041 11985 12046 12051
subst 11919 11985 11922 12040 12052
subst 11919 11922 11923 11984 12053
subst 11918 113 17 11620 12054
subst 11917 544 127 11613 12055
mp 11914 11915 12056
intro 12057
mp 11912 936 12058
intro 12059
gen 12060
mp 116 936 12061
intro 12062
dne 12063
mp 11908 936 12064
intro 12065
gen 12066
mp 131 936 12067
intro 12068
dne 12069
intro 12070
intro 12071
gen 12072
gen 12073
gen 12074
gen 12075
mp 145 11903 12076
intro 12077
= 128 17
imp 12079 89
all 12080
imp 12081 89
= 3733 112
imp 12083 89
all 12084
imp 12085 89
= 12008 17
spec 12084 8 936
+ 265 18
= 12089 1
= 12089 13
= 1 863
refl 3814
law 12093
subst 12092 3814 112 936 12094
subst 5293 112 3814 12095 5295
+ 1 11632
+ 3814 1
+ 863 5
= 1 12099
= 12099 1
+ 11632 1
+ 17 265
+ 12103 5
= 12104 1
+ 5 3659
spec 32 127 11932
+ 17 544
= 12108 25
= 3733 1623
spec 15 127 936
spec 12110 1 12111
refl 12009
law 12113
subst 12109 128 3659 12112 12114
+ 12103 1
+ 17 3733
= 12116 12117
spec 11965 127 11966
spec 12118 1 12119
subst 12105 12009 12106 12115 12120
subst 12105 12106 12097 12107 12121
= 12099 13
spec 12110 5 12111
refl 12098
law 12125
subst 12123 3814 11632 12124 12126
subst 12101 12102 12097 12122 12127
subst 12100 12098 12097 12128 12126
+ 127 13
+ 265 11987
= 12131 1
+ 5 863
= 12133 8
refl 11977
law 12135
subst 12134 3814 11632 12124 12136
all 11949
spec 34 127 936
spec 12138 1 12139
spec 11159 5 12140
subst 12132 11977 12097 12137 12141
= 12089 3733
refl 12008
law 12144
subst 12143 8 13 11421 12145
subst 12090 12130 12097 12142 12146
subst 12090 12097 12098 12129 12147
subst 12091 3814 112 12096 12148
subst 12090 113 17 11620 12149
mp 12087 12088 12150
intro 12151
mp 12086 936 12152
intro 12153
gen 12154
mp 116 936 12155
intro 12156
dne 12157
mp 12082 936 12158
intro 12159
gen 12160
mp 116 936 12161
intro 12162
dne 12163
intro 12164
intro 12165
gen 12166
gen 12167
gen 12168
mp 126 12078 12169
intro 12170
= 10271 1
spec 106 0 936
= 8618 1
subst 12174 5 1 936 11407
mp 12172 12173 12175
intro 12176
intro 12177
gen 12178
gen 12179
mp 111 12171 12180
intro 12181
= 10263 184
spec 100 51 936
= 1 6
subst 12185 184 203 10285 11343
subst 10268 203 184 12186 10265
mp 12183 12184 12187
intro 12188
gen 12189
mp 103 12182 12190
intro 12191
spec 95 1 936
mp 3 12193 5209
intro 12194
gen 12195
mp 98 12192 12196
intro 12197
= 10269 1
spec 90 0 936
mp 12199 12200 10275
intro 12201
gen 12202
mp 93 12198 12203
intro 12204
* 69 184
* 5 184
* 17 12207
= 12206 12208
imp 84 12209
all 12210
* 59 0
* 5 5940
= 12212 12213
ind 84
* 69 0
= 12216 1
* 5 0
= 5933 70
= 1 12218
mul0 1
law 12221
refl 5940
law 12223
subst 12220 5940 0 12222 12224
refl 12218
law 12226
subst 12219 0 5940 12225 12227
= 1 5933
mul0 5
law 12230
subst 12229 12218 0 12231 12227
subst 8337 12218 12213 12228 12232
mul0 59
law 12234
subst 12217 0 12213 12233 12235
mp 12214 12215 12236
* 290 6
= 12238 1
+ 82 69
* 290 5
+ 12241 290
= 12242 1
+ 83 69
* 112 69
+ 12245 290
= 12246 1
+ 59 5
* 17 12248
+ 69 17
* 112 12250
= 12251 6776
* 17 6
= 1 12253
mulS 5 1
law 12255
refl 12207
law 12257
subst 12254 12207 12248 12256 12258
refl 12249
law 12260
subst 12252 12248 12207 12259 12261
= 1 12251
+ 69 1
* 112 12264
+ 12245 6776
= 12265 12266
* 127 8
+ 5918 3771
= 12268 12269
all 12270
spec 74 17 936
spec 12271 59 12272
spec 12267 5 12273
subst 12263 12249 12244 12274 12261
subst 12247 12249 12208 12262 12275
+ 1 290
= 12242 12277
refl 12240
law 12279
subst 12278 82 83 936 12280
subst 12243 12244 12208 12276 12281
mulS 69 1
law 12283
subst 12239 12240 12208 12282 12284
intro 12285
gen 12286
mp 12211 12237 12287
gen 12288
gen 12289
mp 87 12205 12290
intro 12291
* 10967 5
= 12293 1
* 1 18
* 5 10967
= 12296 1
+ 6728 64
+ 6730 11638
= 12299 1
+ 70 64
+ 148 11638
+ 148 1
= 12302 12303
spec 66 1 936
spec 65 5 12305
refl 12301
law 12307
subst 12304 64 59 12306 12308
+ 1 11638
= 12299 12310
spec 65 17 12305
refl 12298
law 12313
subst 12311 6728 70 12312 12314
subst 12300 12301 77 12309 12315
* 5 113
+ 6730 59
= 12317 12318
spec 73 17 10214
spec 12319 5 12320
subst 12297 12298 77 12316 12321
* 10967 1
* 1 10967
= 12323 12324
spec 66 18 936
spec 12325 1 12326
subst 12294 12295 77 12322 12327
gen 12328
gen 12329
gen 12330
mp 81 12292 12331
intro 12332
* 17 11387
* 17 184
+ 69 12335
= 12334 12336
imp 72 12337
all 12338
* 5 10269
+ 59 12218
= 12340 12341
ind 72
* 17 10271
= 12344 1
= 69 1
+ 59 0
+ 69 0
= 12348 12264
refl 12347
law 12350
subst 12349 0 12218 12232 12351
= 1 12348
add0 59
law 12354
subst 12353 12347 59 12355 12351
subst 12346 12347 12341 12352 12356
= 12344 70
refl 12340
law 12359
subst 12358 10269 1 10275 12360
subst 12345 59 12341 12357 12361
mp 12342 12343 12362
* 112 11401
= 12364 1
* 17 9
s 18
* 112 12367
= 12368 1
+ 68 17
* 112 18
+ 12371 112
= 12372 1
+ 71 17
+ 290 148
+ 12375 112
= 12376 1
+ 70 17
+ 69 12378
+ 148 112
+ 290 12380
+ 290 1
= 12381 12382
* 112 6
= 1 12384
mulS 17 1
law 12386
refl 12335
law 12388
subst 12385 12335 12378 12387 12389
refl 12379
law 12391
subst 12383 12378 12335 12390 12392
+ 12375 1
+ 290 12303
= 12394 12395
+ 1025 5
+ 12397 1
+ 1025 8
= 12398 12399
all 12400
spec 23 69 936
spec 12401 70 12402
spec 12396 17 12403
subst 12377 12379 12336 12393 12404
= 12372 3663
refl 12370
law 12407
subst 12406 68 71 936 12408
subst 12373 12374 12336 12405 12409
mulS 17 8
law 12411
subst 12369 12370 12336 12410 12412
= 12364 6776
addS 5 1
law 12415
refl 12334
law 12417
subst 12414 11387 9 12416 12418
subst 12365 12366 12336 12413 12419
intro 12420
gen 12421
mp 12339 12363 12422
gen 12423
gen 12424
mp 75 12333 12425
intro 12426
* 184 5
= 12207 12428
imp 65 12429
all 12430
= 5940 48
ind 65
= 12218 1
* 0 5
= 1 12435
spec 49 1 936
refl 48
law 12438
subst 12436 48 0 12437 12439
subst 12434 0 48 12440 12222
mp 12432 12433 12441
= 12253 1
= 12250 1
+ 64 5
* 6 17
= 1 12446
spec 62 1 936
spec 61 5 12448
refl 12428
law 12450
subst 12447 12428 12445 12449 12451
= 12250 42
refl 12248
law 12454
subst 12453 59 64 936 12455
subst 12444 12445 12428 12452 12456
subst 12443 12248 12428 12457 12256
intro 12458
gen 12459
mp 12431 12442 12460
gen 12461
mp 67 12427 12462
intro 12463
* 6 184
+ 12207 184
= 12465 12466
imp 61 12467
all 12468
* 184 0
+ 5940 0
= 12470 12471
ind 61
* 6 0
= 12474 1
+ 12218 0
= 1 12476
add0 5940
law 12478
refl 12471
law 12480
subst 12477 12471 5940 12479 12481
subst 8337 5940 12471 12482 12225
mul0 184
law 12484
subst 12475 0 12471 12483 12485
mp 12472 12473 12486
* 159 6
= 12488 1
+ 58 6
* 159 5
+ 12491 159
= 12492 1
+ 60 6
+ 69 5
+ 12495 159
= 12496 1
+ 60 5
s 12498
+ 12495 17
s 12500
= 12501 1
+ 12248 1
s 12503
+ 12250 5
s 12505
= 12506 1
+ 12248 184
+ 12250 6
= 12509 11389
refl 12508
law 12511
subst 12510 12248 12207 12259 12512
= 1 12509
addS 12248 1
law 12515
subst 12514 12508 12504 12516 12512
subst 12507 12508 12466 12513 12517
= 12501 184
+ 12495 1
+ 12264 5
= 12520 12521
+ 290 5
+ 12523 1
+ 12382 5
= 12524 12525
all 12526
spec 29 59 936
spec 12527 1 12528
spec 12522 5 12529
refl 12499
law 12531
subst 12519 12498 12503 12530 12532
subst 12502 12504 12466 12518 12533
addS 60 5
law 12535
subst 12497 12499 12466 12534 12536
= 12492 11393
refl 12490
law 12539
subst 12538 58 60 936 12540
subst 12493 12494 12466 12537 12541
mulS 6 1
law 12543
subst 12489 12490 12466 12542 12544
intro 12545
gen 12546
mp 12469 12487 12547
gen 12548
mp 63 12464 12549
intro 12550
* 51 184
= 12552 184
imp 56 12553
all 12554
= 424 0
ind 56
mp 12556 12557 8973
* 51 6
= 12559 1
+ 55 51
+ 1664 51
= 12562 1
+ 55 0
s 12564
+ 1664 0
s 12566
= 12567 1
s 55
s 1664
= 12570 184
refl 12569
law 12572
subst 12571 55 1 936 12573
= 12567 184
add0 55
law 12576
refl 12565
law 12578
subst 12575 12564 55 12577 12579
subst 12568 12569 184 12574 12580
addS 55 0
law 12582
subst 12563 12565 184 12581 12583
mulS 51 1
law 12585
subst 12560 12561 184 12584 12586
intro 12587
gen 12588
mp 12555 12558 12589
mp 57 12551 12590
intro 12591
= 10203 1
+ 5940 1
+ 12218 5
= 12595 1
= 12595 13
refl 12594
law 12598
subst 12597 5940 0 12222 12599
subst 12596 2 1 5209 12600
mulS 1 0
law 12602
subst 12593 12594 1 12601 12603
gen 12604
mp 54 12592 12605
intro 12606
* 0 184
= 12608 0
imp 49 12609
all 12610
= 5937 0
ind 49
mp 12612 12613 5939
* 0 6
= 12615 1
+ 48 0
+ 12435 0
= 12618 1
add0 48
law 12620
subst 12619 48 0 936 12621
mulS 0 1
law 12623
subst 12616 12617 0 12622 12624
intro 12625
gen 12626
mp 12611 12614 12627
mp 50 12607 12628
intro 12629
= 113 25
= 112 17
imp 12631 12632
= 128 8
imp 12634 10559
all 12635
spec 40 17 936
spec 12636 5 12637
spec 12633 1 12638
= 6887 1
spec 14 5 10264
subst 12640 13 8 12641 936
subst 8712 42 8 12642 7032
mp 36 12639 12643
intro 12644
gen 12645
gen 12646
gen 12647
mp 47 12630 12648
intro 12649
+ 17 184
= 12651 11387
imp 12652 37
imp 38 12653
all 12654
= 10271 10269
imp 12656 104
ind 38
subst 12174 10269 1 10275 936
subst 10400 10271 1 12659 11410
intro 12660
mp 12657 12658 12661
= 11499 9
inj 25 8
law 12664
+ 112 6
= 12666 1
subst 12667 11387 9 12416 936
= 1 12666
addS 17 1
law 12670
refl 12651
law 12672
subst 12669 12651 11499 12671 12673
subst 11501 12651 9 12668 12674
mp 12663 12665 12675
mp 36 936 12676
intro 12677
intro 12678
gen 12679
mp 12655 12662 12680
gen 12681
gen 12682
mp 41 12650 12683
intro 12684
+ 112 18
= 12686 1
+ 10967 5
= 12688 1
+ 11987 1
+ 17 112
+ 12691 1
+ 17 113
= 12692 12693
spec 11965 17 11966
spec 12694 1 12695
= 12688 13
spec 7030 5 7031
refl 19
law 12699
subst 12697 18 11987 12698 12700
subst 12689 12690 31 12696 12701
= 1 12688
+ 10967 1
+ 112 25
= 12704 12705
= 12098 12008
all 12707
spec 23 17 936
spec 12708 5 12709
spec 12706 1 12710
subst 12703 19 20 12711 12700
subst 12687 19 31 12702 12712
gen 12713
gen 12714
gen 12715
mp 35 12685 12716
intro 12717
+ 17 13
+ 135 17
= 1 12720
spec 12708 1 12709
spec 11964 5 12722
refl 26
law 12724
subst 12721 26 12719 12723 12725
= 12686 113
refl 20
law 12728
subst 12727 8 13 11421 12729
subst 12687 12719 26 12726 12730
subst 12689 20 26 12731 12711
gen 12732
gen 12733
gen 12734
mp 30 12718 12735
intro 12736
+ 18 184
+ 17 11387
= 12738 12739
imp 21 12740
all 12741
+ 8 0
+ 5 10269
= 12743 12744
ind 21
+ 18 0
= 12747 1
= 18 25
= 1 10271
refl 10269
law 12751
subst 12750 10269 1 10275 12752
refl 8
law 12754
subst 12749 1 10269 12753 12755
add0 8
law 12757
subst 12748 8 12744 12756 12758
mp 12745 12746 12759
+ 10967 6
= 12761 1
s 19
s 12688
= 12764 1
s 20
s 12686
= 12767 1
+ 17 9
+ 112 12367
= 12770 113
= 1 11401
subst 12772 11387 9 12416 11469
refl 12769
law 12774
subst 12771 9 11387 12773 12775
= 1 12770
addS 17 8
law 12778
subst 12777 12769 12766 12779 12775
subst 12768 12769 12739 12776 12780
= 12764 184
refl 12763
law 12783
subst 12782 19 20 936 12784
subst 12765 12766 12739 12781 12785
addS 18 1
law 12787
subst 12762 12763 12739 12786 12788
intro 12789
gen 12790
mp 12742 12760 12791
gen 12792
gen 12793
mp 24 12737 12794
intro 12795
+ 184 5
= 11387 12797
imp 14 12798
all 12799
= 10269 2
ind 14
subst 12172 1 2 5212 10275
mp 12801 12802 12803
= 12367 1
s 13
+ 6 17
= 1 12807
spec 11 1 936
spec 10 5 12809
refl 12797
law 12811
subst 12808 12797 12806 12810 12812
= 12367 184
refl 9
law 12815
subst 12814 8 13 936 12816
subst 12805 12806 12797 12813 12817
subst 11402 9 12797 12818 12416
intro 12819
gen 12820
mp 12800 12804 12821
gen 12822
mp 16 12796 12823
intro 12824
+ 6 184
s 11387
= 12826 12827
imp 10 12828
all 12829
+ 184 0
= 12831 10270
ind 10
+ 6 0
= 12834 1
subst 11322 1 10269 12753 11343
add0 184
law 12837
subst 12835 184 10270 12836 12838
mp 12832 12833 12839
+ 159 6
= 12841 1
s 7
s 11403
= 12844 1
s 9
s 12367
= 12847 184
refl 12846
law 12849
subst 12848 9 11387 12773 12850
= 12844 184
refl 12843
law 12853
subst 12852 7 9 936 12854
subst 12845 12846 12827 12851 12855
addS 6 1
law 12857
subst 12842 12843 12827 12856 12858
intro 12859
gen 12860
mp 12830 12840 12861
gen 12862
mp 12 12825 12863
intro 12864
+ 0 184
= 12866 184
imp 3 12867
all 12868
= 485 0
ind 3
mp 12870 12871 3662
+ 0 6
= 12873 1
s 2
s 246
= 12876 184
refl 12875
law 12878
subst 12877 2 1 936 12879
addS 0 1
law 12881
subst 12874 12875 184 12880 12882
intro 12883
gen 12884
mp 12869 12872 12885
mp 4 12865 12886"
run_cmd ZsqrtdAddPA.PeanisMeta.Checked.install ``target ``certificate `ZsqrtdAddReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ ZsqrtdAddPA.Peanis.Derives .pa [] target :=
  (ZsqrtdAddPA.Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : ZsqrtdAddPA.Peanis.Env) : ZsqrtdAddPA.Peanis.Holds ρ target :=
  ZsqrtdAddPA.Peanis.accept_sound verified ρ
theorem paConsistent : ¬ ZsqrtdAddPA.Peanis.Derives .pa [] .bot := ZsqrtdAddPA.Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((n1 * n2) = 0) → (((n3 * n4) = 0) → (((n5 * n6) = 0) → (((n7 * n8) = 0) → ((((((n2 = 0) → False) → (n4 = 0)) → ((((((n2 = 0) → False) → ((∀ n13 : Nat, ((((((Nat.succ 0) * n2) * n2) + n13) = ((n0 * n3) * n3)) → False)) → False)) → ((((n4 = 0) → False) → ((∀ n13 : Nat, (((((n0 * n4) * n4) + n13) = (((Nat.succ 0) * n1) * n1)) → False)) → False)) → False)) → False) → False)) → False) → ((((((n6 = 0) → False) → (n8 = 0)) → ((((((n6 = 0) → False) → ((∀ n13 : Nat, ((((((Nat.succ 0) * n6) * n6) + n13) = ((n0 * n7) * n7)) → False)) → False)) → ((((n8 = 0) → False) → ((∀ n13 : Nat, (((((n0 * n8) * n8) + n13) = (((Nat.succ 0) * n5) * n5)) → False)) → False)) → False)) → False) → False)) → False) → (((n9 * n10) = 0) → (((n11 * n12) = 0) → ((((n1 + n5) + n10) = ((n2 + n6) + n9)) → ((((n3 + n7) + n12) = ((n4 + n8) + n11)) → (((((n10 = 0) → False) → (n12 = 0)) → ((((((n10 = 0) → False) → ((∀ n13 : Nat, ((((((Nat.succ 0) * n10) * n10) + n13) = ((n0 * n11) * n11)) → False)) → False)) → ((((n12 = 0) → False) → ((∀ n13 : Nat, (((((n0 * n12) * n12) + n13) = (((Nat.succ 0) * n9) * n9)) → False)) → False)) → False)) → False) → False)) → False)))))))))))))))))))))))) :=
  ZsqrtdAddPA.Peanis.export_negative verified ZsqrtdAddPA.Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((n1 * n2) = 0) → (((n3 * n4) = 0) → (((n5 * n6) = 0) → (((n7 * n8) = 0) → (((((n2 = 0) → False) → (n4 = 0)) ∧ ((((n2 = 0) → False) → (∃ n13 : Nat, (((((Nat.succ 0) * n2) * n2) + n13) = ((n0 * n3) * n3)))) ∧ (((n4 = 0) → False) → (∃ n13 : Nat, ((((n0 * n4) * n4) + n13) = (((Nat.succ 0) * n1) * n1)))))) → (((((n6 = 0) → False) → (n8 = 0)) ∧ ((((n6 = 0) → False) → (∃ n13 : Nat, (((((Nat.succ 0) * n6) * n6) + n13) = ((n0 * n7) * n7)))) ∧ (((n8 = 0) → False) → (∃ n13 : Nat, ((((n0 * n8) * n8) + n13) = (((Nat.succ 0) * n5) * n5)))))) → (((n9 * n10) = 0) → (((n11 * n12) = 0) → ((((n1 + n5) + n10) = ((n2 + n6) + n9)) → ((((n3 + n7) + n12) = ((n4 + n8) + n11)) → ((((n10 = 0) → False) → (n12 = 0)) ∧ ((((n10 = 0) → False) → (∃ n13 : Nat, (((((Nat.succ 0) * n10) * n10) + n13) = ((n0 * n11) * n11)))) ∧ (((n12 = 0) → False) → (∃ n13 : Nat, ((((n0 * n12) * n12) + n13) = (((Nat.succ 0) * n9) * n9))))))))))))))))))))))))))))) :=
  ZsqrtdAddPA.Peanis.export_correct verified ZsqrtdAddPA.Peanis.emptyEnv em

#print axioms verified
#print axioms paProof
#print axioms paSound
#print axioms paConsistent
#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [ ``verified, ``paProof, ``paSound, ``paConsistent, ``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end ZsqrtdAddReplay
