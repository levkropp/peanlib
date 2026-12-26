-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact FermatBasicsReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace FermatBasicsPA.Peanis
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

end FermatBasicsPA.Peanis



namespace FermatBasicsPA.Peanis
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

end FermatBasicsPA.Peanis



namespace FermatBasicsPA.Peanis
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

end FermatBasicsPA.Peanis



namespace FermatBasicsPA.Peanis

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

end FermatBasicsPA.Peanis



namespace FermatBasicsPA.Peanis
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

end FermatBasicsPA.Peanis



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace FermatBasicsPA.Peanis.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``FermatBasicsPA.Peanis.Term.var
  | "z" => some ``FermatBasicsPA.Peanis.Term.zero
  | "s" => some ``FermatBasicsPA.Peanis.Term.succ
  | "+" => some ``FermatBasicsPA.Peanis.Term.add
  | "*" => some ``FermatBasicsPA.Peanis.Term.mul
  | "bot" => some ``FermatBasicsPA.Peanis.Form.bot
  | "=" => some ``FermatBasicsPA.Peanis.Form.eq
  | "in" => some ``FermatBasicsPA.Peanis.Form.mem
  | "imp" => some ``FermatBasicsPA.Peanis.Form.imp
  | "all" => some ``FermatBasicsPA.Peanis.Form.allN
  | "allS" => some ``FermatBasicsPA.Peanis.Form.allS
  | "refl" => some ``FermatBasicsPA.Peanis.Law.refl
  | "inj" => some ``FermatBasicsPA.Peanis.Law.injective
  | "nz" => some ``FermatBasicsPA.Peanis.Law.nonzero
  | "add0" => some ``FermatBasicsPA.Peanis.Law.addZero
  | "addS" => some ``FermatBasicsPA.Peanis.Law.addSucc
  | "mul0" => some ``FermatBasicsPA.Peanis.Law.mulZero
  | "mulS" => some ``FermatBasicsPA.Peanis.Law.mulSucc
  | "?" => some ``FermatBasicsPA.Peanis.Proof.hole
  | "hyp" => some ``FermatBasicsPA.Peanis.Proof.hyp
  | "law" => some ``FermatBasicsPA.Peanis.Proof.law
  | "intro" => some ``FermatBasicsPA.Peanis.Proof.intro
  | "mp" => some ``FermatBasicsPA.Peanis.Proof.app
  | "dne" => some ``FermatBasicsPA.Peanis.Proof.dne
  | "gen" => some ``FermatBasicsPA.Peanis.Proof.genN
  | "genS" => some ``FermatBasicsPA.Peanis.Proof.genS
  | "spec" => some ``FermatBasicsPA.Peanis.Proof.specN
  | "specS" => some ``FermatBasicsPA.Peanis.Proof.specS
  | "subst" => some ``FermatBasicsPA.Peanis.Proof.subst
  | "ind" => some ``FermatBasicsPA.Peanis.Proof.ind
  | "comp" => some ``FermatBasicsPA.Peanis.Proof.comp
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

elab "fermat_basics_pa_table% " table:str : term => readTable constructorName table.getString

end FermatBasicsPA.Peanis.Export



namespace FermatBasicsPA.PeanisMeta.Direct
open FermatBasicsPA.Peanis Lean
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
  | term (t : FermatBasicsPA.Peanis.Term)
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

def termM : FermatBasicsPA.Peanis.Term → M Expr
  | .var n => do aM ``FermatBasicsPA.Peanis.Term.var #[← natM n]
  | .zero => cM ``FermatBasicsPA.Peanis.Term.zero
  | .succ x => do aM ``FermatBasicsPA.Peanis.Term.succ #[← termM x]
  | .add x y => do aM ``FermatBasicsPA.Peanis.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``FermatBasicsPA.Peanis.Term.mul #[← termM x,← termM y]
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

end FermatBasicsPA.PeanisMeta.Direct

open FermatBasicsPA.Peanis Lean
namespace FermatBasicsPA.PeanisMeta.Checked
open FermatBasicsPA.PeanisMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (FermatBasicsPA.Peanis.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : FermatBasicsPA.Peanis.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : FermatBasicsPA.Peanis.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end FermatBasicsPA.PeanisMeta.Checked

namespace FermatBasicsPA.PeanisMeta.Checked
open FermatBasicsPA.Peanis Lean Direct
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
end FermatBasicsPA.PeanisMeta.Checked



namespace FermatBasicsReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : FermatBasicsPA.Peanis.Form :=
  fermat_basics_pa_table% "v n5
z
= 0 1
bot
imp 2 3
v n4
= 5 1
imp 6 3
v n3
= 8 1
imp 9 3
s 1
s 11
v n0
+ 12 13
v n1
* 11 15
s 16
= 14 17
imp 18 3
all 19
imp 20 3
v n2
* 13 17
+ 23 11
= 22 24
imp 25 3
all 26
imp 27 3
imp 28 3
imp 21 29
imp 30 3
s 22
+ 32 13
= 33 1
imp 34 3
all 35
imp 36 3
s 15
+ 38 13
* 32 8
s 40
= 39 41
imp 42 3
all 43
imp 44 3
* 13 41
+ 46 15
= 5 47
imp 48 3
all 49
imp 50 3
imp 51 3
imp 45 52
imp 53 3
v n10
* 15 55
s 56
+ 57 13
s 32
* 59 8
s 60
= 58 61
imp 62 3
all 63
imp 64 3
* 13 61
+ 66 56
= 5 67
imp 68 3
all 69
imp 70 3
imp 71 3
imp 65 72
imp 73 3
imp 54 74
imp 37 75
all 76
all 77
s 0
+ 79 13
= 80 17
imp 81 3
all 82
imp 83 3
+ 23 0
= 22 85
imp 86 3
all 87
imp 88 3
imp 89 3
imp 84 90
imp 91 3
imp 92 3
imp 78 93
imp 94 3
imp 95 3
imp 31 96
imp 97 3
imp 98 3
all 99
imp 100 3
imp 101 3
all 102
imp 103 3
v n9
* 15 105
s 106
+ 107 13
= 108 61
imp 109 3
all 110
imp 111 3
+ 66 106
= 5 113
imp 114 3
all 115
imp 116 3
imp 117 3
imp 112 118
imp 119 3
imp 54 120
imp 37 121
all 122
all 123
s 5
+ 125 13
= 126 17
imp 127 3
all 128
imp 129 3
+ 23 5
= 22 131
imp 132 3
all 133
imp 134 3
imp 135 3
imp 130 136
imp 137 3
imp 138 3
imp 124 139
imp 140 3
imp 141 3
imp 31 142
imp 143 3
imp 144 3
all 145
imp 146 3
imp 147 3
all 148
imp 149 3
v n8
* 15 151
s 152
+ 153 13
= 154 61
imp 155 3
all 156
imp 157 3
+ 66 152
= 5 159
imp 160 3
all 161
imp 162 3
imp 163 3
imp 158 164
imp 165 3
imp 54 166
imp 37 167
all 168
all 169
s 8
+ 171 13
= 172 17
imp 173 3
all 174
imp 175 3
+ 23 8
= 22 177
imp 178 3
all 179
imp 180 3
imp 181 3
imp 176 182
imp 183 3
imp 184 3
imp 170 185
imp 186 3
imp 187 3
imp 31 188
imp 189 3
imp 190 3
all 191
imp 192 3
imp 193 3
all 194
imp 195 3
+ 22 15
= 197 13
imp 198 3
imp 196 199
imp 150 200
imp 104 201
imp 10 202
imp 7 203
imp 4 204
all 205
all 206
all 207
all 208
all 209
all 210
= 33 11
imp 212 3
all 213
imp 214 3
imp 215 75
all 216
all 217
* 12 15
s 219
= 80 220
imp 221 3
all 222
imp 223 3
* 13 220
+ 225 0
= 22 226
imp 227 3
all 228
imp 229 3
imp 230 3
imp 224 231
imp 232 3
imp 233 3
imp 218 234
imp 235 3
imp 236 3
imp 31 237
imp 238 3
imp 239 3
all 240
imp 241 3
imp 242 3
all 243
imp 244 3
imp 215 121
all 246
all 247
= 126 220
imp 249 3
all 250
imp 251 3
+ 225 5
= 22 253
imp 254 3
all 255
imp 256 3
imp 257 3
imp 252 258
imp 259 3
imp 260 3
imp 248 261
imp 262 3
imp 263 3
imp 31 264
imp 265 3
imp 266 3
all 267
imp 268 3
imp 269 3
all 270
imp 271 3
imp 215 167
all 273
all 274
= 172 220
imp 276 3
all 277
imp 278 3
+ 225 8
= 22 280
imp 281 3
all 282
imp 283 3
imp 284 3
imp 279 285
imp 286 3
imp 287 3
imp 275 288
imp 289 3
imp 290 3
imp 31 291
imp 292 3
imp 293 3
all 294
imp 295 3
imp 296 3
all 297
imp 298 3
imp 299 199
imp 272 300
imp 245 301
imp 10 302
imp 7 303
imp 4 304
all 305
all 306
all 307
all 308
all 309
all 310
imp 311 3
= 33 12
imp 313 3
all 314
imp 315 3
imp 316 75
all 317
all 318
s 12
* 320 15
s 321
= 80 322
imp 323 3
all 324
imp 325 3
* 13 322
+ 327 0
= 22 328
imp 329 3
all 330
imp 331 3
imp 332 3
imp 326 333
imp 334 3
imp 335 3
imp 319 336
imp 337 3
imp 338 3
imp 31 339
imp 340 3
imp 341 3
all 342
imp 343 3
imp 344 3
all 345
imp 346 3
imp 316 121
all 348
all 349
= 126 322
imp 351 3
all 352
imp 353 3
+ 327 5
= 22 355
imp 356 3
all 357
imp 358 3
imp 359 3
imp 354 360
imp 361 3
imp 362 3
imp 350 363
imp 364 3
imp 365 3
imp 31 366
imp 367 3
imp 368 3
all 369
imp 370 3
imp 371 3
all 372
imp 373 3
imp 316 167
all 375
all 376
= 172 322
imp 378 3
all 379
imp 380 3
+ 327 8
= 22 382
imp 383 3
all 384
imp 385 3
imp 386 3
imp 381 387
imp 388 3
imp 389 3
imp 377 390
imp 391 3
imp 392 3
imp 31 393
imp 394 3
imp 395 3
all 396
imp 397 3
imp 398 3
all 399
imp 400 3
imp 401 199
imp 374 402
imp 347 403
imp 10 404
imp 7 405
imp 4 406
all 407
all 408
all 409
all 410
all 411
all 412
imp 413 3
* 22 13
= 415 15
imp 416 3
all 417
imp 418 3
v n12
= 33 420
imp 421 3
all 422
imp 423 3
imp 424 75
all 425
all 426
s 55
* 428 15
s 429
= 80 430
imp 431 3
all 432
imp 433 3
* 13 430
+ 435 0
= 22 436
imp 437 3
all 438
imp 439 3
imp 440 3
imp 434 441
imp 442 3
imp 443 3
imp 427 444
imp 445 3
imp 446 3
imp 31 447
imp 448 3
imp 449 3
all 450
imp 451 3
imp 452 3
all 453
imp 454 3
imp 424 121
all 456
all 457
= 126 430
imp 459 3
all 460
imp 461 3
+ 435 5
= 22 463
imp 464 3
all 465
imp 466 3
imp 467 3
imp 462 468
imp 469 3
imp 470 3
imp 458 471
imp 472 3
imp 473 3
imp 31 474
imp 475 3
imp 476 3
all 477
imp 478 3
imp 479 3
all 480
imp 481 3
imp 424 167
all 483
all 484
= 172 430
imp 486 3
all 487
imp 488 3
+ 435 8
= 22 490
imp 491 3
all 492
imp 493 3
imp 494 3
imp 489 495
imp 496 3
imp 497 3
imp 485 498
imp 499 3
imp 500 3
imp 31 501
imp 502 3
imp 503 3
all 504
imp 505 3
imp 506 3
all 507
imp 508 3
imp 509 199
imp 482 510
imp 455 511
imp 10 512
imp 7 513
imp 4 514
all 515
all 516
all 517
all 518
all 519
all 520
v n11
= 33 522
imp 523 3
all 524
imp 525 3
imp 526 75
all 527
all 528
s 105
* 530 15
s 531
= 80 532
imp 533 3
all 534
imp 535 3
* 13 532
+ 537 0
= 22 538
imp 539 3
all 540
imp 541 3
imp 542 3
imp 536 543
imp 544 3
imp 545 3
imp 529 546
imp 547 3
imp 548 3
imp 31 549
imp 550 3
imp 551 3
all 552
imp 553 3
imp 554 3
all 555
imp 556 3
imp 526 121
all 558
all 559
= 126 532
imp 561 3
all 562
imp 563 3
+ 537 5
= 22 565
imp 566 3
all 567
imp 568 3
imp 569 3
imp 564 570
imp 571 3
imp 572 3
imp 560 573
imp 574 3
imp 575 3
imp 31 576
imp 577 3
imp 578 3
all 579
imp 580 3
imp 581 3
all 582
imp 583 3
imp 526 167
all 585
all 586
= 172 532
imp 588 3
all 589
imp 590 3
+ 537 8
= 22 592
imp 593 3
all 594
imp 595 3
imp 596 3
imp 591 597
imp 598 3
imp 599 3
imp 587 600
imp 601 3
imp 602 3
imp 31 603
imp 604 3
imp 605 3
all 606
imp 607 3
imp 608 3
all 609
imp 610 3
imp 611 199
imp 584 612
imp 557 613
imp 10 614
imp 7 615
imp 4 616
all 617
all 618
all 619
all 620
all 621
all 622
imp 521 623
imp 419 624
all 625
all 626
= 14 15
imp 628 3
all 629
imp 630 3
* 15 13
= 632 22
imp 633 3
all 634
imp 635 3
= 13 11
imp 637 3
= 13 15
imp 638 639
imp 636 640
all 641
imp 642 3
imp 631 643
imp 644 3
* 12 13
+ 646 11
= 15 647
imp 648 3
all 649
imp 650 3
imp 651 623
imp 645 652
all 653
+ 320 13
= 655 15
imp 656 3
all 657
imp 658 3
imp 659 623
all 660
imp 654 661
imp 662 3
imp 627 663
imp 664 3
imp 665 3
imp 414 666
imp 667 3
imp 668 3
imp 312 669
imp 670 3
imp 671 3
imp 211 672
imp 673 3"
noncomputable def certificate : FermatBasicsPA.Peanis.Proof :=
  fermat_basics_pa_table% "z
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
= 7 17
imp 246 89
all 247
imp 248 89
imp 215 249
all 250
all 251
s 142
+ 253 1
v n5
s 255
= 254 256
imp 257 89
all 258
imp 259 89
* 253 5
+ 261 127
= 262 255
* 253 1
+ 264 17
= 265 255
imp 266 219
imp 263 267
imp 260 268
all 269
all 270
all 271
all 272
all 273
all 274
s 127
= 184 276
imp 277 89
all 278
imp 279 89
* 276 1
+ 281 17
= 282 142
imp 283 89
all 284
imp 285 89
imp 286 89
imp 280 287
imp 288 89
= 7 276
imp 290 89
all 291
imp 292 89
+ 281 5
= 294 142
imp 295 89
all 296
imp 297 89
imp 298 89
imp 293 299
imp 300 89
imp 301 119
imp 289 302
all 303
all 304
all 305
all 306
* 183 127
s 308
= 7 309
imp 310 89
all 311
imp 312 89
* 1 309
+ 314 5
= 142 315
imp 316 89
all 317
imp 318 89
imp 319 89
imp 313 320
imp 321 89
* 309 1
+ 323 5
= 324 142
imp 325 89
all 326
imp 327 89
imp 328 89
imp 313 329
imp 330 89
imp 322 331
all 332
all 333
all 334
all 335
* 276 142
s 337
= 184 338
imp 339 89
all 340
imp 341 89
* 1 338
+ 343 17
= 255 344
imp 345 89
all 346
imp 347 89
imp 348 89
imp 342 349
imp 350 89
= 7 338
imp 352 89
all 353
imp 354 89
+ 343 5
= 255 356
imp 357 89
all 358
imp 359 89
imp 360 89
imp 355 361
imp 362 89
imp 363 119
imp 351 364
all 365
all 366
all 367
all 368
all 369
s 51
+ 371 1
* 51 5
s 373
= 372 374
imp 375 89
all 376
imp 377 89
* 1 374
+ 379 51
= 17 380
imp 381 89
all 382
imp 383 89
imp 384 89
imp 378 385
imp 386 89
= 184 0
imp 388 89
all 389
imp 390 89
v n6
* 5 392
s 393
+ 394 1
s 183
* 396 127
s 397
= 395 398
imp 399 89
all 400
imp 401 89
* 1 398
+ 403 393
= 142 404
imp 405 89
all 406
imp 407 89
imp 408 89
imp 402 409
imp 410 89
imp 322 411
imp 391 412
all 413
all 414
+ 276 1
= 416 374
imp 417 89
all 418
imp 419 89
+ 379 127
= 17 421
imp 422 89
all 423
imp 424 89
imp 425 89
imp 420 426
imp 427 89
imp 428 89
imp 415 429
imp 430 89
imp 431 89
imp 387 432
imp 433 89
imp 434 89
all 435
imp 436 89
imp 437 89
all 438
imp 439 89
= 1 51
imp 440 441
all 442
all 443
= 255 0
imp 445 89
= 142 0
imp 447 89
= 127 0
imp 449 89
v n10
* 5 451
s 452
+ 453 1
= 454 398
imp 455 89
all 456
imp 457 89
+ 403 452
= 142 459
imp 460 89
all 461
imp 462 89
imp 463 89
imp 458 464
imp 465 89
imp 322 466
imp 391 467
all 468
all 469
+ 256 1
= 471 374
imp 472 89
all 473
imp 474 89
+ 379 255
= 17 476
imp 477 89
all 478
imp 479 89
imp 480 89
imp 475 481
imp 482 89
imp 483 89
imp 470 484
imp 485 89
imp 486 89
imp 387 487
imp 488 89
imp 489 89
all 490
imp 491 89
imp 492 89
all 493
imp 494 89
v n9
* 5 496
s 497
+ 498 1
= 499 398
imp 500 89
all 501
imp 502 89
+ 403 497
= 142 504
imp 505 89
all 506
imp 507 89
imp 508 89
imp 503 509
imp 510 89
imp 322 511
imp 391 512
all 513
all 514
= 254 374
imp 516 89
all 517
imp 518 89
+ 379 142
= 17 520
imp 521 89
all 522
imp 523 89
imp 524 89
imp 519 525
imp 526 89
imp 527 89
imp 515 528
imp 529 89
imp 530 89
imp 387 531
imp 532 89
imp 533 89
all 534
imp 535 89
imp 536 89
all 537
imp 538 89
v n8
* 5 540
s 541
+ 542 1
= 543 398
imp 544 89
all 545
imp 546 89
+ 403 541
= 142 548
imp 549 89
all 550
imp 551 89
imp 552 89
imp 547 553
imp 554 89
imp 322 555
imp 391 556
all 557
all 558
imp 559 429
imp 560 89
imp 561 89
imp 387 562
imp 563 89
imp 564 89
all 565
imp 566 89
imp 567 89
all 568
imp 569 89
= 18 1
imp 571 89
imp 570 572
imp 539 573
imp 495 574
imp 450 575
imp 448 576
imp 446 577
all 578
all 579
all 580
all 581
all 582
all 583
+ 51 1
= 585 6
imp 586 89
all 587
imp 588 89
all 589
= 585 17
imp 591 89
all 592
imp 593 89
= 585 5
imp 595 89
all 596
imp 597 89
= 585 69
imp 599 89
all 600
imp 601 89
imp 598 602
imp 594 603
all 604
all 605
* 127 1
= 607 17
imp 608 89
all 609
imp 610 89
= 607 69
imp 612 89
all 613
imp 614 89
imp 611 615
all 616
all 617
all 618
imp 188 123
all 620
all 621
= 25 69
imp 623 89
all 624
imp 625 89
imp 598 626
all 627
all 628
= 8 127
imp 630 89
all 631
imp 632 89
= 59 17
imp 634 89
all 635
imp 636 89
imp 633 637
imp 598 638
all 639
imp 136 89
imp 640 641
imp 642 89
imp 643 89
imp 598 644
imp 645 89
imp 646 89
all 647
imp 648 89
all 649
all 650
= 294 17
imp 652 89
all 653
imp 654 89
imp 655 89
imp 293 656
imp 657 89
imp 658 89
all 659
imp 660 89
all 661
all 662
imp 331 322
all 664
all 665
all 666
all 667
imp 322 89
all 669
imp 670 89
all 671
all 672
all 673
imp 598 212
all 675
* 5 5
* 5 677
s 678
= 58 679
imp 680 89
all 681
imp 682 89
imp 598 683
all 684
* 127 17
* 686 59
* 163 70
= 687 688
all 689
all 690
all 691
all 692
= 585 142
imp 694 89
all 695
imp 696 89
= 8 142
imp 698 89
all 699
imp 700 89
= 59 255
imp 702 89
all 703
imp 704 89
imp 701 705
imp 598 706
all 707
= 25 127
imp 709 89
all 710
imp 711 89
* 183 255
s 713
* 714 5
* 276 255
s 716
* 717 1
s 718
= 715 719
imp 720 89
all 721
imp 722 89
imp 723 89
all 724
imp 725 89
imp 249 726
imp 712 727
imp 708 728
imp 697 729
all 730
all 731
all 732
all 733
s 70
* 5 735
+ 736 1
* 17 737
s 738
s 69
* 740 735
= 739 741
all 742
all 743
all 744
= 59 127
imp 746 89
all 747
imp 748 89
imp 219 749
imp 598 750
all 751
= 7 127
imp 753 89
all 754
imp 755 89
* 6 142
s 757
* 758 1
* 338 17
s 760
= 759 761
imp 762 89
all 763
imp 764 89
imp 756 765
all 766
imp 767 89
all 768
imp 769 89
imp 752 770
imp 594 771
all 772
all 773
s 281
+ 686 5
* 775 776
+ 17 777
* 1 776
+ 779 17
* 780 276
+ 781 5
= 778 782
all 783
all 784
all 785
all 786
* 338 1
= 788 5
imp 789 89
all 790
imp 791 89
+ 255 5
= 793 344
imp 794 89
all 795
imp 796 89
imp 797 89
imp 342 798
imp 799 89
imp 792 800
imp 351 801
all 802
all 803
all 804
all 805
all 806
= 585 127
imp 808 89
all 809
imp 810 89
= 59 142
imp 812 89
all 813
imp 814 89
imp 633 815
imp 598 816
all 817
= 5 344
imp 819 89
all 820
imp 821 89
imp 822 89
imp 342 823
imp 824 89
= 184 255
imp 826 89
all 827
imp 828 89
* 183 392
s 830
= 7 831
imp 832 89
all 833
imp 834 89
v n7
* 1 831
+ 837 5
= 836 838
imp 839 89
all 840
imp 841 89
imp 842 89
imp 835 843
imp 844 89
= 127 838
imp 846 89
all 847
imp 848 89
imp 849 89
imp 835 850
imp 851 89
imp 845 852
imp 829 853
all 854
all 855
imp 856 89
imp 825 857
imp 858 89
imp 859 89
all 860
imp 861 89
imp 633 862
imp 818 863
imp 811 864
all 865
all 866
all 867
all 868
imp 322 701
all 870
all 871
all 872
all 873
= 143 5
imp 875 89
all 876
imp 877 89
* 183 142
s 879
= 7 880
imp 881 89
all 882
imp 883 89
* 1 880
+ 885 5
= 127 886
imp 887 89
all 888
imp 889 89
imp 890 89
imp 884 891
imp 892 89
imp 845 893
imp 829 894
all 895
all 896
imp 897 89
all 898
imp 899 89
imp 878 900
imp 640 901
imp 598 902
all 903
all 904
all 905
all 906
s 261
= 416 908
imp 909 89
all 910
imp 911 89
* 1 908
+ 913 127
= 17 914
imp 915 89
all 916
imp 917 89
imp 918 89
imp 912 919
imp 920 89
= 184 392
imp 922 89
all 923
imp 924 89
* 183 836
s 926
= 7 927
imp 928 89
all 929
imp 930 89
* 1 927
+ 932 5
= 540 933
imp 934 89
all 935
imp 936 89
imp 937 89
imp 931 938
imp 939 89
imp 940 322
imp 925 941
all 942
all 943
imp 944 89
imp 921 945
imp 946 89
imp 947 89
all 948
imp 949 89
imp 950 89
all 951
imp 952 89
all 953
all 954
all 955
all 956
* 183 540
s 958
= 7 959
imp 960 89
all 961
imp 962 89
* 1 959
+ 964 5
= 496 965
imp 966 89
all 967
imp 968 89
imp 969 89
imp 963 970
imp 971 89
imp 972 845
imp 829 973
all 974
all 975
= 184 127
imp 977 89
all 978
imp 979 89
= 255 886
imp 981 89
all 982
imp 983 89
imp 984 89
imp 884 985
imp 986 89
imp 987 845
imp 980 988
imp 976 989
all 990
all 991
all 992
all 993
all 994
all 995
all 996
* 5 836
s 998
+ 999 1
= 1000 398
imp 1001 89
all 1002
imp 1003 89
+ 403 998
= 142 1005
imp 1006 89
all 1007
imp 1008 89
imp 1009 89
imp 1004 1010
imp 1011 89
imp 322 1012
imp 925 1013
all 1014
all 1015
imp 921 89
imp 1016 1017
imp 1018 89
imp 1019 89
imp 387 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
imp 1025 89
all 1026
imp 1027 89
s 392
= 184 1029
imp 1030 89
all 1031
imp 1032 89
imp 1033 1013
all 1034
all 1035
* 127 255
s 1037
+ 1038 1
s 253
* 1040 5
s 1041
= 1039 1042
imp 1043 89
all 1044
imp 1045 89
* 1 1042
+ 1047 1037
= 17 1048
imp 1049 89
all 1050
imp 1051 89
imp 1052 89
imp 1046 1053
imp 1054 89
imp 1055 89
imp 1036 1056
imp 1057 89
imp 1058 89
imp 387 1059
imp 1060 89
imp 1061 89
all 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1028 1067
all 1068
all 1069
all 1070
* 5 255
s 1072
+ 1073 1
= 1074 398
imp 1075 89
all 1076
imp 1077 89
+ 403 1072
= 142 1079
imp 1080 89
all 1081
imp 1082 89
imp 1083 89
imp 1078 1084
imp 1085 89
imp 322 1086
imp 391 1087
all 1088
all 1089
imp 387 89
imp 1090 1091
imp 1092 89
imp 1093 89
imp 387 1094
imp 1095 89
imp 1096 89
all 1097
imp 1098 89
imp 1099 89
all 1100
imp 1101 89
all 1102
= 184 51
imp 1104 89
all 1105
imp 1106 89
imp 1107 1087
all 1108
all 1109
* 371 5
s 1111
= 416 1112
imp 1113 89
all 1114
imp 1115 89
* 1 1112
+ 1117 127
= 17 1118
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
imp 1116 1123
imp 1124 89
imp 1125 89
imp 1110 1126
imp 1127 89
imp 1128 89
imp 387 1129
imp 1130 89
imp 1131 89
all 1132
imp 1133 89
imp 1134 89
all 1135
imp 1136 89
all 1137
imp 1107 467
all 1139
all 1140
= 471 1112
imp 1142 89
all 1143
imp 1144 89
+ 1117 255
= 17 1146
imp 1147 89
all 1148
imp 1149 89
imp 1150 89
imp 1145 1151
imp 1152 89
imp 1153 89
imp 1141 1154
imp 1155 89
imp 1156 89
imp 387 1157
imp 1158 89
imp 1159 89
all 1160
imp 1161 89
imp 1162 89
all 1163
imp 1164 89
imp 1107 512
all 1166
all 1167
= 254 1112
imp 1169 89
all 1170
imp 1171 89
+ 1117 142
= 17 1173
imp 1174 89
all 1175
imp 1176 89
imp 1177 89
imp 1172 1178
imp 1179 89
imp 1180 89
imp 1168 1181
imp 1182 89
imp 1183 89
imp 387 1184
imp 1185 89
imp 1186 89
all 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
imp 1107 556
all 1193
all 1194
imp 1195 1126
imp 1196 89
imp 1197 89
imp 387 1198
imp 1199 89
imp 1200 89
all 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
imp 1206 572
imp 1192 1207
imp 1165 1208
imp 450 1209
imp 448 1210
imp 446 1211
all 1212
all 1213
all 1214
all 1215
all 1216
all 1217
imp 1218 89
= 184 371
imp 1220 89
all 1221
imp 1222 89
imp 1223 1087
all 1224
all 1225
* 127 127
s 1227
+ 1228 1
s 371
* 1230 5
s 1231
= 1229 1232
imp 1233 89
all 1234
imp 1235 89
* 1 1232
+ 1237 1227
= 17 1238
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
imp 1236 1243
imp 1244 89
imp 1245 89
imp 1226 1246
imp 1247 89
imp 1248 89
imp 387 1249
imp 1250 89
imp 1251 89
all 1252
imp 1253 89
imp 1254 89
all 1255
imp 1256 89
all 1257
imp 1223 467
all 1259
all 1260
= 471 1232
imp 1262 89
all 1263
imp 1264 89
+ 1237 255
= 17 1266
imp 1267 89
all 1268
imp 1269 89
imp 1270 89
imp 1265 1271
imp 1272 89
imp 1273 89
imp 1261 1274
imp 1275 89
imp 1276 89
imp 387 1277
imp 1278 89
imp 1279 89
all 1280
imp 1281 89
imp 1282 89
all 1283
imp 1284 89
imp 1223 512
all 1286
all 1287
= 254 1232
imp 1289 89
all 1290
imp 1291 89
+ 1237 142
= 17 1293
imp 1294 89
all 1295
imp 1296 89
imp 1297 89
imp 1292 1298
imp 1299 89
imp 1300 89
imp 1288 1301
imp 1302 89
imp 1303 89
imp 387 1304
imp 1305 89
imp 1306 89
all 1307
imp 1308 89
imp 1309 89
all 1310
imp 1311 89
imp 1223 556
all 1313
all 1314
= 416 1232
imp 1316 89
all 1317
imp 1318 89
+ 1237 127
= 17 1320
imp 1321 89
all 1322
imp 1323 89
imp 1324 89
imp 1319 1325
imp 1326 89
imp 1327 89
imp 1315 1328
imp 1329 89
imp 1330 89
imp 387 1331
imp 1332 89
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
all 1337
imp 1338 89
imp 1339 572
imp 1312 1340
imp 1285 1341
imp 450 1342
imp 448 1343
imp 446 1344
all 1345
all 1346
all 1347
all 1348
all 1349
all 1350
imp 1351 89
imp 1028 89
all 1353
imp 1354 89
all 1355
all 1356
= 416 1042
imp 1358 89
all 1359
imp 1360 89
+ 1047 127
= 17 1362
imp 1363 89
all 1364
imp 1365 89
imp 1366 89
imp 1361 1367
imp 1368 89
imp 1369 89
imp 1036 1370
imp 1371 89
imp 1372 89
imp 387 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
imp 1378 89
all 1379
imp 1380 89
= 184 836
imp 1382 89
all 1383
imp 1384 89
imp 1385 556
all 1386
all 1387
* 256 5
s 1389
= 416 1390
imp 1391 89
all 1392
imp 1393 89
* 1 1390
+ 1395 127
= 17 1396
imp 1397 89
all 1398
imp 1399 89
imp 1400 89
imp 1394 1401
imp 1402 89
imp 1403 89
imp 1388 1404
imp 1405 89
imp 1406 89
imp 387 1407
imp 1408 89
imp 1409 89
all 1410
imp 1411 89
imp 1412 89
all 1413
imp 1414 89
* 1 127
= 5 1416
imp 1417 89
imp 1415 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 1381 1423
all 1424
all 1425
all 1426
imp 1028 598
all 1428
all 1429
imp 598 1430
all 1431
= 254 1390
imp 1433 89
all 1434
imp 1435 89
+ 1395 142
= 17 1437
imp 1438 89
all 1439
imp 1440 89
imp 1441 89
imp 1436 1442
imp 1443 89
imp 1444 89
imp 1388 1445
imp 1446 89
imp 1447 89
imp 387 1448
imp 1449 89
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
all 1454
imp 1455 89
imp 1415 119
imp 1456 1457
all 1458
all 1459
all 1460
all 1461
imp 925 512
all 1463
all 1464
imp 1465 1017
imp 1466 89
imp 1467 89
imp 387 1468
imp 1469 89
imp 1470 89
all 1471
imp 1472 89
imp 1473 89
all 1474
imp 1475 89
+ 540 392
= 184 1477
imp 1478 89
all 1479
imp 1480 89
imp 1481 512
all 1482
all 1483
* 255 127
s 1485
+ 1486 1
+ 392 142
s 1488
* 1489 5
s 1490
= 1487 1491
imp 1492 89
all 1493
imp 1494 89
* 1 1491
+ 1496 1485
= 17 1497
imp 1498 89
all 1499
imp 1500 89
imp 1501 89
imp 1495 1502
imp 1503 89
imp 1504 89
imp 1484 1505
imp 1506 89
imp 1507 89
imp 387 1508
imp 1509 89
imp 1510 89
all 1511
imp 1512 89
imp 1513 89
all 1514
imp 1515 89
imp 1476 1516
all 1517
all 1518
imp 1028 1519
all 1520
all 1521
all 1522
* 540 392
= 184 1524
imp 1525 89
all 1526
imp 1527 89
imp 1528 512
all 1529
all 1530
* 392 142
s 1532
* 1533 5
s 1534
= 416 1535
imp 1536 89
all 1537
imp 1538 89
* 1 1535
+ 1540 127
= 17 1541
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
imp 1539 1546
imp 1547 89
imp 1548 89
imp 1531 1549
imp 1550 89
imp 1551 89
imp 387 1552
imp 1553 89
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
all 1558
imp 1559 89
imp 1028 1560
all 1561
all 1562
imp 1028 1563
all 1564
all 1565
all 1566
= 70 5
imp 1568 89
all 1569
imp 1570 89
v n12
= 184 1572
imp 1573 89
all 1574
imp 1575 89
imp 1576 467
all 1577
all 1578
s 451
* 1580 5
s 1581
= 471 1582
imp 1583 89
all 1584
imp 1585 89
* 1 1582
+ 1587 255
= 17 1588
imp 1589 89
all 1590
imp 1591 89
imp 1592 89
imp 1586 1593
imp 1594 89
imp 1595 89
imp 1579 1596
imp 1597 89
imp 1598 89
imp 387 1599
imp 1600 89
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
all 1605
imp 1606 89
imp 1576 512
all 1608
all 1609
= 254 1582
imp 1611 89
all 1612
imp 1613 89
+ 1587 142
= 17 1615
imp 1616 89
all 1617
imp 1618 89
imp 1619 89
imp 1614 1620
imp 1621 89
imp 1622 89
imp 1610 1623
imp 1624 89
imp 1625 89
imp 387 1626
imp 1627 89
imp 1628 89
all 1629
imp 1630 89
imp 1631 89
all 1632
imp 1633 89
imp 1576 556
all 1635
all 1636
= 416 1582
imp 1638 89
all 1639
imp 1640 89
+ 1587 127
= 17 1642
imp 1643 89
all 1644
imp 1645 89
imp 1646 89
imp 1641 1647
imp 1648 89
imp 1649 89
imp 1637 1650
imp 1651 89
imp 1652 89
imp 387 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
all 1659
imp 1660 89
imp 1661 572
imp 1634 1662
imp 1607 1663
imp 450 1664
imp 448 1665
imp 446 1666
all 1667
all 1668
all 1669
all 1670
all 1671
all 1672
v n11
= 184 1674
imp 1675 89
all 1676
imp 1677 89
imp 1678 467
all 1679
all 1680
s 496
* 1682 5
s 1683
= 471 1684
imp 1685 89
all 1686
imp 1687 89
* 1 1684
+ 1689 255
= 17 1690
imp 1691 89
all 1692
imp 1693 89
imp 1694 89
imp 1688 1695
imp 1696 89
imp 1697 89
imp 1681 1698
imp 1699 89
imp 1700 89
imp 387 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
imp 1678 512
all 1710
all 1711
= 254 1684
imp 1713 89
all 1714
imp 1715 89
+ 1689 142
= 17 1717
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
imp 1716 1722
imp 1723 89
imp 1724 89
imp 1712 1725
imp 1726 89
imp 1727 89
imp 387 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
all 1734
imp 1735 89
imp 1678 556
all 1737
all 1738
= 416 1684
imp 1740 89
all 1741
imp 1742 89
+ 1689 127
= 17 1744
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
imp 1743 1749
imp 1750 89
imp 1751 89
imp 1739 1752
imp 1753 89
imp 1754 89
imp 387 1755
imp 1756 89
imp 1757 89
all 1758
imp 1759 89
imp 1760 89
all 1761
imp 1762 89
imp 1763 572
imp 1736 1764
imp 1709 1765
imp 450 1766
imp 448 1767
imp 446 1768
all 1769
all 1770
all 1771
all 1772
all 1773
all 1774
imp 1673 1775
imp 1571 1776
all 1777
all 1778
= 372 5
imp 1780 89
all 1781
imp 1782 89
imp 441 89
= 1 5
imp 1784 1785
imp 637 1786
all 1787
imp 1788 89
imp 1783 1789
imp 1790 89
imp 1791 89
imp 1785 89
imp 1793 89
imp 1784 1794
imp 1795 89
imp 1796 89
imp 637 1797
imp 1798 89
imp 1799 89
all 1800
imp 1801 89
imp 1792 1802
imp 1783 1803
all 1804
= 48 5
imp 1806 89
all 1807
imp 1808 89
imp 1809 206
all 1810
= 5 0
imp 1812 89
imp 207 1813
imp 1571 1814
all 1815
all 1816
imp 207 123
imp 1571 1818
all 1819
all 1820
imp 249 89
imp 1783 1822
imp 1823 89
imp 1824 89
imp 637 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
imp 1792 1830
imp 1783 1831
all 1832
= 607 5
imp 1834 89
all 1835
imp 1836 89
imp 1571 1837
imp 611 1838
all 1839
all 1840
all 1841
* 0 0
+ 1843 1
= 1844 0
imp 1845 89
all 1846
imp 1847 89
* 51 51
= 585 1849
imp 1850 89
all 1851
imp 1852 89
imp 1853 89
imp 1848 1854
imp 1855 89
imp 201 89
imp 1857 219
all 1858
all 1859
s 677
+ 1861 1
* 6 6
= 1862 1863
imp 1864 89
all 1865
imp 1866 89
all 1867
+ 677 1
= 1869 677
imp 1870 89
all 1871
imp 1872 89
imp 1867 89
imp 1873 1874
imp 1875 89
all 1876
= 1869 17
imp 1878 89
all 1879
imp 1880 89
= 184 1863
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
imp 1881 1886
imp 1887 89
= 1869 276
imp 1889 89
all 1890
imp 1891 89
s 276
+ 1893 1
= 1894 1863
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
imp 1892 1899
imp 1900 89
imp 1901 89
all 1902
imp 1903 89
imp 1888 1904
all 1905
all 1906
imp 1888 89
all 1908
imp 1909 89
all 1910
= 5 51
imp 1912 89
imp 202 1792
imp 1913 1914
imp 1571 1915
all 1916
all 1917
= 372 17
imp 1919 89
all 1920
imp 1921 89
imp 201 1792
imp 1922 1923
imp 1571 1924
all 1925
all 1926
= 254 127
imp 1928 89
all 1929
imp 1930 89
s 161
+ 1932 1
= 1933 163
imp 1934 89
all 1935
imp 1936 89
imp 123 1937
imp 594 1938
imp 1931 1939
all 1940
all 1941
all 1942
all 1943
= 7 677
imp 1945 89
all 1946
imp 1947 89
imp 1783 1948
all 1949
imp 1888 249
imp 1922 1951
all 1952
all 1953
all 1951
imp 1783 1955
all 1956
* 17 17
+ 1958 1
= 1959 127
imp 1960 89
all 1961
imp 1962 89
= 1869 127
imp 1964 89
all 1965
imp 1966 89
= 416 1863
imp 1968 89
all 1969
imp 1970 89
imp 1971 89
imp 1967 1972
imp 1973 89
imp 1974 123
imp 1963 1975
all 1976
all 1977
all 1978
all 1975
imp 637 89
imp 1980 1981
imp 1783 1982
all 1983
imp 1984 89
imp 1783 1985
imp 1986 89
imp 1791 1987
imp 1987 1791
imp 1989 89
imp 1988 1990
imp 1991 89
all 1992
imp 749 89
imp 219 1994
imp 1783 1995
all 1996
= 1 17
imp 1784 1998
imp 749 1999
all 2000
imp 2001 89
imp 1922 2002
imp 2003 89
imp 1997 2004
imp 1885 2005
imp 1922 2006
all 2007
all 2008
= 372 371
imp 2010 89
all 2011
imp 2012 89
= 59 371
imp 2014 89
all 2015
imp 2016 89
= 1 371
imp 1784 2018
imp 2017 2019
all 2020
imp 2021 89
imp 2013 2022
imp 2023 89
imp 1791 1981
imp 2025 89
imp 2026 89
all 2027
imp 2028 89
imp 1784 2029
all 2030
+ 69 1
= 2032 127
imp 2033 89
imp 756 2034
imp 2035 89
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
imp 598 2042
all 2043
all 2044
= 17 0
imp 2046 1812
= 7 142
imp 2048 89
all 2049
imp 2050 89
+ 686 1
= 2052 142
imp 2053 89
imp 2051 2054
imp 2055 89
imp 2056 89
all 2057
imp 2058 89
imp 811 2059
imp 2060 89
imp 2047 2061
imp 2062 89
imp 2036 2063
all 2064
all 2065
all 2066
all 2067
imp 1812 206
imp 594 2039
imp 2070 89
imp 2069 2071
imp 2072 89
imp 2073 89
all 2074
imp 2075 89
all 2076
all 2077
= 1 127
imp 2046 2079
+ 607 5
= 2081 142
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
imp 756 2086
imp 2087 89
imp 811 2088
imp 2089 89
imp 2080 2090
imp 2091 89
imp 2036 2092
all 2093
all 2094
all 2095
all 2096
imp 1812 1998
+ 70 5
= 2099 127
imp 2100 89
all 2101
imp 2102 89
imp 2103 89
imp 249 2104
imp 2105 89
imp 594 2106
imp 2107 89
imp 2098 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
all 2113
all 2114
= 371 0
imp 2116 1785
= 585 371
imp 2118 89
all 2119
imp 2120 89
= 7 371
imp 2122 89
all 2123
imp 2124 89
* 371 1
+ 2126 5
= 2127 17
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
imp 2125 2132
imp 2133 89
imp 2121 2134
imp 2135 89
imp 2117 2136
imp 2137 89
imp 207 441
imp 2138 2139
all 2140
all 2141
+ 1 1
= 5 2143
imp 2144 89
all 2145
imp 2146 89
= 2126 5
imp 2148 89
all 2149
imp 2150 89
imp 2147 2151
imp 2151 2147
imp 2153 89
imp 2152 2154
imp 2155 89
all 2156
imp 231 89
all 2158
imp 2159 89
imp 2160 206
all 2161
= 607 18
imp 2163 89
all 2164
imp 2165 89
imp 2166 1837
imp 611 2167
all 2168
all 2169
all 2170
imp 2166 611
imp 1837 2172
all 2173
all 2174
all 2175
+ 17 163
+ 0 607
= 2177 2178
imp 2179 89
all 2180
imp 2181 89
imp 2182 89
all 2183
imp 2184 89
imp 2185 1571
all 2186
all 2187
* 142 5
+ 127 2189
* 142 1
+ 17 2191
= 2190 2192
imp 2193 89
all 2194
imp 2195 89
imp 2196 89
all 2197
imp 2198 89
+ 17 2189
+ 127 2191
= 2200 2201
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
all 2206
imp 2207 89
imp 2199 2208
all 2209
all 2210
all 2211
= 416 255
imp 2213 89
all 2214
imp 2215 89
* 142 127
+ 2217 17
= 2218 255
imp 2219 89
imp 2216 2220
imp 2221 89
= 7 255
imp 2223 89
all 2224
imp 2225 89
+ 2189 1
= 2227 255
imp 2228 89
imp 2226 2229
imp 2230 89
= 127 5
= 17 1
imp 2233 89
imp 2232 2234
imp 2235 89
imp 2231 2236
imp 2222 2237
all 2238
all 2239
all 2240
all 2241
all 2242
all 2243
imp 2092 2036
imp 2063 2245
imp 811 2246
all 2247
all 2248
all 2249
all 2250
imp 2092 2033
imp 2063 2252
all 2253
all 2254
all 2255
all 2256
+ 142 607
= 2177 2258
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
all 2263
imp 2264 89
imp 2110 2265
all 2266
all 2267
all 2268
+ 17 142
* 255 5
+ 2270 2271
+ 17 127
* 255 1
+ 2273 2274
= 2272 2275
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
+ 142 2271
+ 127 2274
= 2283 2284
imp 2285 89
all 2286
imp 2287 89
imp 2288 89
all 2289
imp 2290 89
imp 2282 2291
all 2292
all 2293
all 2294
all 2295
imp 2291 2282
all 2297
all 2298
all 2299
all 2300
imp 1571 2185
all 2302
all 2303
+ 127 17
+ 2305 2191
= 2190 2306
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
all 2311
imp 2312 89
imp 2313 1837
imp 1837 2313
imp 2315 89
imp 2314 2316
imp 2317 89
all 2318
all 2319
all 2320
+ 2273 1
= 2322 5
imp 2323 89
all 2324
imp 2325 89
imp 201 2326
imp 2199 2327
all 2328
all 2329
all 2330
+ 5 127
= 184 2332
imp 2333 89
all 2334
imp 2335 89
imp 2336 123
imp 2199 2337
all 2338
all 2339
all 2340
imp 756 119
imp 980 2342
imp 2199 2343
all 2344
all 2345
all 2346
+ 127 2271
+ 17 2274
= 2348 2349
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
all 2354
imp 2355 89
= 2283 2349
imp 2357 89
all 2358
imp 2359 89
imp 2360 89
all 2361
imp 2362 89
imp 2356 2363
imp 2291 2364
all 2365
all 2366
all 2367
all 2368
+ 17 607
= 2177 2370
imp 2371 89
all 2372
imp 2373 89
imp 2374 89
all 2375
imp 2376 89
all 2377
all 2378
* 0 5
+ 127 2380
+ 17 48
= 2381 2382
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
imp 2389 119
imp 119 2389
imp 2391 89
imp 2390 2392
imp 2393 89
all 2394
all 2395
= 5 127
imp 447 2397
= 585 255
imp 2399 89
all 2400
imp 2401 89
+ 2274 17
= 2403 142
imp 2404 89
all 2405
imp 2406 89
imp 2407 89
imp 829 2408
imp 2409 89
imp 2402 2410
imp 2411 89
imp 2398 2412
imp 2413 89
imp 447 1998
+ 2274 5
= 2416 127
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
imp 2226 2421
imp 2422 89
imp 2402 2423
imp 2424 89
imp 2415 2425
imp 2426 89
* 392 5
+ 255 2428
* 392 1
+ 142 2430
= 2429 2431
imp 2432 89
all 2433
imp 2434 89
imp 2435 89
all 2436
imp 2437 89
imp 2438 119
imp 119 2438
imp 2440 89
imp 2439 2441
imp 2442 89
imp 2427 2443
imp 2414 2444
all 2445
all 2446
all 2447
all 2448
all 2449
imp 2046 2397
+ 607 17
= 2452 142
imp 2453 89
all 2454
imp 2455 89
imp 2456 89
imp 980 2457
imp 2458 89
imp 811 2459
imp 2460 89
imp 2451 2461
imp 2462 89
imp 2092 119
imp 2463 2464
all 2465
all 2466
all 2467
all 2468
= 2099 0
imp 2470 89
all 2471
imp 2472 89
imp 2473 89
imp 249 2474
imp 2475 89
imp 594 2476
imp 2477 89
imp 2069 2478
imp 2479 89
imp 2480 206
all 2481
all 2482
= 70 127
imp 2484 89
all 2485
imp 2486 89
imp 206 2487
imp 2487 206
imp 2489 89
imp 2488 2490
imp 2491 89
imp 2110 2492
all 2493
all 2494
all 2495
+ 142 69
+ 127 70
= 2497 2498
imp 2499 89
all 2500
imp 2501 89
imp 2502 89
all 2503
imp 2504 89
imp 1812 2079
= 2099 142
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
imp 249 2511
imp 2512 89
imp 594 2513
imp 2514 89
imp 2506 2515
imp 2516 89
imp 2517 1998
all 2518
imp 201 2519
imp 2505 2520
all 2521
all 2522
all 2523
imp 2138 206
all 2525
imp 2147 2526
imp 2526 2147
imp 2528 89
imp 2527 2529
imp 2530 89
all 2531
imp 2147 89
imp 2138 441
all 2534
imp 2533 2535
imp 2535 2533
imp 2537 89
imp 2536 2538
imp 2539 89
all 2540
+ 1111 51
= 2126 2542
imp 2543 89
all 2544
all 2545
imp 2545 89
imp 2547 89
all 2548
= 2542 2143
imp 2550 89
all 2551
imp 2552 89
imp 2553 89
all 2554
+ 2126 51
= 5 2556
imp 2557 89
all 2558
imp 2559 89
imp 2533 2560
imp 2560 2533
imp 2562 89
imp 2561 2563
imp 2564 89
all 2565
imp 2151 89
imp 2560 2567
all 2568
= 17 2556
imp 2570 89
all 2571
imp 2572 89
imp 1571 2573
imp 2560 2574
all 2575
all 2576
imp 2018 89
imp 2578 2560
imp 1791 2579
all 2580
+ 1230 1
= 2582 5
imp 2583 89
all 2584
imp 2585 89
s 1230
* 2587 1
= 2588 5
imp 2589 89
all 2590
imp 2591 89
imp 2592 89
imp 2560 89
imp 637 2594
imp 2595 89
imp 2596 89
imp 1791 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 2593 2602
imp 2586 2603
all 2604
* 1 1
= 2606 0
imp 2607 89
imp 207 2608
all 2609
imp 2607 206
all 2611
+ 677 2606
= 2613 1843
imp 1812 207
imp 2615 89
imp 2614 2616
all 2617
all 2618
imp 2046 89
* 1958 1958
* 677 677
+ 2621 2622
= 2623 2606
imp 2624 207
imp 2620 2625
all 2626
all 2627
all 2628
imp 749 1981
imp 1791 2630
all 2631
imp 637 441
imp 749 2633
all 2634
imp 2632 2635
all 2636
all 2637
imp 2635 89
imp 2630 89
imp 2640 89
imp 1791 2641
imp 2642 89
imp 2643 89
all 2644
imp 2645 89
imp 2639 2646
imp 2646 2639
imp 2648 89
imp 2647 2649
imp 2650 89
all 2651
all 2652
imp 637 637
imp 102 2654
all 2655
imp 2656 89
imp 92 2657
imp 2658 89
imp 2659 89
imp 102 2660
imp 2661 89
all 2662
imp 749 637
imp 815 2664
all 2665
imp 2666 89
imp 637 2667
imp 2668 89
imp 2669 89
imp 749 2670
imp 2671 89
imp 815 637
imp 749 2673
all 2674
imp 2675 89
imp 749 2676
imp 2677 89
imp 2678 89
imp 637 2679
imp 2680 89
imp 2672 2681
all 2682
all 2683
all 2684
= 2191 127
imp 2686 89
all 2687
imp 2688 89
imp 2199 2356
imp 2689 2690
all 2691
all 2692
all 2693
all 2694
imp 705 637
imp 815 2696
all 2697
imp 2698 89
imp 815 2699
imp 2700 89
imp 2701 89
imp 749 2702
imp 2703 89
imp 749 2696
all 2705
imp 2706 89
imp 815 2707
imp 2708 89
imp 2709 89
imp 637 2710
imp 2711 89
imp 2704 2712
imp 2291 2713
all 2714
all 2715
all 2716
all 2717
= 5 17
imp 449 2719
= 184 142
imp 2721 89
all 2722
imp 2723 89
+ 2191 17
= 2725 127
imp 2726 89
all 2727
imp 2728 89
imp 2729 89
imp 2724 2730
imp 2731 89
imp 697 2732
imp 2733 89
imp 2720 2734
imp 2735 89
imp 705 2673
all 2737
imp 2738 89
imp 749 2739
imp 2740 89
imp 2741 89
imp 815 2742
imp 2743 89
imp 2712 2744
imp 2736 2745
all 2746
all 2747
all 2748
all 2749
imp 2672 89
all 2751
imp 2752 89
imp 712 2753
all 2754
all 2755
all 2756
all 2753
all 2758
* 686 1
= 2760 163
imp 2761 89
all 2762
imp 2763 89
imp 1571 2764
all 2765
all 2766
all 2767
imp 2764 1571
imp 2620 2769
all 2770
all 2771
all 2772
= 607 255
imp 2774 89
all 2775
imp 2776 89
= 607 142
imp 2778 89
all 2779
imp 2780 89
= 59 392
imp 2782 89
all 2783
imp 2784 89
imp 705 815
imp 2785 2786
all 2787
imp 2788 89
imp 2781 2789
imp 2790 89
imp 2791 89
imp 2777 2792
imp 2793 89
* 17 255
= 59 2795
imp 2796 89
all 2797
imp 2798 89
* 17 142
= 59 2800
imp 2801 89
all 2802
imp 2803 89
* 17 127
= 59 2805
imp 2806 89
all 2807
imp 2808 89
imp 2804 2809
imp 2799 2810
imp 2794 2811
all 2812
all 2813
all 2814
all 2815
all 2816
imp 119 1571
all 2818
all 2819
= 55 17
imp 2821 89
all 2822
imp 2823 89
= 59 51
imp 2825 89
all 2826
imp 2827 89
imp 637 2828
imp 749 2829
all 2830
imp 2831 89
imp 97 2832
imp 2833 89
imp 2834 89
imp 2824 2835
imp 2836 89
imp 2635 2837
all 2838
all 2839
imp 749 441
imp 637 2841
all 2842
= 59 686
imp 2844 89
all 2845
imp 2846 89
imp 2847 749
imp 749 2847
imp 2849 89
imp 2848 2850
imp 2851 89
imp 2843 2852
all 2853
all 2854
all 2855
imp 815 441
imp 637 2857
all 2858
imp 2847 637
imp 637 2847
imp 2861 89
imp 2860 2862
imp 2863 89
imp 2859 2864
all 2865
all 2866
all 2867
* 1958 1
= 2869 677
imp 2870 89
all 2871
imp 2872 89
imp 2873 1571
all 2874
all 2875
imp 1837 2166
imp 611 2877
all 2878
all 2879
all 2880
imp 1571 2873
all 2882
all 2883
imp 1791 207
all 2885
imp 1791 1783
all 2887
imp 815 2841
all 2889
imp 2890 89
imp 2051 89
imp 2624 2892
imp 2893 89
imp 2894 89
imp 1813 2895
imp 2896 89
imp 2897 89
imp 2620 2898
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
all 2907
imp 2908 89
imp 2891 2909
imp 2624 2910
imp 1813 2911
imp 2620 2912
all 2913
all 2914
all 2915
imp 2125 2139
all 2917
= 51 1
imp 2116 2919
= 2556 5
imp 2921 89
all 2922
imp 2923 89
imp 2924 89
imp 2013 2925
imp 2926 89
imp 2121 2927
imp 2928 89
imp 2920 2929
imp 2930 89
* 2587 5
+ 1958 2932
+ 51 2588
= 2933 2934
imp 2935 89
all 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
imp 2931 2941
all 2942
= 0 1
imp 2116 2944
+ 2126 0
= 2946 5
imp 2947 89
all 2948
imp 2949 89
imp 2950 89
imp 2121 2951
imp 2952 89
imp 2121 2953
imp 2954 89
imp 2945 2955
imp 2956 89
+ 0 2588
= 2933 2958
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
all 2963
imp 2964 89
imp 2957 2965
all 2966
+ 371 2588
= 2933 2968
imp 2969 89
all 2970
imp 2971 89
imp 2972 89
all 2973
imp 2974 89
imp 2975 89
all 2976
+ 148 2271
+ 2305 2274
= 2978 2979
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
imp 2291 2986
all 2987
all 2988
all 2989
all 2990
+ 127 2428
+ 17 2430
= 2992 2993
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
+ 255 127
+ 3001 2428
+ 148 2430
= 3002 3003
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
imp 3000 3010
imp 2438 3011
all 3012
all 3013
all 3014
all 3015
all 3016
* 142 142
+ 3018 1227
= 3019 1958
imp 705 441
imp 2785 3021
all 3022
= 5 142
imp 2116 3024
+ 2126 17
= 3026 255
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
imp 1223 3031
imp 3032 89
imp 2121 3033
imp 3034 89
imp 3025 3035
imp 3036 89
imp 2116 2079
= 2127 142
imp 3039 89
all 3040
imp 3041 89
imp 3042 89
imp 2125 3043
imp 3044 89
imp 2121 3045
imp 3046 89
imp 3038 3047
imp 3048 89
imp 1812 1784
imp 3050 89
imp 3051 89
imp 1912 207
imp 3053 89
imp 3052 3054
imp 3049 3055
imp 3037 3056
imp 3023 3057
imp 3020 3058
all 3059
all 3060
all 3061
all 3062
all 3063
= 59 1227
imp 3065 89
all 3066
imp 3067 89
= 59 1958
imp 3069 89
all 3070
imp 3071 89
imp 3072 441
imp 3068 3073
all 3074
imp 2635 3075
all 3076
all 3077
+ 161 2271
+ 686 2274
= 3079 3080
imp 3081 89
all 3082
imp 3083 89
imp 3084 89
all 3085
imp 3086 89
imp 2291 3087
all 3088
all 3089
all 3090
all 3091
+ 2800 2271
+ 2805 2274
= 3093 3094
imp 3095 89
all 3096
imp 3097 89
imp 3098 89
all 3099
imp 3100 89
imp 2291 3101
all 3102
all 3103
all 3104
all 3105
+ 1485 2428
+ 161 2430
= 3107 3108
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
imp 3000 3115
imp 2438 3116
all 3117
all 3118
all 3119
all 3120
all 3121
+ 1227 1111
+ 17 2126
= 3123 3124
imp 3125 89
all 3126
imp 3127 89
imp 3128 89
all 3129
imp 3130 89
imp 2138 3131
all 3132
all 3133
= 1 677
imp 2116 3135
= 2127 1958
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
imp 2125 3141
imp 3142 89
imp 2121 3143
imp 3144 89
imp 3136 3145
imp 3146 89
imp 2138 3147
all 3148
all 3149
+ 1227 1958
= 3151 677
= 0 127
imp 2116 3153
= 2946 142
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
imp 2121 3159
imp 3160 89
imp 2121 3161
imp 3162 89
imp 3154 3163
imp 3164 89
= 51 17
imp 2116 3166
= 2556 127
imp 3168 89
all 3169
imp 3170 89
imp 3171 89
imp 2013 3172
imp 3173 89
imp 2121 3174
imp 3175 89
imp 3167 3176
imp 3177 89
imp 3178 2534
imp 3165 3179
imp 3152 3180
all 3181
all 3182
all 3183
all 3184
+ 1958 677
= 3186 2606
imp 2890 2635
imp 3187 3188
all 3189
all 3190
all 3191
s 148
+ 3193 1
= 3194 150
imp 3195 89
all 3196
imp 3197 89
imp 123 3198
imp 1931 3199
all 3200
all 3201
all 3202
all 3203
imp 815 2633
all 3205
imp 2635 3206
imp 611 3207
all 3208
all 3209
all 3210
= 69 2606
= 142 677
= 127 2606
imp 3214 89
imp 3213 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
imp 3212 3223
imp 2890 3224
all 3225
all 3226
all 3227
* 183 183
= 416 3229
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
imp 1963 3234
imp 3235 89
imp 1974 119
imp 3236 3237
all 3238
all 3239
all 3240
= 0 17
imp 2116 3242
= 2946 127
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
imp 2121 3248
imp 3249 89
imp 2121 3250
imp 3251 89
imp 3243 3252
imp 3253 89
= 51 5
imp 2116 3255
= 2556 17
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
imp 2013 3261
imp 3262 89
imp 2121 3263
imp 3264 89
imp 3256 3265
imp 3266 89
* 371 59
= 142 3268
+ 127 2606
= 3270 677
= 17 2613
imp 3272 2639
imp 3273 89
imp 3274 89
imp 3271 3275
imp 3276 89
imp 3277 89
imp 3269 3278
imp 3279 89
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
all 3284
imp 3285 89
imp 3267 3286
imp 3254 3287
imp 2890 3288
imp 3187 3289
all 3290
all 3291
all 3292
+ 677 1958
= 3294 2606
imp 3187 3295
all 3296
all 3297
all 3298
imp 2843 2890
imp 3187 3300
all 3301
all 3302
all 3303
imp 2847 441
imp 815 3305
all 3306
imp 2635 3307
imp 3272 3308
all 3309
all 3310
all 3311
= 0 5
imp 2116 3313
= 2946 17
imp 3315 89
all 3316
imp 3317 89
imp 3318 89
imp 2121 3319
imp 3320 89
imp 2121 3321
imp 3322 89
imp 3314 3323
imp 3324 89
imp 3325 2909
imp 3178 3326
imp 2890 3327
imp 2624 3328
imp 1813 3329
imp 2620 3330
all 3331
all 3332
all 3333
imp 2890 2909
imp 2624 3335
imp 1813 3336
imp 2620 3337
all 3338
all 3339
all 3340
imp 2624 2909
imp 1813 3342
imp 2620 3343
all 3344
all 3345
all 3346
* 2606 2606
+ 2622 3348
= 3349 1958
imp 3350 89
imp 207 3351
imp 1813 3352
all 3353
all 3354
all 3355
imp 2624 89
imp 1813 3357
imp 2620 3358
all 3359
all 3360
all 3361
= 2623 3348
imp 3363 89
imp 1813 3364
imp 2620 3365
all 3366
all 3367
all 3368
= 184 2587
imp 3370 89
all 3371
imp 3372 89
imp 3373 467
all 3374
all 3375
s 2587
* 3377 5
s 3378
= 471 3379
imp 3380 89
all 3381
imp 3382 89
* 1 3379
+ 3384 255
= 17 3385
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
imp 3383 3390
imp 3391 89
imp 3392 89
imp 3376 3393
imp 3394 89
imp 3395 89
imp 387 3396
imp 3397 89
imp 3398 89
all 3399
imp 3400 89
imp 3401 89
all 3402
imp 3403 89
imp 3373 512
all 3405
all 3406
= 254 3379
imp 3408 89
all 3409
imp 3410 89
+ 3384 142
= 17 3412
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
imp 3411 3417
imp 3418 89
imp 3419 89
imp 3407 3420
imp 3421 89
imp 3422 89
imp 387 3423
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
all 3429
imp 3430 89
imp 3373 556
all 3432
all 3433
= 416 3379
imp 3435 89
all 3436
imp 3437 89
+ 3384 127
= 17 3439
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
imp 3438 3444
imp 3445 89
imp 3446 89
imp 3434 3447
imp 3448 89
imp 3449 89
imp 387 3450
imp 3451 89
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
imp 3458 572
imp 3431 3459
imp 3404 3460
imp 450 3461
imp 448 3462
imp 446 3463
all 3464
all 3465
all 3466
all 3467
all 3468
all 3469
imp 2560 1775
imp 1791 3471
all 3472
imp 2586 1775
all 3474
imp 3473 3475
imp 3476 89
imp 1779 3477
imp 3478 89
imp 3479 89
imp 1352 3480
imp 3481 89
imp 3482 89
imp 1219 3483
imp 3484 89
hyp
mp 584 3486 3486
mp 1219 3486 3486
mp 1352 3486 3486
mp 1779 3486 3486
mp 3476 3490 3486
intro 3491
mp 3479 3489 3492
intro 3493
mp 3482 3488 3494
intro 3495
mp 3485 3487 3496
intro 3497
intro 3498
spec 2604 1 3486
mp 2586 3500 3486
mp 2593 3501 3486
spec 1778 1 3486
spec 1777 5 3503
mp 637 3504 3486
spec 3472 1 3486
mp 1791 3506 3486
mp 2560 3507 3486
mp 1775 3505 3508
intro 3509
mp 2560 3486 3486
intro 3511
intro 3512
mp 2595 3486 3513
intro 3514
dne 3515
mp 2560 3510 3516
intro 3517
mp 637 3486 3486
intro 3519
intro 3520
mp 2595 3486 3521
intro 3522
dne 3523
mp 637 3518 3524
intro 3525
mp 2596 3486 3486
intro 3527
intro 3528
mp 2598 3486 3529
intro 3530
dne 3531
mp 2596 3526 3532
intro 3533
mp 1791 3486 3486
intro 3535
intro 3536
mp 2598 3486 3537
intro 3538
dne 3539
mp 1791 3534 3540
intro 3541
mp 2599 3542 3486
mp 1673 3486 3543
intro 3544
gen 3545
mp 2601 3502 3546
intro 3547
dne 3548
mp 1775 3486 3549
intro 3550
imp 3470 1775
imp 2592 3552
spec 1778 2587 3486
spec 3553 1 3554
mp 2592 3555 3486
mp 3470 3556 3486
mp 1775 3486 3557
intro 3558
mp 2593 3551 3559
intro 3560
dne 3561
intro 3562
gen 3563
intro 3564
mp 3476 3499 3565
intro 3566
* 255 255
* 3568 3568
* 3018 3018
+ 3569 3570
* 1227 1227
= 3571 3572
= 392 0
imp 3574 89
* 392 392
* 3576 3576
+ 3577 3569
= 3578 3348
imp 3579 89
imp 446 3580
imp 3575 3581
= 836 0
imp 3583 89
* 836 836
* 3585 3585
+ 3586 2622
= 3587 3348
imp 3588 89
imp 1813 3589
imp 3584 3590
all 3591
spec 3368 255 3486
spec 3592 142 3593
spec 3582 127 3594
mp 446 3595 3486
mp 448 3596 3486
= 3578 1
= 2305 1
s 3577
+ 3600 1
= 3601 3379
imp 3602 89
all 3603
imp 3604 89
+ 3384 3577
= 17 3606
imp 3607 89
all 3608
imp 3609 89
imp 3610 89
imp 3605 3611
imp 3612 89
imp 3613 89
imp 3434 3614
imp 3615 89
imp 3616 89
imp 387 3617
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
imp 3407 3447
imp 3626 89
imp 3627 89
imp 387 3628
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
imp 3636 119
imp 3431 3637
imp 3376 3420
imp 3639 89
imp 3640 89
imp 387 3641
imp 3642 89
imp 3643 89
all 3644
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
imp 3376 3447
imp 3650 89
imp 3651 89
imp 387 3652
imp 3653 89
imp 3654 89
all 3655
imp 3656 89
imp 3657 89
all 3658
imp 3659 89
imp 3660 119
imp 3649 3661
all 3662
* 5 1674
s 3664
+ 3665 1
= 3666 398
imp 3667 89
all 3668
imp 3669 89
+ 403 3664
= 142 3671
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
imp 3670 3676
imp 3677 89
imp 322 3678
imp 1385 3679
all 3680
all 3681
imp 3682 1445
imp 3683 89
imp 3684 89
imp 387 3685
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
imp 3682 1404
imp 3694 89
imp 3695 89
imp 387 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
imp 3704 119
imp 3693 3705
all 3706
all 3707
spec 1461 127 3486
spec 3708 2587 3709
spec 3663 1 3710
spec 3638 3572 3711
mp 3458 3712 3486
imp 829 512
all 3714
all 3715
s 3586
+ 3717 1
* 276 5
s 3719
= 3718 3720
imp 3721 89
all 3722
imp 3723 89
* 1 3720
+ 3725 3586
= 17 3726
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
imp 3724 3731
imp 3732 89
imp 3733 89
imp 3716 3734
imp 3735 89
imp 3736 89
imp 387 3737
imp 3738 89
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
all 3743
imp 3744 89
* 371 371
= 3746 1
+ 51 51
+ 51 3748
+ 51 3749
= 1 2587
= 2587 1
+ 3749 51
= 3753 1
+ 3748 51
+ 51 3755
= 3756 585
+ 3748 1
+ 51 585
= 3758 3759
+ 51 5
+ 3761 1
+ 51 8
= 3762 3763
all 3764
spec 23 51 3486
spec 3765 51 3766
spec 3760 51 3767
refl 3756
law 3769
subst 3757 3755 3749 3768 3770
+ 3749 1
+ 51 3758
= 3772 3773
spec 3765 3748 3766
spec 3774 51 3775
subst 3754 3756 3750 3771 3776
s 3749
= 1 3753
+ 3749 0
s 3780
= 3781 208
add0 3749
law 3783
refl 3781
law 3785
subst 3782 3780 3749 3784 3786
addS 3749 0
law 3788
subst 3754 3781 3778 3787 3789
refl 3753
law 3791
subst 3779 3753 3778 3790 3792
= 2587 208
= 1230 1
s 3748
= 1 3755
= 3755 1
+ 3748 0
s 3799
= 3800 208
add0 3748
law 3802
refl 3800
law 3804
subst 3801 3799 3748 3803 3805
addS 3748 0
law 3807
subst 3798 3800 3796 3806 3808
refl 3755
law 3810
subst 3797 3755 3796 3809 3811
= 1230 208
= 1 3748
= 3748 1
+ 51 0
s 3816
= 3817 208
add0 51
law 3819
refl 3817
law 3821
subst 3818 3816 51 3820 3822
addS 51 0
law 3824
subst 3815 3817 371 3823 3825
refl 3748
law 3827
subst 3814 3748 371 3826 3828
refl 1230
law 3830
subst 3813 371 3748 3829 3831
subst 3795 3796 3755 3812 3832
subst 3795 3755 3749 3768 3833
refl 2587
law 3835
subst 3794 1230 3749 3834 3836
subst 3752 3778 3753 3793 3837
subst 3752 3753 3750 3777 3838
subst 3751 2587 3750 3839 3836
* 3748 3748
= 3841 1
+ 3748 3748
spec 3760 3748 3767
* 51 3748
+ 3845 3845
= 3846 1
+ 3748 3845
= 3848 3758
= 3845 1
+ 1849 1849
= 3851 1
+ 51 1849
= 3853 585
spec 56 51 3486
refl 3853
law 3856
subst 3854 1849 51 3855 3857
+ 1 1849
= 3851 3859
refl 3851
law 3861
subst 3860 1849 51 3855 3862
subst 3852 3853 3748 3858 3863
* 51 585
+ 1849 55
= 3865 3866
* 51 8
+ 373 55
= 3868 3869
all 3870
spec 74 51 3486
spec 3871 51 3872
spec 3867 51 3873
subst 3850 3851 3748 3864 3874
refl 3848
law 3876
subst 3849 3845 3748 3875 3877
+ 1 3845
= 3846 3879
refl 3846
law 3881
subst 3880 3845 3748 3875 3882
subst 3847 3848 3843 3878 3883
* 3748 1
+ 55 55
= 3885 3886
* 3761 1
+ 55 59
= 3888 3889
all 3890
spec 80 51 3486
spec 3891 51 3892
spec 3887 3748 3893
subst 3842 3846 3843 3884 3894
subst 3842 3843 3750 3844 3895
* 3748 371
= 3897 3885
refl 3897
law 3899
subst 3898 371 3748 3829 3900
* 1 371
= 3746 3902
refl 3746
law 3904
subst 3903 371 3748 3829 3905
subst 3747 3897 3841 3901 3906
subst 3747 3841 3750 3896 3907
subst 3747 3750 2587 3840 3908
* 540 540
* 5 3910
s 3911
+ 3912 1
= 3913 398
imp 3914 89
all 3915
imp 3916 89
+ 403 3911
= 142 3918
imp 3919 89
all 3920
imp 3921 89
imp 3922 89
imp 3917 3923
imp 3924 89
imp 322 3925
imp 1223 3926
all 3927
all 3928
= 3601 1232
imp 3930 89
all 3931
imp 3932 89
+ 1237 3577
= 17 3934
imp 3935 89
all 3936
imp 3937 89
imp 3938 89
imp 3933 3939
imp 3940 89
imp 3941 89
imp 3929 3942
imp 3943 89
imp 3944 89
imp 387 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
* 496 496
* 5 3954
s 3955
+ 3956 1
= 3957 398
imp 3958 89
all 3959
imp 3960 89
+ 403 3955
= 142 3962
imp 3963 89
all 3964
imp 3965 89
imp 3966 89
imp 3961 3967
imp 3968 89
imp 322 3969
imp 1223 3970
all 3971
all 3972
imp 3973 1328
imp 3974 89
imp 3975 89
imp 387 3976
imp 3977 89
imp 3978 89
all 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
= 184 3746
imp 3985 89
all 3986
imp 3987 89
imp 3988 512
all 3989
all 3990
s 3746
* 3992 5
s 3993
= 416 3994
imp 3995 89
all 3996
imp 3997 89
* 1 3994
+ 3999 127
= 17 4000
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
imp 3998 4005
imp 4006 89
imp 4007 89
imp 3991 4008
imp 4009 89
imp 4010 89
imp 387 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
all 4017
imp 4018 89
imp 3984 4019
* 451 451
* 5 4021
s 4022
+ 4023 1
= 4024 398
imp 4025 89
all 4026
imp 4027 89
+ 403 4022
= 142 4029
imp 4030 89
all 4031
imp 4032 89
imp 4033 89
imp 4028 4034
imp 4035 89
imp 322 4036
imp 925 4037
all 4038
all 4039
imp 4040 1017
imp 4041 89
imp 4042 89
imp 387 4043
imp 4044 89
imp 4045 89
all 4046
imp 4047 89
imp 4048 89
all 4049
imp 4050 89
* 371 392
= 184 4052
imp 4053 89
all 4054
imp 4055 89
imp 4056 467
all 4057
all 4058
* 371 142
s 4060
* 4061 5
s 4062
= 416 4063
imp 4064 89
all 4065
imp 4066 89
* 1 4063
+ 4068 127
= 17 4069
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
imp 4067 4074
imp 4075 89
imp 4076 89
imp 4059 4077
imp 4078 89
imp 4079 89
imp 387 4080
imp 4081 89
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
imp 4051 4088
all 4089
s 3576
+ 4091 1
= 4092 1232
imp 4093 89
all 4094
imp 4095 89
+ 1237 3576
= 17 4097
imp 4098 89
all 4099
imp 4100 89
imp 4101 89
imp 4096 4102
imp 4103 89
imp 4104 89
imp 1315 4105
imp 4106 89
imp 4107 89
imp 387 4108
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
imp 1288 1328
imp 4117 89
imp 4118 89
imp 387 4119
imp 4120 89
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
all 4125
imp 4126 89
imp 4056 3679
all 4128
all 4129
imp 4130 4077
imp 4131 89
imp 4132 89
imp 387 4133
imp 4134 89
imp 4135 89
all 4136
imp 4137 89
imp 4138 89
all 4139
imp 4140 89
imp 1028 4141
all 4142
all 4143
imp 4127 4144
imp 925 467
all 4146
all 4147
imp 4148 1017
imp 4149 89
imp 4150 89
imp 387 4151
imp 4152 89
imp 4153 89
all 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
* 5 1572
s 4160
+ 4161 1
= 4162 398
imp 4163 89
all 4164
imp 4165 89
+ 403 4160
= 142 4167
imp 4168 89
all 4169
imp 4170 89
imp 4171 89
imp 4166 4172
imp 4173 89
imp 322 4174
imp 1528 4175
all 4176
all 4177
imp 4178 1549
imp 4179 89
imp 4180 89
imp 387 4181
imp 4182 89
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
imp 1028 4189
all 4190
all 4191
imp 4159 4192
all 4193
spec 1566 127 3486
spec 4194 371 4195
spec 4145 1227 4196
spec 1257 127 3486
mp 4116 4197 4198
spec 4090 371 4199
spec 4020 3572 4200
spec 1257 1227 3486
mp 3953 4201 4202
subst 3745 3746 2587 3909 4203
mp 3625 3713 4204
subst 3599 1 3572 4205 3486
+ 1 3569
= 4207 2305
= 1 3577
* 3910 3910
s 4210
+ 4211 1
= 4212 3379
imp 4213 89
all 4214
imp 4215 89
+ 3384 4210
= 17 4217
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
imp 4216 4222
imp 4223 89
imp 4224 89
imp 3376 4225
imp 4226 89
imp 4227 89
imp 387 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
imp 3373 3679
all 4237
all 4238
+ 1029 1
= 4240 3379
imp 4241 89
all 4242
imp 4243 89
+ 3384 392
= 17 4245
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
imp 4244 4250
imp 4251 89
imp 4252 89
imp 4239 4253
imp 4254 89
imp 4255 89
imp 387 4256
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
imp 4239 3447
imp 4265 89
imp 4266 89
imp 387 4267
imp 4268 89
imp 4269 89
all 4270
imp 4271 89
imp 4272 89
all 4273
imp 4274 89
= 127 1
imp 4275 4276
imp 4264 4277
imp 3373 4175
all 4279
all 4280
imp 4281 3420
imp 4282 89
imp 4283 89
imp 387 4284
imp 4285 89
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
all 4290
imp 4291 89
imp 4281 3447
imp 4293 89
imp 4294 89
imp 387 4295
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
imp 4300 89
all 4301
imp 4302 89
imp 4303 119
imp 4292 4304
all 4305
v n13
* 5 4307
s 4308
+ 4309 1
= 4310 398
imp 4311 89
all 4312
imp 4313 89
+ 403 4308
= 142 4315
imp 4316 89
all 4317
imp 4318 89
imp 4319 89
imp 4314 4320
imp 4321 89
imp 322 4322
imp 1385 4323
all 4324
all 4325
imp 4326 1445
imp 4327 89
imp 4328 89
imp 387 4329
imp 4330 89
imp 4331 89
all 4332
imp 4333 89
imp 4334 89
all 4335
imp 4336 89
imp 4326 1404
imp 4338 89
imp 4339 89
imp 387 4340
imp 4341 89
imp 4342 89
all 4343
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
imp 4348 119
imp 4337 4349
all 4350
all 4351
spec 1461 255 3486
spec 4352 2587 4353
spec 4306 17 4354
spec 4278 3569 4355
mp 3404 4356 3486
imp 829 3679
all 4358
all 4359
* 3954 3954
s 4361
+ 4362 1
= 4363 3720
imp 4364 89
all 4365
imp 4366 89
+ 3725 4361
= 17 4368
imp 4369 89
all 4370
imp 4371 89
imp 4372 89
imp 4367 4373
imp 4374 89
imp 4375 89
imp 4360 4376
imp 4377 89
imp 4378 89
imp 387 4379
imp 4380 89
imp 4381 89
all 4382
imp 4383 89
imp 4384 89
all 4385
imp 4386 89
imp 1223 4037
all 4388
all 4389
= 4212 1232
imp 4391 89
all 4392
imp 4393 89
+ 1237 4210
= 17 4395
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
imp 4394 4400
imp 4401 89
imp 4402 89
imp 4390 4403
imp 4404 89
imp 4405 89
imp 387 4406
imp 4407 89
imp 4408 89
all 4409
imp 4410 89
imp 4411 89
all 4412
imp 4413 89
* 1674 1674
* 5 4415
s 4416
+ 4417 1
= 4418 398
imp 4419 89
all 4420
imp 4421 89
+ 403 4416
= 142 4423
imp 4424 89
all 4425
imp 4426 89
imp 4427 89
imp 4422 4428
imp 4429 89
imp 322 4430
imp 1223 4431
all 4432
all 4433
imp 4434 1328
imp 4435 89
imp 4436 89
imp 387 4437
imp 4438 89
imp 4439 89
all 4440
imp 4441 89
imp 4442 89
all 4443
imp 4444 89
imp 3988 3679
all 4446
all 4447
imp 4448 4008
imp 4449 89
imp 4450 89
imp 387 4451
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
all 4457
imp 4458 89
imp 4445 4459
* 1572 1572
* 5 4461
s 4462
+ 4463 1
= 4464 398
imp 4465 89
all 4466
imp 4467 89
+ 403 4462
= 142 4469
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
imp 4468 4474
imp 4475 89
imp 322 4476
imp 925 4477
all 4478
all 4479
imp 4480 1017
imp 4481 89
imp 4482 89
imp 387 4483
imp 4484 89
imp 4485 89
all 4486
imp 4487 89
imp 4488 89
all 4489
imp 4490 89
imp 4056 4175
all 4492
all 4493
imp 4494 4077
imp 4495 89
imp 4496 89
imp 387 4497
imp 4498 89
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
all 4503
imp 4504 89
imp 4491 4505
all 4506
s 3910
+ 4508 1
= 4509 1232
imp 4510 89
all 4511
imp 4512 89
+ 1237 3910
= 17 4514
imp 4515 89
all 4516
imp 4517 89
imp 4518 89
imp 4513 4519
imp 4520 89
imp 4521 89
imp 1261 4522
imp 4523 89
imp 4524 89
imp 387 4525
imp 4526 89
imp 4527 89
all 4528
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
imp 1223 3679
all 4534
all 4535
imp 4536 1328
imp 4537 89
imp 4538 89
imp 387 4539
imp 4540 89
imp 4541 89
all 4542
imp 4543 89
imp 4544 89
all 4545
imp 4546 89
imp 4056 4323
all 4548
all 4549
imp 4550 4077
imp 4551 89
imp 4552 89
imp 387 4553
imp 4554 89
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
all 4559
imp 4560 89
imp 1028 4561
all 4562
all 4563
imp 4547 4564
imp 925 4175
all 4566
all 4567
imp 4568 1017
imp 4569 89
imp 4570 89
imp 387 4571
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
imp 4576 89
all 4577
imp 4578 89
v n14
* 5 4580
s 4581
+ 4582 1
= 4583 398
imp 4584 89
all 4585
imp 4586 89
+ 403 4581
= 142 4588
imp 4589 89
all 4590
imp 4591 89
imp 4592 89
imp 4587 4593
imp 4594 89
imp 322 4595
imp 1528 4596
all 4597
all 4598
imp 4599 1549
imp 4600 89
imp 4601 89
imp 387 4602
imp 4603 89
imp 4604 89
all 4605
imp 4606 89
imp 4607 89
all 4608
imp 4609 89
imp 1028 4610
all 4611
all 4612
imp 4579 4613
all 4614
spec 1566 255 3486
spec 4615 371 4616
spec 4565 3568 4617
spec 1257 255 3486
mp 4533 4618 4619
spec 4507 371 4620
spec 4460 3569 4621
spec 1257 3568 3486
mp 4414 4622 4623
subst 4387 3746 2587 3909 4624
mp 4236 4357 4625
refl 17
law 4627
subst 2079 17 3569 4626 4628
refl 3569
law 4630
subst 4209 3569 17 4629 4631
= 128 2305
= 1 3569
= 3718 3379
imp 4635 89
all 4636
imp 4637 89
+ 3384 3586
= 17 4639
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
imp 4638 4644
imp 4645 89
imp 4646 89
imp 3407 4647
imp 4648 89
imp 4649 89
imp 387 4650
imp 4651 89
imp 4652 89
all 4653
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
imp 3660 2233
imp 3404 4659
imp 4239 3420
imp 4661 89
imp 4662 89
imp 387 4663
imp 4664 89
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
imp 4275 119
imp 4671 4672
all 4673
imp 1385 4175
all 4675
all 4676
imp 4677 1445
imp 4678 89
imp 4679 89
imp 387 4680
imp 4681 89
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
all 4686
imp 4687 89
imp 4677 1404
imp 4689 89
imp 4690 89
imp 387 4691
imp 4692 89
imp 4693 89
all 4694
imp 4695 89
imp 4696 89
all 4697
imp 4698 89
imp 4699 119
imp 4688 4700
all 4701
all 4702
spec 1461 142 3486
spec 4703 2587 4704
spec 4674 5 4705
spec 4660 3570 4706
mp 3431 4707 3486
imp 829 467
all 4709
all 4710
= 4212 3720
imp 4712 89
all 4713
imp 4714 89
+ 3725 4210
= 17 4716
imp 4717 89
all 4718
imp 4719 89
imp 4720 89
imp 4715 4721
imp 4722 89
imp 4723 89
imp 4711 4724
imp 4725 89
imp 4726 89
imp 387 4727
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
all 4733
imp 4734 89
= 3718 1232
imp 4736 89
all 4737
imp 4738 89
+ 1237 3586
= 17 4740
imp 4741 89
all 4742
imp 4743 89
imp 4744 89
imp 4739 4745
imp 4746 89
imp 4747 89
imp 3973 4748
imp 4749 89
imp 4750 89
imp 387 4751
imp 4752 89
imp 4753 89
all 4754
imp 4755 89
imp 4756 89
all 4757
imp 4758 89
imp 4390 1328
imp 4760 89
imp 4761 89
imp 387 4762
imp 4763 89
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
all 4768
imp 4769 89
imp 3988 467
all 4771
all 4772
imp 4773 4008
imp 4774 89
imp 4775 89
imp 387 4776
imp 4777 89
imp 4778 89
all 4779
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
imp 4770 4784
imp 925 4431
all 4786
all 4787
imp 4788 1017
imp 4789 89
imp 4790 89
imp 387 4791
imp 4792 89
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
all 4797
imp 4798 89
imp 4799 4141
all 4800
s 3585
+ 4802 1
= 4803 1232
imp 4804 89
all 4805
imp 4806 89
+ 1237 3585
= 17 4808
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
imp 4807 4813
imp 4814 89
imp 4815 89
imp 1288 4816
imp 4817 89
imp 4818 89
imp 387 4819
imp 4820 89
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
imp 1261 1328
imp 4828 89
imp 4829 89
imp 387 4830
imp 4831 89
imp 4832 89
all 4833
imp 4834 89
imp 4835 89
all 4836
imp 4837 89
imp 1028 4505
all 4839
all 4840
imp 4838 4841
imp 925 3679
all 4843
all 4844
imp 4845 1017
imp 4846 89
imp 4847 89
imp 387 4848
imp 4849 89
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
imp 1528 4323
all 4857
all 4858
imp 4859 1549
imp 4860 89
imp 4861 89
imp 387 4862
imp 4863 89
imp 4864 89
all 4865
imp 4866 89
imp 4867 89
all 4868
imp 4869 89
imp 1028 4870
all 4871
all 4872
imp 4856 4873
all 4874
spec 1566 142 3486
spec 4875 371 4876
spec 4842 3018 4877
spec 1257 142 3486
mp 4827 4878 4879
spec 4801 371 4880
spec 4785 3570 4881
spec 1257 3018 3486
mp 4759 4882 4883
subst 4735 3746 2587 3909 4884
mp 4658 4708 4885
refl 5
law 4887
subst 1998 5 3570 4886 4888
refl 3570
law 4890
subst 4634 3570 5 4889 4891
refl 18
law 4893
subst 4633 5 3570 4892 4894
subst 4208 17 3569 4632 4895
subst 3598 18 3572 4206 4896
mp 3573 3597 4897
intro 4898
intro 4899
intro 4900
intro 4901
intro 4902
intro 4903
intro 4904
gen 4905
gen 4906
gen 4907
gen 4908
gen 4909
gen 4910
mp 3470 3567 4911
intro 4912
+ 3572 2621
= 4914 2606
imp 4915 89
imp 2620 4916
imp 450 4917
+ 3570 2622
= 4919 2606
imp 4920 89
imp 1813 4921
imp 448 4922
all 4923
spec 3361 17 3486
spec 4924 5 4925
spec 4918 2606 4926
mp 2620 4927 3486
mp 1813 4928 3486
mp 3363 4929 3486
intro 4930
intro 4931
intro 4932
gen 4933
gen 4934
gen 4935
mp 3369 4913 4936
intro 4937
+ 3572 3348
= 4939 677
imp 4940 89
imp 207 4941
imp 450 4942
spec 3355 1 3486
spec 3354 17 4944
spec 4943 5 4945
mp 2620 4946 3486
mp 1813 4947 3486
mp 2624 4948 3486
intro 4949
intro 4950
intro 4951
gen 4952
gen 4953
gen 4954
mp 3362 4938 4955
intro 4956
imp 249 3355
all 4958
all 4959
= 7 6
imp 4961 89
all 4962
imp 4963 89
= 7 183
imp 4965 89
all 4966
imp 4967 89
imp 4968 3355
spec 4959 208 3486
spec 4969 1 4970
spec 107 208 3486
mp 4964 4971 4972
gen 4973
intro 4974
all 4969
imp 4959 4976
all 4977
= 7 0
imp 4979 89
all 4980
imp 4981 89
imp 4982 3355
all 4983
ind 4959
spec 196 1 3486
imp 112 201
imp 391 4987
= 416 17
imp 4989 89
all 4990
imp 4991 89
= 416 5
imp 4993 89
all 4994
imp 4995 89
imp 123 4996
imp 4992 4997
all 4998
spec 140 208 3486
spec 4999 0 5000
spec 4988 1 5001
mp 4982 5002 3486
spec 112 1 3486
mp 112 5003 5004
mp 195 4986 5005
intro 5006
dne 5007
intro 5008
gen 5009
mp 4984 4985 5010
= 7 392
imp 5012 89
all 5013
imp 5014 89
imp 5015 89
imp 2624 5016
imp 5017 89
imp 5018 89
imp 1813 5019
imp 5020 89
imp 5021 89
imp 2620 5022
imp 5023 89
imp 5024 89
all 5025
imp 5026 89
imp 5027 89
all 5028
imp 5029 89
imp 5030 89
all 5031
+ 3572 2622
= 5033 2606
imp 5034 2909
imp 1813 5035
imp 450 5036
all 5037
spec 3346 5 3486
spec 5038 1 5039
spec 3344 17 5040
mp 1813 5041 3486
mp 207 5042 3486
mp 3350 5043 3486
= 7 836
imp 5045 89
all 5046
imp 5047 89
imp 5048 3355
spec 5049 1 3486
mp 5015 5050 3486
spec 3354 17 5051
spec 4943 5 5052
mp 2620 5053 3486
mp 1813 5054 3486
mp 2624 5055 3486
intro 5056
mp 5015 3486 3486
intro 5058
intro 5059
mp 5017 3486 5060
intro 5061
dne 5062
mp 5015 5057 5063
intro 5064
mp 2624 3486 3486
intro 5066
intro 5067
mp 5017 3486 5068
intro 5069
dne 5070
mp 2624 5065 5071
intro 5072
mp 5018 3486 3486
intro 5074
intro 5075
mp 5020 3486 5076
intro 5077
dne 5078
mp 5018 5073 5079
intro 5080
mp 1813 3486 3486
intro 5082
intro 5083
mp 5020 3486 5084
intro 5085
dne 5086
mp 1813 5081 5087
intro 5088
mp 5021 3486 3486
intro 5090
intro 5091
mp 5023 3486 5092
intro 5093
dne 5094
mp 5021 5089 5095
intro 5096
mp 2620 3486 3486
intro 5098
intro 5099
mp 5023 3486 5100
intro 5101
dne 5102
mp 2620 5097 5103
intro 5104
mp 5024 5105 3486
mp 89 3486 5106
intro 5107
gen 5108
mp 5026 3486 5109
intro 5110
dne 5111
mp 89 3486 5112
intro 5113
gen 5114
mp 5029 3486 5115
intro 5116
dne 5117
mp 89 3486 5118
intro 5119
gen 5120
mp 5032 5044 5121
intro 5122
dne 5123
intro 5124
intro 5125
intro 5126
gen 5127
gen 5128
intro 5129
imp 2051 3355
spec 5131 1 3486
imp 136 201
imp 980 5133
spec 4999 5 5000
spec 5134 17 5135
mp 249 5136 3486
= 416 6
imp 5138 89
all 5139
imp 5140 89
imp 5141 136
spec 621 5 3486
spec 5142 17 5143
mp 280 5144 3486
mp 712 5137 5145
mp 756 5132 5146
intro 5147
gen 5148
mp 4959 5130 5149
intro 5150
gen 5151
intro 5152
gen 5153
mp 4978 5011 5154
mp 4960 4975 5155
mp 3356 4957 5156
intro 5157
imp 705 2857
all 5159
imp 5160 89
imp 5161 2909
imp 4915 5162
imp 2620 5163
imp 450 5164
imp 2785 2841
all 5166
imp 5167 89
imp 5168 2909
imp 4920 5169
imp 1813 5170
imp 448 5171
all 5172
spec 2915 17 3486
spec 5173 5 5174
spec 5165 1 5175
mp 2620 5176 3486
mp 1813 5177 3486
mp 2624 5178 3486
mp 2891 5179 3486
mp 2909 3486 5180
intro 5181
imp 5160 2909
imp 4915 5183
imp 2620 5184
imp 450 5185
imp 5167 2909
imp 4920 5187
imp 1813 5188
imp 448 5189
all 5190
spec 3340 17 3486
spec 5191 5 5192
spec 5186 1 5193
mp 2620 5194 3486
mp 1813 5195 3486
mp 2624 5196 3486
mp 2890 5197 3486
mp 2909 3486 5198
intro 5199
mp 2891 5182 5200
intro 5201
dne 5202
intro 5203
intro 5204
intro 5205
gen 5206
gen 5207
gen 5208
mp 3347 5158 5209
intro 5210
imp 3049 89
all 5212
= 1 142
imp 1812 5214
= 2099 255
imp 5216 89
all 5217
imp 5218 89
imp 5219 89
imp 249 5220
imp 5221 89
imp 594 5222
imp 5223 89
imp 5215 5224
imp 5225 89
imp 5226 89
all 5227
imp 5228 89
spec 2114 17 3486
spec 5229 371 5230
imp 2226 89
imp 2624 5232
imp 5233 89
imp 5234 89
imp 1813 5235
imp 5236 89
imp 5237 89
imp 2620 5238
imp 5239 89
imp 5240 89
all 5241
imp 5242 89
imp 5243 89
all 5244
imp 5245 89
imp 5246 89
all 5247
imp 5248 89
imp 5032 89
= 51 142
imp 2116 5251
= 2556 255
imp 5253 89
all 5254
imp 5255 89
imp 5256 89
imp 2013 5257
imp 5258 89
imp 2121 5259
imp 5260 89
imp 5252 5261
imp 5262 89
+ 3570 3572
= 5264 1958
= 3571 2606
= 59 836
imp 5267 89
all 5268
imp 5269 89
imp 2785 441
imp 5270 5271
all 5272
= 51 255
imp 2116 5274
= 2556 392
imp 5276 89
all 5277
imp 5278 89
imp 5279 89
imp 2013 5280
imp 5281 89
imp 2121 5282
imp 5283 89
imp 5275 5284
imp 5285 89
= 0 142
imp 2116 5287
= 2946 255
imp 5289 89
all 5290
imp 5291 89
imp 5292 89
imp 2121 5293
imp 5294 89
imp 2121 5295
imp 5296 89
imp 5288 5297
imp 5298 89
imp 5299 2909
imp 5286 5300
imp 5273 5301
imp 5266 5302
imp 448 5303
imp 446 5304
+ 3577 2622
= 5306 2606
= 59 540
imp 5308 89
all 5309
imp 5310 89
imp 5311 2841
all 5312
= 51 392
imp 2116 5314
= 2556 836
imp 5316 89
all 5317
imp 5318 89
imp 5319 89
imp 2013 5320
imp 5321 89
imp 2121 5322
imp 5323 89
imp 5315 5324
imp 5325 89
imp 5326 3326
imp 5313 5327
imp 5307 5328
imp 1813 5329
imp 3575 5330
all 5331
spec 3333 142 3486
spec 5332 127 5333
spec 5305 17 5334
mp 448 5335 3486
mp 450 5336 3486
mp 5265 5337 3486
mp 3023 5338 3486
mp 5263 5339 3486
mp 3165 5340 3486
intro 5341
imp 2116 5214
= 2127 255
imp 5344 89
all 5345
imp 5346 89
imp 5347 89
imp 2125 5348
imp 5349 89
imp 2121 5350
imp 5351 89
imp 5343 5352
imp 5353 89
subst 5354 1 0 3486 3486
mp 3165 5342 5355
intro 5356
= 1 255
imp 2116 5358
= 2127 392
imp 5360 89
all 5361
imp 5362 89
imp 5363 89
imp 2125 5364
imp 5365 89
imp 2121 5366
imp 5367 89
imp 5359 5368
imp 5369 89
subst 5370 5 51 3486 3486
mp 5263 5357 5371
intro 5372
mp 206 3486 3486
intro 5374
intro 5375
mp 3053 3486 5376
intro 5377
dne 5378
mp 206 5373 5379
intro 5380
mp 1912 3486 3486
intro 5382
intro 5383
mp 3053 3486 5384
intro 5385
dne 5386
mp 1912 5381 5387
intro 5388
mp 3054 5389 3486
intro 5390
mp 3052 3486 3486
mp 3054 5391 5392
mp 5250 3486 5393
intro 5394
= 51 127
imp 2116 5396
= 2556 142
imp 5398 89
all 5399
imp 5400 89
imp 5401 89
imp 2013 5402
imp 5403 89
imp 2121 5404
imp 5405 89
imp 5397 5406
imp 5407 89
imp 705 5271
all 5409
+ 3572 3570
= 5411 1958
+ 3570 3569
= 5413 2606
imp 5270 441
imp 2785 5415
all 5416
= 0 255
imp 2116 5418
= 2946 392
imp 5420 89
all 5421
imp 5422 89
imp 5423 89
imp 2121 5424
imp 5425 89
imp 2121 5426
imp 5427 89
imp 5419 5428
imp 5429 89
imp 5430 2909
imp 5263 5431
imp 5417 5432
imp 5414 5433
imp 446 5434
imp 448 5435
+ 3569 2622
= 5437 2606
imp 5270 2841
all 5439
imp 5286 3326
imp 5440 5441
imp 5438 5442
imp 1813 5443
imp 446 5444
all 5445
spec 3333 127 3486
spec 5446 142 5447
spec 5436 17 5448
mp 450 5449 3486
mp 448 5450 3486
imp 5266 5414
+ 3577 677
= 5453 2606
+ 677 3577
= 5455 2606
imp 5454 5456
all 5457
spec 3298 3018 3486
spec 5458 1227 5459
spec 5452 17 5460
mp 5265 5461 3486
mp 5412 5451 5462
spec 5272 1 3486
mp 2785 5464 3486
mp 705 5465 3486
intro 5466
intro 5467
gen 5468
mp 5410 5463 5469
mp 5408 5470 3486
mp 5299 5471 3486
intro 5472
subst 5354 1 51 3486 3486
mp 5408 5473 5474
intro 5475
subst 5370 5 0 3486 3486
mp 5299 5476 5477
intro 5478
mp 441 3486 3486
intro 5480
intro 5481
mp 3050 3486 5482
intro 5483
dne 5484
mp 441 5479 5485
intro 5486
mp 1812 3486 3486
intro 5488
intro 5489
mp 3050 3486 5490
intro 5491
dne 5492
mp 1812 5487 5493
intro 5494
mp 3051 5495 3486
mp 5250 3486 5496
intro 5497
mp 3052 5395 5498
intro 5499
dne 5500
intro 5501
= 1 1227
imp 2116 5503
= 2127 3018
imp 5505 89
all 5506
imp 5507 89
imp 5508 89
imp 2125 5509
imp 5510 89
imp 2121 5511
imp 5512 89
imp 5504 5513
imp 5514 89
= 5 3018
imp 2116 5516
= 3026 3568
imp 5518 89
all 5519
imp 5520 89
imp 5521 89
imp 1223 5522
imp 5523 89
imp 2121 5524
imp 5525 89
imp 5517 5526
imp 5527 89
= 59 3576
imp 5529 89
all 5530
imp 5531 89
= 59 3568
imp 5533 89
all 5534
imp 5535 89
imp 5536 441
imp 5532 5537
all 5538
= 3571 1227
= 59 3585
imp 5541 89
all 5542
imp 5543 89
imp 5532 441
imp 5544 5545
all 5546
= 17 3568
imp 2116 5548
= 416 371
imp 5550 89
all 5551
imp 5552 89
+ 2126 127
= 5554 3576
imp 5555 89
all 5556
imp 5557 89
imp 5558 89
imp 5553 5559
imp 5560 89
imp 2121 5561
imp 5562 89
imp 5549 5563
imp 5564 89
= 1 3018
imp 2116 5566
= 2127 3568
imp 5568 89
all 5569
imp 5570 89
imp 5571 89
imp 2125 5572
imp 5573 89
imp 2121 5574
imp 5575 89
imp 5567 5576
imp 5577 89
imp 2046 1784
imp 5579 89
imp 5580 89
= 17 51
imp 5582 207
imp 5583 89
imp 5581 5584
imp 5578 5585
imp 5565 5586
imp 5547 5587
imp 5540 5588
= 3578 3018
= 59 3910
imp 5591 89
all 5592
imp 5593 89
imp 5544 441
imp 5594 5595
all 5596
= 5 3576
imp 2116 5598
= 3026 3585
imp 5600 89
all 5601
imp 5602 89
imp 5603 89
imp 1223 5604
imp 5605 89
imp 2121 5606
imp 5607 89
imp 5599 5608
imp 5609 89
= 1 3568
imp 2116 5611
= 2127 3576
imp 5613 89
all 5614
imp 5615 89
imp 5616 89
imp 2125 5617
imp 5618 89
imp 2121 5619
imp 5620 89
imp 5612 5621
imp 5622 89
imp 5623 3055
imp 5610 5624
imp 5597 5625
imp 5590 5626
all 5627
+ 3586 3577
= 5629 1958
= 59 3954
imp 5631 89
all 5632
imp 5633 89
imp 5594 441
imp 5634 5635
all 5636
= 5 3585
imp 2116 5638
= 3026 3910
imp 5640 89
all 5641
imp 5642 89
imp 5643 89
imp 1223 5644
imp 5645 89
imp 2121 5646
imp 5647 89
imp 5639 5648
imp 5649 89
= 1 3576
imp 2116 5651
= 2127 3585
imp 5653 89
all 5654
imp 5655 89
imp 5656 89
imp 2125 5657
imp 5658 89
imp 2121 5659
imp 5660 89
imp 5652 5661
imp 5662 89
imp 5663 3055
imp 5650 5664
imp 5637 5665
imp 5630 5666
all 5667
all 5668
+ 4210 1227
= 5670 1958
= 59 4021
imp 5672 89
all 5673
imp 5674 89
imp 5675 3021
all 5676
= 5 3910
imp 2116 5678
= 3026 3954
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
imp 1223 5684
imp 5685 89
imp 2121 5686
imp 5687 89
imp 5679 5688
imp 5689 89
imp 5690 3056
imp 5677 5691
imp 5671 5692
all 5693
all 5694
all 5695
spec 3063 3018 3486
spec 5696 1227 5697
spec 5669 17 5698
spec 5628 5 5699
spec 5589 1 5700
mp 5265 5701 3486
imp 5270 2633
all 5703
imp 5544 3073
all 5705
imp 5704 5706
spec 3077 142 3486
spec 5707 127 5708
mp 3023 5709 3486
mp 5539 5702 5710
imp 5370 5623
spec 3149 142 3486
spec 5712 5 5713
mp 3037 5714 3486
mp 5528 5711 5715
imp 5354 5578
spec 3149 127 3486
spec 5717 1 5718
mp 3049 5719 3486
mp 5515 5716 5720
mp 3055 5502 5721
mp 5250 3486 5722
intro 5723
gen 5724
mp 5213 5231 5725
intro 5726
dne 5727
mp 5249 3486 5728
intro 5729
gen 5730
mp 5213 5231 5731
intro 5732
dne 5733
intro 5734
intro 5735
intro 5736
intro 5737
gen 5738
gen 5739
gen 5740
mp 3341 5211 5741
intro 5742
= 59 3018
imp 5744 89
all 5745
imp 5746 89
imp 3068 441
imp 5747 5748
all 5749
imp 2121 3316
imp 5751 89
= 17 2126
= 3018 3268
+ 3568 2606
= 5755 677
= 127 2613
imp 5757 2639
imp 5758 89
imp 5759 89
imp 5756 5760
imp 5761 89
imp 5762 89
imp 5754 5763
imp 5764 89
imp 5765 89
all 5766
imp 5767 89
imp 5768 89
all 5769
= 51 1227
imp 2116 5771
= 2556 3018
imp 5773 89
all 5774
imp 5775 89
imp 5776 89
imp 2013 5777
imp 5778 89
imp 2121 5779
imp 5780 89
imp 5772 5781
imp 5782 89
= 0 1958
imp 2116 5784
= 2946 1227
imp 5786 89
all 5787
imp 5788 89
imp 5789 89
imp 2121 5790
imp 5791 89
imp 2121 5792
imp 5793 89
imp 5785 5794
imp 5795 89
imp 5747 5537
all 5797
+ 2621 3572
= 5799 677
= 5411 2606
imp 5536 5545
all 5802
= 0 1227
imp 2116 5804
= 2946 3018
imp 5806 89
all 5807
imp 5808 89
imp 5809 89
imp 2121 5810
imp 5811 89
imp 2121 5812
imp 5813 89
imp 5805 5814
imp 5815 89
= 51 3018
imp 2116 5817
= 2556 3568
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
imp 2013 5823
imp 5824 89
imp 2121 5825
imp 5826 89
imp 5818 5827
imp 5828 89
= 3568 3268
+ 3576 2606
= 5831 677
imp 5832 3275
imp 5833 89
imp 5834 89
imp 5830 5835
imp 5836 89
imp 5837 89
all 5838
imp 5839 89
imp 5840 89
all 5841
imp 5842 89
imp 5829 5843
imp 5816 5844
imp 5803 5845
imp 5801 5846
+ 3570 677
= 5848 2606
imp 5532 2841
all 5850
= 0 3018
imp 2116 5852
= 2946 3568
imp 5854 89
all 5855
imp 5856 89
imp 5857 89
imp 2121 5858
imp 5859 89
imp 2121 5860
imp 5861 89
imp 5853 5862
imp 5863 89
= 3576 3268
imp 5865 3278
imp 5866 89
imp 5867 89
all 5868
imp 5869 89
imp 5870 89
all 5871
imp 5872 89
imp 3267 5873
imp 5864 5874
imp 5851 5875
imp 5849 5876
all 5877
spec 3292 1958 3486
spec 5878 1227 5879
spec 5847 5 5880
= 4914 677
= 5264 2606
imp 5883 5801
+ 3569 677
= 5885 2606
+ 677 3569
= 5887 2606
imp 5886 5888
all 5889
spec 3298 1227 3486
spec 5890 1958 5891
spec 5884 5 5892
mp 5882 5893 3486
mp 5800 5881 5894
spec 5538 1 3486
mp 5536 5896 3486
mp 5747 5897 3486
intro 5898
intro 5899
gen 5900
mp 5798 5895 5901
imp 3049 5515
spec 3149 17 3486
spec 5903 0 5904
mp 3254 5905 3486
mp 5796 5902 5906
spec 5717 51 5718
mp 5408 5908 3486
mp 5783 5907 5909
imp 5048 89
imp 2624 5911
imp 5912 89
imp 5913 89
imp 1813 5914
imp 5915 89
imp 5916 89
imp 2620 5917
imp 5918 89
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
all 5923
imp 5924 89
imp 5925 89
all 5926
imp 5927 89
imp 2138 89
all 5929
spec 2114 1 3486
spec 2113 371 5931
= 7 540
imp 5933 89
all 5934
imp 5935 89
imp 5936 89
imp 2624 5937
imp 5938 89
imp 5939 89
imp 1813 5940
imp 5941 89
imp 5942 89
imp 2620 5943
imp 5944 89
imp 5945 89
all 5946
imp 5947 89
imp 5948 89
all 5949
imp 5950 89
imp 5951 89
all 5952
imp 5953 89
= 51 51
imp 5955 89
imp 206 5956
imp 5957 89
imp 5958 89
= 51 0
imp 5960 89
imp 441 5961
imp 5962 89
imp 5959 5963
= 127 3268
+ 540 2606
= 5966 677
= 142 2613
imp 5968 2639
imp 5969 89
imp 5970 89
imp 5967 5971
imp 5972 89
imp 5973 89
imp 5965 5974
imp 5975 89
imp 5976 89
all 5977
imp 5978 89
imp 5979 89
all 5980
imp 5311 441
imp 749 5982
all 5983
+ 677 3576
= 5985 1958
+ 1958 3585
= 5987 2606
= 59 496
imp 5989 89
all 5990
imp 5991 89
imp 5992 441
imp 815 5993
all 5994
= 51 836
imp 2116 5996
= 2556 540
imp 5998 89
all 5999
imp 6000 89
imp 6001 89
imp 2013 6002
imp 6003 89
imp 2121 6004
imp 6005 89
imp 5997 6006
imp 6007 89
+ 496 2606
= 6009 677
imp 6010 3275
imp 6011 89
imp 6012 89
imp 3269 6013
imp 6014 89
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
imp 6008 6021
imp 3254 6022
imp 5995 6023
imp 5988 6024
+ 1227 677
= 6026 2606
imp 705 2841
all 6028
= 255 3268
imp 6030 3278
imp 6031 89
imp 6032 89
all 6033
imp 6034 89
imp 6035 89
all 6036
imp 6037 89
imp 3267 6038
imp 3165 6039
imp 6029 6040
imp 6027 6041
all 6042
spec 3292 5 3486
spec 6043 392 6044
spec 6025 17 6045
+ 3576 677
= 6047 1958
+ 3585 1958
= 6049 2606
imp 6050 5988
+ 3910 677
= 6052 2606
+ 677 3910
= 6054 2606
imp 6053 6055
all 6056
spec 3298 392 3486
spec 6057 5 6058
spec 6051 17 6059
mp 6048 6060 3486
mp 5986 6046 6061
imp 5992 2857
spec 6063 1 3486
mp 5311 6064 3486
mp 749 6065 3486
intro 6066
intro 6067
gen 6068
mp 5984 6062 6069
mp 3325 6070 3486
mp 5326 6071 3486
= 7 496
imp 6073 89
all 6074
imp 6075 89
imp 6076 89
imp 2624 6077
imp 6078 89
imp 6079 89
imp 1813 6080
imp 6081 89
imp 6082 89
imp 2620 6083
imp 6084 89
imp 6085 89
all 6086
imp 6087 89
imp 6088 89
all 6089
imp 6090 89
imp 6091 89
all 6092
imp 6093 89
= 7 451
imp 6095 89
all 6096
imp 6097 89
imp 6098 89
imp 2624 6099
imp 6100 89
imp 6101 89
imp 1813 6102
imp 6103 89
imp 6104 89
imp 2620 6105
imp 6106 89
imp 6107 89
all 6108
imp 6109 89
imp 6110 89
all 6111
imp 6112 89
imp 6113 89
all 6114
imp 6115 89
imp 2785 3305
all 6117
= 392 677
= 686 2606
imp 6120 89
imp 6119 6121
imp 6122 89
imp 6123 89
all 6124
imp 6125 89
imp 6126 89
all 6127
* 142 59
= 6129 3568
= 59 2217
imp 6131 89
all 6132
imp 6133 89
imp 6134 441
imp 5270 6135
all 6136
* 255 69
= 6138 2606
= 836 677
= 2217 2606
imp 6141 89
imp 6140 6142
imp 6143 89
imp 6144 89
all 6145
imp 6146 89
imp 6147 89
all 6148
imp 6149 89
imp 6139 6150
imp 6137 6151
= 2428 2606
= 540 677
imp 6154 3215
imp 6155 89
imp 6156 89
all 6157
imp 6158 89
imp 6159 89
all 6160
imp 6161 89
imp 6153 6162
imp 5313 6163
all 6164
spec 3227 142 3486
spec 6165 59 6166
spec 6152 255 6167
mp 6118 6168 3486
imp 3794 89
all 6170
= 2587 0
imp 6172 89
spec 213 2587 3486
= 0 2587
= 585 2587
imp 6176 89
all 6177
imp 6178 89
imp 2944 89
imp 598 6180
spec 204 0 3486
spec 6181 2587 6182
+ 51 1230
= 6184 2587
spec 6177 1230 3486
= 6184 1
= 6184 585
refl 6184
law 6189
subst 6188 1230 3749 3834 6190
subst 6187 3750 2587 3840 6191
mp 6185 6186 6192
intro 6193
mp 6179 6183 6194
subst 3751 2587 0 3486 3836
mp 6175 6195 6196
intro 6197
mp 6173 6174 6198
= 3576 6138
* 3576 208
* 6138 208
= 6201 6202
* 3585 208
* 392 686
* 6205 208
= 6204 6206
= 3585 6205
imp 6207 6208
* 3910 208
= 6210 236
= 3910 5
imp 6211 6212
all 6213
spec 244 3576 3486
spec 6214 6138 6215
spec 6209 1 6216
* 3585 1
* 6205 1
= 6218 6219
* 3585 2587
= 6221 1
* 4052 4052
* 6138 2587
* 371 836
* 6225 6225
= 6226 1
= 3954 1
* 255 142
* 371 6229
* 392 255
* 371 6231
= 6232 1
* 371 69
* 255 6234
* 371 6235
* 371 686
* 392 6237
* 371 6238
= 6239 1
* 5 2795
+ 6241 6241
+ 6241 6242
+ 6241 6243
* 6205 2587
= 1 6245
= 6245 1
* 6241 3750
* 127 392
* 17 6249
* 6250 3750
= 6251 1
* 6241 51
* 6241 3749
+ 6253 6254
* 6250 51
* 6250 3749
+ 6256 6257
= 6258 1
+ 6241 6254
+ 6250 6257
+ 6250 1
= 6261 6262
= 6257 1
* 6241 3748
+ 6253 6265
* 6250 3748
+ 6256 6267
= 6268 1
+ 6241 6265
+ 6250 6267
= 6271 6262
= 6267 1
+ 6253 6253
+ 6256 6256
= 6275 1
+ 6241 6253
+ 6250 6256
= 6278 6262
spec 53 6241 3486
refl 6277
law 6281
subst 6279 6253 6241 6280 6282
+ 1 6256
= 6275 6284
refl 6274
law 6286
subst 6285 6253 6241 6280 6287
subst 6276 6277 6242 6283 6288
* 6250 585
* 6250 1
+ 6256 6291
= 6290 6292
* 142 836
* 127 6294
* 6295 8
* 6295 5
* 6295 1
+ 6297 6298
= 6296 6299
all 6300
spec 74 6241 3486
spec 6301 51 6302
spec 6293 51 6303
subst 6273 6274 6242 6289 6304
refl 6270
law 6306
subst 6272 6265 6242 6305 6307
+ 1 6267
= 6268 6309
refl 6266
law 6311
subst 6310 6253 6241 6280 6312
subst 6269 6270 6243 6308 6313
spec 6293 3748 6303
subst 6264 6266 6243 6314 6315
refl 6260
law 6317
subst 6263 6254 6243 6316 6318
+ 1 6257
= 6258 6320
refl 6255
law 6322
subst 6321 6253 6241 6280 6323
subst 6259 6260 6244 6319 6324
spec 6293 3749 6303
subst 6252 6255 6244 6325 6326
* 6241 2587
* 6250 2587
= 6329 6291
refl 6328
law 6331
subst 6330 2587 3750 3839 6332
* 1 2587
= 6245 6334
= 6205 1
* 5 17
* 255 6337
* 392 2805
= 6339 1
* 255 17
* 5 6341
* 392 127
* 17 6343
= 6344 70
* 1 392
= 2430 6346
spec 66 255 3486
spec 6347 17 6348
refl 6342
law 6350
subst 6345 6341 2795 6349 6351
* 1072 17
* 17 392
* 6354 1
* 17 2430
= 6355 6356
* 163 1
* 127 59
= 6358 6359
all 6360
spec 86 5 3486
spec 6361 255 6362
spec 6357 17 6363
* 2271 17
* 392 17
* 6366 127
= 6367 1416
spec 6347 5 6348
refl 6365
law 6370
subst 6368 2271 1072 6369 6371
= 1 6367
* 6366 1
* 392 70
= 6374 6375
* 836 5
* 6377 1
* 836 59
= 6378 6379
all 6380
spec 86 255 3486
spec 6381 5 6382
spec 6376 17 6383
subst 6373 6365 6338 6384 6371
subst 6340 6365 6353 6372 6385
subst 6340 6353 6342 6364 6386
subst 6340 6342 6241 6352 6387
= 6205 2430
= 607 1416
spec 66 17 3486
spec 6390 5 6391
refl 6138
law 6393
subst 6389 69 6337 6392 6394
subst 6336 6338 6241 6388 6395
refl 6224
law 6397
subst 6335 6138 6241 6396 6398
subst 6247 6328 6248 6333 6399
subst 6247 6248 6244 6327 6400
subst 6246 6224 6244 6401 6398
* 3748 6242
+ 6250 6250
* 3748 6404
= 6405 1
+ 6242 6242
+ 6404 1
+ 6250 6262
= 6408 6409
+ 6295 5
+ 6411 1
+ 6295 8
= 6412 6413
all 6414
spec 23 6241 3486
spec 6415 6241 6416
spec 6410 6242 6417
* 51 6242
+ 6419 6419
* 51 6404
+ 6421 6421
= 6422 1
+ 6242 6419
+ 6404 6421
= 6425 6408
= 6421 1
* 51 6241
+ 6428 6428
* 51 6250
+ 6430 6430
= 6431 1
+ 6241 6428
+ 6250 6430
= 6434 6262
spec 56 6241 3486
refl 6433
law 6437
subst 6435 6428 6241 6436 6438
+ 1 6430
= 6431 6440
refl 6429
law 6442
subst 6441 6428 6241 6436 6443
subst 6432 6433 6242 6439 6444
* 51 6262
+ 6430 55
= 6446 6447
spec 3871 6241 3872
spec 6448 6241 6449
subst 6427 6429 6242 6445 6450
refl 6424
law 6452
subst 6426 6419 6242 6451 6453
+ 1 6421
= 6422 6455
refl 6420
law 6457
subst 6456 6419 6242 6451 6458
subst 6423 6424 6407 6454 6459
spec 3887 6242 3893
subst 6406 6420 6407 6460 6461
subst 6406 6407 6244 6418 6462
* 3748 6235
* 3748 6238
= 6465 3885
= 6238 1
+ 6337 6337
* 255 6468
+ 2805 2805
* 392 6470
= 6471 1
+ 6338 6338
+ 6339 6339
= 6474 1
+ 6241 6338
+ 6250 6339
= 6477 6262
refl 6476
law 6479
subst 6478 6338 6241 6388 6480
+ 1 6339
= 6474 6482
refl 6473
law 6484
subst 6483 6338 6241 6388 6485
subst 6475 6476 6242 6481 6486
+ 2805 1
* 392 6488
+ 6339 2430
= 6489 6490
* 836 8
* 836 1
+ 6377 6493
= 6492 6494
all 6495
spec 74 255 3486
spec 6496 6337 6497
spec 6491 6337 6498
subst 6472 6473 6242 6487 6499
= 6238 2430
= 6237 1
* 3748 6337
* 3748 2805
= 6504 1
* 51 6337
+ 6506 6506
* 51 2805
+ 6508 6508
= 6509 1
+ 6337 6506
+ 2805 6508
= 6512 6488
spec 56 6337 3486
refl 6511
law 6515
subst 6513 6506 6337 6514 6516
+ 1 6508
= 6509 6518
refl 6507
law 6520
subst 6519 6506 6337 6514 6521
subst 6510 6511 6468 6517 6522
spec 3887 6337 3893
subst 6505 6507 6468 6523 6524
* 3748 69
* 3748 686
= 6527 3885
refl 6526
law 6529
subst 6528 69 6337 6392 6530
* 1 686
= 6237 6532
refl 6234
law 6534
subst 6533 371 3748 3829 6535
subst 6502 6526 6503 6531 6536
subst 6502 6503 6468 6525 6537
refl 6235
law 6539
subst 6501 6234 6468 6538 6540
subst 6467 6469 6242 6500 6541
refl 6464
law 6543
subst 6466 6235 6242 6542 6544
* 1 6238
= 6239 6546
refl 6236
law 6548
subst 6547 371 3748 3829 6549
subst 6240 6464 6403 6545 6550
subst 6240 6403 6244 6463 6551
subst 6240 6244 6224 6402 6552
* 371 2430
= 6554 6239
refl 142
law 6556
subst 5358 142 6234 3486 6557
subst 6555 6234 142 6558 6549
subst 6233 6236 6224 6553 6559
subst 6228 6230 6224 6560 3486
= 2606 3954
= 1 6225
= 1 496
refl 540
law 6565
subst 6564 540 4052 3486 6566
refl 4052
law 6568
subst 6563 4052 540 6567 6569
refl 3910
law 6571
subst 6562 540 4052 6570 6572
subst 6227 3910 6224 6561 6573
+ 3576 3576
+ 3576 6575
+ 3576 6576
= 1 6226
+ 392 392
* 6579 6579
+ 836 836
* 6581 6581
= 6582 1
+ 6575 6575
+ 3585 3585
+ 6585 1
+ 3585 1
+ 3585 6587
= 6586 6588
+ 3910 5
+ 6590 1
+ 3910 8
= 6591 6592
all 6593
spec 23 3576 3486
spec 6594 3576 6595
spec 6589 6575 6596
* 392 6579
+ 6598 6598
* 836 6581
+ 6600 6600
= 6601 1
+ 6575 6598
+ 6585 6600
= 6604 6586
+ 836 1
* 836 6606
+ 3585 6493
= 6607 6608
* 540 8
* 540 5
* 540 1
+ 6611 6612
= 6610 6613
all 6614
spec 74 392 3486
spec 6615 392 6616
spec 6609 392 6617
refl 6603
law 6619
subst 6605 6598 6575 6618 6620
+ 1 6600
= 6601 6622
refl 6599
law 6624
subst 6623 6598 6575 6618 6625
subst 6602 6603 6584 6621 6626
* 6581 1
+ 6493 6493
= 6628 6629
+ 540 5
* 6631 1
+ 6612 59
= 6632 6633
all 6634
spec 80 392 3486
spec 6635 392 6636
spec 6630 6579 6637
subst 6583 6599 6584 6627 6638
subst 6583 6584 6577 6597 6639
* 6579 4052
* 6581 6225
= 6642 6628
= 6225 1
* 3748 392
* 3748 836
= 6646 1
* 51 392
+ 6648 6648
* 51 836
+ 6650 6650
= 6651 1
+ 392 6648
+ 836 6650
= 6654 6606
spec 56 392 3486
refl 6653
law 6657
subst 6655 6648 392 6656 6658
+ 1 6650
= 6651 6660
refl 6649
law 6662
subst 6661 6648 392 6656 6663
subst 6652 6653 6579 6659 6664
spec 3887 392 3893
subst 6647 6649 6579 6665 6666
* 1 836
= 6225 6668
subst 6669 371 3748 3829 6569
subst 6644 6645 6579 6667 6670
refl 6641
law 6672
subst 6643 4052 6579 6671 6673
* 1 6225
= 6226 6675
refl 6223
law 6677
subst 6676 4052 6579 6671 6678
subst 6227 6641 6580 6674 6679
subst 6227 6580 6577 6640 6680
subst 6578 6223 6577 6681 6678
* 3576 3750
* 3585 3750
= 6684 1
* 3576 51
* 3576 3749
+ 6686 6687
* 3585 51
* 3585 3749
+ 6689 6690
= 6691 1
+ 3576 6687
+ 3585 6690
= 6694 6587
= 6690 1
* 3576 3748
+ 6686 6697
* 3585 3748
+ 6689 6699
= 6700 1
+ 3576 6697
+ 3585 6699
= 6703 6587
= 6699 1
+ 6686 6686
+ 6689 6689
= 6707 1
+ 3576 6686
+ 3585 6689
= 6710 6587
spec 53 3576 3486
refl 6709
law 6713
subst 6711 6686 3576 6712 6714
+ 1 6689
= 6707 6716
refl 6706
law 6718
subst 6717 6686 3576 6712 6719
subst 6708 6709 6575 6715 6720
* 3585 585
+ 6689 6218
= 6722 6723
* 3910 8
* 3910 5
* 3910 1
+ 6726 6727
= 6725 6728
all 6729
spec 74 3576 3486
spec 6730 51 6731
spec 6724 51 6732
subst 6705 6706 6575 6721 6733
refl 6702
law 6735
subst 6704 6697 6575 6734 6736
+ 1 6699
= 6700 6738
refl 6698
law 6740
subst 6739 6686 3576 6712 6741
subst 6701 6702 6576 6737 6742
spec 6724 3748 6732
subst 6696 6698 6576 6743 6744
refl 6693
law 6746
subst 6695 6687 6576 6745 6747
+ 1 6690
= 6691 6749
refl 6688
law 6751
subst 6750 6686 3576 6712 6752
subst 6692 6693 6577 6748 6753
spec 6724 3749 6732
subst 6685 6688 6577 6754 6755
= 6221 6218
* 3576 2587
refl 6758
law 6759
subst 6757 2587 3750 3839 6760
subst 6222 6683 6577 6756 6761
subst 6222 6577 6223 6682 6762
subst 6222 6223 6224 6574 6763
subst 6220 2587 208 3486 6764
mp 6203 6217 6765
mp 6200 3486 6766
intro 6767
gen 6768
mp 6171 6199 6769
intro 6770
dne 6771
refl 3568
law 6773
subst 5651 3568 6129 6772 6774
mp 6130 6169 6775
= 7 1674
imp 6777 89
all 6778
imp 6779 89
imp 6780 89
imp 2624 6781
imp 6782 89
imp 6783 89
imp 1813 6784
imp 6785 89
imp 6786 89
imp 2620 6787
imp 6788 89
imp 6789 89
all 6790
imp 6791 89
imp 6792 89
all 6793
imp 6794 89
imp 6795 89
all 6796
imp 6797 89
= 7 1572
imp 6799 89
all 6800
imp 6801 89
imp 6802 89
imp 2624 6803
imp 6804 89
imp 6805 89
imp 1813 6806
imp 6807 89
imp 6808 89
imp 2620 6809
imp 6810 89
imp 6811 89
all 6812
imp 6813 89
imp 6814 89
all 6815
imp 6816 89
imp 6817 89
all 6818
imp 6819 89
= 255 677
= 142 2606
imp 6822 89
imp 6821 6823
imp 6824 89
imp 6825 89
all 6826
imp 6827 89
imp 6828 89
all 6829
= 255 2606
imp 6831 89
imp 6119 6832
imp 6833 89
imp 6834 89
all 6835
imp 6836 89
imp 6837 89
all 6838
imp 6839 89
imp 6141 6840
imp 3023 6841
= 2271 2606
imp 6140 3215
imp 6844 89
imp 6845 89
all 6846
imp 6847 89
imp 6848 89
all 6849
imp 6850 89
imp 6843 6851
imp 5440 6852
all 6853
spec 3227 127 3486
spec 6854 17 6855
spec 6842 1 6856
mp 5160 6857 3486
mp 6120 6858 3486
= 7 4307
imp 6860 89
all 6861
imp 6862 89
imp 6863 89
imp 2624 6864
imp 6865 89
imp 6866 89
imp 1813 6867
imp 6868 89
imp 6869 89
imp 2620 6870
imp 6871 89
imp 6872 89
all 6873
imp 6874 89
imp 6875 89
all 6876
imp 6877 89
imp 6878 89
all 6879
imp 6880 89
= 7 4580
imp 6882 89
all 6883
imp 6884 89
imp 6885 89
imp 2624 6886
imp 6887 89
imp 6888 89
imp 1813 6889
imp 6890 89
imp 6891 89
imp 2620 6892
imp 6893 89
imp 6894 89
all 6895
imp 6896 89
imp 6897 89
all 6898
imp 6899 89
imp 6900 89
all 6901
imp 6902 89
imp 5034 6864
imp 6904 89
imp 6905 89
imp 1813 6906
imp 6907 89
imp 6908 89
imp 450 6909
imp 6910 89
imp 6911 89
all 6912
imp 6913 89
imp 6914 89
all 6915
imp 6916 89
spec 6901 5 3486
spec 6915 1 3486
= 3349 1227
= 254 1674
imp 6921 89
all 6922
imp 6923 89
imp 6924 89
imp 6920 6925
imp 6926 89
imp 6927 89
imp 207 6928
imp 6929 89
imp 6930 89
imp 1813 6931
imp 6932 89
spec 6812 127 3486
mp 207 3486 3486
= 2623 1
+ 3568 3018
+ 3576 3568
= 6938 1
subst 6564 540 6937 3486 6566
subst 6939 540 1227 3486 6940
+ 2606 2622
= 6942 6938
= 1 1958
= 1 392
refl 255
law 6946
subst 6945 255 677 3486 6947
refl 677
law 6949
subst 6944 677 255 6948 6950
= 5831 6938
subst 5358 142 2606 3486 6557
refl 2606
law 6954
subst 3135 2606 142 6953 6955
refl 6937
law 6957
subst 6952 142 2606 6956 6958
subst 6943 255 677 6951 6959
subst 6936 6937 1227 6941 6960
mp 6920 3486 6961
+ 1682 1
= 6963 1674
imp 6964 89
all 6965
imp 6966 89
= 254 1682
imp 6968 89
all 6969
imp 6970 89
= 471 1580
imp 6972 89
all 6973
imp 6974 89
+ 1580 1
= 6976 5
imp 6977 89
all 6978
imp 6979 89
= 471 5
imp 6981 89
all 6982
imp 6983 89
imp 6980 6984
imp 6975 6985
= 4240 17
imp 6987 89
all 6988
imp 6989 89
= 4240 5
imp 6991 89
all 6992
imp 6993 89
imp 123 6994
imp 6990 6995
all 6996
s 540
spec 140 276 3486
spec 6997 6998 6999
spec 6986 451 7000
= 143 496
imp 7002 89
all 7003
imp 7004 89
+ 255 1
= 7006 5
imp 7007 89
all 7008
imp 7009 89
= 471 6
imp 7011 89
all 7012
imp 7013 89
imp 7010 7014
spec 190 127 3486
spec 7015 540 7016
subst 6564 540 1227 3486 6566
= 8 3568
imp 7019 89
all 7020
imp 7021 89
* 51 127
spec 56 127 3486
= 143 142
imp 7025 89
all 7026
imp 7027 89
* 51 255
+ 7029 1
= 7030 2271
imp 7031 89
all 7032
imp 7033 89
imp 7010 7034
imp 2402 7035
= 585 392
imp 7037 89
all 7038
imp 7039 89
* 51 17
+ 7041 1
= 7042 2428
imp 7043 89
all 7044
imp 7045 89
imp 123 7046
imp 7040 7047
all 7048
= 7042 163
imp 7050 89
all 7051
imp 7052 89
imp 123 7053
imp 811 7054
all 7055
all 7056
spec 172 51 3486
spec 7057 127 7058
spec 7049 127 7059
spec 7036 127 7060
imp 3153 89
= 2 142
imp 7063 89
all 7064
imp 7065 89
imp 6180 598
imp 112 7067
spec 225 0 3486
spec 7068 127 7069
spec 112 127 3486
mp 7066 7070 7071
refl 0
law 7073
subst 206 0 127 3486 7074
mp 449 3486 7075
intro 7076
mp 7062 7072 7077
mp 697 7061 7078
spec 107 127 3486
mp 7028 7079 7080
subst 7022 7023 127 7024 7081
subst 7010 1227 540 7018 7082
mp 7005 7017 7083
mp 6971 7001 7084
+ 3910 3585
= 1 1674
refl 451
law 7088
subst 7087 451 7086 3486 7089
s 3954
+ 7091 1
+ 3954 3910
= 7092 7093
imp 7094 89
all 7095
imp 7096 89
= 6963 7091
imp 7098 89
all 7099
imp 7100 89
s 4021
= 6976 7102
imp 7103 89
all 7104
imp 7105 89
+ 7102 1
= 7107 5
imp 7108 89
all 7109
imp 7110 89
imp 7111 6980
imp 7106 7112
s 1674
+ 7114 1
= 7115 17
imp 7116 89
all 7117
imp 7118 89
= 7115 5
imp 7120 89
all 7121
imp 7122 89
imp 123 7123
imp 7119 7124
all 7125
spec 140 6998 3486
spec 7126 4508 7127
spec 7113 7086 7128
+ 496 1
= 7130 3954
imp 7131 89
all 7132
imp 7133 89
+ 451 1
= 7135 5
imp 7136 89
all 7137
imp 7138 89
= 6976 6
imp 7140 89
all 7141
imp 7142 89
imp 7139 7143
spec 190 540 3486
spec 7144 3910 7145
= 8 4021
imp 7147 89
all 7148
imp 7149 89
* 51 540
spec 56 540 3486
= 7130 496
imp 7153 89
all 7154
imp 7155 89
= 585 496
imp 7157 89
all 7158
imp 7159 89
= 585 451
imp 7161 89
all 7162
imp 7163 89
* 51 451
+ 7165 1
* 451 5
= 7166 7167
imp 7168 89
all 7169
imp 7170 89
imp 7139 7171
imp 7164 7172
= 585 1674
imp 7174 89
all 7175
imp 7176 89
* 1674 5
= 7042 7178
imp 7179 89
all 7180
imp 7181 89
imp 123 7182
imp 7177 7183
all 7184
spec 7057 540 7058
spec 7185 540 7186
spec 7173 540 7187
= 0 540
imp 7189 89
= 2 496
imp 7191 89
all 7192
imp 7193 89
spec 7068 540 7069
spec 112 540 3486
mp 7194 7195 7196
= 540 0
subst 206 0 540 3486 7074
mp 7198 3486 7199
intro 7200
mp 7190 7197 7201
mp 7160 7188 7202
spec 107 540 3486
mp 7156 7203 7204
subst 7150 7151 540 7152 7205
mp 7134 7146 7206
mp 7101 7129 7207
+ 3585 3910
= 1 7093
+ 3954 1
+ 1 3954
= 7211 7212
spec 15 3910 3486
spec 7213 3585 7214
refl 7086
law 7216
subst 7210 7086 7209 7215 7217
+ 3954 4021
= 7 7219
imp 7220 89
all 7221
imp 7222 89
+ 0 3910
spec 3 3910 3486
= 7211 3954
imp 7226 89
all 7227
imp 7228 89
= 585 3910
imp 7230 89
all 7231
imp 7232 89
= 585 3954
imp 7234 89
all 7235
imp 7236 89
+ 4021 1
= 7238 5
imp 7239 89
all 7240
imp 7241 89
+ 0 4021
s 7243
+ 7244 1
+ 3954 5
= 7245 7246
imp 7247 89
all 7248
imp 7249 89
imp 7242 7250
imp 7237 7251
= 585 4021
imp 7253 89
all 7254
imp 7255 89
+ 0 17
s 7257
+ 7258 1
+ 4021 5
= 7259 7260
imp 7261 89
all 7262
imp 7263 89
imp 123 7264
imp 7256 7265
all 7266
= 7259 150
imp 7268 89
all 7269
imp 7270 89
imp 123 7271
imp 811 7272
all 7273
all 7274
spec 3203 0 3486
spec 7275 3585 7276
spec 7267 3910 7277
spec 7252 3910 7278
= 585 540
imp 7280 89
all 7281
imp 7282 89
* 496 5
= 585 7284
imp 7285 89
all 7286
imp 7287 89
imp 598 7288
imp 7160 7289
spec 605 836 3486
spec 7290 836 7291
= 0 836
imp 7293 89
= 2 540
imp 7295 89
all 7296
imp 7297 89
spec 7068 836 7069
spec 112 836 3486
mp 7298 7299 7300
subst 206 0 836 3486 7074
mp 3583 3486 7302
intro 7303
mp 7294 7301 7304
mp 7283 7292 7305
mp 7283 7306 7305
mp 7233 7279 7307
spec 107 3910 3486
mp 7229 7308 7309
subst 7223 7224 3910 7225 7310
subst 7111 7209 7086 7218 7311
mp 7097 7208 7312
subst 6980 7086 451 7090 7313
mp 6967 7085 7314
mp 6924 6962 7315
intro 7316
mp 6927 6935 7317
intro 7318
mp 6930 5082 7319
intro 7320
mp 6933 6934 7321
intro 7322
mp 6814 6919 7323
intro 7324
mp 6917 6918 7325
intro 7326
intro 7327
= 255 1
= 677 1
mul0 0
law 7331
= 2606 1843
refl 1
law 7334
subst 1785 1 0 3486 7335
refl 1843
law 7337
subst 7333 0 1 7336 7338
subst 7330 1843 0 7332 7339
subst 7329 2606 0 7340 3486
mp 447 3486 7341
intro 7342
mp 448 7343 3486
intro 7344
mp 207 7328 7345
intro 7346
= 392 1
= 1958 1
subst 1998 5 0 3486 4888
subst 7333 0 5 7350 7338
subst 7349 1843 0 7332 7351
subst 7348 677 0 7352 3486
mp 445 3486 7353
intro 7354
mp 446 7355 3486
intro 7356
mp 1813 7347 7357
intro 7358
mp 6822 3486 3486
intro 7360
intro 7361
mp 6824 3486 7362
intro 7363
dne 7364
mp 6822 7359 7365
intro 7366
mp 6821 3486 3486
intro 7368
intro 7369
mp 6824 3486 7370
intro 7371
dne 7372
mp 6821 7367 7373
intro 7374
mp 6825 7375 3486
mp 6903 3486 7376
intro 7377
gen 7378
mp 6827 3486 7379
intro 7380
dne 7381
mp 6881 3486 7382
intro 7383
gen 7384
mp 6830 6859 7385
intro 7386
dne 7387
intro 7388
= 836 1
subst 7390 677 0 7352 3486
mp 3574 3486 7391
intro 7392
mp 3575 7393 3486
intro 7394
mp 1813 7389 7395
intro 7396
mp 6120 3486 3486
intro 7398
intro 7399
mp 6122 3486 7400
intro 7401
dne 7402
mp 6120 7397 7403
intro 7404
mp 6119 3486 3486
intro 7406
intro 7407
mp 6122 3486 7408
intro 7409
dne 7410
mp 6119 7405 7411
intro 7412
mp 6123 7413 3486
mp 6820 3486 7414
intro 7415
gen 7416
mp 6125 3486 7417
intro 7418
dne 7419
mp 6798 3486 7420
intro 7421
gen 7422
mp 6128 6776 7423
intro 7424
dne 7425
intro 7426
+ 1958 2606
= 255 7428
= 59 161
imp 7430 89
all 7431
imp 7432 89
imp 7433 441
imp 5270 7434
all 7435
imp 3206 7436
imp 7429 7437
= 392 2613
imp 5311 3305
all 7440
imp 2635 7441
imp 7439 7442
all 7443
spec 3311 142 3486
spec 7444 5 7445
spec 7438 1 7446
mp 5968 7447 3486
mp 2635 7448 3486
mp 6118 7427 7449
intro 7450
= 142 1
= 6234 1
* 5 0
* 371 7454
* 17 0
* 371 7456
= 7457 1
* 3748 0
mul0 3748
law 7460
* 3748 7454
* 3748 7456
= 7463 3885
mul0 5
law 7465
refl 7462
law 7467
subst 7464 7454 0 7466 7468
* 1 7456
= 7457 7470
refl 7455
law 7472
subst 7471 371 3748 3829 7473
subst 7458 7462 7459 7469 7474
subst 7458 7459 0 7461 7475
* 371 70
= 7477 7457
subst 7478 0 1 7336 7473
subst 7453 7455 0 7476 7479
subst 7452 3268 0 7480 3486
mp 449 3486 7481
intro 7482
mp 450 7483 3486
intro 7484
mp 207 7451 7485
intro 7486
* 371 48
* 371 2380
= 7489 1
* 3748 48
* 3748 2380
= 7492 3885
spec 49 1 3486
refl 7491
law 7495
subst 7493 48 0 7494 7496
* 1 2380
= 7489 7498
refl 7488
law 7500
subst 7499 371 3748 3829 7501
subst 7490 7491 7459 7497 7502
subst 7490 7459 0 7461 7503
* 371 64
= 7505 7489
subst 7506 0 5 7350 7501
subst 7453 7488 0 7504 7507
subst 7452 3268 0 7508 3486
mp 449 3486 7509
intro 7510
mp 450 7511 3486
intro 7512
mp 1813 7487 7513
intro 7514
mp 2635 3486 3486
intro 7516
intro 7517
mp 5969 3486 7518
intro 7519
dne 7520
mp 2635 7515 7521
intro 7522
mp 5968 3486 3486
intro 7524
intro 7525
mp 5969 3486 7526
intro 7527
dne 7528
mp 5968 7523 7529
intro 7530
mp 5970 3486 3486
intro 7532
intro 7533
mp 5972 3486 7534
intro 7535
dne 7536
mp 5970 7531 7537
intro 7538
mp 5967 3486 3486
intro 7540
intro 7541
mp 5972 3486 7542
intro 7543
dne 7544
mp 5967 7539 7545
intro 7546
mp 5973 3486 3486
intro 7548
intro 7549
mp 5975 3486 7550
intro 7551
dne 7552
mp 5973 7547 7553
intro 7554
mp 5965 3486 3486
intro 7556
intro 7557
mp 5975 3486 7558
intro 7559
dne 7560
mp 5965 7555 7561
intro 7562
mp 5976 7563 3486
mp 6116 3486 7564
intro 7565
gen 7566
mp 5978 3486 7567
intro 7568
dne 7569
mp 6094 3486 7570
intro 7571
gen 7572
mp 5981 6072 7573
intro 7574
dne 7575
intro 7576
imp 2116 1998
= 2127 127
imp 7579 89
all 7580
imp 7581 89
imp 7582 89
imp 2125 7583
imp 7584 89
imp 2121 7585
imp 7586 89
imp 7578 7587
imp 7588 89
subst 7589 1 0 3486 3486
mp 3325 7577 7590
intro 7591
= 0 51
= 585 51
imp 7594 89
all 7595
imp 7596 89
spec 6181 51 6182
= 3816 51
spec 7595 0 3486
mp 7599 7600 3820
intro 7601
mp 7597 7598 7602
refl 51
law 7604
subst 441 51 0 3486 7605
mp 7593 7603 7606
intro 7607
mp 5957 3486 5376
intro 7609
dne 7610
mp 206 3486 7611
intro 7612
mp 5959 3486 7613
mp 5960 3486 3486
intro 7615
intro 7616
mp 5962 7614 7617
intro 7618
dne 7619
mp 5960 7608 7620
intro 7621
dne 7622
mp 206 3486 7623
intro 7624
mp 207 7625 5375
intro 7626
dne 7627
mp 206 7592 7628
intro 7629
= 5987 1227
imp 2116 2719
= 3026 127
imp 7633 89
all 7634
imp 7635 89
imp 7636 89
imp 1223 7637
imp 7638 89
imp 2121 7639
imp 7640 89
imp 7632 7641
imp 7642 89
= 1 836
imp 2116 7644
= 2127 540
imp 7646 89
all 7647
imp 7648 89
imp 7649 89
imp 2125 7650
imp 7651 89
imp 2121 7652
imp 7653 89
imp 7645 7654
imp 7655 89
imp 7656 3055
imp 7643 7657
imp 5995 7658
imp 7631 7659
+ 1227 3910
= 7661 3018
= 59 451
imp 7663 89
all 7664
imp 7665 89
imp 7666 441
imp 705 7667
all 7668
imp 2116 2397
= 3026 142
imp 7671 89
all 7672
imp 7673 89
imp 7674 89
imp 1223 7675
imp 7676 89
imp 2121 7677
imp 7678 89
imp 7670 7679
imp 7680 89
= 1 540
imp 2116 7682
= 2127 496
imp 7684 89
all 7685
imp 7686 89
imp 7687 89
imp 2125 7688
imp 7689 89
imp 2121 7690
imp 7691 89
imp 7683 7692
imp 7693 89
imp 7694 3055
imp 7681 7695
imp 7669 7696
imp 7662 7697
all 7698
+ 3018 3954
= 7700 1958
= 59 1674
imp 7702 89
all 7703
imp 7704 89
imp 7705 441
imp 2785 7706
all 7707
imp 2116 6564
= 2127 451
imp 7710 89
all 7711
imp 7712 89
imp 7713 89
imp 2125 7714
imp 7715 89
imp 2121 7716
imp 7717 89
imp 7709 7718
imp 7719 89
imp 7720 3055
imp 3037 7721
imp 7708 7722
imp 7701 7723
all 7724
all 7725
+ 3568 1227
= 7727 1958
imp 5270 3021
all 7729
= 5 255
imp 2116 7731
= 3026 392
imp 7733 89
all 7734
imp 7735 89
imp 7736 89
imp 1223 7737
imp 7738 89
imp 2121 7739
imp 7740 89
imp 7732 7741
imp 7742 89
imp 7743 3056
imp 7730 7744
imp 7728 7745
all 7746
all 7747
all 7748
spec 3063 5 3486
spec 7749 392 7750
spec 7726 17 7751
spec 7699 1 7752
spec 7660 51 7753
mp 5986 7754 6061
mp 5984 7755 6069
mp 2138 7756 3486
mp 5326 7757 3486
mp 5964 7630 7758
mp 5954 3486 7759
intro 7760
gen 7761
mp 5930 5932 7762
intro 7763
dne 7764
intro 7765
= 6047 2606
imp 2843 5313
imp 7767 7768
+ 3585 677
= 7770 2606
imp 5992 2841
all 7772
imp 2843 7773
imp 7771 7774
all 7775
spec 3303 255 3486
spec 7776 1 7777
spec 7769 5 7778
mp 5756 7779 3486
mp 2635 7780 3486
mp 5704 7766 7781
intro 7782
mp 5756 7783 3486
intro 7784
= 3018 0
spec 2611 142 3486
= 3568 1
subst 7788 3268 0 7480 3486
mp 7786 7787 7789
mp 447 3486 7790
intro 7791
mp 448 7792 3486
intro 7793
mp 207 7785 7794
intro 7795
subst 7788 3268 0 7508 3486
mp 7786 7787 7797
mp 447 3486 7798
intro 7799
mp 448 7800 3486
intro 7801
mp 1813 7796 7802
intro 7803
mp 5758 3486 7518
intro 7805
dne 7806
mp 2635 7804 7807
intro 7808
mp 5757 3486 3486
intro 7810
intro 7811
mp 5758 3486 7812
intro 7813
dne 7814
mp 5757 7809 7815
intro 7816
mp 5759 3486 3486
intro 7818
intro 7819
mp 5761 3486 7820
intro 7821
dne 7822
mp 5759 7817 7823
intro 7824
mp 5756 3486 3486
intro 7826
intro 7827
mp 5761 3486 7828
intro 7829
dne 7830
mp 5756 7825 7831
intro 7832
mp 5762 3486 3486
intro 7834
intro 7835
mp 5764 3486 7836
intro 7837
dne 7838
mp 5762 7833 7839
intro 7840
mp 5754 3486 3486
intro 7842
intro 7843
mp 5764 3486 7844
intro 7845
dne 7846
mp 5754 7841 7847
intro 7848
mp 5765 7849 3486
mp 5928 3486 7850
intro 7851
gen 7852
mp 5767 3486 7853
intro 7854
dne 7855
mp 5250 3486 7856
intro 7857
gen 7858
mp 5770 5910 7859
intro 7860
dne 7861
intro 7862
+ 1111 0
= 7864 1
= 1 1111
= 1111 1
* 3748 5
= 7868 1
+ 373 373
= 7870 1
+ 1 55
+ 5 373
= 7873 8
spec 56 1 3486
refl 7872
law 7876
subst 7874 55 1 7875 7877
+ 1 373
= 7870 7879
refl 3886
law 7881
subst 7880 55 1 7875 7882
subst 7871 7872 2143 7878 7883
spec 3887 1 3893
subst 7869 3886 2143 7884 7885
= 1111 64
refl 2126
law 7888
subst 7887 371 3748 3829 7889
subst 7867 3885 2143 7886 7890
subst 7866 2126 2143 7891 7889
+ 2143 0
add0 2143
law 7894
+ 1 0
= 7864 7896
refl 2946
law 7898
subst 7897 2126 2143 7891 7899
subst 7865 7893 2143 7895 7900
subst 7865 2143 2126 7892 7901
= 1 7864
subst 7903 2946 17 3486 7899
subst 4276 2946 2126 7902 7904
mp 5753 7863 7905
intro 7906
mp 2121 3486 3486
mp 3315 7908 3486
intro 7909
mp 5752 7907 7910
mp 5249 3486 7911
intro 7912
gen 7913
mp 3317 3486 7914
intro 7915
dne 7916
intro 7917
mp 3318 3486 3486
intro 7919
intro 7920
mp 3320 3486 7921
intro 7922
dne 7923
mp 3318 7918 7924
intro 7925
intro 7908
intro 7927
mp 3320 3486 7928
intro 7929
dne 7930
mp 2121 7926 7931
intro 7932
mp 3322 3486 3486
intro 7934
intro 7935
mp 3324 3486 7936
intro 7937
dne 7938
= 3748 371
spec 2119 51 3486
refl 371
law 7942
subst 2018 371 3748 3829 7943
mp 7940 7941 7944
intro 7945
mp 2121 7939 7946
mp 3321 7933 7947
intro 7948
imp 705 2633
all 7950
imp 5536 3073
all 7952
imp 7951 7953
spec 3077 17 3486
spec 7954 5 7955
mp 2890 7956 3486
mp 5750 7949 7957
intro 7958
intro 7959
intro 7960
intro 7961
intro 7962
intro 7963
gen 7964
gen 7965
gen 7966
mp 3334 5743 7967
intro 7968
imp 2847 89
imp 815 7970
imp 1791 7971
all 7972
imp 705 1981
imp 1791 7974
all 7975
imp 7976 7951
spec 2637 17 3486
spec 7977 59 7978
imp 2919 89
imp 1783 7980
spec 204 51 3486
spec 7981 1 7982
mp 1783 3486 3486
intro 7984
intro 7985
mp 1790 3486 7986
intro 7987
dne 7988
mp 1783 7983 7989
subst 1785 1 51 3486 7335
mp 2919 7990 7991
intro 7992
spec 2889 1 3486
mp 749 7994 3486
mp 637 7995 3486
mp 441 7993 7996
intro 7997
imp 3068 749
imp 749 3068
imp 8000 89
imp 7999 8001
imp 637 3021
all 8003
imp 5747 815
imp 815 5747
imp 8006 89
imp 8005 8007
imp 8008 89
imp 8004 8009
imp 637 5271
all 8011
= 59 6341
imp 8013 89
all 8014
imp 8015 89
imp 8016 637
imp 637 8016
imp 8018 89
imp 8017 8019
imp 8020 89
imp 8012 8021
all 8022
spec 2867 17 3486
spec 8023 17 8024
spec 8010 1 8025
= 70 142
imp 8027 89
all 8028
imp 8029 89
mp 2001 3486 3486
intro 8031
intro 8032
mp 2003 3486 8033
intro 8034
dne 8035
spec 2000 1 8036
mp 637 8037 3486
mp 1784 8038 3486
subst 705 1 5 8039 3486
mp 8030 3486 8040
intro 8041
dne 8042
intro 8043
intro 8044
gen 8045
mp 2859 8026 8046
mp 7999 3486 3486
intro 8048
intro 8049
mp 8002 8047 8050
intro 8051
dne 8052
+ 1958 1227
= 59 8054
imp 8055 89
all 8056
imp 8057 89
= 70 1227
imp 8059 89
all 8060
imp 8061 89
+ 1227 5
= 70 8063
imp 8064 89
all 8065
imp 8066 89
imp 8067 1571
imp 8062 8068
spec 2170 1 3486
spec 2169 677 8070
spec 8069 1958 8071
= 70 163
imp 8073 89
all 8074
imp 8075 89
imp 2487 8076
spec 618 1 3486
spec 617 5 8078
spec 8077 5 8079
mp 637 8080 3486
mp 3072 8072 8081
+ 1227 1
+ 1 1227
= 8083 8084
spec 15 1958 3486
spec 8085 677 8086
subst 7452 3186 3294 8087 3486
subst 1571 127 3294 8088 3486
mp 8058 8082 8089
mp 3068 8053 8090
mp 749 3486 8091
intro 8092
mp 749 3486 3486
intro 8094
mp 1994 8093 8095
intro 8096
dne 8097
mp 749 7998 8098
intro 8099
imp 6134 749
imp 749 6134
imp 8102 89
imp 8101 8103
imp 8104 89
imp 8004 8105
spec 8023 5 8024
spec 8106 1 8107
mp 2859 8108 8046
mp 2860 3486 3486
intro 8110
intro 8111
mp 2863 8109 8112
intro 8113
dne 8114
mp 2847 8115 3486
mp 637 8100 8116
mp 89 3486 8117
intro 8118
imp 3072 637
imp 637 3072
imp 8121 89
imp 8120 8122
imp 8002 89
imp 2859 8124
imp 7433 637
imp 637 7433
imp 8127 89
imp 8126 8128
imp 8129 89
imp 8004 8130
all 8131
spec 2867 5 3486
spec 8132 5 8133
spec 8125 1 8134
subst 815 1 5 8039 3486
mp 2487 3486 8136
intro 8137
dne 8138
intro 8139
intro 8140
gen 8141
mp 2843 8135 8142
mp 8120 3486 3486
intro 8144
intro 8145
mp 8123 8143 8146
intro 8147
dne 8148
= 59 3151
imp 8150 89
all 8151
imp 8152 89
= 70 3018
imp 8154 89
all 8155
imp 8156 89
+ 3018 5
= 70 8158
imp 8159 89
all 8160
imp 8161 89
imp 8162 1571
imp 8157 8163
spec 2169 1958 8070
spec 8164 677 8165
= 70 2189
imp 8167 89
all 8168
imp 8169 89
imp 8030 8170
spec 617 17 8078
spec 8171 17 8172
mp 749 8173 3486
mp 3068 8166 8174
refl 3186
law 8176
subst 7452 3186 3186 8177 3486
subst 1571 127 3186 8178 3486
mp 8153 8175 8179
mp 3072 8149 8180
mp 637 3486 8181
intro 8182
mp 1981 8183 3520
intro 8184
dne 8185
mp 637 7998 8186
mp 89 3486 8187
intro 8188
mp 1994 8119 8189
intro 8190
dne 8191
intro 8192
intro 8193
intro 8194
gen 8195
mp 7973 7979 8196
intro 8197
intro 8198
gen 8199
gen 8200
gen 8201
mp 3312 7969 8202
intro 8203
imp 815 1994
imp 1791 8205
all 8206
spec 7977 5 7978
imp 749 2857
spec 8209 1 3486
mp 637 8210 3486
mp 749 8211 3486
mp 441 7993 8212
intro 8213
= 70 3568
imp 8215 89
all 8216
imp 8217 89
+ 3568 5
= 70 8219
imp 8220 89
all 8221
imp 8222 89
imp 1571 8223
imp 8218 8224
spec 2880 1 3486
spec 2879 1227 8226
spec 8225 1958 8227
= 70 255
imp 8229 89
all 8230
imp 8231 89
= 70 2271
imp 8233 89
all 8234
imp 8235 89
imp 8232 8236
spec 617 127 8078
spec 8237 127 8238
mp 815 8239 3486
mp 5747 8228 8240
mp 3068 8241 8174
subst 1571 3151 677 3486 8242
mp 3072 8149 8243
mp 637 3486 8244
intro 8245
mp 1981 8246 3520
intro 8247
dne 8248
mp 637 8214 8249
intro 8250
intro 8251
intro 8252
gen 8253
mp 8207 8208 8254
intro 8255
intro 8256
gen 8257
gen 8258
gen 8259
mp 3304 8204 8260
intro 8261
= 8054 1
= 1 3151
subst 8264 3186 3294 8087 8177
subst 8263 3186 2606 3486 8265
intro 8266
gen 8267
gen 8268
gen 8269
mp 3299 8262 8270
intro 8271
+ 142 2606
= 8273 677
imp 8274 5760
imp 8275 89
imp 8276 89
imp 6030 8277
imp 8278 89
imp 8279 89
all 8280
imp 8281 89
imp 8282 89
all 8283
imp 8284 89
imp 2121 3245
imp 8286 89
= 392 3268
+ 255 2606
= 8289 677
imp 8290 5971
imp 8291 89
imp 8292 89
imp 8288 8293
imp 8294 89
imp 8295 89
all 8296
imp 8297 89
imp 8298 89
all 8299
imp 8300 89
imp 2013 3169
imp 8302 89
= 836 3268
+ 392 2606
= 8305 677
= 255 2613
imp 8307 2639
imp 8308 89
imp 8309 89
imp 8306 8310
imp 8311 89
imp 8312 89
imp 8304 8313
imp 8314 89
imp 8315 89
all 8316
imp 8317 89
imp 8318 89
all 8319
imp 8320 89
= 254 142
imp 8322 89
all 8323
imp 8324 89
spec 196 127 3486
= 7006 142
imp 8327 89
all 8328
imp 8329 89
= 254 255
imp 8331 89
all 8332
imp 8333 89
= 471 392
imp 8335 89
all 8336
imp 8337 89
+ 392 1
= 8339 5
imp 8340 89
all 8341
imp 8342 89
imp 8343 6984
imp 8338 8344
spec 6997 142 6999
spec 8345 127 8346
* 371 17
+ 8348 51
s 8349
+ 8350 1
= 8351 5
imp 8352 89
all 8353
imp 8354 89
+ 1112 1
= 8356 8348
imp 8357 89
all 8358
imp 8359 89
s 8348
+ 8361 1
* 371 127
= 8362 8363
imp 8364 89
all 8365
imp 8366 89
+ 8363 5
= 8351 8368
imp 8369 89
all 8370
imp 8371 89
imp 598 8372
imp 8367 8373
s 8363
+ 8375 1
= 8376 4060
imp 8377 89
all 8378
imp 8379 89
+ 8363 17
s 8381
+ 8382 1
+ 4060 5
= 8383 8384
imp 8385 89
all 8386
imp 8387 89
imp 123 8388
imp 8380 8389
all 8390
+ 4061 1
= 8392 127
imp 8393 89
all 8394
imp 8395 89
+ 4060 17
s 8397
+ 8398 1
= 8399 150
imp 8400 89
all 8401
imp 8402 89
imp 123 8403
imp 8396 8404
all 8405
all 8406
spec 3203 2126 3486
spec 8407 1111 8408
spec 8391 51 8409
spec 8374 51 8410
= 7 8363
imp 8412 89
all 8413
imp 8414 89
* 5 371
= 8416 1
* 1 3748
* 5 3748
= 8419 1
+ 52 52
* 5 51
+ 8422 8422
= 8423 1
+ 1 52
+ 5 8422
= 8426 8
spec 53 1 3486
refl 8425
law 8429
subst 8427 52 1 8428 8430
+ 1 8422
= 8423 8432
refl 8421
law 8434
subst 8433 52 1 8428 8435
subst 8424 8425 2143 8431 8436
* 5 585
+ 8422 59
= 8438 8439
spec 74 1 3486
spec 73 51 8441
spec 8440 51 8442
subst 8420 8421 2143 8437 8443
= 8416 59
refl 3902
law 8446
subst 8445 371 3748 3829 8447
subst 8417 8418 2143 8444 8448
subst 8417 2143 2126 7892 8449
* 17 371
s 8451
+ 8452 1
= 8453 5
imp 8454 89
all 8455
imp 8456 89
= 8451 1
+ 5 5
= 1 8348
= 8348 1
* 3748 17
= 8462 1
+ 7041 7041
= 8464 1
+ 17 7041
= 8466 25
spec 56 5 3486
refl 7873
law 8469
subst 8467 373 5 8468 8470
+ 1 7041
= 8464 8472
refl 7870
law 8474
subst 8473 373 5 8468 8475
subst 8465 7873 8459 8471 8476
spec 3887 5 3893
subst 8463 7870 8459 8477 8478
* 1 17
= 8348 8480
refl 1111
law 8482
subst 8481 371 3748 3829 8483
subst 8461 7868 8459 8479 8484
subst 8460 1111 8459 8485 8483
* 17 3748
= 8487 1
* 17 51
+ 8489 8489
= 8490 1
+ 17 8489
= 8492 25
spec 53 5 3486
refl 8426
law 8495
subst 8493 8422 5 8494 8496
+ 1 8489
= 8490 8498
refl 8423
law 8500
subst 8499 8422 5 8494 8501
subst 8491 8426 8459 8497 8502
* 17 585
+ 8489 70
= 8504 8505
* 127 8
+ 163 607
= 8507 8508
all 8509
spec 74 5 3486
spec 8510 51 8511
spec 8506 51 8512
subst 8488 8423 8459 8503 8513
= 8451 70
refl 8416
law 8516
subst 8515 371 3748 3829 8517
subst 8458 8419 8459 8514 8518
subst 8458 8459 1111 8486 8519
= 8453 163
imp 8521 89
all 8522
imp 8523 89
imp 1783 8524
imp 2121 8525
imp 980 8526
= 416 142
imp 8528 89
all 8529
imp 8530 89
s 686
+ 8532 1
= 8533 2189
imp 8534 89
all 8535
imp 8536 89
imp 123 8537
imp 594 8538
imp 8531 8539
all 8540
spec 1943 1 3486
spec 1942 5 8542
spec 8541 371 8543
spec 8527 371 8544
imp 641 756
spec 251 5 3486
spec 8546 1 8547
mp 215 8548 3486
mp 249 8545 8549
mp 2121 8550 7946
spec 107 371 3486
mp 2013 8551 8552
subst 8457 8416 1111 8520 8553
subst 8415 3902 2126 8450 8554
mp 8360 8411 8555
spec 107 51 3486
mp 7597 8556 8557
subst 8355 2542 142 3486 8558
subst 5015 2556 127 3486 8559
mp 8334 8347 8560
+ 3018 1
= 8562 3018
imp 8563 89
all 8564
imp 8565 89
s 3018
+ 8567 1
* 253 253
= 8568 8569
imp 8570 89
all 8571
imp 8572 89
imp 8573 89
imp 8566 8574
imp 8575 89
+ 3568 1
= 8577 3018
imp 8578 89
all 8579
imp 8580 89
+ 3576 1
= 8582 3568
imp 8583 89
all 8584
imp 8585 89
= 1869 3568
imp 8587 89
all 8588
imp 8589 89
s 3568
+ 8591 1
= 8592 1863
imp 8593 89
all 8594
imp 8595 89
imp 8596 89
imp 8590 8597
imp 8598 89
imp 8599 8343
imp 8586 8600
= 1959 3576
imp 8602 89
all 8603
imp 8604 89
= 1869 3576
imp 8606 89
all 8607
imp 8608 89
= 4092 1863
imp 8610 89
all 8611
imp 8612 89
imp 8613 89
imp 8609 8614
imp 8615 89
imp 8616 123
imp 8605 8617
all 8618
spec 1978 1227 3486
spec 8619 142 8620
spec 8601 127 8621
+ 6938 1
= 8623 3018
imp 8624 89
all 8625
imp 8626 89
= 8577 6938
imp 8628 89
all 8629
imp 8630 89
+ 3585 3576
= 8582 8632
imp 8633 89
all 8634
imp 8635 89
+ 8632 1
= 8637 5
imp 8638 89
all 8639
imp 8640 89
= 8582 5
imp 8642 89
all 8643
imp 8644 89
imp 8641 8645
imp 8636 8646
= 6587 17
imp 8648 89
all 8649
imp 8650 89
= 6587 5
imp 8652 89
all 8653
imp 8654 89
imp 123 8655
imp 8651 8656
all 8657
spec 140 3018 3486
spec 8658 6937 8659
spec 8647 1227 8660
+ 3018 3568
= 8662 6937
spec 8629 3568 3486
= 1 6938
+ 1 3576
= 8582 8666
spec 15 3568 3486
spec 8667 3018 8668
subst 8665 6937 8662 8669 6958
mp 8663 8664 8670
intro 8671
mp 8631 8661 8672
= 6937 1227
imp 6939 8641
spec 125 6937 3486
spec 8675 1227 8676
mp 8674 8677 3486
mp 8627 8673 8678
mp 8581 8622 8679
spec 1876 127 3486
mp 8576 8680 8681
mp 8330 8561 8682
mp 8325 8326 8683
intro 8684
dne 8685
= 540 3268
+ 836 2606
= 8688 677
imp 7439 2639
imp 8690 89
imp 8691 89
imp 8689 8692
imp 8693 89
imp 8694 89
imp 8687 8695
imp 8696 89
imp 8697 89
all 8698
imp 8699 89
imp 8700 89
all 8701
imp 8702 89
+ 142 127
+ 8704 51
= 59 8705
imp 8706 89
all 8707
imp 8708 89
imp 8709 2633
all 8710
= 8705 677
= 17 2606
imp 8713 89
imp 8712 8714
imp 8715 89
imp 8716 89
all 8717
imp 8718 89
imp 8719 89
all 8720
+ 18 51
* 8722 1
= 8723 1227
+ 255 142
+ 8725 51
= 59 8726
imp 8727 89
all 8728
imp 8729 89
imp 8730 2841
all 8731
+ 2305 51
* 8733 5
= 8734 2606
= 8726 677
imp 8736 3215
imp 8737 89
imp 8738 89
all 8739
imp 8740 89
imp 8741 89
all 8742
imp 8743 89
imp 8735 8744
imp 8732 8745
+ 392 255
+ 8747 51
= 59 8748
imp 8749 89
all 8750
imp 8751 89
imp 8752 2841
all 8753
* 8705 5
= 8755 2606
= 8748 677
imp 8757 3215
imp 8758 89
imp 8759 89
all 8760
imp 8761 89
imp 8762 89
all 8763
imp 8764 89
imp 8756 8765
imp 8754 8766
all 8767
spec 3227 8722 3486
spec 8768 1 8769
spec 8746 127 8770
mp 8711 8771 3486
= 3018 8734
* 3018 208
* 8734 208
= 8774 8775
* 3568 208
* 8705 17
* 8778 208
= 8777 8779
= 3568 8778
imp 8780 8781
= 6201 236
= 3576 5
imp 8783 8784
all 8785
spec 244 3018 3486
spec 8786 8734 8787
spec 8782 1 8788
* 3568 1
* 8778 1
= 8790 8791
* 3568 2587
= 8793 1
* 2587 3018
* 8734 2587
* 2587 3568
= 8797 1
* 2587 8734
* 2587 8778
= 8800 1
* 5 127
+ 8802 8802
+ 8802 8803
+ 8802 8804
+ 6337 8805
+ 6337 8806
+ 6337 8807
+ 6337 8808
+ 5 8809
+ 5 8810
+ 5 8811
+ 5 8812
* 8778 2587
= 1 8814
= 8814 1
+ 6337 8802
+ 5 8817
* 8818 3750
+ 2805 2800
+ 17 8820
* 8821 3750
= 8822 1
+ 5 8459
+ 5 8824
+ 8825 8809
+ 17 17
+ 17 8827
+ 17 8828
+ 2800 2800
+ 2800 8830
+ 2800 8831
+ 2805 8832
+ 2805 8833
+ 2805 8834
+ 2805 8835
+ 8829 8836
= 8837 1
+ 8824 8809
+ 5 8839
+ 8828 8836
+ 17 8841
= 8842 25
= 8841 1
+ 8459 8809
+ 5 8845
+ 8827 8836
+ 17 8847
= 8848 25
+ 8827 1
+ 17 25
= 8850 8851
+ 127 8
= 174 8853
all 8854
spec 23 5 3486
spec 8855 5 8856
spec 8852 8809 8857
refl 8846
law 8859
subst 8849 8845 8811 8858 8860
+ 8828 1
+ 17 8850
= 8862 8863
spec 8855 8459 8856
spec 8864 8809 8865
subst 8844 8846 8812 8861 8866
refl 8840
law 8868
subst 8843 8839 8812 8867 8869
+ 8829 1
+ 17 8862
= 8871 8872
spec 8855 8824 8856
spec 8873 8809 8874
subst 8838 8840 8813 8870 8875
* 5 3750
* 8817 3750
+ 8877 8878
* 17 3750
* 8820 3750
+ 8880 8881
= 8882 1
+ 8825 8878
+ 8829 8881
= 8885 8871
= 8881 1
+ 6337 6468
+ 6337 8888
+ 8889 8805
+ 2805 6470
+ 2805 8891
+ 8892 8832
= 8893 1
+ 8888 8805
+ 6337 8895
+ 8891 8832
+ 2805 8897
= 8898 6488
= 8897 1
+ 6468 8805
+ 6337 8901
+ 6470 8832
+ 2805 8903
= 8904 6488
+ 6470 1
+ 2805 6488
= 8906 8907
* 127 142
+ 8909 5
+ 8910 1
+ 8909 8
= 8911 8912
all 8913
spec 23 6337 3486
spec 8914 6337 8915
spec 8908 8805 8916
refl 8902
law 8918
subst 8905 8901 8807 8917 8919
+ 8891 1
+ 2805 8906
= 8921 8922
spec 8914 6468 8915
spec 8923 8805 8924
subst 8900 8902 8808 8920 8925
refl 8896
law 8927
subst 8899 8895 8808 8926 8928
+ 8892 1
+ 2805 8921
= 8930 8931
spec 8914 8888 8915
spec 8932 8805 8933
subst 8894 8896 8809 8929 8934
* 6337 3750
* 8802 3750
+ 8936 8937
* 2805 3750
* 2800 3750
+ 8939 8940
= 8941 1
+ 8889 8937
+ 8892 8940
= 8944 8930
= 8940 1
* 8802 51
* 8802 3749
+ 8947 8948
* 2800 51
* 2800 3749
+ 8950 8951
= 8952 1
+ 8802 8948
+ 2800 8951
+ 2800 1
= 8955 8956
= 8951 1
* 8802 3748
+ 8947 8959
* 2800 3748
+ 8950 8961
= 8962 1
+ 8802 8959
+ 2800 8961
= 8965 8956
= 8961 1
+ 8947 8947
+ 8950 8950
= 8969 1
+ 8802 8947
+ 2800 8950
= 8972 8956
spec 53 8802 3486
refl 8971
law 8975
subst 8973 8947 8802 8974 8976
+ 1 8950
= 8969 8978
refl 8968
law 8980
subst 8979 8947 8802 8974 8981
subst 8970 8971 8803 8977 8982
* 2800 585
* 2800 1
+ 8950 8985
= 8984 8986
* 1037 8
* 1037 5
* 1037 1
+ 8989 8990
= 8988 8991
all 8992
spec 74 8802 3486
spec 8993 51 8994
spec 8987 51 8995
subst 8967 8968 8803 8983 8996
refl 8964
law 8998
subst 8966 8959 8803 8997 8999
+ 1 8961
= 8962 9001
refl 8960
law 9003
subst 9002 8947 8802 8974 9004
subst 8963 8964 8804 9000 9005
spec 8987 3748 8995
subst 8958 8960 8804 9006 9007
refl 8954
law 9009
subst 8957 8948 8804 9008 9010
+ 1 8951
= 8952 9012
refl 8949
law 9014
subst 9013 8947 8802 8974 9015
subst 8953 8954 8805 9011 9016
spec 8987 3749 8995
subst 8946 8949 8805 9017 9018
refl 8943
law 9020
subst 8945 8937 8805 9019 9021
+ 1 8940
= 8941 9023
= 8939 1
* 6337 51
* 6337 3749
+ 9026 9027
* 2805 51
* 2805 3749
+ 9029 9030
= 9031 1
+ 6337 9027
+ 2805 9030
= 9034 6488
= 9030 1
* 6337 3748
+ 9026 9037
* 2805 3748
+ 9029 9039
= 9040 1
+ 6337 9037
+ 2805 9039
= 9043 6488
= 9039 1
+ 9026 9026
+ 9029 9029
= 9047 1
+ 6337 9026
+ 2805 9029
= 9050 6488
spec 53 6337 3486
refl 9049
law 9053
subst 9051 9026 6337 9052 9054
+ 1 9029
= 9047 9056
refl 9046
law 9058
subst 9057 9026 6337 9052 9059
subst 9048 9049 6468 9055 9060
* 2805 585
* 2805 1
+ 9029 9063
= 9062 9064
* 8909 8
* 8909 5
* 8909 1
+ 9067 9068
= 9066 9069
all 9070
spec 74 6337 3486
spec 9071 51 9072
spec 9065 51 9073
subst 9045 9046 6468 9061 9074
refl 9042
law 9076
subst 9044 9037 6468 9075 9077
+ 1 9039
= 9040 9079
refl 9038
law 9081
subst 9080 9026 6337 9052 9082
subst 9041 9042 8888 9078 9083
spec 9065 3748 9073
subst 9036 9038 8888 9084 9085
refl 9033
law 9087
subst 9035 9027 8888 9086 9088
+ 1 9030
= 9031 9090
refl 9028
law 9092
subst 9091 9026 6337 9052 9093
subst 9032 9033 8889 9089 9094
spec 9065 3749 9073
subst 9025 9028 8889 9095 9096
refl 8938
law 9098
subst 9024 8936 8889 9097 9099
subst 8942 8943 8890 9022 9100
* 8820 1
+ 9063 8985
= 9102 9103
* 8910 1
+ 9068 59
= 9105 9106
all 9107
spec 80 6337 3486
spec 9108 8802 9109
spec 9104 3750 9110
subst 8887 8938 8890 9101 9111
subst 8887 8890 8809 8935 9112
refl 8884
law 9114
subst 8886 8878 8809 9113 9115
+ 1 8881
= 8882 9117
= 8880 1
* 5 3749
+ 8422 9120
* 17 3749
+ 8489 9122
= 9123 1
+ 5 9120
+ 17 9122
= 9126 25
= 9122 1
+ 8422 8419
+ 8489 8487
= 9130 1
+ 5 8419
+ 17 8487
= 9133 25
refl 9132
law 9135
subst 9134 8419 8459 8514 9136
+ 1 8487
= 9130 9138
refl 9129
law 9140
subst 9139 8422 5 8494 9141
subst 9131 9132 8824 9137 9142
spec 8506 3748 8512
subst 9128 9129 8824 9143 9144
refl 9125
law 9146
subst 9127 9120 8824 9145 9147
+ 1 9122
= 9123 9149
refl 9121
law 9151
subst 9150 8422 5 8494 9152
subst 9124 9125 8825 9148 9153
spec 8506 3749 8512
subst 9119 9121 8825 9154 9155
refl 8879
law 9157
subst 9118 8877 8825 9156 9158
subst 8883 8884 8826 9116 9159
* 8821 1
+ 70 9102
= 9161 9162
* 150 1
+ 607 59
= 9164 9165
all 9166
spec 80 5 3486
spec 9167 8817 9168
spec 9163 3750 9169
subst 8823 8879 8826 9160 9170
subst 8823 8826 8813 8876 9171
* 8818 2587
* 8821 2587
= 9174 9161
refl 9173
law 9176
subst 9175 2587 3750 3839 9177
= 8814 6334
= 8778 1
+ 51 2273
* 9181 5
+ 127 142
+ 51 9183
* 9184 17
= 9185 1
* 2273 5
+ 373 9187
* 9183 17
+ 7041 9189
= 9190 1
+ 5 9187
+ 17 9189
= 9193 25
= 9189 1
+ 69 163
+ 686 161
= 9197 1
+ 6337 163
+ 2805 161
= 9200 6488
* 1 142
= 2191 9202
spec 66 127 3486
spec 9203 5 9204
refl 9199
law 9206
subst 9201 163 8802 9205 9207
+ 1 161
= 9197 9209
refl 9196
law 9211
subst 9210 69 6337 6392 9212
subst 9198 9199 8817 9208 9213
* 9183 1
+ 607 2191
= 9215 9216
+ 142 5
* 9218 1
+ 2191 59
= 9219 9220
all 9221
spec 80 17 3486
spec 9222 127 9223
spec 9217 5 9224
subst 9195 9196 8817 9214 9225
refl 9192
law 9227
subst 9194 9187 8817 9226 9228
+ 1 9189
= 9190 9230
refl 9188
law 9232
subst 9231 373 5 8468 9233
subst 9191 9192 8818 9229 9234
* 9184 1
+ 55 9215
= 9236 9237
spec 3891 2273 3892
spec 9238 5 9239
subst 9186 9188 8818 9235 9240
= 8778 8480
= 8705 1
+ 2273 51
+ 9183 51
= 9245 1
+ 51 127
+ 17 9247
+ 127 585
+ 51 128
= 9249 9250
+ 142 8
+ 5 143
= 9252 9253
all 9254
spec 34 17 3486
spec 9255 51 9256
spec 9251 127 9257
+ 127 51
+ 17 9259
+ 142 51
+ 127 9261
= 9262 128
+ 1 142
= 143 9264
spec 15 127 3486
spec 9265 51 9266
refl 9260
law 9268
subst 9263 9259 9247 9267 9269
+ 9183 1
+ 127 143
= 9271 9272
+ 9218 1
= 9274 9252
all 9275
spec 23 17 3486
spec 9276 127 9277
spec 9273 51 9278
subst 9246 9260 9248 9270 9279
subst 9246 9248 9181 9258 9280
+ 1 51
= 8705 9282
spec 9265 17 9266
refl 8733
law 9285
subst 9283 2305 2273 9284 9286
subst 9243 9244 9181 9281 9287
refl 8734
law 9289
subst 9242 8733 9181 9288 9290
subst 9180 9182 8818 9241 9291
refl 8796
law 9293
subst 9179 8734 8818 9292 9294
subst 8816 9173 8819 9178 9295
subst 8816 8819 8813 9172 9296
subst 8815 8796 8813 9297 9294
* 3750 8818
* 3750 8821
= 9300 1
+ 6337 8804
+ 6337 9302
+ 6337 9303
+ 5 9304
+ 5 9305
+ 5 9306
+ 8818 9307
+ 2805 8831
+ 2805 9309
+ 2805 9310
+ 17 9311
+ 17 9312
+ 17 9313
+ 8821 9314
= 9315 1
+ 8817 9307
+ 5 9317
+ 8820 9314
+ 17 9319
= 9320 25
= 9319 1
+ 5 8808
+ 5 9323
+ 5 9324
+ 6337 9325
+ 17 8835
+ 17 9327
+ 17 9328
+ 2805 9329
= 9330 1
+ 6337 9324
+ 5 9332
+ 2805 9328
+ 17 9334
= 9335 25
= 9334 1
+ 6337 9323
+ 5 9338
+ 2805 9327
+ 17 9340
= 9341 25
+ 2805 25
+ 17 6488
= 9343 9344
+ 8909 1
+ 5 9346
= 8912 9347
all 9348
spec 34 6337 3486
spec 9349 5 9350
spec 9345 8808 9351
refl 9339
law 9353
subst 9342 9338 8810 9352 9354
spec 9345 9323 9351
subst 9337 9339 8811 9355 9356
refl 9333
law 9358
subst 9336 9332 8811 9357 9359
spec 9345 9324 9351
subst 9331 9333 8812 9360 9361
+ 8802 9307
+ 6337 9363
+ 2800 9314
+ 2805 9365
= 9366 6488
= 9365 1
+ 8802 9306
+ 5 9369
+ 2800 9313
+ 17 9371
= 9372 25
= 9371 1
+ 8802 9305
+ 5 9375
+ 2800 9312
+ 17 9377
= 9378 25
= 9377 1
+ 8802 9304
+ 5 9381
+ 2800 9311
+ 17 9383
= 9384 25
= 9383 1
+ 8802 9303
+ 6337 9387
+ 2800 9310
+ 2805 9389
= 9390 6488
= 9389 1
+ 8802 9302
+ 6337 9393
+ 2800 9309
+ 2805 9395
= 9396 6488
+ 2800 6488
+ 2805 8956
= 9398 9399
+ 1037 8
+ 1037 1
+ 5 9402
= 9401 9403
all 9404
spec 34 8802 3486
spec 9405 6337 9406
spec 9400 8804 9407
refl 9394
law 9409
subst 9397 9393 8806 9408 9410
spec 9400 9302 9407
subst 9392 9394 8807 9411 9412
refl 9388
law 9414
subst 9391 9387 8807 9413 9415
spec 9400 9303 9407
subst 9386 9388 8808 9416 9417
refl 9382
law 9419
subst 9385 9381 8808 9418 9420
+ 2800 25
+ 17 8956
= 9422 9423
spec 9405 5 9406
spec 9424 9304 9425
subst 9380 9382 9323 9421 9426
refl 9376
law 9428
subst 9379 9375 9323 9427 9429
spec 9424 9305 9425
subst 9374 9376 9324 9430 9431
refl 9370
law 9433
subst 9373 9369 9324 9432 9434
spec 9424 9306 9425
subst 9368 9370 9325 9435 9436
refl 9364
law 9438
subst 9367 9363 9325 9437 9439
+ 8820 1
= 9441 9399
spec 8914 8802 8915
spec 9442 9307 9443
subst 9322 9364 9326 9440 9444
subst 9322 9326 8812 9362 9445
refl 9318
law 9447
subst 9321 9317 8812 9446 9448
+ 8821 1
+ 17 9441
= 9450 9451
spec 8855 8817 8856
spec 9452 9307 9453
subst 9316 9318 8813 9449 9454
* 51 8818
* 3749 8818
+ 9456 9457
* 51 8821
* 3749 8821
+ 9459 9460
= 9461 1
+ 8818 9457
+ 8821 9460
= 9464 9450
= 9460 1
+ 6337 8803
+ 6337 9467
+ 5 9468
+ 5 9469
+ 8818 9470
+ 2805 8830
+ 2805 9472
+ 17 9473
+ 17 9474
+ 8821 9475
= 9476 1
+ 8817 9470
+ 5 9478
+ 8820 9475
+ 17 9480
= 9481 25
= 9480 1
+ 5 9303
+ 5 9484
+ 6337 9485
+ 17 9310
+ 17 9487
+ 2805 9488
= 9489 1
+ 6337 9484
+ 5 9491
+ 2805 9487
+ 17 9493
= 9494 25
spec 9345 9303 9351
refl 9492
law 9497
subst 9495 9491 9305 9496 9498
spec 9345 9484 9351
subst 9490 9492 9306 9499 9500
+ 8802 9470
+ 6337 9502
+ 2800 9475
+ 2805 9504
= 9505 6488
= 9504 1
+ 8802 9469
+ 5 9508
+ 2800 9474
+ 17 9510
= 9511 25
= 9510 1
+ 8802 9468
+ 5 9514
+ 2800 9473
+ 17 9516
= 9517 25
= 9516 1
+ 8802 9467
+ 6337 9520
+ 2800 9472
+ 2805 9522
= 9523 6488
spec 9400 8803 9407
refl 9521
law 9526
subst 9524 9520 9302 9525 9527
spec 9400 9467 9407
subst 9519 9521 9303 9528 9529
refl 9515
law 9531
subst 9518 9514 9303 9530 9532
spec 9424 9468 9425
subst 9513 9515 9484 9533 9534
refl 9509
law 9536
subst 9512 9508 9484 9535 9537
spec 9424 9469 9425
subst 9507 9509 9485 9538 9539
refl 9503
law 9541
subst 9506 9502 9485 9540 9542
spec 9442 9470 9443
subst 9483 9503 9486 9543 9544
subst 9483 9486 9306 9501 9545
refl 9479
law 9547
subst 9482 9478 9306 9546 9548
spec 9452 9470 9453
subst 9477 9479 9307 9549 9550
* 3748 8818
+ 9456 9552
* 3748 8821
+ 9459 9554
= 9555 1
+ 8818 9552
+ 8821 9554
= 9558 9450
= 9554 1
+ 8818 8818
+ 8821 8821
= 9562 1
+ 8817 8818
+ 5 9564
+ 8820 8821
+ 17 9566
= 9567 25
= 9566 1
+ 5 9467
+ 6337 9570
spec 9345 9467 9351
+ 8802 8818
+ 6337 9573
+ 2800 8821
+ 2805 9575
= 9576 6488
= 9575 1
+ 8802 8817
+ 5 9579
+ 2800 8820
+ 17 9581
= 9582 25
spec 9400 8802 9407
refl 9580
law 9585
subst 9583 9579 9467 9584 9586
spec 9424 8817 9425
subst 9578 9580 9570 9587 9588
refl 9574
law 9590
subst 9577 9573 9570 9589 9591
spec 9442 8818 9443
subst 9569 9574 9571 9592 9593
subst 9569 9571 9469 9572 9594
refl 9565
law 9596
subst 9568 9564 9469 9595 9597
spec 9452 8818 9453
subst 9563 9565 9470 9598 9599
+ 9456 9456
+ 9459 9459
= 9602 1
+ 8818 9456
+ 8821 9459
= 9605 9450
= 9459 1
* 51 8817
+ 373 9608
* 51 8820
+ 7041 9610
= 9611 1
+ 5 9608
+ 17 9610
= 9614 25
= 9610 1
* 51 8802
+ 6506 9617
* 51 2800
+ 6508 9619
= 9620 1
+ 6337 9617
+ 2805 9619
= 9623 6488
spec 56 8802 3486
refl 9622
law 9626
subst 9624 9617 8802 9625 9627
+ 1 9619
= 9620 9629
refl 9618
law 9631
subst 9630 6506 6337 6514 9632
subst 9621 9622 8817 9628 9633
* 51 6488
+ 6508 55
= 9635 9636
spec 3871 6337 3872
spec 9637 8802 9638
subst 9616 9618 8817 9634 9639
refl 9613
law 9641
subst 9615 9608 8817 9640 9642
+ 1 9610
= 9611 9644
refl 9609
law 9646
subst 9645 373 5 8468 9647
subst 9612 9613 8818 9643 9648
* 51 25
+ 7041 55
= 9650 9651
spec 3871 5 3872
spec 9652 8817 9653
subst 9607 9609 8818 9649 9654
refl 9604
law 9656
subst 9606 9456 8818 9655 9657
+ 1 9459
= 9602 9659
refl 9601
law 9661
subst 9660 9456 8818 9655 9662
subst 9603 9604 9561 9658 9663
spec 3887 8818 3893
subst 9560 9601 9561 9664 9665
subst 9560 9561 9470 9600 9666
refl 9557
law 9668
subst 9559 9552 9470 9667 9669
+ 1 9554
= 9555 9671
refl 9553
law 9673
subst 9672 9456 8818 9655 9674
subst 9556 9557 9471 9670 9675
* 3749 1
+ 55 3885
= 9677 9678
spec 3891 3748 3892
spec 9679 8818 9680
subst 9466 9553 9471 9676 9681
subst 9466 9471 9307 9551 9682
refl 9463
law 9684
subst 9465 9457 9307 9683 9685
+ 1 9460
= 9461 9687
refl 9458
law 9689
subst 9688 9456 8818 9655 9690
subst 9462 9463 9308 9686 9691
* 3750 1
+ 55 9677
= 9693 9694
spec 3891 3749 3892
spec 9695 8818 9696
subst 9301 9458 9308 9692 9697
subst 9301 9308 8813 9455 9698
* 3750 8734
* 3750 8778
= 9701 9693
refl 9700
law 9703
subst 9702 8734 8818 9292 9704
* 1 8778
= 8800 9706
refl 8799
law 9708
subst 9707 2587 3750 3839 9709
subst 8801 9700 9299 9705 9710
subst 8801 9299 8813 9699 9711
subst 8801 8813 8796 9298 9712
+ 3576 8795
+ 3576 8799
= 9714 9715
+ 1 8797
+ 1 8800
= 9717 9718
= 8797 8800
imp 9719 9720
* 2587 3576
+ 1 9722
= 9723 13
= 9722 5
imp 9724 9725
all 9726
spec 46 8795 3486
spec 9727 8799 9728
spec 9721 3576 9729
+ 3585 8797
= 9731 1
+ 3576 3585
= 7209 1
= 7086 1
= 3576 1
* 8349 8349
+ 8363 51
* 9738 9738
= 9739 1
* 371 150
+ 9741 51
* 9742 9742
* 371 148
+ 9744 51
* 9745 9745
= 9746 1
+ 127 150
+ 9748 51
* 9749 5
* 2587 9750
+ 9739 9751
+ 142 148
+ 9753 51
* 9754 17
* 2587 9755
+ 2606 9756
+ 3585 8800
= 9757 9758
+ 4060 51
= 1 9760
refl 9738
law 9762
subst 9761 9738 392 3486 9763
+ 143 51
* 9765 17
* 2587 9766
+ 3585 9767
= 9768 9758
= 1 148
refl 150
law 9771
subst 9770 150 17 3486 9772
refl 9715
law 9774
subst 9769 17 150 9773 9775
subst 9759 392 9738 9764 9776
+ 1227 1227
+ 1227 9778
+ 1227 9779
+ 127 9780
+ 127 9781
+ 127 9782
+ 127 9783
+ 8802 9784
+ 8802 9785
+ 8802 9786
+ 8802 9787
+ 8802 9788
+ 8802 9789
+ 8802 9790
+ 8802 9791
+ 677 9792
+ 677 9793
+ 677 9794
+ 677 9795
+ 5 9796
+ 5 9797
+ 5 9798
+ 5 9799
+ 51 9800
* 9760 9760
+ 9802 9756
= 1 9803
= 9803 1
+ 51 9784
+ 8802 8805
+ 8802 9807
+ 8802 9808
+ 8802 9809
+ 677 9810
+ 677 9811
+ 677 9812
+ 677 9813
+ 5 9814
+ 5 9815
+ 5 9816
+ 5 9817
+ 9806 9818
+ 3018 3018
+ 3018 9820
+ 3018 9821
+ 142 9822
+ 142 9823
+ 142 9824
+ 142 9825
+ 51 9826
+ 2800 8832
+ 2800 9828
+ 2800 9829
+ 2800 9830
+ 1958 9831
+ 1958 9832
+ 1958 9833
+ 1958 9834
+ 17 9835
+ 17 9836
+ 17 9837
+ 17 9838
+ 9827 9839
= 9840 1
+ 9784 9818
+ 51 9842
+ 9826 9839
+ 51 9844
= 9845 585
= 9844 1
+ 8802 9783
+ 8802 9848
+ 8802 9849
+ 8802 9850
+ 8802 9851
+ 8802 9852
+ 8802 9853
+ 8802 9854
+ 677 9855
+ 677 9856
+ 677 9857
+ 677 9858
+ 5 9859
+ 5 9860
+ 5 9861
+ 5 9862
+ 127 9863
+ 2800 9825
+ 2800 9865
+ 2800 9866
+ 2800 9867
+ 2800 9868
+ 2800 9869
+ 2800 9870
+ 2800 9871
+ 1958 9872
+ 1958 9873
+ 1958 9874
+ 1958 9875
+ 17 9876
+ 17 9877
+ 17 9878
+ 17 9879
+ 142 9880
= 9881 1
+ 127 9862
+ 5 9883
+ 142 9879
+ 17 9885
= 9886 25
= 9885 1
+ 127 9861
+ 5 9889
+ 142 9878
+ 17 9891
= 9892 25
= 9891 1
+ 127 9860
+ 5 9895
+ 142 9877
+ 17 9897
= 9898 25
= 9897 1
+ 127 9859
+ 5 9901
+ 142 9876
+ 17 9903
= 9904 25
= 9903 1
+ 127 9858
+ 677 9907
+ 142 9875
+ 1958 9909
= 9910 1959
= 9909 1
+ 127 9857
+ 677 9913
+ 142 9874
+ 1958 9915
= 9916 1959
= 9915 1
+ 127 9856
+ 677 9919
+ 142 9873
+ 1958 9921
= 9922 1959
= 9921 1
+ 127 9855
+ 677 9925
+ 142 9872
+ 1958 9927
= 9928 1959
= 9927 1
+ 127 9854
+ 8802 9931
+ 142 9871
+ 2800 9933
= 9934 8956
= 9933 1
+ 127 9853
+ 8802 9937
+ 142 9870
+ 2800 9939
= 9940 8956
= 9939 1
+ 127 9852
+ 8802 9943
+ 142 9869
+ 2800 9945
= 9946 8956
= 9945 1
+ 127 9851
+ 8802 9949
+ 142 9868
+ 2800 9951
= 9952 8956
= 9951 1
+ 127 9850
+ 8802 9955
+ 142 9867
+ 2800 9957
= 9958 8956
= 9957 1
+ 127 9849
+ 8802 9961
+ 142 9866
+ 2800 9963
= 9964 8956
= 9963 1
+ 127 9848
+ 8802 9967
+ 142 9865
+ 2800 9969
= 9970 8956
+ 142 8956
+ 2800 143
= 9972 9973
+ 255 8
+ 5 7006
= 9975 9976
all 9977
spec 34 127 3486
spec 9978 8802 9979
spec 9974 9783 9980
refl 9968
law 9982
subst 9971 9967 9785 9981 9983
spec 9974 9848 9980
subst 9966 9968 9786 9984 9985
refl 9962
law 9987
subst 9965 9961 9786 9986 9988
spec 9974 9849 9980
subst 9960 9962 9787 9989 9990
refl 9956
law 9992
subst 9959 9955 9787 9991 9993
spec 9974 9850 9980
subst 9954 9956 9788 9994 9995
refl 9950
law 9997
subst 9953 9949 9788 9996 9998
spec 9974 9851 9980
subst 9948 9950 9789 9999 10000
refl 9944
law 10002
subst 9947 9943 9789 10001 10003
spec 9974 9852 9980
subst 9942 9944 9790 10004 10005
refl 9938
law 10007
subst 9941 9937 9790 10006 10008
spec 9974 9853 9980
subst 9936 9938 9791 10009 10010
refl 9932
law 10012
subst 9935 9931 9791 10011 10013
spec 9974 9854 9980
subst 9930 9932 9792 10014 10015
refl 9926
law 10017
subst 9929 9925 9792 10016 10018
+ 142 1959
+ 1958 143
= 10020 10021
spec 9978 677 9979
spec 10022 9855 10023
subst 9924 9926 9793 10019 10024
refl 9920
law 10026
subst 9923 9919 9793 10025 10027
spec 10022 9856 10023
subst 9918 9920 9794 10028 10029
refl 9914
law 10031
subst 9917 9913 9794 10030 10032
spec 10022 9857 10023
subst 9912 9914 9795 10033 10034
refl 9908
law 10036
subst 9911 9907 9795 10035 10037
spec 10022 9858 10023
subst 9906 9908 9796 10038 10039
refl 9902
law 10041
subst 9905 9901 9796 10040 10042
+ 142 25
+ 17 143
= 10044 10045
spec 9978 5 9979
spec 10046 9859 10047
subst 9900 9902 9797 10043 10048
refl 9896
law 10050
subst 9899 9895 9797 10049 10051
spec 10046 9860 10047
subst 9894 9896 9798 10052 10053
refl 9890
law 10055
subst 9893 9889 9798 10054 10056
spec 10046 9861 10047
subst 9888 9890 9799 10057 10058
refl 9884
law 10060
subst 9887 9883 9799 10059 10061
spec 10046 9862 10047
subst 9882 9884 9800 10062 10063
+ 9783 9818
+ 127 10065
+ 9825 9839
+ 142 10067
= 10068 143
= 10067 1
+ 8802 9782
+ 8802 10071
+ 8802 10072
+ 8802 10073
+ 8802 10074
+ 8802 10075
+ 8802 10076
+ 8802 10077
+ 677 10078
+ 677 10079
+ 677 10080
+ 677 10081
+ 5 10082
+ 5 10083
+ 5 10084
+ 5 10085
+ 127 10086
+ 2800 9824
+ 2800 10088
+ 2800 10089
+ 2800 10090
+ 2800 10091
+ 2800 10092
+ 2800 10093
+ 2800 10094
+ 1958 10095
+ 1958 10096
+ 1958 10097
+ 1958 10098
+ 17 10099
+ 17 10100
+ 17 10101
+ 17 10102
+ 142 10103
= 10104 1
+ 127 10085
+ 5 10106
+ 142 10102
+ 17 10108
= 10109 25
= 10108 1
+ 127 10084
+ 5 10112
+ 142 10101
+ 17 10114
= 10115 25
= 10114 1
+ 127 10083
+ 5 10118
+ 142 10100
+ 17 10120
= 10121 25
= 10120 1
+ 127 10082
+ 5 10124
+ 142 10099
+ 17 10126
= 10127 25
= 10126 1
+ 127 10081
+ 677 10130
+ 142 10098
+ 1958 10132
= 10133 1959
= 10132 1
+ 127 10080
+ 677 10136
+ 142 10097
+ 1958 10138
= 10139 1959
= 10138 1
+ 127 10079
+ 677 10142
+ 142 10096
+ 1958 10144
= 10145 1959
= 10144 1
+ 127 10078
+ 677 10148
+ 142 10095
+ 1958 10150
= 10151 1959
= 10150 1
+ 127 10077
+ 8802 10154
+ 142 10094
+ 2800 10156
= 10157 8956
= 10156 1
+ 127 10076
+ 8802 10160
+ 142 10093
+ 2800 10162
= 10163 8956
= 10162 1
+ 127 10075
+ 8802 10166
+ 142 10092
+ 2800 10168
= 10169 8956
= 10168 1
+ 127 10074
+ 8802 10172
+ 142 10091
+ 2800 10174
= 10175 8956
= 10174 1
+ 127 10073
+ 8802 10178
+ 142 10090
+ 2800 10180
= 10181 8956
= 10180 1
+ 127 10072
+ 8802 10184
+ 142 10089
+ 2800 10186
= 10187 8956
= 10186 1
+ 127 10071
+ 8802 10190
+ 142 10088
+ 2800 10192
= 10193 8956
spec 9974 9782 9980
refl 10191
law 10196
subst 10194 10190 9848 10195 10197
spec 9974 10071 9980
subst 10189 10191 9849 10198 10199
refl 10185
law 10201
subst 10188 10184 9849 10200 10202
spec 9974 10072 9980
subst 10183 10185 9850 10203 10204
refl 10179
law 10206
subst 10182 10178 9850 10205 10207
spec 9974 10073 9980
subst 10177 10179 9851 10208 10209
refl 10173
law 10211
subst 10176 10172 9851 10210 10212
spec 9974 10074 9980
subst 10171 10173 9852 10213 10214
refl 10167
law 10216
subst 10170 10166 9852 10215 10217
spec 9974 10075 9980
subst 10165 10167 9853 10218 10219
refl 10161
law 10221
subst 10164 10160 9853 10220 10222
spec 9974 10076 9980
subst 10159 10161 9854 10223 10224
refl 10155
law 10226
subst 10158 10154 9854 10225 10227
spec 9974 10077 9980
subst 10153 10155 9855 10228 10229
refl 10149
law 10231
subst 10152 10148 9855 10230 10232
spec 10022 10078 10023
subst 10147 10149 9856 10233 10234
refl 10143
law 10236
subst 10146 10142 9856 10235 10237
spec 10022 10079 10023
subst 10141 10143 9857 10238 10239
refl 10137
law 10241
subst 10140 10136 9857 10240 10242
spec 10022 10080 10023
subst 10135 10137 9858 10243 10244
refl 10131
law 10246
subst 10134 10130 9858 10245 10247
spec 10022 10081 10023
subst 10129 10131 9859 10248 10249
refl 10125
law 10251
subst 10128 10124 9859 10250 10252
spec 10046 10082 10047
subst 10123 10125 9860 10253 10254
refl 10119
law 10256
subst 10122 10118 9860 10255 10257
spec 10046 10083 10047
subst 10117 10119 9861 10258 10259
refl 10113
law 10261
subst 10116 10112 9861 10260 10262
spec 10046 10084 10047
subst 10111 10113 9862 10263 10264
refl 10107
law 10266
subst 10110 10106 9862 10265 10267
spec 10046 10085 10047
subst 10105 10107 9863 10268 10269
+ 9782 9818
+ 127 10271
+ 9824 9839
+ 142 10273
= 10274 143
= 10273 1
+ 8802 9781
+ 8802 10277
+ 8802 10278
+ 8802 10279
+ 8802 10280
+ 8802 10281
+ 8802 10282
+ 8802 10283
+ 677 10284
+ 677 10285
+ 677 10286
+ 677 10287
+ 5 10288
+ 5 10289
+ 5 10290
+ 5 10291
+ 127 10292
+ 2800 9823
+ 2800 10294
+ 2800 10295
+ 2800 10296
+ 2800 10297
+ 2800 10298
+ 2800 10299
+ 2800 10300
+ 1958 10301
+ 1958 10302
+ 1958 10303
+ 1958 10304
+ 17 10305
+ 17 10306
+ 17 10307
+ 17 10308
+ 142 10309
= 10310 1
+ 127 10291
+ 5 10312
+ 142 10308
+ 17 10314
= 10315 25
= 10314 1
+ 127 10290
+ 5 10318
+ 142 10307
+ 17 10320
= 10321 25
= 10320 1
+ 127 10289
+ 5 10324
+ 142 10306
+ 17 10326
= 10327 25
= 10326 1
+ 127 10288
+ 5 10330
+ 142 10305
+ 17 10332
= 10333 25
= 10332 1
+ 127 10287
+ 677 10336
+ 142 10304
+ 1958 10338
= 10339 1959
= 10338 1
+ 127 10286
+ 677 10342
+ 142 10303
+ 1958 10344
= 10345 1959
= 10344 1
+ 127 10285
+ 677 10348
+ 142 10302
+ 1958 10350
= 10351 1959
= 10350 1
+ 127 10284
+ 677 10354
+ 142 10301
+ 1958 10356
= 10357 1959
= 10356 1
+ 127 10283
+ 8802 10360
+ 142 10300
+ 2800 10362
= 10363 8956
= 10362 1
+ 127 10282
+ 8802 10366
+ 142 10299
+ 2800 10368
= 10369 8956
= 10368 1
+ 127 10281
+ 8802 10372
+ 142 10298
+ 2800 10374
= 10375 8956
= 10374 1
+ 127 10280
+ 8802 10378
+ 142 10297
+ 2800 10380
= 10381 8956
= 10380 1
+ 127 10279
+ 8802 10384
+ 142 10296
+ 2800 10386
= 10387 8956
= 10386 1
+ 127 10278
+ 8802 10390
+ 142 10295
+ 2800 10392
= 10393 8956
= 10392 1
+ 127 10277
+ 8802 10396
+ 142 10294
+ 2800 10398
= 10399 8956
spec 9974 9781 9980
refl 10397
law 10402
subst 10400 10396 10071 10401 10403
spec 9974 10277 9980
subst 10395 10397 10072 10404 10405
refl 10391
law 10407
subst 10394 10390 10072 10406 10408
spec 9974 10278 9980
subst 10389 10391 10073 10409 10410
refl 10385
law 10412
subst 10388 10384 10073 10411 10413
spec 9974 10279 9980
subst 10383 10385 10074 10414 10415
refl 10379
law 10417
subst 10382 10378 10074 10416 10418
spec 9974 10280 9980
subst 10377 10379 10075 10419 10420
refl 10373
law 10422
subst 10376 10372 10075 10421 10423
spec 9974 10281 9980
subst 10371 10373 10076 10424 10425
refl 10367
law 10427
subst 10370 10366 10076 10426 10428
spec 9974 10282 9980
subst 10365 10367 10077 10429 10430
refl 10361
law 10432
subst 10364 10360 10077 10431 10433
spec 9974 10283 9980
subst 10359 10361 10078 10434 10435
refl 10355
law 10437
subst 10358 10354 10078 10436 10438
spec 10022 10284 10023
subst 10353 10355 10079 10439 10440
refl 10349
law 10442
subst 10352 10348 10079 10441 10443
spec 10022 10285 10023
subst 10347 10349 10080 10444 10445
refl 10343
law 10447
subst 10346 10342 10080 10446 10448
spec 10022 10286 10023
subst 10341 10343 10081 10449 10450
refl 10337
law 10452
subst 10340 10336 10081 10451 10453
spec 10022 10287 10023
subst 10335 10337 10082 10454 10455
refl 10331
law 10457
subst 10334 10330 10082 10456 10458
spec 10046 10288 10047
subst 10329 10331 10083 10459 10460
refl 10325
law 10462
subst 10328 10324 10083 10461 10463
spec 10046 10289 10047
subst 10323 10325 10084 10464 10465
refl 10319
law 10467
subst 10322 10318 10084 10466 10468
spec 10046 10290 10047
subst 10317 10319 10085 10469 10470
refl 10313
law 10472
subst 10316 10312 10085 10471 10473
spec 10046 10291 10047
subst 10311 10313 10086 10474 10475
+ 9781 9818
+ 127 10477
+ 9823 9839
+ 142 10479
= 10480 143
= 10479 1
+ 8802 9780
+ 8802 10483
+ 8802 10484
+ 8802 10485
+ 8802 10486
+ 8802 10487
+ 8802 10488
+ 8802 10489
+ 677 10490
+ 677 10491
+ 677 10492
+ 677 10493
+ 5 10494
+ 5 10495
+ 5 10496
+ 5 10497
+ 127 10498
+ 2800 9822
+ 2800 10500
+ 2800 10501
+ 2800 10502
+ 2800 10503
+ 2800 10504
+ 2800 10505
+ 2800 10506
+ 1958 10507
+ 1958 10508
+ 1958 10509
+ 1958 10510
+ 17 10511
+ 17 10512
+ 17 10513
+ 17 10514
+ 142 10515
= 10516 1
+ 127 10497
+ 5 10518
+ 142 10514
+ 17 10520
= 10521 25
= 10520 1
+ 127 10496
+ 5 10524
+ 142 10513
+ 17 10526
= 10527 25
= 10526 1
+ 127 10495
+ 5 10530
+ 142 10512
+ 17 10532
= 10533 25
= 10532 1
+ 127 10494
+ 5 10536
+ 142 10511
+ 17 10538
= 10539 25
= 10538 1
+ 127 10493
+ 677 10542
+ 142 10510
+ 1958 10544
= 10545 1959
= 10544 1
+ 127 10492
+ 677 10548
+ 142 10509
+ 1958 10550
= 10551 1959
= 10550 1
+ 127 10491
+ 677 10554
+ 142 10508
+ 1958 10556
= 10557 1959
= 10556 1
+ 127 10490
+ 677 10560
+ 142 10507
+ 1958 10562
= 10563 1959
= 10562 1
+ 127 10489
+ 8802 10566
+ 142 10506
+ 2800 10568
= 10569 8956
= 10568 1
+ 127 10488
+ 8802 10572
+ 142 10505
+ 2800 10574
= 10575 8956
= 10574 1
+ 127 10487
+ 8802 10578
+ 142 10504
+ 2800 10580
= 10581 8956
= 10580 1
+ 127 10486
+ 8802 10584
+ 142 10503
+ 2800 10586
= 10587 8956
= 10586 1
+ 127 10485
+ 8802 10590
+ 142 10502
+ 2800 10592
= 10593 8956
= 10592 1
+ 127 10484
+ 8802 10596
+ 142 10501
+ 2800 10598
= 10599 8956
= 10598 1
+ 127 10483
+ 8802 10602
+ 142 10500
+ 2800 10604
= 10605 8956
spec 9974 9780 9980
refl 10603
law 10608
subst 10606 10602 10277 10607 10609
spec 9974 10483 9980
subst 10601 10603 10278 10610 10611
refl 10597
law 10613
subst 10600 10596 10278 10612 10614
spec 9974 10484 9980
subst 10595 10597 10279 10615 10616
refl 10591
law 10618
subst 10594 10590 10279 10617 10619
spec 9974 10485 9980
subst 10589 10591 10280 10620 10621
refl 10585
law 10623
subst 10588 10584 10280 10622 10624
spec 9974 10486 9980
subst 10583 10585 10281 10625 10626
refl 10579
law 10628
subst 10582 10578 10281 10627 10629
spec 9974 10487 9980
subst 10577 10579 10282 10630 10631
refl 10573
law 10633
subst 10576 10572 10282 10632 10634
spec 9974 10488 9980
subst 10571 10573 10283 10635 10636
refl 10567
law 10638
subst 10570 10566 10283 10637 10639
spec 9974 10489 9980
subst 10565 10567 10284 10640 10641
refl 10561
law 10643
subst 10564 10560 10284 10642 10644
spec 10022 10490 10023
subst 10559 10561 10285 10645 10646
refl 10555
law 10648
subst 10558 10554 10285 10647 10649
spec 10022 10491 10023
subst 10553 10555 10286 10650 10651
refl 10549
law 10653
subst 10552 10548 10286 10652 10654
spec 10022 10492 10023
subst 10547 10549 10287 10655 10656
refl 10543
law 10658
subst 10546 10542 10287 10657 10659
spec 10022 10493 10023
subst 10541 10543 10288 10660 10661
refl 10537
law 10663
subst 10540 10536 10288 10662 10664
spec 10046 10494 10047
subst 10535 10537 10289 10665 10666
refl 10531
law 10668
subst 10534 10530 10289 10667 10669
spec 10046 10495 10047
subst 10529 10531 10290 10670 10671
refl 10525
law 10673
subst 10528 10524 10290 10672 10674
spec 10046 10496 10047
subst 10523 10525 10291 10675 10676
refl 10519
law 10678
subst 10522 10518 10291 10677 10679
spec 10046 10497 10047
subst 10517 10519 10292 10680 10681
+ 9780 9818
+ 127 10683
+ 9822 9839
+ 142 10685
= 10686 143
= 10685 1
+ 8802 9779
+ 8802 10689
+ 8802 10690
+ 8802 10691
+ 8802 10692
+ 8802 10693
+ 8802 10694
+ 8802 10695
+ 677 10696
+ 677 10697
+ 677 10698
+ 677 10699
+ 5 10700
+ 5 10701
+ 5 10702
+ 5 10703
+ 1227 10704
+ 2800 9821
+ 2800 10706
+ 2800 10707
+ 2800 10708
+ 2800 10709
+ 2800 10710
+ 2800 10711
+ 2800 10712
+ 1958 10713
+ 1958 10714
+ 1958 10715
+ 1958 10716
+ 17 10717
+ 17 10718
+ 17 10719
+ 17 10720
+ 3018 10721
= 10722 1
+ 1227 10703
+ 5 10724
+ 3018 10720
+ 17 10726
= 10727 25
= 10726 1
+ 1227 10702
+ 5 10730
+ 3018 10719
+ 17 10732
= 10733 25
= 10732 1
+ 1227 10701
+ 5 10736
+ 3018 10718
+ 17 10738
= 10739 25
= 10738 1
+ 1227 10700
+ 5 10742
+ 3018 10717
+ 17 10744
= 10745 25
= 10744 1
+ 1227 10699
+ 677 10748
+ 3018 10716
+ 1958 10750
= 10751 1959
= 10750 1
+ 1227 10698
+ 677 10754
+ 3018 10715
+ 1958 10756
= 10757 1959
= 10756 1
+ 1227 10697
+ 677 10760
+ 3018 10714
+ 1958 10762
= 10763 1959
= 10762 1
+ 1227 10696
+ 677 10766
+ 3018 10713
+ 1958 10768
= 10769 1959
= 10768 1
+ 1227 10695
+ 8802 10772
+ 3018 10712
+ 2800 10774
= 10775 8956
= 10774 1
+ 1227 10694
+ 8802 10778
+ 3018 10711
+ 2800 10780
= 10781 8956
= 10780 1
+ 1227 10693
+ 8802 10784
+ 3018 10710
+ 2800 10786
= 10787 8956
= 10786 1
+ 1227 10692
+ 8802 10790
+ 3018 10709
+ 2800 10792
= 10793 8956
= 10792 1
+ 1227 10691
+ 8802 10796
+ 3018 10708
+ 2800 10798
= 10799 8956
= 10798 1
+ 1227 10690
+ 8802 10802
+ 3018 10707
+ 2800 10804
= 10805 8956
= 10804 1
+ 1227 10689
+ 8802 10808
+ 3018 10706
+ 2800 10810
= 10811 8956
+ 3018 8956
+ 2800 8562
= 10813 10814
+ 3568 8
+ 5 8577
= 10816 10817
all 10818
spec 34 1227 3486
spec 10819 8802 10820
spec 10815 9779 10821
refl 10809
law 10823
subst 10812 10808 10483 10822 10824
spec 10815 10689 10821
subst 10807 10809 10484 10825 10826
refl 10803
law 10828
subst 10806 10802 10484 10827 10829
spec 10815 10690 10821
subst 10801 10803 10485 10830 10831
refl 10797
law 10833
subst 10800 10796 10485 10832 10834
spec 10815 10691 10821
subst 10795 10797 10486 10835 10836
refl 10791
law 10838
subst 10794 10790 10486 10837 10839
spec 10815 10692 10821
subst 10789 10791 10487 10840 10841
refl 10785
law 10843
subst 10788 10784 10487 10842 10844
spec 10815 10693 10821
subst 10783 10785 10488 10845 10846
refl 10779
law 10848
subst 10782 10778 10488 10847 10849
spec 10815 10694 10821
subst 10777 10779 10489 10850 10851
refl 10773
law 10853
subst 10776 10772 10489 10852 10854
spec 10815 10695 10821
subst 10771 10773 10490 10855 10856
refl 10767
law 10858
subst 10770 10766 10490 10857 10859
+ 3018 1959
+ 1958 8562
= 10861 10862
spec 10819 677 10820
spec 10863 10696 10864
subst 10765 10767 10491 10860 10865
refl 10761
law 10867
subst 10764 10760 10491 10866 10868
spec 10863 10697 10864
subst 10759 10761 10492 10869 10870
refl 10755
law 10872
subst 10758 10754 10492 10871 10873
spec 10863 10698 10864
subst 10753 10755 10493 10874 10875
refl 10749
law 10877
subst 10752 10748 10493 10876 10878
spec 10863 10699 10864
subst 10747 10749 10494 10879 10880
refl 10743
law 10882
subst 10746 10742 10494 10881 10883
+ 3018 25
+ 17 8562
= 10885 10886
spec 10819 5 10820
spec 10887 10700 10888
subst 10741 10743 10495 10884 10889
refl 10737
law 10891
subst 10740 10736 10495 10890 10892
spec 10887 10701 10888
subst 10735 10737 10496 10893 10894
refl 10731
law 10896
subst 10734 10730 10496 10895 10897
spec 10887 10702 10888
subst 10729 10731 10497 10898 10899
refl 10725
law 10901
subst 10728 10724 10497 10900 10902
spec 10887 10703 10888
subst 10723 10725 10498 10903 10904
+ 9779 9818
+ 1227 10906
+ 9821 9839
+ 3018 10908
= 10909 8562
= 10908 1
+ 8802 9778
+ 8802 10912
+ 8802 10913
+ 8802 10914
+ 8802 10915
+ 8802 10916
+ 8802 10917
+ 8802 10918
+ 677 10919
+ 677 10920
+ 677 10921
+ 677 10922
+ 5 10923
+ 5 10924
+ 5 10925
+ 5 10926
+ 1227 10927
+ 2800 9820
+ 2800 10929
+ 2800 10930
+ 2800 10931
+ 2800 10932
+ 2800 10933
+ 2800 10934
+ 2800 10935
+ 1958 10936
+ 1958 10937
+ 1958 10938
+ 1958 10939
+ 17 10940
+ 17 10941
+ 17 10942
+ 17 10943
+ 3018 10944
= 10945 1
+ 1227 10926
+ 5 10947
+ 3018 10943
+ 17 10949
= 10950 25
= 10949 1
+ 1227 10925
+ 5 10953
+ 3018 10942
+ 17 10955
= 10956 25
= 10955 1
+ 1227 10924
+ 5 10959
+ 3018 10941
+ 17 10961
= 10962 25
= 10961 1
+ 1227 10923
+ 5 10965
+ 3018 10940
+ 17 10967
= 10968 25
= 10967 1
+ 1227 10922
+ 677 10971
+ 3018 10939
+ 1958 10973
= 10974 1959
= 10973 1
+ 1227 10921
+ 677 10977
+ 3018 10938
+ 1958 10979
= 10980 1959
= 10979 1
+ 1227 10920
+ 677 10983
+ 3018 10937
+ 1958 10985
= 10986 1959
= 10985 1
+ 1227 10919
+ 677 10989
+ 3018 10936
+ 1958 10991
= 10992 1959
= 10991 1
+ 1227 10918
+ 8802 10995
+ 3018 10935
+ 2800 10997
= 10998 8956
= 10997 1
+ 1227 10917
+ 8802 11001
+ 3018 10934
+ 2800 11003
= 11004 8956
= 11003 1
+ 1227 10916
+ 8802 11007
+ 3018 10933
+ 2800 11009
= 11010 8956
= 11009 1
+ 1227 10915
+ 8802 11013
+ 3018 10932
+ 2800 11015
= 11016 8956
= 11015 1
+ 1227 10914
+ 8802 11019
+ 3018 10931
+ 2800 11021
= 11022 8956
= 11021 1
+ 1227 10913
+ 8802 11025
+ 3018 10930
+ 2800 11027
= 11028 8956
= 11027 1
+ 1227 10912
+ 8802 11031
+ 3018 10929
+ 2800 11033
= 11034 8956
spec 10815 9778 10821
refl 11032
law 11037
subst 11035 11031 10689 11036 11038
spec 10815 10912 10821
subst 11030 11032 10690 11039 11040
refl 11026
law 11042
subst 11029 11025 10690 11041 11043
spec 10815 10913 10821
subst 11024 11026 10691 11044 11045
refl 11020
law 11047
subst 11023 11019 10691 11046 11048
spec 10815 10914 10821
subst 11018 11020 10692 11049 11050
refl 11014
law 11052
subst 11017 11013 10692 11051 11053
spec 10815 10915 10821
subst 11012 11014 10693 11054 11055
refl 11008
law 11057
subst 11011 11007 10693 11056 11058
spec 10815 10916 10821
subst 11006 11008 10694 11059 11060
refl 11002
law 11062
subst 11005 11001 10694 11061 11063
spec 10815 10917 10821
subst 11000 11002 10695 11064 11065
refl 10996
law 11067
subst 10999 10995 10695 11066 11068
spec 10815 10918 10821
subst 10994 10996 10696 11069 11070
refl 10990
law 11072
subst 10993 10989 10696 11071 11073
spec 10863 10919 10864
subst 10988 10990 10697 11074 11075
refl 10984
law 11077
subst 10987 10983 10697 11076 11078
spec 10863 10920 10864
subst 10982 10984 10698 11079 11080
refl 10978
law 11082
subst 10981 10977 10698 11081 11083
spec 10863 10921 10864
subst 10976 10978 10699 11084 11085
refl 10972
law 11087
subst 10975 10971 10699 11086 11088
spec 10863 10922 10864
subst 10970 10972 10700 11089 11090
refl 10966
law 11092
subst 10969 10965 10700 11091 11093
spec 10887 10923 10888
subst 10964 10966 10701 11094 11095
refl 10960
law 11097
subst 10963 10959 10701 11096 11098
spec 10887 10924 10888
subst 10958 10960 10702 11099 11100
refl 10954
law 11102
subst 10957 10953 10702 11101 11103
spec 10887 10925 10888
subst 10952 10954 10703 11104 11105
refl 10948
law 11107
subst 10951 10947 10703 11106 11108
spec 10887 10926 10888
subst 10946 10948 10704 11109 11110
+ 9778 9818
+ 1227 11112
+ 9820 9839
+ 3018 11114
= 11115 8562
= 11114 1
+ 8802 1227
+ 8802 11118
+ 8802 11119
+ 8802 11120
+ 8802 11121
+ 8802 11122
+ 8802 11123
+ 8802 11124
+ 677 11125
+ 677 11126
+ 677 11127
+ 677 11128
+ 5 11129
+ 5 11130
+ 5 11131
+ 5 11132
+ 1227 11133
+ 2800 3018
+ 2800 11135
+ 2800 11136
+ 2800 11137
+ 2800 11138
+ 2800 11139
+ 2800 11140
+ 2800 11141
+ 1958 11142
+ 1958 11143
+ 1958 11144
+ 1958 11145
+ 17 11146
+ 17 11147
+ 17 11148
+ 17 11149
+ 3018 11150
= 11151 1
+ 1227 11132
+ 5 11153
+ 3018 11149
+ 17 11155
= 11156 25
= 11155 1
+ 1227 11131
+ 5 11159
+ 3018 11148
+ 17 11161
= 11162 25
= 11161 1
+ 1227 11130
+ 5 11165
+ 3018 11147
+ 17 11167
= 11168 25
= 11167 1
+ 1227 11129
+ 5 11171
+ 3018 11146
+ 17 11173
= 11174 25
= 11173 1
+ 1227 11128
+ 677 11177
+ 3018 11145
+ 1958 11179
= 11180 1959
= 11179 1
+ 1227 11127
+ 677 11183
+ 3018 11144
+ 1958 11185
= 11186 1959
= 11185 1
+ 1227 11126
+ 677 11189
+ 3018 11143
+ 1958 11191
= 11192 1959
= 11191 1
+ 1227 11125
+ 677 11195
+ 3018 11142
+ 1958 11197
= 11198 1959
= 11197 1
+ 1227 11124
+ 8802 11201
+ 3018 11141
+ 2800 11203
= 11204 8956
= 11203 1
+ 1227 11123
+ 8802 11207
+ 3018 11140
+ 2800 11209
= 11210 8956
= 11209 1
+ 1227 11122
+ 8802 11213
+ 3018 11139
+ 2800 11215
= 11216 8956
= 11215 1
+ 1227 11121
+ 8802 11219
+ 3018 11138
+ 2800 11221
= 11222 8956
= 11221 1
+ 1227 11120
+ 8802 11225
+ 3018 11137
+ 2800 11227
= 11228 8956
= 11227 1
+ 1227 11119
+ 8802 11231
+ 3018 11136
+ 2800 11233
= 11234 8956
= 11233 1
+ 1227 11118
+ 8802 11237
+ 3018 11135
+ 2800 11239
= 11240 8956
spec 10815 1227 10821
refl 11238
law 11243
subst 11241 11237 10912 11242 11244
spec 10815 11118 10821
subst 11236 11238 10913 11245 11246
refl 11232
law 11248
subst 11235 11231 10913 11247 11249
spec 10815 11119 10821
subst 11230 11232 10914 11250 11251
refl 11226
law 11253
subst 11229 11225 10914 11252 11254
spec 10815 11120 10821
subst 11224 11226 10915 11255 11256
refl 11220
law 11258
subst 11223 11219 10915 11257 11259
spec 10815 11121 10821
subst 11218 11220 10916 11260 11261
refl 11214
law 11263
subst 11217 11213 10916 11262 11264
spec 10815 11122 10821
subst 11212 11214 10917 11265 11266
refl 11208
law 11268
subst 11211 11207 10917 11267 11269
spec 10815 11123 10821
subst 11206 11208 10918 11270 11271
refl 11202
law 11273
subst 11205 11201 10918 11272 11274
spec 10815 11124 10821
subst 11200 11202 10919 11275 11276
refl 11196
law 11278
subst 11199 11195 10919 11277 11279
spec 10863 11125 10864
subst 11194 11196 10920 11280 11281
refl 11190
law 11283
subst 11193 11189 10920 11282 11284
spec 10863 11126 10864
subst 11188 11190 10921 11285 11286
refl 11184
law 11288
subst 11187 11183 10921 11287 11289
spec 10863 11127 10864
subst 11182 11184 10922 11290 11291
refl 11178
law 11293
subst 11181 11177 10922 11292 11294
spec 10863 11128 10864
subst 11176 11178 10923 11295 11296
refl 11172
law 11298
subst 11175 11171 10923 11297 11299
spec 10887 11129 10888
subst 11170 11172 10924 11300 11301
refl 11166
law 11303
subst 11169 11165 10924 11302 11304
spec 10887 11130 10888
subst 11164 11166 10925 11305 11306
refl 11160
law 11308
subst 11163 11159 10925 11307 11309
spec 10887 11131 10888
subst 11158 11160 10926 11310 11311
refl 11154
law 11313
subst 11157 11153 10926 11312 11314
spec 10887 11132 10888
subst 11152 11154 10927 11315 11316
+ 1227 9818
+ 1227 11318
+ 3018 9839
+ 3018 11320
= 11321 8562
= 11320 1
+ 1227 9817
+ 5 11324
+ 3018 9838
+ 17 11326
= 11327 25
= 11326 1
+ 1227 9816
+ 5 11330
+ 3018 9837
+ 17 11332
= 11333 25
= 11332 1
+ 1227 9815
+ 5 11336
+ 3018 9836
+ 17 11338
= 11339 25
= 11338 1
+ 1227 9814
+ 5 11342
+ 3018 9835
+ 17 11344
= 11345 25
= 11344 1
+ 1227 9813
+ 677 11348
+ 3018 9834
+ 1958 11350
= 11351 1959
= 11350 1
+ 1227 9812
+ 677 11354
+ 3018 9833
+ 1958 11356
= 11357 1959
= 11356 1
+ 1227 9811
+ 677 11360
+ 3018 9832
+ 1958 11362
= 11363 1959
= 11362 1
+ 1227 9810
+ 677 11366
+ 3018 9831
+ 1958 11368
= 11369 1959
= 11368 1
+ 1227 9809
+ 8802 11372
+ 3018 9830
+ 2800 11374
= 11375 8956
= 11374 1
+ 1227 9808
+ 8802 11378
+ 3018 9829
+ 2800 11380
= 11381 8956
= 11380 1
+ 1227 9807
+ 8802 11384
+ 3018 9828
+ 2800 11386
= 11387 8956
= 11386 1
+ 1227 8805
+ 8802 11390
+ 3018 8832
+ 2800 11392
= 11393 8956
= 11392 1
+ 1227 8804
+ 8802 11396
+ 3018 8831
+ 2800 11398
= 11399 8956
= 11398 1
+ 1227 8803
+ 8802 11402
+ 3018 8830
+ 2800 11404
= 11405 8956
= 11404 1
+ 1227 8802
+ 8802 11408
+ 3018 2800
+ 2800 11410
= 11411 8956
+ 1 3018
= 8562 11413
spec 15 1227 3486
spec 11414 8802 11415
refl 11409
law 11417
subst 11412 11408 11118 11416 11418
spec 10815 8802 10821
subst 11407 11409 11119 11419 11420
refl 11403
law 11422
subst 11406 11402 11119 11421 11423
spec 10815 8803 10821
subst 11401 11403 11120 11424 11425
refl 11397
law 11427
subst 11400 11396 11120 11426 11428
spec 10815 8804 10821
subst 11395 11397 11121 11429 11430
refl 11391
law 11432
subst 11394 11390 11121 11431 11433
spec 10815 8805 10821
subst 11389 11391 11122 11434 11435
refl 11385
law 11437
subst 11388 11384 11122 11436 11438
spec 10815 9807 10821
subst 11383 11385 11123 11439 11440
refl 11379
law 11442
subst 11382 11378 11123 11441 11443
spec 10815 9808 10821
subst 11377 11379 11124 11444 11445
refl 11373
law 11447
subst 11376 11372 11124 11446 11448
spec 10815 9809 10821
subst 11371 11373 11125 11449 11450
refl 11367
law 11452
subst 11370 11366 11125 11451 11453
spec 10863 9810 10864
subst 11365 11367 11126 11454 11455
refl 11361
law 11457
subst 11364 11360 11126 11456 11458
spec 10863 9811 10864
subst 11359 11361 11127 11459 11460
refl 11355
law 11462
subst 11358 11354 11127 11461 11463
spec 10863 9812 10864
subst 11353 11355 11128 11464 11465
refl 11349
law 11467
subst 11352 11348 11128 11466 11468
spec 10863 9813 10864
subst 11347 11349 11129 11469 11470
refl 11343
law 11472
subst 11346 11342 11129 11471 11473
spec 10887 9814 10888
subst 11341 11343 11130 11474 11475
refl 11337
law 11477
subst 11340 11336 11130 11476 11478
spec 10887 9815 10888
subst 11335 11337 11131 11479 11480
refl 11331
law 11482
subst 11334 11330 11131 11481 11483
spec 10887 9816 10888
subst 11329 11331 11132 11484 11485
refl 11325
law 11487
subst 11328 11324 11132 11486 11488
spec 10887 9817 10888
subst 11323 11325 11133 11489 11490
refl 11319
law 11492
subst 11322 11318 11133 11491 11493
+ 9820 1
+ 3018 8562
= 11495 11496
+ 8219 1
= 11498 10816
all 11499
spec 23 1227 3486
spec 11500 1227 11501
spec 11497 9818 11502
subst 11117 11319 11134 11494 11503
subst 11117 11134 10927 11317 11504
refl 11113
law 11506
subst 11116 11112 10927 11505 11507
+ 9821 1
+ 3018 11495
= 11509 11510
spec 11500 9778 11501
spec 11511 9818 11512
subst 10911 11113 10928 11508 11513
subst 10911 10928 10704 11111 11514
refl 10907
law 11516
subst 10910 10906 10704 11515 11517
+ 9822 1
+ 3018 11509
= 11519 11520
spec 11500 9779 11501
spec 11521 9818 11522
subst 10688 10907 10705 11518 11523
subst 10688 10705 10498 10905 11524
refl 10684
law 11526
subst 10687 10683 10498 11525 11527
+ 9823 1
+ 142 11519
= 11529 11530
+ 793 1
= 11532 9975
all 11533
spec 23 127 3486
spec 11534 9780 11535
spec 11531 9818 11536
subst 10482 10684 10499 11528 11537
subst 10482 10499 10292 10682 11538
refl 10478
law 11540
subst 10481 10477 10292 11539 11541
+ 9824 1
+ 142 11529
= 11543 11544
spec 11534 9781 11535
spec 11545 9818 11546
subst 10276 10478 10293 11542 11547
subst 10276 10293 10086 10476 11548
refl 10272
law 11550
subst 10275 10271 10086 11549 11551
+ 9825 1
+ 142 11543
= 11553 11554
spec 11534 9782 11535
spec 11555 9818 11556
subst 10070 10272 10087 11552 11557
subst 10070 10087 9863 10270 11558
refl 10066
law 11560
subst 10069 10065 9863 11559 11561
+ 9826 1
+ 142 11553
= 11563 11564
spec 11534 9783 11535
spec 11565 9818 11566
subst 9847 10066 9864 11562 11567
subst 9847 9864 9800 10064 11568
refl 9843
law 11570
subst 9846 9842 9800 11569 11571
+ 9827 1
+ 51 11563
= 11573 11574
spec 3765 9784 3766
spec 11575 9818 11576
subst 9841 9843 9801 11572 11577
+ 9806 9751
+ 9827 9756
= 11580 11573
= 9756 1
+ 677 8803
+ 5 11583
* 3750 11584
+ 1958 8830
+ 17 11586
* 3750 11587
= 11588 1
+ 677 9808
+ 677 11590
+ 677 11591
+ 5 11592
+ 5 11593
+ 5 11594
+ 11584 11595
+ 1958 9829
+ 1958 11597
+ 1958 11598
+ 17 11599
+ 17 11600
+ 17 11601
+ 11587 11602
= 11603 1
+ 11583 11595
+ 5 11605
+ 11586 11602
+ 17 11607
= 11608 25
= 11607 1
+ 5 9813
+ 5 11611
+ 5 11612
+ 677 11613
+ 17 9834
+ 17 11615
+ 17 11616
+ 1958 11617
= 11618 1
+ 677 11612
+ 5 11620
+ 1958 11616
+ 17 11622
= 11623 25
= 11622 1
+ 677 11611
+ 5 11626
+ 1958 11615
+ 17 11628
= 11629 25
+ 1958 25
+ 17 1959
= 11631 11632
+ 1227 8
+ 5 8083
= 11634 11635
all 11636
spec 34 677 3486
spec 11637 5 11638
spec 11633 9813 11639
refl 11627
law 11641
subst 11630 11626 9815 11640 11642
spec 11633 11611 11639
subst 11625 11627 9816 11643 11644
refl 11621
law 11646
subst 11624 11620 9816 11645 11647
spec 11633 11612 11639
subst 11619 11621 9817 11648 11649
+ 8803 11595
+ 677 11651
+ 8830 11602
+ 1958 11653
= 11654 1959
= 11653 1
+ 677 9809
+ 677 11657
+ 677 11658
+ 5 11659
+ 5 11660
+ 5 11661
+ 8802 11662
+ 1958 9830
+ 1958 11664
+ 1958 11665
+ 17 11666
+ 17 11667
+ 17 11668
+ 2800 11669
= 11670 1
+ 8802 11661
+ 5 11672
+ 2800 11668
+ 17 11674
= 11675 25
= 11674 1
+ 8802 11660
+ 5 11678
+ 2800 11667
+ 17 11680
= 11681 25
= 11680 1
+ 8802 11659
+ 5 11684
+ 2800 11666
+ 17 11686
= 11687 25
= 11686 1
+ 8802 11658
+ 677 11690
+ 2800 11665
+ 1958 11692
= 11693 1959
= 11692 1
+ 8802 11657
+ 677 11696
+ 2800 11664
+ 1958 11698
= 11699 1959
+ 2800 1959
+ 1958 8956
= 11701 11702
spec 9405 677 9406
spec 11703 9809 11704
refl 11697
law 11706
subst 11700 11696 9811 11705 11707
spec 11703 11657 11704
subst 11695 11697 9812 11708 11709
refl 11691
law 11711
subst 11694 11690 9812 11710 11712
spec 11703 11658 11704
subst 11689 11691 9813 11713 11714
refl 11685
law 11716
subst 11688 11684 9813 11715 11717
spec 9424 11659 9425
subst 11683 11685 11611 11718 11719
refl 11679
law 11721
subst 11682 11678 11611 11720 11722
spec 9424 11660 9425
subst 11677 11679 11612 11723 11724
refl 11673
law 11726
subst 11676 11672 11612 11725 11727
spec 9424 11661 9425
subst 11671 11673 11613 11728 11729
+ 8802 11595
+ 8802 11731
+ 2800 11602
+ 2800 11733
= 11734 8956
= 11733 1
+ 8802 11594
+ 5 11737
+ 2800 11601
+ 17 11739
= 11740 25
= 11739 1
+ 8802 11593
+ 5 11743
+ 2800 11600
+ 17 11745
= 11746 25
= 11745 1
+ 8802 11592
+ 5 11749
+ 2800 11599
+ 17 11751
= 11752 25
= 11751 1
+ 8802 11591
+ 677 11755
+ 2800 11598
+ 1958 11757
= 11758 1959
= 11757 1
+ 8802 11590
+ 677 11761
+ 2800 11597
+ 1958 11763
= 11764 1959
spec 11703 9808 11704
refl 11762
law 11767
subst 11765 11761 11657 11766 11768
spec 11703 11590 11704
subst 11760 11762 11658 11769 11770
refl 11756
law 11772
subst 11759 11755 11658 11771 11773
spec 11703 11591 11704
subst 11754 11756 11659 11774 11775
refl 11750
law 11777
subst 11753 11749 11659 11776 11778
spec 9424 11592 9425
subst 11748 11750 11660 11779 11780
refl 11744
law 11782
subst 11747 11743 11660 11781 11783
spec 9424 11593 9425
subst 11742 11744 11661 11784 11785
refl 11738
law 11787
subst 11741 11737 11661 11786 11788
spec 9424 11594 9425
subst 11736 11738 11662 11789 11790
refl 11732
law 11792
subst 11735 11731 11662 11791 11793
+ 8830 1
+ 2800 8956
= 11795 11796
+ 1037 5
+ 11798 1
= 11799 9401
all 11800
spec 23 8802 3486
spec 11801 8802 11802
spec 11797 11595 11803
subst 11656 11732 11663 11794 11804
subst 11656 11663 11613 11730 11805
refl 11652
law 11807
subst 11655 11651 11613 11806 11808
+ 11586 1
+ 1958 11795
= 11810 11811
+ 8063 1
= 11813 11634
all 11814
spec 23 677 3486
spec 11815 8803 11816
spec 11812 11595 11817
subst 11610 11652 11614 11809 11818
subst 11610 11614 9817 11650 11819
refl 11606
law 11821
subst 11609 11605 9817 11820 11822
+ 11587 1
+ 17 11810
= 11824 11825
spec 8855 11583 8856
spec 11826 11595 11827
subst 11604 11606 9818 11823 11828
* 51 11584
* 3749 11584
+ 11830 11831
* 51 11587
* 3749 11587
+ 11833 11834
= 11835 1
+ 11584 11831
+ 11587 11834
= 11838 11824
= 11834 1
+ 677 8805
+ 677 11841
+ 5 11842
+ 5 11843
+ 11584 11844
+ 1958 8832
+ 1958 11846
+ 17 11847
+ 17 11848
+ 11587 11849
= 11850 1
+ 11583 11844
+ 5 11852
+ 11586 11849
+ 17 11854
= 11855 25
= 11854 1
+ 5 11591
+ 5 11858
+ 677 11859
+ 17 11598
+ 17 11861
+ 1958 11862
= 11863 1
+ 677 11858
+ 5 11865
+ 1958 11861
+ 17 11867
= 11868 25
spec 11633 11591 11639
refl 11866
law 11871
subst 11869 11865 11593 11870 11872
spec 11633 11858 11639
subst 11864 11866 11594 11873 11874
+ 8803 11844
+ 677 11876
+ 8830 11849
+ 1958 11878
= 11879 1959
= 11878 1
+ 677 9807
+ 677 11882
+ 5 11883
+ 5 11884
+ 8802 11885
+ 1958 9828
+ 1958 11887
+ 17 11888
+ 17 11889
+ 2800 11890
= 11891 1
+ 8802 11884
+ 5 11893
+ 2800 11889
+ 17 11895
= 11896 25
= 11895 1
+ 8802 11883
+ 5 11899
+ 2800 11888
+ 17 11901
= 11902 25
= 11901 1
+ 8802 11882
+ 677 11905
+ 2800 11887
+ 1958 11907
= 11908 1959
spec 11703 9807 11704
refl 11906
law 11911
subst 11909 11905 11590 11910 11912
spec 11703 11882 11704
subst 11904 11906 11591 11913 11914
refl 11900
law 11916
subst 11903 11899 11591 11915 11917
spec 9424 11883 9425
subst 11898 11900 11858 11918 11919
refl 11894
law 11921
subst 11897 11893 11858 11920 11922
spec 9424 11884 9425
subst 11892 11894 11859 11923 11924
+ 8802 11844
+ 8802 11926
+ 2800 11849
+ 2800 11928
= 11929 8956
= 11928 1
+ 8802 11843
+ 5 11932
+ 2800 11848
+ 17 11934
= 11935 25
= 11934 1
+ 8802 11842
+ 5 11938
+ 2800 11847
+ 17 11940
= 11941 25
= 11940 1
+ 8802 11841
+ 677 11944
+ 2800 11846
+ 1958 11946
= 11947 1959
spec 11703 8805 11704
refl 11945
law 11950
subst 11948 11944 11882 11949 11951
spec 11703 11841 11704
subst 11943 11945 11883 11952 11953
refl 11939
law 11955
subst 11942 11938 11883 11954 11956
spec 9424 11842 9425
subst 11937 11939 11884 11957 11958
refl 11933
law 11960
subst 11936 11932 11884 11959 11961
spec 9424 11843 9425
subst 11931 11933 11885 11962 11963
refl 11927
law 11965
subst 11930 11926 11885 11964 11966
spec 11797 11844 11803
subst 11881 11927 11886 11967 11968
subst 11881 11886 11859 11925 11969
refl 11877
law 11971
subst 11880 11876 11859 11970 11972
spec 11812 11844 11817
subst 11857 11877 11860 11973 11974
subst 11857 11860 11594 11875 11975
refl 11853
law 11977
subst 11856 11852 11594 11976 11978
spec 11826 11844 11827
subst 11851 11853 11595 11979 11980
* 3748 11584
+ 11830 11982
* 3748 11587
+ 11833 11984
= 11985 1
+ 11584 11982
+ 11587 11984
= 11988 11824
= 11984 1
+ 11584 11584
+ 11587 11587
= 11992 1
+ 11583 11584
+ 5 11994
+ 11586 11587
+ 17 11996
= 11997 25
= 11996 1
+ 5 11841
+ 677 12000
spec 11633 11841 11639
+ 8803 11584
+ 677 12003
+ 8830 11587
+ 1958 12005
= 12006 1959
= 12005 1
+ 677 8804
+ 5 12009
+ 8802 12010
+ 1958 8831
+ 17 12012
+ 2800 12013
= 12014 1
+ 8802 12009
+ 5 12016
+ 2800 12012
+ 17 12018
= 12019 25
spec 11703 8804 11704
refl 12017
law 12022
subst 12020 12016 11841 12021 12023
spec 9424 12009 9425
subst 12015 12017 12000 12024 12025
+ 8802 11584
+ 8802 12027
+ 2800 11587
+ 2800 12029
= 12030 8956
= 12029 1
+ 8802 11583
+ 5 12033
+ 2800 11586
+ 17 12035
= 12036 25
spec 11703 8803 11704
refl 12034
law 12039
subst 12037 12033 12009 12038 12040
spec 9424 11583 9425
subst 12032 12034 12010 12041 12042
refl 12028
law 12044
subst 12031 12027 12010 12043 12045
spec 11797 11584 11803
subst 12008 12028 12011 12046 12047
subst 12008 12011 12000 12026 12048
refl 12004
law 12050
subst 12007 12003 12000 12049 12051
spec 11812 11584 11817
subst 11999 12004 12001 12052 12053
subst 11999 12001 11843 12002 12054
refl 11995
law 12056
subst 11998 11994 11843 12055 12057
spec 11826 11584 11827
subst 11993 11995 11844 12058 12059
+ 11830 11830
+ 11833 11833
= 12062 1
+ 11584 11830
+ 11587 11833
= 12065 11824
= 11833 1
* 51 11583
+ 373 12068
* 51 11586
+ 7041 12070
= 12071 1
+ 5 12068
+ 17 12070
= 12074 25
= 12070 1
* 51 677
* 51 8803
+ 12077 12078
* 51 1958
* 51 8830
+ 12080 12081
= 12082 1
+ 677 12078
+ 1958 12081
= 12085 1959
= 12081 1
+ 9617 9617
+ 9619 9619
= 12089 1
+ 8802 9617
+ 2800 9619
= 12092 8956
refl 12091
law 12094
subst 12093 9617 8802 9625 12095
= 12089 9629
refl 12088
law 12098
subst 12097 9617 8802 9625 12099
subst 12090 12091 8803 12096 12100
* 51 8956
+ 9619 55
= 12102 12103
spec 3871 8802 3872
spec 12104 8802 12105
subst 12087 12088 8803 12101 12106
refl 12084
law 12108
subst 12086 12078 8803 12107 12109
+ 1 12081
= 12082 12111
spec 56 677 3486
refl 12079
law 12114
subst 12112 12077 677 12113 12115
subst 12083 12084 11583 12110 12116
* 51 1959
+ 12080 55
= 12118 12119
spec 3871 677 3872
spec 12120 8803 12121
subst 12076 12079 11583 12117 12122
refl 12073
law 12124
subst 12075 12068 11583 12123 12125
+ 1 12070
= 12071 12127
refl 12069
law 12129
subst 12128 373 5 8468 12130
subst 12072 12073 11584 12126 12131
spec 9652 11583 9653
subst 12067 12069 11584 12132 12133
refl 12064
law 12135
subst 12066 11830 11584 12134 12136
+ 1 11833
= 12062 12138
refl 12061
law 12140
subst 12139 11830 11584 12134 12141
subst 12063 12064 11991 12137 12142
spec 3887 11584 3893
subst 11990 12061 11991 12143 12144
subst 11990 11991 11844 12060 12145
refl 11987
law 12147
subst 11989 11982 11844 12146 12148
+ 1 11984
= 11985 12150
refl 11983
law 12152
subst 12151 11830 11584 12134 12153
subst 11986 11987 11845 12149 12154
spec 9679 11584 9680
subst 11840 11983 11845 12155 12156
subst 11840 11845 11595 11981 12157
refl 11837
law 12159
subst 11839 11831 11595 12158 12160
+ 1 11834
= 11835 12162
refl 11832
law 12164
subst 12163 11830 11584 12134 12165
subst 11836 11837 11596 12161 12166
spec 9695 11584 9696
subst 11589 11832 11596 12167 12168
subst 11589 11596 9818 11829 12169
* 3750 9750
* 3750 9755
= 12172 9693
= 9755 1
+ 127 127
+ 5 12175
+ 51 12176
* 12177 5
+ 142 142
+ 17 12179
+ 51 12180
* 12181 17
= 12182 1
* 12176 5
+ 373 12184
* 12180 17
+ 7041 12186
= 12187 1
+ 5 12184
+ 17 12186
= 12190 25
= 12186 1
* 12175 5
+ 677 12193
* 12179 17
+ 1958 12195
= 12196 1959
= 12195 1
+ 163 163
+ 161 161
= 12200 1
+ 8802 163
+ 2800 161
= 12203 8956
refl 12202
law 12205
subst 12204 163 8802 9205 12206
= 12200 9209
refl 12199
law 12209
subst 12208 163 8802 9205 12210
subst 12201 12202 8803 12207 12211
* 12179 1
+ 2191 2191
= 12213 12214
* 793 1
+ 2274 59
= 12216 12217
all 12218
spec 80 127 3486
spec 12219 127 12220
spec 12215 5 12221
subst 12198 12199 8803 12212 12222
refl 12194
law 12224
subst 12197 12193 8803 12223 12225
* 12180 1
+ 70 12213
= 12227 12228
spec 9167 12175 9168
spec 12229 5 12230
subst 12192 12194 11583 12226 12231
refl 12189
law 12233
subst 12191 12184 11583 12232 12234
+ 1 12186
= 12187 12236
refl 12185
law 12238
subst 12237 373 5 8468 12239
subst 12188 12189 11584 12235 12240
* 12181 1
+ 55 12227
= 12242 12243
spec 3891 12176 3892
spec 12244 5 12245
subst 12183 12185 11584 12241 12246
= 9755 8480
= 9754 1
+ 12176 51
+ 12180 51
= 12251 1
+ 51 12175
+ 5 12253
+ 17 585
+ 51 25
= 12255 12256
+ 5 128
= 8853 12258
all 12259
spec 34 5 3486
spec 12260 51 12261
spec 12257 12175 12262
+ 12175 51
+ 5 12264
+ 12179 51
+ 17 12266
= 12267 25
= 12266 1
+ 127 9247
+ 142 585
+ 51 143
= 12271 12272
spec 9978 51 9979
spec 12273 127 12274
+ 127 9259
+ 142 9261
= 12277 143
refl 12276
law 12279
subst 12278 9259 9247 9267 12280
+ 12179 1
+ 142 143
= 12282 12283
spec 11534 127 11535
spec 12284 51 12285
subst 12269 12276 12270 12281 12286
subst 12269 12270 12253 12275 12287
refl 12265
law 12289
subst 12268 12264 12253 12288 12290
+ 12180 1
+ 17 12282
= 12292 12293
spec 8855 12175 8856
spec 12294 51 12295
subst 12252 12265 12254 12291 12296
subst 12252 12254 12177 12263 12297
= 9754 9282
= 9753 1
+ 127 2332
spec 10046 127 10047
= 9753 143
spec 9265 5 9266
refl 9748
law 12305
subst 12303 150 2332 12304 12306
subst 12300 12301 12176 12302 12307
refl 9749
law 12309
subst 12299 9748 12176 12308 12310
subst 12249 12250 12177 12298 12311
refl 9750
law 12313
subst 12248 9749 12177 12312 12314
subst 12174 12178 11584 12247 12315
refl 12171
law 12317
subst 12173 9750 11584 12316 12318
* 1 9755
= 9756 12320
refl 9751
law 12322
subst 12321 2587 3750 3839 12323
subst 11582 12171 11585 12319 12324
subst 11582 11585 9818 12170 12325
refl 11579
law 12327
subst 11581 9751 9818 12326 12328
+ 1 9756
= 9803 12330
= 9802 1
* 12253 12253
+ 51 12179
* 12334 12334
= 12335 1
+ 12253 9782
+ 12334 9824
= 12338 1
+ 12175 9782
+ 51 12340
+ 12179 9824
+ 51 12342
= 12343 585
spec 12284 9782 12285
refl 12341
law 12346
subst 12344 12340 9784 12345 12347
+ 12334 1
+ 51 12282
= 12349 12350
spec 3765 12175 3766
spec 12351 9782 12352
subst 12339 12341 9806 12348 12353
* 51 12253
* 12175 12253
+ 12355 12356
* 51 12334
* 12179 12334
+ 12358 12359
= 12360 1
+ 12253 12356
+ 12334 12359
= 12363 12349
= 12359 1
+ 127 9778
+ 12366 12366
+ 142 9820
+ 12368 12368
= 12369 1
+ 9778 12366
+ 127 12371
+ 9820 12368
+ 142 12373
= 12374 143
= 12373 1
+ 127 9779
+ 1227 12377
+ 3018 143
+ 142 8562
= 12379 12380
spec 10819 127 10820
spec 12381 9779 12382
+ 1227 12366
+ 1227 12384
+ 3018 12368
+ 3018 12386
= 12387 8562
spec 12381 9778 12382
refl 12385
law 12390
subst 12388 12384 12377 12389 12391
spec 11497 12366 11502
subst 12376 12385 12378 12392 12393
subst 12376 12378 9781 12383 12394
refl 12372
law 12396
subst 12375 12371 9781 12395 12397
+ 12368 1
+ 142 11495
= 12399 12400
spec 11534 9778 11535
spec 12401 12366 12402
subst 12370 12372 9782 12398 12403
* 127 12253
+ 12405 12405
* 142 12334
+ 12407 12407
= 12408 1
+ 12366 12405
+ 12368 12407
= 12411 12399
= 12407 1
* 127 51
* 127 12175
+ 12414 12415
* 142 51
* 142 12179
+ 12417 12418
= 12419 1
+ 127 12415
+ 142 12418
= 12422 143
* 142 143
+ 3018 2191
= 12424 12425
* 255 8
+ 2271 2274
= 12427 12428
all 12429
spec 74 127 3486
spec 12430 127 12431
spec 12426 127 12432
refl 12421
law 12434
subst 12423 12415 9778 12433 12435
+ 1 12418
= 12419 12437
spec 53 127 3486
refl 12416
law 12440
subst 12438 12414 127 12439 12441
subst 12420 12421 12366 12436 12442
* 142 585
+ 12417 2191
= 12444 12445
spec 12430 51 12431
spec 12446 12175 12447
subst 12413 12416 12366 12443 12448
refl 12410
law 12450
subst 12412 12405 12366 12449 12451
+ 1 12407
= 12408 12453
refl 12406
law 12455
subst 12454 12405 12366 12449 12456
subst 12409 12410 12367 12452 12457
spec 12215 12253 12221
subst 12365 12406 12367 12458 12459
subst 12365 12367 9782 12404 12460
refl 12362
law 12462
subst 12364 12356 9782 12461 12463
+ 1 12359
= 12360 12465
= 12358 1
* 51 12175
+ 1849 12468
* 51 12179
+ 1849 12470
= 12471 1
+ 51 12468
+ 51 12470
= 12474 585
= 12470 1
+ 7023 7023
* 51 142
+ 12478 12478
= 12479 1
+ 127 7023
+ 142 12478
= 12482 143
refl 12481
law 12484
subst 12483 7023 127 7024 12485
+ 1 12478
= 12479 12487
refl 12477
law 12489
subst 12488 7023 127 7024 12490
subst 12480 12481 12175 12486 12491
* 51 143
+ 12478 55
= 12493 12494
spec 3871 127 3872
spec 12495 127 12496
subst 12476 12477 12175 12492 12497
refl 12473
law 12499
subst 12475 12468 12175 12498 12500
+ 1 12470
= 12471 12502
refl 12469
law 12504
subst 12503 1849 51 3855 12505
subst 12472 12473 12253 12501 12506
spec 3867 12175 3873
subst 12467 12469 12253 12507 12508
refl 12357
law 12510
subst 12466 12355 12253 12509 12511
subst 12361 12362 12337 12464 12512
* 12334 1
+ 55 12213
= 12514 12515
spec 3891 12175 3892
spec 12516 12253 12517
subst 12336 12357 12337 12513 12518
subst 12336 12337 9806 12354 12519
* 12253 9738
* 12334 9760
= 12522 12514
= 9760 1
= 9760 9282
= 4060 1
* 3748 127
* 3748 142
= 12528 1
spec 3887 127 3893
subst 12529 12477 12175 12492 12530
= 4060 9202
refl 8363
law 12533
subst 12532 371 3748 3829 12534
subst 12526 12527 12175 12531 12535
subst 12525 8363 12175 12536 9763
subst 12524 12264 12253 12288 12537
refl 12521
law 12539
subst 12523 9738 12253 12538 12540
* 1 9760
= 9802 12542
refl 9739
law 12544
subst 12543 9738 12253 12538 12545
subst 12332 12521 12333 12541 12546
subst 12332 12333 9806 12520 12547
refl 9752
law 12549
subst 12331 9739 9806 12548 12550
subst 9805 11579 9819 12329 12551
subst 9805 9819 9801 11578 12552
subst 9804 9752 9801 12553 12550
+ 5 12176
+ 51 12555
* 12556 12556
+ 17 12180
+ 51 12558
* 12559 12559
= 12560 1
+ 12556 10084
+ 12559 10101
= 12563 1
+ 12555 10084
+ 51 12565
+ 12558 10101
+ 51 12567
= 12568 585
= 12567 1
+ 12176 10084
+ 5 12571
+ 12180 10101
+ 17 12573
= 12574 25
= 12573 1
+ 12175 10084
+ 5 12577
+ 12179 10101
+ 17 12579
= 12580 25
= 12579 1
+ 127 10112
+ 142 10114
= 12584 143
refl 12583
law 12586
subst 12585 10112 9861 10260 12587
spec 12284 10084 12285
subst 12582 12583 9889 12588 12589
subst 12582 9889 9798 10054 12590
refl 12578
law 12592
subst 12581 12577 9798 12591 12593
spec 12294 10084 12295
subst 12576 12578 9799 12594 12595
refl 12572
law 12597
subst 12575 12571 9799 12596 12598
+ 12558 1
+ 17 12292
= 12600 12601
spec 8855 12176 8856
spec 12602 10084 12603
subst 12570 12572 9800 12599 12604
refl 12566
law 12606
subst 12569 12565 9800 12605 12607
+ 12559 1
+ 51 12600
= 12609 12610
spec 3765 12555 3766
spec 12611 10084 12612
subst 12564 12566 9801 12608 12613
* 51 12556
* 12555 12556
+ 12615 12616
* 51 12559
* 12558 12559
+ 12618 12619
= 12620 1
+ 12556 12616
+ 12559 12619
= 12623 12609
= 12619 1
+ 677 11583
+ 5 12626
+ 677 10076
+ 677 12628
+ 5 12629
+ 12627 12630
+ 1958 11586
+ 17 12632
+ 1958 10093
+ 1958 12634
+ 17 12635
+ 12633 12636
= 12637 1
+ 12626 12630
+ 5 12639
+ 12632 12636
+ 17 12641
= 12642 25
= 12641 1
+ 5 10081
+ 677 12645
spec 11633 10081 11639
+ 11583 12630
+ 677 12648
+ 11586 12636
+ 1958 12650
= 12651 1959
= 12650 1
+ 5 10080
+ 677 12654
spec 11633 10080 11639
+ 8803 12630
+ 677 12657
+ 8830 12636
+ 1958 12659
= 12660 1959
= 12659 1
+ 677 10077
+ 677 12663
+ 5 12664
+ 8802 12665
+ 1958 10094
+ 1958 12667
+ 17 12668
+ 2800 12669
= 12670 1
+ 8802 12664
+ 5 12672
+ 2800 12668
+ 17 12674
= 12675 25
= 12674 1
+ 8802 12663
+ 677 12678
+ 2800 12667
+ 1958 12680
= 12681 1959
spec 11703 10077 11704
refl 12679
law 12684
subst 12682 12678 10079 12683 12685
spec 11703 12663 11704
subst 12677 12679 10080 12686 12687
refl 12673
law 12689
subst 12676 12672 10080 12688 12690
spec 9424 12664 9425
subst 12671 12673 12654 12691 12692
+ 8802 12630
+ 8802 12694
+ 2800 12636
+ 2800 12696
= 12697 8956
= 12696 1
+ 8802 12629
+ 5 12700
+ 2800 12635
+ 17 12702
= 12703 25
= 12702 1
+ 8802 12628
+ 677 12706
+ 2800 12634
+ 1958 12708
= 12709 1959
spec 11703 10076 11704
refl 12707
law 12712
subst 12710 12706 12663 12711 12713
spec 11703 12628 11704
subst 12705 12707 12664 12714 12715
refl 12701
law 12717
subst 12704 12700 12664 12716 12718
spec 9424 12629 9425
subst 12699 12701 12665 12719 12720
refl 12695
law 12722
subst 12698 12694 12665 12721 12723
spec 11797 12630 11803
subst 12662 12695 12666 12724 12725
subst 12662 12666 12654 12693 12726
refl 12658
law 12728
subst 12661 12657 12654 12727 12729
spec 11812 12630 11817
subst 12653 12658 12655 12730 12731
subst 12653 12655 12645 12656 12732
refl 12649
law 12734
subst 12652 12648 12645 12733 12735
+ 12632 1
+ 1958 11810
= 12737 12738
spec 11815 11583 11816
spec 12739 12630 12740
subst 12644 12649 12646 12736 12741
subst 12644 12646 10083 12647 12742
refl 12640
law 12744
subst 12643 12639 10083 12743 12745
+ 12633 1
+ 17 12737
= 12747 12748
spec 8855 12626 8856
spec 12749 12630 12750
subst 12638 12640 10084 12746 12751
* 5 12556
* 12176 12556
+ 12753 12754
* 17 12559
* 12180 12559
+ 12756 12757
= 12758 1
+ 12627 12754
+ 12633 12757
= 12761 12747
= 12757 1
+ 12627 10074
+ 12633 10091
= 12765 1
+ 12626 10074
+ 5 12767
+ 12632 10091
+ 17 12769
= 12770 25
= 12769 1
+ 11583 10074
+ 677 12773
+ 11586 10091
+ 1958 12775
= 12776 1959
= 12775 1
+ 8803 10074
+ 677 12779
+ 8830 10091
+ 1958 12781
= 12782 1959
spec 11797 10074 11803
refl 12780
law 12785
subst 12783 12779 10076 12784 12786
spec 11812 10074 11817
subst 12778 12780 12628 12787 12788
refl 12774
law 12790
subst 12777 12773 12628 12789 12791
spec 12739 10074 12740
subst 12772 12774 12629 12792 12793
refl 12768
law 12795
subst 12771 12767 12629 12794 12796
spec 12749 10074 12750
subst 12766 12768 12630 12797 12798
* 12175 12556
+ 12753 12800
* 12179 12559
+ 12756 12802
= 12803 1
+ 12627 12800
+ 12633 12802
= 12806 12747
= 12802 1
+ 8802 12366
+ 8802 12809
+ 12810 12810
+ 2800 12368
+ 2800 12812
+ 12813 12813
= 12814 1
+ 12809 12810
+ 8802 12816
+ 12812 12813
+ 2800 12818
= 12819 8956
= 12818 1
+ 12366 12810
+ 8802 12822
+ 12368 12813
+ 2800 12824
= 12825 8956
= 12824 1
+ 9778 12810
+ 127 12828
+ 9820 12813
+ 142 12830
= 12831 143
= 12830 1
+ 8802 12377
+ 8802 12834
+ 1227 12835
+ 142 9821
+ 2800 12837
+ 2800 12838
+ 3018 12839
= 12840 1
+ 1227 12834
+ 8802 12842
+ 3018 12838
+ 2800 12844
= 12845 8956
= 12844 1
+ 8802 12378
+ 3018 12837
+ 2800 12849
= 12850 8956
refl 12848
law 12852
subst 12851 12378 9781 12383 12853
spec 10815 12377 10821
subst 12847 12848 10277 12854 12855
refl 12843
law 12857
subst 12846 12842 10277 12856 12858
spec 10815 12834 10821
subst 12841 12843 10278 12859 12860
+ 1227 12810
+ 1227 12862
+ 3018 12813
+ 3018 12864
= 12865 8562
= 12864 1
+ 1227 12809
+ 8802 12868
+ 3018 12812
+ 2800 12870
= 12871 8956
= 12870 1
+ 8802 12384
+ 2800 12386
= 12875 8956
refl 12874
law 12877
subst 12876 12384 12377 12389 12878
spec 10815 12366 10821
subst 12873 12874 12834 12879 12880
refl 12869
law 12882
subst 12872 12868 12834 12881 12883
spec 10815 12809 10821
subst 12867 12869 12835 12884 12885
refl 12863
law 12887
subst 12866 12862 12835 12886 12888
spec 11497 12810 11502
subst 12833 12863 12836 12889 12890
subst 12833 12836 10278 12861 12891
refl 12829
law 12893
subst 12832 12828 10278 12892 12894
spec 12401 12810 12402
subst 12827 12829 10390 12895 12896
subst 12827 10390 10072 10406 12897
refl 12823
law 12899
subst 12826 12822 10072 12898 12900
+ 12812 1
+ 2800 12399
= 12902 12903
spec 11801 12366 11802
spec 12904 12810 12905
subst 12821 12823 10073 12901 12906
refl 12817
law 12908
subst 12820 12816 10073 12907 12909
+ 12813 1
+ 2800 12902
= 12911 12912
spec 11801 12809 11802
spec 12913 12810 12914
subst 12815 12817 10074 12910 12915
* 127 12556
+ 12917 12917
* 142 12559
+ 12919 12919
= 12920 1
+ 12810 12917
+ 12813 12919
= 12923 12911
= 12919 1
+ 127 10913
+ 142 10930
= 12927 1
+ 127 10912
+ 8802 12929
+ 142 10929
+ 2800 12931
= 12932 8956
spec 9974 9778 9980
refl 12930
law 12935
subst 12933 12929 12809 12934 12936
spec 9974 10912 9980
subst 12928 12930 12810 12937 12938
* 127 12555
+ 12414 12940
* 142 12558
+ 12417 12942
= 12943 1
+ 127 12940
+ 142 12942
= 12946 143
= 12942 1
* 127 12176
+ 163 12949
* 142 12180
+ 161 12951
= 12952 1
+ 8802 12949
+ 2800 12951
= 12955 8956
= 12951 1
+ 163 12415
+ 161 12418
= 12959 1
+ 8802 12415
+ 2800 12418
= 12962 8956
refl 12961
law 12964
subst 12963 12415 9778 12433 12965
= 12959 12437
refl 12958
law 12968
subst 12967 163 8802 9205 12969
subst 12960 12961 10912 12966 12970
* 142 25
+ 161 2191
= 12972 12973
spec 12430 5 12431
spec 12974 12175 12975
subst 12957 12958 10912 12971 12976
refl 12954
law 12978
subst 12956 12949 10912 12977 12979
+ 1 12951
= 12952 12981
refl 12950
law 12983
subst 12982 163 8802 9205 12984
subst 12953 12954 10913 12980 12985
spec 12974 12176 12975
subst 12948 12950 10913 12986 12987
refl 12945
law 12989
subst 12947 12940 10913 12988 12990
+ 1 12942
= 12943 12992
refl 12941
law 12994
subst 12993 12414 127 12439 12995
subst 12944 12945 12926 12991 12996
spec 12446 12555 12447
subst 12925 12941 12926 12997 12998
subst 12925 12926 12810 12939 12999
refl 12922
law 13001
subst 12924 12917 12810 13000 13002
+ 1 12919
= 12920 13004
refl 12918
law 13006
subst 13005 12917 12810 13000 13007
subst 12921 12922 12811 13003 13008
spec 12215 12556 12221
subst 12808 12918 12811 13009 13010
subst 12808 12811 10074 12916 13011
refl 12805
law 13013
subst 12807 12800 10074 13012 13014
+ 1 12802
= 12803 13016
= 12756 1
* 5 12555
+ 8422 13019
* 17 12558
+ 8489 13021
= 13022 1
+ 5 13019
+ 17 13021
= 13025 25
= 13021 1
* 5 12176
+ 677 13028
* 17 12180
+ 1958 13030
= 13031 1959
= 13030 1
* 5 12175
+ 677 13034
* 17 12179
+ 1958 13036
= 13037 1959
* 17 143
+ 2800 70
= 13039 13040
spec 8510 127 8511
spec 13041 127 13042
refl 13035
law 13044
subst 13038 13034 8803 13043 13045
* 17 25
+ 1958 70
= 13047 13048
spec 8510 5 8511
spec 13049 12175 13050
subst 13033 13035 11583 13046 13051
refl 13029
law 13053
subst 13032 13028 11583 13052 13054
spec 13049 12176 13050
subst 13027 13029 12626 13055 13056
refl 13024
law 13058
subst 13026 13019 12626 13057 13059
+ 1 13021
= 13022 13061
refl 13020
law 13063
subst 13062 8422 5 8494 13064
subst 13023 13024 12627 13060 13065
spec 8506 12555 8512
subst 13018 13020 12627 13066 13067
refl 12801
law 13069
subst 13017 12753 12627 13068 13070
subst 12804 12805 12764 13015 13071
spec 12229 12556 12230
subst 12763 12801 12764 13072 13073
subst 12763 12764 12630 12799 13074
refl 12760
law 13076
subst 12762 12754 12630 13075 13077
+ 1 12757
= 12758 13079
refl 12755
law 13081
subst 13080 12753 12627 13068 13082
subst 12759 12760 12631 13078 13083
* 12558 1
+ 70 12227
= 13085 13086
spec 9167 12176 9168
spec 13087 12556 13088
subst 12625 12755 12631 13084 13089
subst 12625 12631 10084 12752 13090
refl 12622
law 13092
subst 12624 12616 10084 13091 13093
+ 1 12619
= 12620 13095
= 12618 1
* 51 12555
+ 1849 13098
* 51 12558
+ 1849 13100
= 13101 1
+ 51 13098
+ 51 13100
= 13104 585
= 13100 1
* 51 12176
+ 373 13107
* 51 12180
+ 7041 13109
= 13110 1
+ 5 13107
+ 17 13109
= 13113 25
= 13109 1
+ 373 12468
+ 7041 12470
= 13117 1
+ 5 12468
+ 17 12470
= 13120 25
refl 13119
law 13122
subst 13121 12468 12175 12498 13123
= 13117 12502
refl 13116
law 13126
subst 13125 373 5 8468 13127
subst 13118 13119 12176 13124 13128
spec 9652 12175 9653
subst 13115 13116 12176 13129 13130
refl 13112
law 13132
subst 13114 13107 12176 13131 13133
+ 1 13109
= 13110 13135
refl 13108
law 13137
subst 13136 373 5 8468 13138
subst 13111 13112 12555 13134 13139
spec 9652 12176 9653
subst 13106 13108 12555 13140 13141
refl 13103
law 13143
subst 13105 13098 12555 13142 13144
+ 1 13100
= 13101 13146
refl 13099
law 13148
subst 13147 1849 51 3855 13149
subst 13102 13103 12556 13145 13150
spec 3867 12555 3873
subst 13097 13099 12556 13151 13152
refl 12617
law 13154
subst 13096 12615 12556 13153 13155
subst 12621 12622 12562 13094 13156
* 12559 1
+ 55 13085
= 13158 13159
spec 3891 12555 3892
spec 13160 12556 13161
subst 12561 12617 12562 13157 13162
subst 12561 12562 9801 12614 13163
* 12556 9742
* 12559 9745
= 13166 13158
= 9745 1
+ 12555 51
+ 12558 51
= 13170 1
+ 5 12177
spec 12257 12176 12262
+ 5 12250
+ 17 12251
= 13175 25
refl 13174
law 13177
subst 13176 12250 12177 12298 13178
spec 12602 51 12603
subst 13171 13174 13172 13179 13180
subst 13171 13172 12556 13173 13181
= 9745 9282
= 9744 1
* 3748 2332
* 3748 2270
= 13186 1
+ 2332 2332
+ 2270 2270
= 13189 1
+ 5 12301
+ 142 2270
+ 17 13192
= 13193 25
refl 13191
law 13195
subst 13194 12301 12176 12302 13196
+ 2270 1
= 13198 10045
spec 8855 127 8856
spec 13199 2332 13200
subst 13190 13191 12555 13197 13201
* 51 2332
+ 13203 13203
* 51 2270
+ 13205 13205
= 13206 1
+ 2332 13203
+ 2270 13205
= 13209 13198
= 13205 1
+ 373 7023
+ 7041 12478
= 13213 1
+ 5 7023
+ 17 12478
= 13216 25
refl 13215
law 13218
subst 13217 7023 127 7024 13219
= 13213 12487
refl 13212
law 13222
subst 13221 373 5 8468 13223
subst 13214 13215 2332 13220 13224
spec 9652 127 9653
subst 13211 13212 2332 13225 13226
refl 13208
law 13228
subst 13210 13203 2332 13227 13229
+ 1 13205
= 13206 13231
refl 13204
law 13233
subst 13232 13203 2332 13227 13234
subst 13207 13208 13188 13230 13235
spec 3887 2332 3893
subst 13187 13204 13188 13236 13237
subst 13187 13188 12555 13202 13238
* 3748 150
* 3748 148
= 13241 3885
refl 13240
law 13243
subst 13242 150 2332 12304 13244
* 1 148
= 9744 13246
refl 9741
law 13248
subst 13247 371 3748 3829 13249
subst 13184 13240 13185 13245 13250
subst 13184 13185 12555 13239 13251
refl 9742
law 13253
subst 13183 9741 12555 13252 13254
subst 13168 13169 12556 13182 13255
refl 13165
law 13257
subst 13167 9742 12556 13256 13258
* 1 9745
= 9746 13260
refl 9743
law 13262
subst 13261 9742 12556 13256 13263
subst 9747 13165 12557 13259 13264
subst 9747 12557 9801 13164 13265
subst 9747 9801 9752 12554 13266
subst 9747 9752 9715 9777 13267
* 2556 2556
= 13269 9746
subst 2079 17 150 9773 4628
subst 13270 150 17 13271 13263
subst 9740 9743 9715 13268 13272
= 2606 9739
= 1 9738
refl 8349
law 13276
subst 13275 8349 255 3486 13277
subst 6945 255 8349 13278 6947
refl 9737
law 13280
subst 13274 8349 255 13279 13281
subst 9736 9737 9715 13273 13282
subst 9735 3568 9715 13283 3486
= 1 7086
+ 3910 1
+ 1 3910
= 13286 13287
spec 15 3585 3486
spec 13288 3576 13289
refl 8632
law 13291
subst 13285 8632 9733 13290 13292
subst 9734 8632 9715 13284 13293
= 6587 7209
= 1 8797
= 1 3910
= 3910 1
+ 4060 0
* 13299 13299
* 371 255
+ 13301 0
* 13302 13302
= 13303 1
* 3750 3018
* 3750 3568
= 13306 1
* 51 3018
* 3749 3018
+ 13308 13309
* 51 3568
* 3749 3568
+ 13311 13312
= 13313 1
+ 3018 13309
+ 3568 13312
= 13316 8577
= 13312 1
* 3748 3018
+ 13308 13319
* 3748 3568
+ 13311 13321
= 13322 1
+ 3018 13319
+ 3568 13321
= 13325 8577
= 13321 1
+ 13308 13308
+ 13311 13311
= 13329 1
+ 3018 13308
+ 3568 13311
= 13332 8577
spec 56 3018 3486
refl 13331
law 13335
subst 13333 13308 3018 13334 13336
+ 1 13311
= 13329 13338
refl 13328
law 13340
subst 13339 13308 3018 13334 13341
subst 13330 13331 9820 13337 13342
spec 3887 3018 3893
subst 13327 13328 9820 13343 13344
refl 13324
law 13346
subst 13326 13319 9820 13345 13347
+ 1 13321
= 13322 13349
refl 13320
law 13351
subst 13350 13308 3018 13334 13352
subst 13323 13324 9821 13348 13353
spec 9679 3018 9680
subst 13318 13320 9821 13354 13355
refl 13315
law 13357
subst 13317 13309 9821 13356 13358
+ 1 13312
= 13313 13360
refl 13310
law 13362
subst 13361 13308 3018 13334 13363
subst 13314 13315 9822 13359 13364
spec 9695 3018 9696
subst 13307 13310 9822 13365 13366
* 1 3568
= 8797 13368
refl 8795
law 13370
subst 13369 2587 3750 3839 13371
subst 8798 13305 9822 13367 13372
subst 13296 8795 9822 13373 13371
* 12179 12179
+ 255 255
* 13376 13376
= 13377 1
+ 9820 9820
+ 3568 3568
+ 13380 1
+ 3568 8577
= 13381 13382
+ 3576 5
+ 13384 1
+ 3576 8
= 13385 13386
all 13387
spec 23 3018 3486
spec 13388 3018 13389
spec 13383 9820 13390
+ 12418 12418
* 255 13376
+ 13393 13393
= 13394 1
+ 9820 12418
+ 13380 13393
= 13397 13381
* 255 7006
+ 3568 2274
= 13399 13400
* 392 8
+ 2428 2430
= 13402 13403
all 13404
spec 74 142 3486
spec 13405 142 13406
spec 13401 142 13407
refl 13396
law 13409
subst 13398 12418 9820 13408 13410
+ 1 13393
= 13394 13412
refl 13392
law 13414
subst 13413 12418 9820 13408 13415
subst 13395 13396 13379 13411 13416
* 13376 1
+ 2274 2274
= 13418 13419
+ 392 5
* 13421 1
+ 2430 59
= 13422 13423
all 13424
spec 80 142 3486
spec 13425 142 13426
spec 13420 12179 13427
subst 13378 13392 13379 13417 13428
subst 13378 13379 9822 13391 13429
* 12179 13299
* 13376 13302
= 13432 13418
= 13302 1
+ 12179 0
add0 12179
law 13436
= 13302 7896
= 13301 1
* 3748 255
= 13440 1
+ 7029 7029
= 13442 1
+ 255 7029
= 13444 7006
spec 56 142 3486
refl 12482
law 13447
subst 13445 12478 142 13446 13448
+ 1 7029
= 13442 13450
refl 12479
law 13452
subst 13451 12478 142 13446 13453
subst 13443 12482 12179 13449 13454
spec 3887 142 3893
subst 13441 12479 12179 13455 13456
* 1 255
= 13301 13458
refl 4060
law 13460
subst 13459 371 3748 3829 13461
subst 13439 12528 12179 13457 13462
refl 13299
law 13464
subst 13438 4060 12179 13463 13465
subst 13434 13435 12179 13437 13466
refl 13431
law 13468
subst 13433 13299 12179 13467 13469
* 1 13302
= 13303 13471
refl 13300
law 13473
subst 13472 13299 12179 13467 13474
subst 13304 13431 13375 13470 13475
subst 13304 13375 9822 13430 13476
subst 13304 9822 8795 13374 13477
= 2606 13303
= 1 13302
subst 13480 13299 836 3486 13465
refl 836
law 13482
subst 7682 836 13299 13481 13483
subst 13479 13299 836 13484 13474
subst 13298 13300 8795 13478 13485
refl 3585
law 13487
subst 13297 3585 8795 13486 13488
subst 13296 8795 3585 13489 13371
refl 9733
law 13491
subst 13295 3585 8795 13490 13492
subst 9732 9733 9715 13294 13493
mp 9716 9730 13494
subst 8798 8799 8796 9713 13495
* 3018 3750
* 3568 3750
= 13498 1
* 3018 51
* 3018 3749
+ 13500 13501
* 3568 51
* 3568 3749
+ 13503 13504
= 13505 1
+ 3018 13501
+ 3568 13504
= 13508 8577
= 13504 1
* 3018 3748
+ 13500 13511
* 3568 3748
+ 13503 13513
= 13514 1
+ 3018 13511
+ 3568 13513
= 13517 8577
= 13513 1
+ 13500 13500
+ 13503 13503
= 13521 1
+ 3018 13500
+ 3568 13503
= 13524 8577
spec 53 3018 3486
refl 13523
law 13527
subst 13525 13500 3018 13526 13528
+ 1 13503
= 13521 13530
refl 13520
law 13532
subst 13531 13500 3018 13526 13533
subst 13522 13523 9820 13529 13534
* 3568 585
+ 13503 8790
= 13536 13537
* 3576 8
* 3576 5
* 3576 1
+ 13540 13541
= 13539 13542
all 13543
spec 74 3018 3486
spec 13544 51 13545
spec 13538 51 13546
subst 13519 13520 9820 13535 13547
refl 13516
law 13549
subst 13518 13511 9820 13548 13550
+ 1 13513
= 13514 13552
refl 13512
law 13554
subst 13553 13500 3018 13526 13555
subst 13515 13516 9821 13551 13556
spec 13538 3748 13546
subst 13510 13512 9821 13557 13558
refl 13507
law 13560
subst 13509 13501 9821 13559 13561
+ 1 13504
= 13505 13563
refl 13502
law 13565
subst 13564 13500 3018 13526 13566
subst 13506 13507 9822 13562 13567
spec 13538 3749 13546
subst 13499 13502 9822 13568 13569
= 8793 8790
* 3018 2587
refl 13572
law 13573
subst 13571 2587 3750 3839 13574
subst 8794 13497 9822 13570 13575
subst 8794 9822 8795 13374 13576
subst 8794 8795 8796 13496 13577
subst 8792 2587 208 3486 13578
mp 8776 8789 13579
mp 8773 3486 13580
intro 13581
gen 13582
mp 6171 6199 13583
intro 13584
dne 13585
refl 1227
law 13587
subst 5566 1227 8723 13586 13588
mp 8724 8772 13589
= 496 3268
= 836 2613
imp 13592 2639
imp 13593 89
imp 13594 89
imp 5967 13595
imp 13596 89
imp 13597 89
imp 13591 13598
imp 13599 89
imp 13600 89
all 13601
imp 13602 89
imp 13603 89
all 13604
imp 13605 89
= 451 3268
= 540 2613
imp 13608 2639
imp 13609 89
imp 13610 89
imp 6010 13611
imp 13612 89
imp 13613 89
imp 13607 13614
imp 13615 89
imp 13616 89
all 13617
imp 13618 89
imp 13619 89
all 13620
imp 13621 89
= 496 7477
= 5966 1958
= 836 7428
imp 3206 89
imp 13625 13626
imp 13627 89
imp 13628 89
imp 13624 13629
imp 13630 89
imp 13631 89
imp 13623 13632
imp 13633 89
imp 13634 89
all 13635
imp 13636 89
spec 13620 5 3486
spec 13635 1 3486
= 496 1
+ 4052 0
= 13641 1
= 2126 6234
= 1 69
= 8582 3576
imp 13645 89
all 13646
imp 13647 89
* 1029 1029
= 4092 13649
imp 13650 89
all 13651
imp 13652 89
imp 13653 89
imp 13648 13654
imp 13655 89
* 69 69
+ 13657 1
= 13658 3576
imp 13659 89
all 13660
imp 13661 89
* 740 740
= 4092 13663
imp 13664 89
all 13665
imp 13666 89
imp 13667 89
imp 13662 13668
imp 13669 89
* 686 686
+ 13671 1
= 13672 3585
imp 13673 89
all 13674
imp 13675 89
* 8532 8532
= 4803 13677
imp 13678 89
all 13679
imp 13680 89
imp 13681 89
imp 13676 13682
imp 13683 89
= 1869 3585
imp 13685 89
all 13686
imp 13687 89
= 4803 1863
imp 13689 89
all 13690
imp 13691 89
imp 13692 89
imp 13688 13693
imp 13694 89
= 69 1
imp 13695 13696
imp 13684 13697
= 1959 3910
imp 13699 89
all 13700
imp 13701 89
= 4509 3229
imp 13703 89
all 13704
imp 13705 89
imp 13706 89
imp 13702 13707
imp 13708 89
= 1869 3910
imp 13710 89
all 13711
imp 13712 89
= 4509 1863
imp 13714 89
all 13715
imp 13716 89
imp 13717 89
imp 13713 13718
imp 13719 89
imp 13720 119
imp 13709 13721
all 13722
spec 3240 3568 3486
spec 13723 59 13724
spec 13698 255 13725
= 13672 5
imp 13727 89
all 13728
imp 13729 89
= 7 13677
imp 13731 89
all 13732
imp 13733 89
imp 13734 89
imp 13730 13735
imp 13736 89
* 59 59
= 13657 1
* 677 2606
* 1958 677
= 13741 1
* 8705 2606
* 8726 677
= 13744 1
* 8726 127
= 3576 13746
* 13746 208
= 6201 13748
* 8748 142
* 13750 208
= 6204 13751
= 3585 13750
imp 13752 13753
spec 6214 13746 6215
spec 13754 1 13755
* 13750 1
= 6218 13757
* 13746 2587
* 2587 3585
= 13760 1
* 2587 13746
* 2587 13750
= 13763 1
+ 1037 1037
+ 1037 13765
+ 1037 13766
+ 8909 13767
+ 8909 13768
+ 8909 13769
+ 8909 13770
+ 127 13771
+ 127 13772
+ 127 13773
+ 127 13774
* 13750 2587
= 1 13776
= 13776 1
+ 8909 1037
+ 127 13779
* 13780 3750
* 142 255
* 142 392
+ 13782 13783
+ 142 13784
* 13785 3750
= 13786 1
+ 127 12175
+ 127 13788
+ 13789 13771
+ 142 12179
+ 142 13791
+ 13783 13783
+ 13783 13793
+ 13783 13794
+ 13782 13795
+ 13782 13796
+ 13782 13797
+ 13782 13798
+ 13792 13799
= 13800 1
+ 13788 13771
+ 127 13802
+ 13791 13799
+ 142 13804
= 13805 143
= 13804 1
+ 12175 13771
+ 127 13808
+ 12179 13799
+ 142 13810
= 13811 143
spec 12284 13771 12285
refl 13809
law 13814
subst 13812 13808 13773 13813 13815
+ 13791 1
+ 142 12282
= 13817 13818
spec 11534 12175 11535
spec 13819 13771 13820
subst 13807 13809 13774 13816 13821
refl 13803
law 13823
subst 13806 13802 13774 13822 13824
+ 13792 1
+ 142 13817
= 13826 13827
spec 11534 13788 11535
spec 13828 13771 13829
subst 13801 13803 13775 13825 13830
* 127 3750
* 13779 3750
+ 13832 13833
* 142 3750
* 13784 3750
+ 13835 13836
= 13837 1
+ 13789 13833
+ 13792 13836
= 13840 13826
= 13836 1
+ 8909 8909
+ 8909 13843
+ 8909 13844
+ 13845 13767
+ 13782 13782
+ 13782 13847
+ 13782 13848
+ 13849 13795
= 13850 1
+ 13844 13767
+ 8909 13852
+ 13848 13795
+ 13782 13854
+ 13782 1
= 13855 13856
= 13854 1
+ 13843 13767
+ 8909 13859
+ 13847 13795
+ 13782 13861
= 13862 13856
+ 13847 1
+ 13782 13856
= 13864 13865
* 255 392
+ 13867 5
+ 13868 1
+ 13867 8
= 13869 13870
all 13871
spec 23 8909 3486
spec 13872 8909 13873
spec 13866 13767 13874
refl 13860
law 13876
subst 13863 13859 13769 13875 13877
+ 13848 1
+ 13782 13864
= 13879 13880
spec 13872 13843 13873
spec 13881 13767 13882
subst 13858 13860 13770 13878 13883
refl 13853
law 13885
subst 13857 13852 13770 13884 13886
+ 13849 1
+ 13782 13879
= 13888 13889
spec 13872 13844 13873
spec 13890 13767 13891
subst 13851 13853 13771 13887 13892
* 8909 3750
* 1037 3750
+ 13894 13895
* 13782 3750
* 13783 3750
+ 13897 13898
= 13899 1
+ 13845 13895
+ 13849 13898
= 13902 13888
= 13898 1
* 1037 51
* 1037 3749
+ 13905 13906
* 13783 51
* 13783 3749
+ 13908 13909
= 13910 1
+ 1037 13906
+ 13783 13909
+ 13783 1
= 13913 13914
= 13909 1
* 1037 3748
+ 13905 13917
* 13783 3748
+ 13908 13919
= 13920 1
+ 1037 13917
+ 13783 13919
= 13923 13914
= 13919 1
+ 13905 13905
+ 13908 13908
= 13927 1
+ 1037 13905
+ 13783 13908
= 13930 13914
spec 53 1037 3486
refl 13929
law 13933
subst 13931 13905 1037 13932 13934
+ 1 13908
= 13927 13936
refl 13926
law 13938
subst 13937 13905 1037 13932 13939
subst 13928 13929 13765 13935 13940
* 13783 585
* 13783 1
+ 13908 13943
= 13942 13944
* 255 836
* 13946 8
* 13946 5
* 13946 1
+ 13948 13949
= 13947 13950
all 13951
spec 74 1037 3486
spec 13952 51 13953
spec 13945 51 13954
subst 13925 13926 13765 13941 13955
refl 13922
law 13957
subst 13924 13917 13765 13956 13958
+ 1 13919
= 13920 13960
refl 13918
law 13962
subst 13961 13905 1037 13932 13963
subst 13921 13922 13766 13959 13964
spec 13945 3748 13954
subst 13916 13918 13766 13965 13966
refl 13912
law 13968
subst 13915 13906 13766 13967 13969
+ 1 13909
= 13910 13971
refl 13907
law 13973
subst 13972 13905 1037 13932 13974
subst 13911 13912 13767 13970 13975
spec 13945 3749 13954
subst 13904 13907 13767 13976 13977
refl 13901
law 13979
subst 13903 13895 13767 13978 13980
+ 1 13898
= 13899 13982
= 13897 1
* 8909 51
* 8909 3749
+ 13985 13986
* 13782 51
* 13782 3749
+ 13988 13989
= 13990 1
+ 8909 13986
+ 13782 13989
= 13993 13856
= 13989 1
* 8909 3748
+ 13985 13996
* 13782 3748
+ 13988 13998
= 13999 1
+ 8909 13996
+ 13782 13998
= 14002 13856
= 13998 1
+ 13985 13985
+ 13988 13988
= 14006 1
+ 8909 13985
+ 13782 13988
= 14009 13856
spec 53 8909 3486
refl 14008
law 14012
subst 14010 13985 8909 14011 14013
+ 1 13988
= 14006 14015
refl 14005
law 14017
subst 14016 13985 8909 14011 14018
subst 14007 14008 13843 14014 14019
* 13782 585
* 13782 1
+ 13988 14022
= 14021 14023
* 13867 8
* 13867 5
* 13867 1
+ 14026 14027
= 14025 14028
all 14029
spec 74 8909 3486
spec 14030 51 14031
spec 14024 51 14032
subst 14004 14005 13843 14020 14033
refl 14001
law 14035
subst 14003 13996 13843 14034 14036
+ 1 13998
= 13999 14038
refl 13997
law 14040
subst 14039 13985 8909 14011 14041
subst 14000 14001 13844 14037 14042
spec 14024 3748 14032
subst 13995 13997 13844 14043 14044
refl 13992
law 14046
subst 13994 13986 13844 14045 14047
+ 1 13989
= 13990 14049
refl 13987
law 14051
subst 14050 13985 8909 14011 14052
subst 13991 13992 13845 14048 14053
spec 14024 3749 14032
subst 13984 13987 13845 14054 14055
refl 13896
law 14057
subst 13983 13894 13845 14056 14058
subst 13900 13901 13846 13981 14059
* 13784 1
+ 14022 13943
= 14061 14062
* 13868 1
+ 14027 59
= 14064 14065
all 14066
spec 80 8909 3486
spec 14067 1037 14068
spec 14063 3750 14069
subst 13842 13896 13846 14060 14070
subst 13842 13846 13771 13893 14071
refl 13839
law 14073
subst 13841 13833 13771 14072 14074
+ 1 13836
= 13837 14076
= 13835 1
* 127 3749
+ 12414 14079
* 142 3749
+ 12417 14081
= 14082 1
+ 127 14079
+ 142 14081
= 14085 143
= 14081 1
* 127 3748
+ 12414 14088
* 142 3748
+ 12417 14090
= 14091 1
+ 127 14088
+ 142 14090
= 14094 143
= 14090 1
+ 12414 12414
+ 12417 12417
= 14098 1
+ 127 12414
+ 142 12417
= 14101 143
refl 14100
law 14103
subst 14102 12414 127 12439 14104
+ 1 12417
= 14098 14106
refl 14097
law 14108
subst 14107 12414 127 12439 14109
subst 14099 14100 12175 14105 14110
spec 12446 51 12447
subst 14096 14097 12175 14111 14112
refl 14093
law 14114
subst 14095 14088 12175 14113 14115
+ 1 14090
= 14091 14117
refl 14089
law 14119
subst 14118 12414 127 12439 14120
subst 14092 14093 13788 14116 14121
spec 12446 3748 12447
subst 14087 14089 13788 14122 14123
refl 14084
law 14125
subst 14086 14079 13788 14124 14126
+ 1 14081
= 14082 14128
refl 14080
law 14130
subst 14129 12414 127 12439 14131
subst 14083 14084 13789 14127 14132
spec 12446 3749 12447
subst 14078 14080 13789 14133 14134
refl 13834
law 14136
subst 14077 13832 13789 14135 14137
subst 13838 13839 13790 14075 14138
* 13785 1
+ 2191 14061
= 14140 14141
spec 12219 13779 12220
spec 14142 3750 14143
subst 13787 13834 13790 14139 14144
subst 13787 13790 13775 13831 14145
* 13780 2587
* 13785 2587
= 14148 14140
refl 14147
law 14150
subst 14149 2587 3750 3839 14151
= 13776 6334
= 13750 1
+ 142 255
+ 51 14155
* 14156 127
+ 255 392
+ 51 14158
* 14159 142
= 14160 1
* 14155 127
+ 7023 14162
* 14158 142
+ 12478 14164
= 14165 1
+ 127 14162
+ 142 14164
= 14168 143
= 14164 1
+ 2217 1485
+ 6229 1532
= 14172 1
+ 8909 1485
+ 13782 1532
= 14175 13856
spec 6347 127 6348
refl 14174
law 14178
subst 14176 1485 1037 14177 14179
+ 1 1532
= 14172 14181
= 2274 13458
spec 66 142 3486
spec 14183 127 14184
refl 14171
law 14186
subst 14182 2217 8909 14185 14187
subst 14173 14174 13779 14180 14188
* 14158 1
+ 2274 2430
= 14190 14191
spec 13425 255 13426
spec 14192 127 14193
subst 14170 14171 13779 14189 14194
refl 14167
law 14196
subst 14169 14162 13779 14195 14197
+ 1 14164
= 14165 14199
refl 14163
law 14201
subst 14200 7023 127 7024 14202
subst 14166 14167 13780 14198 14203
* 14159 1
+ 55 14190
= 14205 14206
spec 3891 14155 3892
spec 14207 127 14208
subst 14161 14163 13780 14204 14209
= 13750 9202
= 8748 1
+ 14155 51
+ 14158 51
= 14214 1
+ 51 255
+ 142 14216
+ 255 585
+ 51 7006
= 14218 14219
+ 392 8
+ 5 8339
= 14221 14222
all 14223
spec 34 142 3486
spec 14224 51 14225
spec 14220 255 14226
+ 255 51
+ 142 14228
+ 392 51
+ 255 14230
= 14231 7006
+ 1 392
= 8339 14233
spec 15 255 3486
spec 14234 51 14235
refl 14229
law 14237
subst 14232 14228 14216 14236 14238
+ 14158 1
+ 255 8339
= 14240 14241
+ 13421 1
= 14243 14221
all 14244
spec 23 142 3486
spec 14245 255 14246
spec 14242 51 14247
subst 14215 14229 14217 14239 14248
subst 14215 14217 14156 14227 14249
= 8748 9282
spec 14234 142 14235
refl 8726
law 14253
subst 14251 8725 14155 14252 14254
subst 14212 14213 14156 14250 14255
refl 13746
law 14257
subst 14211 8726 14156 14256 14258
subst 14154 14157 13780 14210 14259
refl 13759
law 14261
subst 14153 13746 13780 14260 14262
subst 13778 14147 13781 14152 14263
subst 13778 13781 13775 14146 14264
subst 13777 13759 13775 14265 14262
* 3750 13780
* 3750 13785
= 14268 1
+ 8909 13766
+ 8909 14270
+ 8909 14271
+ 127 14272
+ 127 14273
+ 127 14274
+ 13780 14275
+ 13782 13794
+ 13782 14277
+ 13782 14278
+ 142 14279
+ 142 14280
+ 142 14281
+ 13785 14282
= 14283 1
+ 13779 14275
+ 127 14285
+ 13784 14282
+ 142 14287
= 14288 143
= 14287 1
+ 127 13770
+ 127 14291
+ 127 14292
+ 8909 14293
+ 142 13798
+ 142 14295
+ 142 14296
+ 13782 14297
= 14298 1
+ 8909 14292
+ 127 14300
+ 13782 14296
+ 142 14302
= 14303 143
= 14302 1
+ 8909 14291
+ 127 14306
+ 13782 14295
+ 142 14308
= 14309 143
+ 13782 143
+ 142 13856
= 14311 14312
+ 13867 1
+ 5 14314
= 13870 14315
all 14316
spec 34 8909 3486
spec 14317 127 14318
spec 14313 13770 14319
refl 14307
law 14321
subst 14310 14306 13772 14320 14322
spec 14313 14291 14319
subst 14305 14307 13773 14323 14324
refl 14301
law 14326
subst 14304 14300 13773 14325 14327
spec 14313 14292 14319
subst 14299 14301 13774 14328 14329
+ 1037 14275
+ 8909 14331
+ 13783 14282
+ 13782 14333
= 14334 13856
= 14333 1
+ 1037 14274
+ 127 14337
+ 13783 14281
+ 142 14339
= 14340 143
= 14339 1
+ 1037 14273
+ 127 14343
+ 13783 14280
+ 142 14345
= 14346 143
= 14345 1
+ 1037 14272
+ 127 14349
+ 13783 14279
+ 142 14351
= 14352 143
= 14351 1
+ 1037 14271
+ 8909 14355
+ 13783 14278
+ 13782 14357
= 14358 13856
= 14357 1
+ 1037 14270
+ 8909 14361
+ 13783 14277
+ 13782 14363
= 14364 13856
+ 13783 13856
+ 13782 13914
= 14366 14367
+ 13946 8
+ 13946 1
+ 5 14370
= 14369 14371
all 14372
spec 34 1037 3486
spec 14373 8909 14374
spec 14368 13766 14375
refl 14362
law 14377
subst 14365 14361 13768 14376 14378
spec 14368 14270 14375
subst 14360 14362 13769 14379 14380
refl 14356
law 14382
subst 14359 14355 13769 14381 14383
spec 14368 14271 14375
subst 14354 14356 13770 14384 14385
refl 14350
law 14387
subst 14353 14349 13770 14386 14388
+ 13783 143
+ 142 13914
= 14390 14391
spec 14373 127 14374
spec 14392 14272 14393
subst 14348 14350 14291 14389 14394
refl 14344
law 14396
subst 14347 14343 14291 14395 14397
spec 14392 14273 14393
subst 14342 14344 14292 14398 14399
refl 14338
law 14401
subst 14341 14337 14292 14400 14402
spec 14392 14274 14393
subst 14336 14338 14293 14403 14404
refl 14332
law 14406
subst 14335 14331 14293 14405 14407
+ 13784 1
= 14409 14367
spec 13872 1037 13873
spec 14410 14275 14411
subst 14290 14332 14294 14408 14412
subst 14290 14294 13774 14330 14413
refl 14286
law 14415
subst 14289 14285 13774 14414 14416
+ 13785 1
+ 142 14409
= 14418 14419
spec 11534 13779 11535
spec 14420 14275 14421
subst 14284 14286 13775 14417 14422
* 51 13780
* 3749 13780
+ 14424 14425
* 51 13785
* 3749 13785
+ 14427 14428
= 14429 1
+ 13780 14425
+ 13785 14428
= 14432 14418
= 14428 1
+ 8909 13765
+ 8909 14435
+ 127 14436
+ 127 14437
+ 13780 14438
+ 13782 13793
+ 13782 14440
+ 142 14441
+ 142 14442
+ 13785 14443
= 14444 1
+ 13779 14438
+ 127 14446
+ 13784 14443
+ 142 14448
= 14449 143
= 14448 1
+ 127 14271
+ 127 14452
+ 8909 14453
+ 142 14278
+ 142 14455
+ 13782 14456
= 14457 1
+ 8909 14452
+ 127 14459
+ 13782 14455
+ 142 14461
= 14462 143
spec 14313 14271 14319
refl 14460
law 14465
subst 14463 14459 14273 14464 14466
spec 14313 14452 14319
subst 14458 14460 14274 14467 14468
+ 1037 14438
+ 8909 14470
+ 13783 14443
+ 13782 14472
= 14473 13856
= 14472 1
+ 1037 14437
+ 127 14476
+ 13783 14442
+ 142 14478
= 14479 143
= 14478 1
+ 1037 14436
+ 127 14482
+ 13783 14441
+ 142 14484
= 14485 143
= 14484 1
+ 1037 14435
+ 8909 14488
+ 13783 14440
+ 13782 14490
= 14491 13856
spec 14368 13765 14375
refl 14489
law 14494
subst 14492 14488 14270 14493 14495
spec 14368 14435 14375
subst 14487 14489 14271 14496 14497
refl 14483
law 14499
subst 14486 14482 14271 14498 14500
spec 14392 14436 14393
subst 14481 14483 14452 14501 14502
refl 14477
law 14504
subst 14480 14476 14452 14503 14505
spec 14392 14437 14393
subst 14475 14477 14453 14506 14507
refl 14471
law 14509
subst 14474 14470 14453 14508 14510
spec 14410 14438 14411
subst 14451 14471 14454 14511 14512
subst 14451 14454 14274 14469 14513
refl 14447
law 14515
subst 14450 14446 14274 14514 14516
spec 14420 14438 14421
subst 14445 14447 14275 14517 14518
* 3748 13780
+ 14424 14520
* 3748 13785
+ 14427 14522
= 14523 1
+ 13780 14520
+ 13785 14522
= 14526 14418
= 14522 1
+ 13780 13780
+ 13785 13785
= 14530 1
+ 13779 13780
+ 127 14532
+ 13784 13785
+ 142 14534
= 14535 143
= 14534 1
+ 127 14435
+ 8909 14538
spec 14313 14435 14319
+ 1037 13780
+ 8909 14541
+ 13783 13785
+ 13782 14543
= 14544 13856
= 14543 1
+ 1037 13779
+ 127 14547
+ 13783 13784
+ 142 14549
= 14550 143
spec 14368 1037 14375
refl 14548
law 14553
subst 14551 14547 14435 14552 14554
spec 14392 13779 14393
subst 14546 14548 14538 14555 14556
refl 14542
law 14558
subst 14545 14541 14538 14557 14559
spec 14410 13780 14411
subst 14537 14542 14539 14560 14561
subst 14537 14539 14437 14540 14562
refl 14533
law 14564
subst 14536 14532 14437 14563 14565
spec 14420 13780 14421
subst 14531 14533 14438 14566 14567
+ 14424 14424
+ 14427 14427
= 14570 1
+ 13780 14424
+ 13785 14427
= 14573 14418
= 14427 1
* 51 13779
+ 7023 14576
* 51 13784
+ 12478 14578
= 14579 1
+ 127 14576
+ 142 14578
= 14582 143
= 14578 1
* 51 8909
* 51 1037
+ 14585 14586
* 51 13782
* 51 13783
+ 14588 14589
= 14590 1
+ 8909 14586
+ 13782 14589
= 14593 13856
spec 56 1037 3486
refl 14592
law 14596
subst 14594 14586 1037 14595 14597
+ 1 14589
= 14590 14599
spec 56 8909 3486
refl 14587
law 14602
subst 14600 14585 8909 14601 14603
subst 14591 14592 13779 14598 14604
* 51 13856
+ 14588 55
= 14606 14607
spec 3871 8909 3872
spec 14608 1037 14609
subst 14584 14587 13779 14605 14610
refl 14581
law 14612
subst 14583 14576 13779 14611 14613
+ 1 14578
= 14579 14615
refl 14577
law 14617
subst 14616 7023 127 7024 14618
subst 14580 14581 13780 14614 14619
spec 12495 13779 12496
subst 14575 14577 13780 14620 14621
refl 14572
law 14623
subst 14574 14424 13780 14622 14624
+ 1 14427
= 14570 14626
refl 14569
law 14628
subst 14627 14424 13780 14622 14629
subst 14571 14572 14529 14625 14630
spec 3887 13780 3893
subst 14528 14569 14529 14631 14632
subst 14528 14529 14438 14568 14633
refl 14525
law 14635
subst 14527 14520 14438 14634 14636
+ 1 14522
= 14523 14638
refl 14521
law 14640
subst 14639 14424 13780 14622 14641
subst 14524 14525 14439 14637 14642
spec 9679 13780 9680
subst 14434 14521 14439 14643 14644
subst 14434 14439 14275 14519 14645
refl 14431
law 14647
subst 14433 14425 14275 14646 14648
+ 1 14428
= 14429 14650
refl 14426
law 14652
subst 14651 14424 13780 14622 14653
subst 14430 14431 14276 14649 14654
spec 9695 13780 9696
subst 14269 14426 14276 14655 14656
subst 14269 14276 13775 14423 14657
* 3750 13746
* 3750 13750
= 14660 9693
refl 14659
law 14662
subst 14661 13746 13780 14260 14663
* 1 13750
= 13763 14665
refl 13762
law 14667
subst 14666 2587 3750 3839 14668
subst 13764 14659 14267 14664 14669
subst 13764 14267 13775 14658 14670
subst 13764 13775 13759 14266 14671
+ 3910 9722
+ 3910 13762
= 14673 14674
+ 1 13760
+ 1 13763
= 14676 14677
= 13760 13763
imp 14678 14679
* 2587 3910
+ 1 14681
= 14682 13
= 14681 5
imp 14683 14684
all 14685
spec 46 9722 3486
spec 14686 13762 14687
spec 14680 3910 14688
+ 3954 13760
= 14690 1
+ 3910 3954
= 7219 1
+ 4021 3954
= 14694 1
+ 13301 51
* 14696 14696
= 14697 1
* 371 3001
+ 14699 51
* 14700 14700
* 371 1488
+ 14702 51
* 14703 14703
= 14704 1
+ 255 3001
+ 14706 51
* 14707 127
* 2587 14708
+ 14697 14709
+ 392 1488
+ 14711 51
* 14712 142
* 2587 14713
+ 2606 14714
+ 3954 13763
= 14715 14716
+ 4052 51
= 1 14718
refl 14696
law 14720
subst 14719 14696 540 3486 14721
+ 8339 51
* 14723 142
* 2587 14724
+ 3954 14725
= 14726 14716
= 1 1488
refl 3001
law 14729
subst 14728 3001 142 3486 14730
refl 14674
law 14732
subst 14727 142 3001 14731 14733
subst 14717 540 14696 14722 14734
+ 3568 13380
+ 3568 14736
+ 255 14737
+ 255 14738
+ 255 14739
+ 255 14740
+ 1037 14741
+ 1037 14742
+ 1037 14743
+ 1037 14744
+ 1037 14745
+ 1037 14746
+ 1037 14747
+ 1037 14748
+ 1227 14749
+ 1227 14750
+ 1227 14751
+ 1227 14752
+ 127 14753
+ 127 14754
+ 127 14755
+ 127 14756
+ 51 14757
* 14718 14718
+ 14759 14714
= 1 14760
= 14760 1
+ 51 14741
+ 1037 13767
+ 1037 14764
+ 1037 14765
+ 1037 14766
+ 1227 14767
+ 1227 14768
+ 1227 14769
+ 1227 14770
+ 127 14771
+ 127 14772
+ 127 14773
+ 127 14774
+ 14763 14775
+ 392 6577
+ 392 14777
+ 392 14778
+ 392 14779
+ 51 14780
+ 13783 13795
+ 13783 14782
+ 13783 14783
+ 13783 14784
+ 3018 14785
+ 3018 14786
+ 3018 14787
+ 3018 14788
+ 142 14789
+ 142 14790
+ 142 14791
+ 142 14792
+ 14781 14793
= 14794 1
+ 14741 14775
+ 51 14796
+ 14780 14793
+ 51 14798
= 14799 585
= 14798 1
+ 1037 14740
+ 1037 14802
+ 1037 14803
+ 1037 14804
+ 1037 14805
+ 1037 14806
+ 1037 14807
+ 1037 14808
+ 1227 14809
+ 1227 14810
+ 1227 14811
+ 1227 14812
+ 127 14813
+ 127 14814
+ 127 14815
+ 127 14816
+ 255 14817
+ 13783 14779
+ 13783 14819
+ 13783 14820
+ 13783 14821
+ 13783 14822
+ 13783 14823
+ 13783 14824
+ 13783 14825
+ 3018 14826
+ 3018 14827
+ 3018 14828
+ 3018 14829
+ 142 14830
+ 142 14831
+ 142 14832
+ 142 14833
+ 392 14834
= 14835 1
+ 255 14816
+ 127 14837
+ 392 14833
+ 142 14839
= 14840 143
= 14839 1
+ 255 14815
+ 127 14843
+ 392 14832
+ 142 14845
= 14846 143
= 14845 1
+ 255 14814
+ 127 14849
+ 392 14831
+ 142 14851
= 14852 143
= 14851 1
+ 255 14813
+ 127 14855
+ 392 14830
+ 142 14857
= 14858 143
= 14857 1
+ 255 14812
+ 1227 14861
+ 392 14829
+ 3018 14863
= 14864 8562
= 14863 1
+ 255 14811
+ 1227 14867
+ 392 14828
+ 3018 14869
= 14870 8562
= 14869 1
+ 255 14810
+ 1227 14873
+ 392 14827
+ 3018 14875
= 14876 8562
= 14875 1
+ 255 14809
+ 1227 14879
+ 392 14826
+ 3018 14881
= 14882 8562
= 14881 1
+ 255 14808
+ 1037 14885
+ 392 14825
+ 13783 14887
= 14888 13914
= 14887 1
+ 255 14807
+ 1037 14891
+ 392 14824
+ 13783 14893
= 14894 13914
= 14893 1
+ 255 14806
+ 1037 14897
+ 392 14823
+ 13783 14899
= 14900 13914
= 14899 1
+ 255 14805
+ 1037 14903
+ 392 14822
+ 13783 14905
= 14906 13914
= 14905 1
+ 255 14804
+ 1037 14909
+ 392 14821
+ 13783 14911
= 14912 13914
= 14911 1
+ 255 14803
+ 1037 14915
+ 392 14820
+ 13783 14917
= 14918 13914
= 14917 1
+ 255 14802
+ 1037 14921
+ 392 14819
+ 13783 14923
= 14924 13914
+ 392 13914
+ 13783 8339
= 14926 14927
+ 836 8
+ 5 6606
= 14929 14930
all 14931
spec 34 255 3486
spec 14932 1037 14933
spec 14928 14740 14934
refl 14922
law 14936
subst 14925 14921 14742 14935 14937
spec 14928 14802 14934
subst 14920 14922 14743 14938 14939
refl 14916
law 14941
subst 14919 14915 14743 14940 14942
spec 14928 14803 14934
subst 14914 14916 14744 14943 14944
refl 14910
law 14946
subst 14913 14909 14744 14945 14947
spec 14928 14804 14934
subst 14908 14910 14745 14948 14949
refl 14904
law 14951
subst 14907 14903 14745 14950 14952
spec 14928 14805 14934
subst 14902 14904 14746 14953 14954
refl 14898
law 14956
subst 14901 14897 14746 14955 14957
spec 14928 14806 14934
subst 14896 14898 14747 14958 14959
refl 14892
law 14961
subst 14895 14891 14747 14960 14962
spec 14928 14807 14934
subst 14890 14892 14748 14963 14964
refl 14886
law 14966
subst 14889 14885 14748 14965 14967
spec 14928 14808 14934
subst 14884 14886 14749 14968 14969
refl 14880
law 14971
subst 14883 14879 14749 14970 14972
+ 392 8562
+ 3018 8339
= 14974 14975
spec 14932 1227 14933
spec 14976 14809 14977
subst 14878 14880 14750 14973 14978
refl 14874
law 14980
subst 14877 14873 14750 14979 14981
spec 14976 14810 14977
subst 14872 14874 14751 14982 14983
refl 14868
law 14985
subst 14871 14867 14751 14984 14986
spec 14976 14811 14977
subst 14866 14868 14752 14987 14988
refl 14862
law 14990
subst 14865 14861 14752 14989 14991
spec 14976 14812 14977
subst 14860 14862 14753 14992 14993
refl 14856
law 14995
subst 14859 14855 14753 14994 14996
+ 392 143
+ 142 8339
= 14998 14999
spec 14932 127 14933
spec 15000 14813 15001
subst 14854 14856 14754 14997 15002
refl 14850
law 15004
subst 14853 14849 14754 15003 15005
spec 15000 14814 15001
subst 14848 14850 14755 15006 15007
refl 14844
law 15009
subst 14847 14843 14755 15008 15010
spec 15000 14815 15001
subst 14842 14844 14756 15011 15012
refl 14838
law 15014
subst 14841 14837 14756 15013 15015
spec 15000 14816 15001
subst 14836 14838 14757 15016 15017
+ 14740 14775
+ 255 15019
+ 14779 14793
+ 392 15021
= 15022 8339
= 15021 1
+ 1037 14739
+ 1037 15025
+ 1037 15026
+ 1037 15027
+ 1037 15028
+ 1037 15029
+ 1037 15030
+ 1037 15031
+ 1227 15032
+ 1227 15033
+ 1227 15034
+ 1227 15035
+ 127 15036
+ 127 15037
+ 127 15038
+ 127 15039
+ 255 15040
+ 13783 14778
+ 13783 15042
+ 13783 15043
+ 13783 15044
+ 13783 15045
+ 13783 15046
+ 13783 15047
+ 13783 15048
+ 3018 15049
+ 3018 15050
+ 3018 15051
+ 3018 15052
+ 142 15053
+ 142 15054
+ 142 15055
+ 142 15056
+ 392 15057
= 15058 1
+ 255 15039
+ 127 15060
+ 392 15056
+ 142 15062
= 15063 143
= 15062 1
+ 255 15038
+ 127 15066
+ 392 15055
+ 142 15068
= 15069 143
= 15068 1
+ 255 15037
+ 127 15072
+ 392 15054
+ 142 15074
= 15075 143
= 15074 1
+ 255 15036
+ 127 15078
+ 392 15053
+ 142 15080
= 15081 143
= 15080 1
+ 255 15035
+ 1227 15084
+ 392 15052
+ 3018 15086
= 15087 8562
= 15086 1
+ 255 15034
+ 1227 15090
+ 392 15051
+ 3018 15092
= 15093 8562
= 15092 1
+ 255 15033
+ 1227 15096
+ 392 15050
+ 3018 15098
= 15099 8562
= 15098 1
+ 255 15032
+ 1227 15102
+ 392 15049
+ 3018 15104
= 15105 8562
= 15104 1
+ 255 15031
+ 1037 15108
+ 392 15048
+ 13783 15110
= 15111 13914
= 15110 1
+ 255 15030
+ 1037 15114
+ 392 15047
+ 13783 15116
= 15117 13914
= 15116 1
+ 255 15029
+ 1037 15120
+ 392 15046
+ 13783 15122
= 15123 13914
= 15122 1
+ 255 15028
+ 1037 15126
+ 392 15045
+ 13783 15128
= 15129 13914
= 15128 1
+ 255 15027
+ 1037 15132
+ 392 15044
+ 13783 15134
= 15135 13914
= 15134 1
+ 255 15026
+ 1037 15138
+ 392 15043
+ 13783 15140
= 15141 13914
= 15140 1
+ 255 15025
+ 1037 15144
+ 392 15042
+ 13783 15146
= 15147 13914
spec 14928 14739 14934
refl 15145
law 15150
subst 15148 15144 14802 15149 15151
spec 14928 15025 14934
subst 15143 15145 14803 15152 15153
refl 15139
law 15155
subst 15142 15138 14803 15154 15156
spec 14928 15026 14934
subst 15137 15139 14804 15157 15158
refl 15133
law 15160
subst 15136 15132 14804 15159 15161
spec 14928 15027 14934
subst 15131 15133 14805 15162 15163
refl 15127
law 15165
subst 15130 15126 14805 15164 15166
spec 14928 15028 14934
subst 15125 15127 14806 15167 15168
refl 15121
law 15170
subst 15124 15120 14806 15169 15171
spec 14928 15029 14934
subst 15119 15121 14807 15172 15173
refl 15115
law 15175
subst 15118 15114 14807 15174 15176
spec 14928 15030 14934
subst 15113 15115 14808 15177 15178
refl 15109
law 15180
subst 15112 15108 14808 15179 15181
spec 14928 15031 14934
subst 15107 15109 14809 15182 15183
refl 15103
law 15185
subst 15106 15102 14809 15184 15186
spec 14976 15032 14977
subst 15101 15103 14810 15187 15188
refl 15097
law 15190
subst 15100 15096 14810 15189 15191
spec 14976 15033 14977
subst 15095 15097 14811 15192 15193
refl 15091
law 15195
subst 15094 15090 14811 15194 15196
spec 14976 15034 14977
subst 15089 15091 14812 15197 15198
refl 15085
law 15200
subst 15088 15084 14812 15199 15201
spec 14976 15035 14977
subst 15083 15085 14813 15202 15203
refl 15079
law 15205
subst 15082 15078 14813 15204 15206
spec 15000 15036 15001
subst 15077 15079 14814 15207 15208
refl 15073
law 15210
subst 15076 15072 14814 15209 15211
spec 15000 15037 15001
subst 15071 15073 14815 15212 15213
refl 15067
law 15215
subst 15070 15066 14815 15214 15216
spec 15000 15038 15001
subst 15065 15067 14816 15217 15218
refl 15061
law 15220
subst 15064 15060 14816 15219 15221
spec 15000 15039 15001
subst 15059 15061 14817 15222 15223
+ 14739 14775
+ 255 15225
+ 14778 14793
+ 392 15227
= 15228 8339
= 15227 1
+ 1037 14738
+ 1037 15231
+ 1037 15232
+ 1037 15233
+ 1037 15234
+ 1037 15235
+ 1037 15236
+ 1037 15237
+ 1227 15238
+ 1227 15239
+ 1227 15240
+ 1227 15241
+ 127 15242
+ 127 15243
+ 127 15244
+ 127 15245
+ 255 15246
+ 13783 14777
+ 13783 15248
+ 13783 15249
+ 13783 15250
+ 13783 15251
+ 13783 15252
+ 13783 15253
+ 13783 15254
+ 3018 15255
+ 3018 15256
+ 3018 15257
+ 3018 15258
+ 142 15259
+ 142 15260
+ 142 15261
+ 142 15262
+ 392 15263
= 15264 1
+ 255 15245
+ 127 15266
+ 392 15262
+ 142 15268
= 15269 143
= 15268 1
+ 255 15244
+ 127 15272
+ 392 15261
+ 142 15274
= 15275 143
= 15274 1
+ 255 15243
+ 127 15278
+ 392 15260
+ 142 15280
= 15281 143
= 15280 1
+ 255 15242
+ 127 15284
+ 392 15259
+ 142 15286
= 15287 143
= 15286 1
+ 255 15241
+ 1227 15290
+ 392 15258
+ 3018 15292
= 15293 8562
= 15292 1
+ 255 15240
+ 1227 15296
+ 392 15257
+ 3018 15298
= 15299 8562
= 15298 1
+ 255 15239
+ 1227 15302
+ 392 15256
+ 3018 15304
= 15305 8562
= 15304 1
+ 255 15238
+ 1227 15308
+ 392 15255
+ 3018 15310
= 15311 8562
= 15310 1
+ 255 15237
+ 1037 15314
+ 392 15254
+ 13783 15316
= 15317 13914
= 15316 1
+ 255 15236
+ 1037 15320
+ 392 15253
+ 13783 15322
= 15323 13914
= 15322 1
+ 255 15235
+ 1037 15326
+ 392 15252
+ 13783 15328
= 15329 13914
= 15328 1
+ 255 15234
+ 1037 15332
+ 392 15251
+ 13783 15334
= 15335 13914
= 15334 1
+ 255 15233
+ 1037 15338
+ 392 15250
+ 13783 15340
= 15341 13914
= 15340 1
+ 255 15232
+ 1037 15344
+ 392 15249
+ 13783 15346
= 15347 13914
= 15346 1
+ 255 15231
+ 1037 15350
+ 392 15248
+ 13783 15352
= 15353 13914
spec 14928 14738 14934
refl 15351
law 15356
subst 15354 15350 15025 15355 15357
spec 14928 15231 14934
subst 15349 15351 15026 15358 15359
refl 15345
law 15361
subst 15348 15344 15026 15360 15362
spec 14928 15232 14934
subst 15343 15345 15027 15363 15364
refl 15339
law 15366
subst 15342 15338 15027 15365 15367
spec 14928 15233 14934
subst 15337 15339 15028 15368 15369
refl 15333
law 15371
subst 15336 15332 15028 15370 15372
spec 14928 15234 14934
subst 15331 15333 15029 15373 15374
refl 15327
law 15376
subst 15330 15326 15029 15375 15377
spec 14928 15235 14934
subst 15325 15327 15030 15378 15379
refl 15321
law 15381
subst 15324 15320 15030 15380 15382
spec 14928 15236 14934
subst 15319 15321 15031 15383 15384
refl 15315
law 15386
subst 15318 15314 15031 15385 15387
spec 14928 15237 14934
subst 15313 15315 15032 15388 15389
refl 15309
law 15391
subst 15312 15308 15032 15390 15392
spec 14976 15238 14977
subst 15307 15309 15033 15393 15394
refl 15303
law 15396
subst 15306 15302 15033 15395 15397
spec 14976 15239 14977
subst 15301 15303 15034 15398 15399
refl 15297
law 15401
subst 15300 15296 15034 15400 15402
spec 14976 15240 14977
subst 15295 15297 15035 15403 15404
refl 15291
law 15406
subst 15294 15290 15035 15405 15407
spec 14976 15241 14977
subst 15289 15291 15036 15408 15409
refl 15285
law 15411
subst 15288 15284 15036 15410 15412
spec 15000 15242 15001
subst 15283 15285 15037 15413 15414
refl 15279
law 15416
subst 15282 15278 15037 15415 15417
spec 15000 15243 15001
subst 15277 15279 15038 15418 15419
refl 15273
law 15421
subst 15276 15272 15038 15420 15422
spec 15000 15244 15001
subst 15271 15273 15039 15423 15424
refl 15267
law 15426
subst 15270 15266 15039 15425 15427
spec 15000 15245 15001
subst 15265 15267 15040 15428 15429
+ 14738 14775
+ 255 15431
+ 14777 14793
+ 392 15433
= 15434 8339
= 15433 1
+ 1037 14737
+ 1037 15437
+ 1037 15438
+ 1037 15439
+ 1037 15440
+ 1037 15441
+ 1037 15442
+ 1037 15443
+ 1227 15444
+ 1227 15445
+ 1227 15446
+ 1227 15447
+ 127 15448
+ 127 15449
+ 127 15450
+ 127 15451
+ 255 15452
+ 13783 6577
+ 13783 15454
+ 13783 15455
+ 13783 15456
+ 13783 15457
+ 13783 15458
+ 13783 15459
+ 13783 15460
+ 3018 15461
+ 3018 15462
+ 3018 15463
+ 3018 15464
+ 142 15465
+ 142 15466
+ 142 15467
+ 142 15468
+ 392 15469
= 15470 1
+ 255 15451
+ 127 15472
+ 392 15468
+ 142 15474
= 15475 143
= 15474 1
+ 255 15450
+ 127 15478
+ 392 15467
+ 142 15480
= 15481 143
= 15480 1
+ 255 15449
+ 127 15484
+ 392 15466
+ 142 15486
= 15487 143
= 15486 1
+ 255 15448
+ 127 15490
+ 392 15465
+ 142 15492
= 15493 143
= 15492 1
+ 255 15447
+ 1227 15496
+ 392 15464
+ 3018 15498
= 15499 8562
= 15498 1
+ 255 15446
+ 1227 15502
+ 392 15463
+ 3018 15504
= 15505 8562
= 15504 1
+ 255 15445
+ 1227 15508
+ 392 15462
+ 3018 15510
= 15511 8562
= 15510 1
+ 255 15444
+ 1227 15514
+ 392 15461
+ 3018 15516
= 15517 8562
= 15516 1
+ 255 15443
+ 1037 15520
+ 392 15460
+ 13783 15522
= 15523 13914
= 15522 1
+ 255 15442
+ 1037 15526
+ 392 15459
+ 13783 15528
= 15529 13914
= 15528 1
+ 255 15441
+ 1037 15532
+ 392 15458
+ 13783 15534
= 15535 13914
= 15534 1
+ 255 15440
+ 1037 15538
+ 392 15457
+ 13783 15540
= 15541 13914
= 15540 1
+ 255 15439
+ 1037 15544
+ 392 15456
+ 13783 15546
= 15547 13914
= 15546 1
+ 255 15438
+ 1037 15550
+ 392 15455
+ 13783 15552
= 15553 13914
= 15552 1
+ 255 15437
+ 1037 15556
+ 392 15454
+ 13783 15558
= 15559 13914
spec 14928 14737 14934
refl 15557
law 15562
subst 15560 15556 15231 15561 15563
spec 14928 15437 14934
subst 15555 15557 15232 15564 15565
refl 15551
law 15567
subst 15554 15550 15232 15566 15568
spec 14928 15438 14934
subst 15549 15551 15233 15569 15570
refl 15545
law 15572
subst 15548 15544 15233 15571 15573
spec 14928 15439 14934
subst 15543 15545 15234 15574 15575
refl 15539
law 15577
subst 15542 15538 15234 15576 15578
spec 14928 15440 14934
subst 15537 15539 15235 15579 15580
refl 15533
law 15582
subst 15536 15532 15235 15581 15583
spec 14928 15441 14934
subst 15531 15533 15236 15584 15585
refl 15527
law 15587
subst 15530 15526 15236 15586 15588
spec 14928 15442 14934
subst 15525 15527 15237 15589 15590
refl 15521
law 15592
subst 15524 15520 15237 15591 15593
spec 14928 15443 14934
subst 15519 15521 15238 15594 15595
refl 15515
law 15597
subst 15518 15514 15238 15596 15598
spec 14976 15444 14977
subst 15513 15515 15239 15599 15600
refl 15509
law 15602
subst 15512 15508 15239 15601 15603
spec 14976 15445 14977
subst 15507 15509 15240 15604 15605
refl 15503
law 15607
subst 15506 15502 15240 15606 15608
spec 14976 15446 14977
subst 15501 15503 15241 15609 15610
refl 15497
law 15612
subst 15500 15496 15241 15611 15613
spec 14976 15447 14977
subst 15495 15497 15242 15614 15615
refl 15491
law 15617
subst 15494 15490 15242 15616 15618
spec 15000 15448 15001
subst 15489 15491 15243 15619 15620
refl 15485
law 15622
subst 15488 15484 15243 15621 15623
spec 15000 15449 15001
subst 15483 15485 15244 15624 15625
refl 15479
law 15627
subst 15482 15478 15244 15626 15628
spec 15000 15450 15001
subst 15477 15479 15245 15629 15630
refl 15473
law 15632
subst 15476 15472 15245 15631 15633
spec 15000 15451 15001
subst 15471 15473 15246 15634 15635
+ 14737 14775
+ 255 15637
+ 6577 14793
+ 392 15639
= 15640 8339
= 15639 1
+ 1037 14736
+ 1037 15643
+ 1037 15644
+ 1037 15645
+ 1037 15646
+ 1037 15647
+ 1037 15648
+ 1037 15649
+ 1227 15650
+ 1227 15651
+ 1227 15652
+ 1227 15653
+ 127 15654
+ 127 15655
+ 127 15656
+ 127 15657
+ 3568 15658
+ 13783 6576
+ 13783 15660
+ 13783 15661
+ 13783 15662
+ 13783 15663
+ 13783 15664
+ 13783 15665
+ 13783 15666
+ 3018 15667
+ 3018 15668
+ 3018 15669
+ 3018 15670
+ 142 15671
+ 142 15672
+ 142 15673
+ 142 15674
+ 3576 15675
= 15676 1
+ 3568 15657
+ 127 15678
+ 3576 15674
+ 142 15680
= 15681 143
= 15680 1
+ 3568 15656
+ 127 15684
+ 3576 15673
+ 142 15686
= 15687 143
= 15686 1
+ 3568 15655
+ 127 15690
+ 3576 15672
+ 142 15692
= 15693 143
= 15692 1
+ 3568 15654
+ 127 15696
+ 3576 15671
+ 142 15698
= 15699 143
= 15698 1
+ 3568 15653
+ 1227 15702
+ 3576 15670
+ 3018 15704
= 15705 8562
= 15704 1
+ 3568 15652
+ 1227 15708
+ 3576 15669
+ 3018 15710
= 15711 8562
= 15710 1
+ 3568 15651
+ 1227 15714
+ 3576 15668
+ 3018 15716
= 15717 8562
= 15716 1
+ 3568 15650
+ 1227 15720
+ 3576 15667
+ 3018 15722
= 15723 8562
= 15722 1
+ 3568 15649
+ 1037 15726
+ 3576 15666
+ 13783 15728
= 15729 13914
= 15728 1
+ 3568 15648
+ 1037 15732
+ 3576 15665
+ 13783 15734
= 15735 13914
= 15734 1
+ 3568 15647
+ 1037 15738
+ 3576 15664
+ 13783 15740
= 15741 13914
= 15740 1
+ 3568 15646
+ 1037 15744
+ 3576 15663
+ 13783 15746
= 15747 13914
= 15746 1
+ 3568 15645
+ 1037 15750
+ 3576 15662
+ 13783 15752
= 15753 13914
= 15752 1
+ 3568 15644
+ 1037 15756
+ 3576 15661
+ 13783 15758
= 15759 13914
= 15758 1
+ 3568 15643
+ 1037 15762
+ 3576 15660
+ 13783 15764
= 15765 13914
+ 3576 13914
+ 13783 8582
= 15767 15768
+ 3585 8
+ 5 6587
= 15770 15771
all 15772
spec 34 3568 3486
spec 15773 1037 15774
spec 15769 14736 15775
refl 15763
law 15777
subst 15766 15762 15437 15776 15778
spec 15769 15643 15775
subst 15761 15763 15438 15779 15780
refl 15757
law 15782
subst 15760 15756 15438 15781 15783
spec 15769 15644 15775
subst 15755 15757 15439 15784 15785
refl 15751
law 15787
subst 15754 15750 15439 15786 15788
spec 15769 15645 15775
subst 15749 15751 15440 15789 15790
refl 15745
law 15792
subst 15748 15744 15440 15791 15793
spec 15769 15646 15775
subst 15743 15745 15441 15794 15795
refl 15739
law 15797
subst 15742 15738 15441 15796 15798
spec 15769 15647 15775
subst 15737 15739 15442 15799 15800
refl 15733
law 15802
subst 15736 15732 15442 15801 15803
spec 15769 15648 15775
subst 15731 15733 15443 15804 15805
refl 15727
law 15807
subst 15730 15726 15443 15806 15808
spec 15769 15649 15775
subst 15725 15727 15444 15809 15810
refl 15721
law 15812
subst 15724 15720 15444 15811 15813
+ 3576 8562
+ 3018 8582
= 15815 15816
spec 15773 1227 15774
spec 15817 15650 15818
subst 15719 15721 15445 15814 15819
refl 15715
law 15821
subst 15718 15714 15445 15820 15822
spec 15817 15651 15818
subst 15713 15715 15446 15823 15824
refl 15709
law 15826
subst 15712 15708 15446 15825 15827
spec 15817 15652 15818
subst 15707 15709 15447 15828 15829
refl 15703
law 15831
subst 15706 15702 15447 15830 15832
spec 15817 15653 15818
subst 15701 15703 15448 15833 15834
refl 15697
law 15836
subst 15700 15696 15448 15835 15837
+ 3576 143
+ 142 8582
= 15839 15840
spec 15773 127 15774
spec 15841 15654 15842
subst 15695 15697 15449 15838 15843
refl 15691
law 15845
subst 15694 15690 15449 15844 15846
spec 15841 15655 15842
subst 15689 15691 15450 15847 15848
refl 15685
law 15850
subst 15688 15684 15450 15849 15851
spec 15841 15656 15842
subst 15683 15685 15451 15852 15853
refl 15679
law 15855
subst 15682 15678 15451 15854 15856
spec 15841 15657 15842
subst 15677 15679 15452 15857 15858
+ 14736 14775
+ 3568 15860
+ 6576 14793
+ 3576 15862
= 15863 8582
= 15862 1
+ 1037 13380
+ 1037 15866
+ 1037 15867
+ 1037 15868
+ 1037 15869
+ 1037 15870
+ 1037 15871
+ 1037 15872
+ 1227 15873
+ 1227 15874
+ 1227 15875
+ 1227 15876
+ 127 15877
+ 127 15878
+ 127 15879
+ 127 15880
+ 3568 15881
+ 13783 6575
+ 13783 15883
+ 13783 15884
+ 13783 15885
+ 13783 15886
+ 13783 15887
+ 13783 15888
+ 13783 15889
+ 3018 15890
+ 3018 15891
+ 3018 15892
+ 3018 15893
+ 142 15894
+ 142 15895
+ 142 15896
+ 142 15897
+ 3576 15898
= 15899 1
+ 3568 15880
+ 127 15901
+ 3576 15897
+ 142 15903
= 15904 143
= 15903 1
+ 3568 15879
+ 127 15907
+ 3576 15896
+ 142 15909
= 15910 143
= 15909 1
+ 3568 15878
+ 127 15913
+ 3576 15895
+ 142 15915
= 15916 143
= 15915 1
+ 3568 15877
+ 127 15919
+ 3576 15894
+ 142 15921
= 15922 143
= 15921 1
+ 3568 15876
+ 1227 15925
+ 3576 15893
+ 3018 15927
= 15928 8562
= 15927 1
+ 3568 15875
+ 1227 15931
+ 3576 15892
+ 3018 15933
= 15934 8562
= 15933 1
+ 3568 15874
+ 1227 15937
+ 3576 15891
+ 3018 15939
= 15940 8562
= 15939 1
+ 3568 15873
+ 1227 15943
+ 3576 15890
+ 3018 15945
= 15946 8562
= 15945 1
+ 3568 15872
+ 1037 15949
+ 3576 15889
+ 13783 15951
= 15952 13914
= 15951 1
+ 3568 15871
+ 1037 15955
+ 3576 15888
+ 13783 15957
= 15958 13914
= 15957 1
+ 3568 15870
+ 1037 15961
+ 3576 15887
+ 13783 15963
= 15964 13914
= 15963 1
+ 3568 15869
+ 1037 15967
+ 3576 15886
+ 13783 15969
= 15970 13914
= 15969 1
+ 3568 15868
+ 1037 15973
+ 3576 15885
+ 13783 15975
= 15976 13914
= 15975 1
+ 3568 15867
+ 1037 15979
+ 3576 15884
+ 13783 15981
= 15982 13914
= 15981 1
+ 3568 15866
+ 1037 15985
+ 3576 15883
+ 13783 15987
= 15988 13914
spec 15769 13380 15775
refl 15986
law 15991
subst 15989 15985 15643 15990 15992
spec 15769 15866 15775
subst 15984 15986 15644 15993 15994
refl 15980
law 15996
subst 15983 15979 15644 15995 15997
spec 15769 15867 15775
subst 15978 15980 15645 15998 15999
refl 15974
law 16001
subst 15977 15973 15645 16000 16002
spec 15769 15868 15775
subst 15972 15974 15646 16003 16004
refl 15968
law 16006
subst 15971 15967 15646 16005 16007
spec 15769 15869 15775
subst 15966 15968 15647 16008 16009
refl 15962
law 16011
subst 15965 15961 15647 16010 16012
spec 15769 15870 15775
subst 15960 15962 15648 16013 16014
refl 15956
law 16016
subst 15959 15955 15648 16015 16017
spec 15769 15871 15775
subst 15954 15956 15649 16018 16019
refl 15950
law 16021
subst 15953 15949 15649 16020 16022
spec 15769 15872 15775
subst 15948 15950 15650 16023 16024
refl 15944
law 16026
subst 15947 15943 15650 16025 16027
spec 15817 15873 15818
subst 15942 15944 15651 16028 16029
refl 15938
law 16031
subst 15941 15937 15651 16030 16032
spec 15817 15874 15818
subst 15936 15938 15652 16033 16034
refl 15932
law 16036
subst 15935 15931 15652 16035 16037
spec 15817 15875 15818
subst 15930 15932 15653 16038 16039
refl 15926
law 16041
subst 15929 15925 15653 16040 16042
spec 15817 15876 15818
subst 15924 15926 15654 16043 16044
refl 15920
law 16046
subst 15923 15919 15654 16045 16047
spec 15841 15877 15842
subst 15918 15920 15655 16048 16049
refl 15914
law 16051
subst 15917 15913 15655 16050 16052
spec 15841 15878 15842
subst 15912 15914 15656 16053 16054
refl 15908
law 16056
subst 15911 15907 15656 16055 16057
spec 15841 15879 15842
subst 15906 15908 15657 16058 16059
refl 15902
law 16061
subst 15905 15901 15657 16060 16062
spec 15841 15880 15842
subst 15900 15902 15658 16063 16064
+ 13380 14775
+ 3568 16066
+ 6575 14793
+ 3576 16068
= 16069 8582
= 16068 1
+ 1037 3568
+ 1037 16072
+ 1037 16073
+ 1037 16074
+ 1037 16075
+ 1037 16076
+ 1037 16077
+ 1037 16078
+ 1227 16079
+ 1227 16080
+ 1227 16081
+ 1227 16082
+ 127 16083
+ 127 16084
+ 127 16085
+ 127 16086
+ 3568 16087
+ 13783 3576
+ 13783 16089
+ 13783 16090
+ 13783 16091
+ 13783 16092
+ 13783 16093
+ 13783 16094
+ 13783 16095
+ 3018 16096
+ 3018 16097
+ 3018 16098
+ 3018 16099
+ 142 16100
+ 142 16101
+ 142 16102
+ 142 16103
+ 3576 16104
= 16105 1
+ 3568 16086
+ 127 16107
+ 3576 16103
+ 142 16109
= 16110 143
= 16109 1
+ 3568 16085
+ 127 16113
+ 3576 16102
+ 142 16115
= 16116 143
= 16115 1
+ 3568 16084
+ 127 16119
+ 3576 16101
+ 142 16121
= 16122 143
= 16121 1
+ 3568 16083
+ 127 16125
+ 3576 16100
+ 142 16127
= 16128 143
= 16127 1
+ 3568 16082
+ 1227 16131
+ 3576 16099
+ 3018 16133
= 16134 8562
= 16133 1
+ 3568 16081
+ 1227 16137
+ 3576 16098
+ 3018 16139
= 16140 8562
= 16139 1
+ 3568 16080
+ 1227 16143
+ 3576 16097
+ 3018 16145
= 16146 8562
= 16145 1
+ 3568 16079
+ 1227 16149
+ 3576 16096
+ 3018 16151
= 16152 8562
= 16151 1
+ 3568 16078
+ 1037 16155
+ 3576 16095
+ 13783 16157
= 16158 13914
= 16157 1
+ 3568 16077
+ 1037 16161
+ 3576 16094
+ 13783 16163
= 16164 13914
= 16163 1
+ 3568 16076
+ 1037 16167
+ 3576 16093
+ 13783 16169
= 16170 13914
= 16169 1
+ 3568 16075
+ 1037 16173
+ 3576 16092
+ 13783 16175
= 16176 13914
= 16175 1
+ 3568 16074
+ 1037 16179
+ 3576 16091
+ 13783 16181
= 16182 13914
= 16181 1
+ 3568 16073
+ 1037 16185
+ 3576 16090
+ 13783 16187
= 16188 13914
= 16187 1
+ 3568 16072
+ 1037 16191
+ 3576 16089
+ 13783 16193
= 16194 13914
spec 15769 3568 15775
refl 16192
law 16197
subst 16195 16191 15866 16196 16198
spec 15769 16072 15775
subst 16190 16192 15867 16199 16200
refl 16186
law 16202
subst 16189 16185 15867 16201 16203
spec 15769 16073 15775
subst 16184 16186 15868 16204 16205
refl 16180
law 16207
subst 16183 16179 15868 16206 16208
spec 15769 16074 15775
subst 16178 16180 15869 16209 16210
refl 16174
law 16212
subst 16177 16173 15869 16211 16213
spec 15769 16075 15775
subst 16172 16174 15870 16214 16215
refl 16168
law 16217
subst 16171 16167 15870 16216 16218
spec 15769 16076 15775
subst 16166 16168 15871 16219 16220
refl 16162
law 16222
subst 16165 16161 15871 16221 16223
spec 15769 16077 15775
subst 16160 16162 15872 16224 16225
refl 16156
law 16227
subst 16159 16155 15872 16226 16228
spec 15769 16078 15775
subst 16154 16156 15873 16229 16230
refl 16150
law 16232
subst 16153 16149 15873 16231 16233
spec 15817 16079 15818
subst 16148 16150 15874 16234 16235
refl 16144
law 16237
subst 16147 16143 15874 16236 16238
spec 15817 16080 15818
subst 16142 16144 15875 16239 16240
refl 16138
law 16242
subst 16141 16137 15875 16241 16243
spec 15817 16081 15818
subst 16136 16138 15876 16244 16245
refl 16132
law 16247
subst 16135 16131 15876 16246 16248
spec 15817 16082 15818
subst 16130 16132 15877 16249 16250
refl 16126
law 16252
subst 16129 16125 15877 16251 16253
spec 15841 16083 15842
subst 16124 16126 15878 16254 16255
refl 16120
law 16257
subst 16123 16119 15878 16256 16258
spec 15841 16084 15842
subst 16118 16120 15879 16259 16260
refl 16114
law 16262
subst 16117 16113 15879 16261 16263
spec 15841 16085 15842
subst 16112 16114 15880 16264 16265
refl 16108
law 16267
subst 16111 16107 15880 16266 16268
spec 15841 16086 15842
subst 16106 16108 15881 16269 16270
+ 3568 14775
+ 3568 16272
+ 3576 14793
+ 3576 16274
= 16275 8582
= 16274 1
+ 3568 14774
+ 127 16278
+ 3576 14792
+ 142 16280
= 16281 143
= 16280 1
+ 3568 14773
+ 127 16284
+ 3576 14791
+ 142 16286
= 16287 143
= 16286 1
+ 3568 14772
+ 127 16290
+ 3576 14790
+ 142 16292
= 16293 143
= 16292 1
+ 3568 14771
+ 127 16296
+ 3576 14789
+ 142 16298
= 16299 143
= 16298 1
+ 3568 14770
+ 1227 16302
+ 3576 14788
+ 3018 16304
= 16305 8562
= 16304 1
+ 3568 14769
+ 1227 16308
+ 3576 14787
+ 3018 16310
= 16311 8562
= 16310 1
+ 3568 14768
+ 1227 16314
+ 3576 14786
+ 3018 16316
= 16317 8562
= 16316 1
+ 3568 14767
+ 1227 16320
+ 3576 14785
+ 3018 16322
= 16323 8562
= 16322 1
+ 3568 14766
+ 1037 16326
+ 3576 14784
+ 13783 16328
= 16329 13914
= 16328 1
+ 3568 14765
+ 1037 16332
+ 3576 14783
+ 13783 16334
= 16335 13914
= 16334 1
+ 3568 14764
+ 1037 16338
+ 3576 14782
+ 13783 16340
= 16341 13914
= 16340 1
+ 3568 13767
+ 1037 16344
+ 3576 13795
+ 13783 16346
= 16347 13914
= 16346 1
+ 3568 13766
+ 1037 16350
+ 3576 13794
+ 13783 16352
= 16353 13914
= 16352 1
+ 3568 13765
+ 1037 16356
+ 3576 13793
+ 13783 16358
= 16359 13914
= 16358 1
+ 3568 1037
+ 1037 16362
+ 3576 13783
+ 13783 16364
= 16365 13914
spec 8667 1037 8668
refl 16363
law 16368
subst 16366 16362 16072 16367 16369
spec 15769 1037 15775
subst 16361 16363 16073 16370 16371
refl 16357
law 16373
subst 16360 16356 16073 16372 16374
spec 15769 13765 15775
subst 16355 16357 16074 16375 16376
refl 16351
law 16378
subst 16354 16350 16074 16377 16379
spec 15769 13766 15775
subst 16349 16351 16075 16380 16381
refl 16345
law 16383
subst 16348 16344 16075 16382 16384
spec 15769 13767 15775
subst 16343 16345 16076 16385 16386
refl 16339
law 16388
subst 16342 16338 16076 16387 16389
spec 15769 14764 15775
subst 16337 16339 16077 16390 16391
refl 16333
law 16393
subst 16336 16332 16077 16392 16394
spec 15769 14765 15775
subst 16331 16333 16078 16395 16396
refl 16327
law 16398
subst 16330 16326 16078 16397 16399
spec 15769 14766 15775
subst 16325 16327 16079 16400 16401
refl 16321
law 16403
subst 16324 16320 16079 16402 16404
spec 15817 14767 15818
subst 16319 16321 16080 16405 16406
refl 16315
law 16408
subst 16318 16314 16080 16407 16409
spec 15817 14768 15818
subst 16313 16315 16081 16410 16411
refl 16309
law 16413
subst 16312 16308 16081 16412 16414
spec 15817 14769 15818
subst 16307 16309 16082 16415 16416
refl 16303
law 16418
subst 16306 16302 16082 16417 16419
spec 15817 14770 15818
subst 16301 16303 16083 16420 16421
refl 16297
law 16423
subst 16300 16296 16083 16422 16424
spec 15841 14771 15842
subst 16295 16297 16084 16425 16426
refl 16291
law 16428
subst 16294 16290 16084 16427 16429
spec 15841 14772 15842
subst 16289 16291 16085 16430 16431
refl 16285
law 16433
subst 16288 16284 16085 16432 16434
spec 15841 14773 15842
subst 16283 16285 16086 16435 16436
refl 16279
law 16438
subst 16282 16278 16086 16437 16439
spec 15841 14774 15842
subst 16277 16279 16087 16440 16441
refl 16273
law 16443
subst 16276 16272 16087 16442 16444
+ 6575 1
+ 3576 8582
= 16446 16447
+ 3585 5
+ 16449 1
= 16450 15770
all 16451
spec 23 3568 3486
spec 16452 3568 16453
spec 16448 14775 16454
subst 16071 16273 16088 16445 16455
subst 16071 16088 15881 16271 16456
refl 16067
law 16458
subst 16070 16066 15881 16457 16459
+ 6576 1
+ 3576 16446
= 16461 16462
spec 16452 13380 16453
spec 16463 14775 16464
subst 15865 16067 15882 16460 16465
subst 15865 15882 15658 16065 16466
refl 15861
law 16468
subst 15864 15860 15658 16467 16469
+ 6577 1
+ 3576 16461
= 16471 16472
spec 16452 14736 16453
spec 16473 14775 16474
subst 15642 15861 15659 16470 16475
subst 15642 15659 15452 15859 16476
refl 15638
law 16478
subst 15641 15637 15452 16477 16479
+ 14777 1
+ 392 16471
= 16481 16482
+ 836 5
+ 16484 1
= 16485 14929
all 16486
spec 23 255 3486
spec 16487 14737 16488
spec 16483 14775 16489
subst 15436 15638 15453 16480 16490
subst 15436 15453 15246 15636 16491
refl 15432
law 16493
subst 15435 15431 15246 16492 16494
+ 14778 1
+ 392 16481
= 16496 16497
spec 16487 14738 16488
spec 16498 14775 16499
subst 15230 15432 15247 16495 16500
subst 15230 15247 15040 15430 16501
refl 15226
law 16503
subst 15229 15225 15040 16502 16504
+ 14779 1
+ 392 16496
= 16506 16507
spec 16487 14739 16488
spec 16508 14775 16509
subst 15024 15226 15041 16505 16510
subst 15024 15041 14817 15224 16511
refl 15020
law 16513
subst 15023 15019 14817 16512 16514
+ 14780 1
+ 392 16506
= 16516 16517
spec 16487 14740 16488
spec 16518 14775 16519
subst 14801 15020 14818 16515 16520
subst 14801 14818 14757 15018 16521
refl 14797
law 16523
subst 14800 14796 14757 16522 16524
+ 14781 1
+ 51 16516
= 16526 16527
spec 3765 14741 3766
spec 16528 14775 16529
subst 14795 14797 14758 16525 16530
+ 14763 14709
+ 14781 14714
= 16533 16526
= 14714 1
+ 1227 13765
+ 127 16536
* 3750 16537
+ 3018 13793
+ 142 16539
* 3750 16540
= 16541 1
+ 1227 14765
+ 1227 16543
+ 1227 16544
+ 127 16545
+ 127 16546
+ 127 16547
+ 16537 16548
+ 3018 14783
+ 3018 16550
+ 3018 16551
+ 142 16552
+ 142 16553
+ 142 16554
+ 16540 16555
= 16556 1
+ 16536 16548
+ 127 16558
+ 16539 16555
+ 142 16560
= 16561 143
= 16560 1
+ 127 14770
+ 127 16564
+ 127 16565
+ 1227 16566
+ 142 14788
+ 142 16568
+ 142 16569
+ 3018 16570
= 16571 1
+ 1227 16565
+ 127 16573
+ 3018 16569
+ 142 16575
= 16576 143
= 16575 1
+ 1227 16564
+ 127 16579
+ 3018 16568
+ 142 16581
= 16582 143
spec 12381 14770 12382
refl 16580
law 16585
subst 16583 16579 14772 16584 16586
spec 12381 16564 12382
subst 16578 16580 14773 16587 16588
refl 16574
law 16590
subst 16577 16573 14773 16589 16591
spec 12381 16565 12382
subst 16572 16574 14774 16592 16593
+ 13765 16548
+ 1227 16595
+ 13793 16555
+ 3018 16597
= 16598 8562
= 16597 1
+ 1227 14766
+ 1227 16601
+ 1227 16602
+ 127 16603
+ 127 16604
+ 127 16605
+ 1037 16606
+ 3018 14784
+ 3018 16608
+ 3018 16609
+ 142 16610
+ 142 16611
+ 142 16612
+ 13783 16613
= 16614 1
+ 1037 16605
+ 127 16616
+ 13783 16612
+ 142 16618
= 16619 143
= 16618 1
+ 1037 16604
+ 127 16622
+ 13783 16611
+ 142 16624
= 16625 143
= 16624 1
+ 1037 16603
+ 127 16628
+ 13783 16610
+ 142 16630
= 16631 143
= 16630 1
+ 1037 16602
+ 1227 16634
+ 13783 16609
+ 3018 16636
= 16637 8562
= 16636 1
+ 1037 16601
+ 1227 16640
+ 13783 16608
+ 3018 16642
= 16643 8562
+ 13783 8562
+ 3018 13914
= 16645 16646
spec 14373 1227 14374
spec 16647 14766 16648
refl 16641
law 16650
subst 16644 16640 14768 16649 16651
spec 16647 16601 16648
subst 16639 16641 14769 16652 16653
refl 16635
law 16655
subst 16638 16634 14769 16654 16656
spec 16647 16602 16648
subst 16633 16635 14770 16657 16658
refl 16629
law 16660
subst 16632 16628 14770 16659 16661
spec 14392 16603 14393
subst 16627 16629 16564 16662 16663
refl 16623
law 16665
subst 16626 16622 16564 16664 16666
spec 14392 16604 14393
subst 16621 16623 16565 16667 16668
refl 16617
law 16670
subst 16620 16616 16565 16669 16671
spec 14392 16605 14393
subst 16615 16617 16566 16672 16673
+ 1037 16548
+ 1037 16675
+ 13783 16555
+ 13783 16677
= 16678 13914
= 16677 1
+ 1037 16547
+ 127 16681
+ 13783 16554
+ 142 16683
= 16684 143
= 16683 1
+ 1037 16546
+ 127 16687
+ 13783 16553
+ 142 16689
= 16690 143
= 16689 1
+ 1037 16545
+ 127 16693
+ 13783 16552
+ 142 16695
= 16696 143
= 16695 1
+ 1037 16544
+ 1227 16699
+ 13783 16551
+ 3018 16701
= 16702 8562
= 16701 1
+ 1037 16543
+ 1227 16705
+ 13783 16550
+ 3018 16707
= 16708 8562
spec 16647 14765 16648
refl 16706
law 16711
subst 16709 16705 16601 16710 16712
spec 16647 16543 16648
subst 16704 16706 16602 16713 16714
refl 16700
law 16716
subst 16703 16699 16602 16715 16717
spec 16647 16544 16648
subst 16698 16700 16603 16718 16719
refl 16694
law 16721
subst 16697 16693 16603 16720 16722
spec 14392 16545 14393
subst 16692 16694 16604 16723 16724
refl 16688
law 16726
subst 16691 16687 16604 16725 16727
spec 14392 16546 14393
subst 16686 16688 16605 16728 16729
refl 16682
law 16731
subst 16685 16681 16605 16730 16732
spec 14392 16547 14393
subst 16680 16682 16606 16733 16734
refl 16676
law 16736
subst 16679 16675 16606 16735 16737
+ 13793 1
+ 13783 13914
= 16739 16740
+ 13946 5
+ 16742 1
= 16743 14369
all 16744
spec 23 1037 3486
spec 16745 1037 16746
spec 16741 16548 16747
subst 16600 16676 16607 16738 16748
subst 16600 16607 16566 16674 16749
refl 16596
law 16751
subst 16599 16595 16566 16750 16752
+ 16539 1
+ 3018 16739
= 16754 16755
spec 11500 13765 11501
spec 16756 16548 16757
subst 16563 16596 16567 16753 16758
subst 16563 16567 14774 16594 16759
refl 16559
law 16761
subst 16562 16558 14774 16760 16762
+ 16540 1
+ 142 16754
= 16764 16765
spec 11534 16536 11535
spec 16766 16548 16767
subst 16557 16559 14775 16763 16768
* 51 16537
* 3749 16537
+ 16770 16771
* 51 16540
* 3749 16540
+ 16773 16774
= 16775 1
+ 16537 16771
+ 16540 16774
= 16778 16764
= 16774 1
+ 1227 13767
+ 1227 16781
+ 127 16782
+ 127 16783
+ 16537 16784
+ 3018 13795
+ 3018 16786
+ 142 16787
+ 142 16788
+ 16540 16789
= 16790 1
+ 16536 16784
+ 127 16792
+ 16539 16789
+ 142 16794
= 16795 143
= 16794 1
+ 127 16544
+ 127 16798
+ 1227 16799
+ 142 16551
+ 142 16801
+ 3018 16802
= 16803 1
+ 1227 16798
+ 127 16805
+ 3018 16801
+ 142 16807
= 16808 143
spec 12381 16544 12382
refl 16806
law 16811
subst 16809 16805 16546 16810 16812
spec 12381 16798 12382
subst 16804 16806 16547 16813 16814
+ 13765 16784
+ 1227 16816
+ 13793 16789
+ 3018 16818
= 16819 8562
= 16818 1
+ 1227 14764
+ 1227 16822
+ 127 16823
+ 127 16824
+ 1037 16825
+ 3018 14782
+ 3018 16827
+ 142 16828
+ 142 16829
+ 13783 16830
= 16831 1
+ 1037 16824
+ 127 16833
+ 13783 16829
+ 142 16835
= 16836 143
= 16835 1
+ 1037 16823
+ 127 16839
+ 13783 16828
+ 142 16841
= 16842 143
= 16841 1
+ 1037 16822
+ 1227 16845
+ 13783 16827
+ 3018 16847
= 16848 8562
spec 16647 14764 16648
refl 16846
law 16851
subst 16849 16845 16543 16850 16852
spec 16647 16822 16648
subst 16844 16846 16544 16853 16854
refl 16840
law 16856
subst 16843 16839 16544 16855 16857
spec 14392 16823 14393
subst 16838 16840 16798 16858 16859
refl 16834
law 16861
subst 16837 16833 16798 16860 16862
spec 14392 16824 14393
subst 16832 16834 16799 16863 16864
+ 1037 16784
+ 1037 16866
+ 13783 16789
+ 13783 16868
= 16869 13914
= 16868 1
+ 1037 16783
+ 127 16872
+ 13783 16788
+ 142 16874
= 16875 143
= 16874 1
+ 1037 16782
+ 127 16878
+ 13783 16787
+ 142 16880
= 16881 143
= 16880 1
+ 1037 16781
+ 1227 16884
+ 13783 16786
+ 3018 16886
= 16887 8562
spec 16647 13767 16648
refl 16885
law 16890
subst 16888 16884 16822 16889 16891
spec 16647 16781 16648
subst 16883 16885 16823 16892 16893
refl 16879
law 16895
subst 16882 16878 16823 16894 16896
spec 14392 16782 14393
subst 16877 16879 16824 16897 16898
refl 16873
law 16900
subst 16876 16872 16824 16899 16901
spec 14392 16783 14393
subst 16871 16873 16825 16902 16903
refl 16867
law 16905
subst 16870 16866 16825 16904 16906
spec 16741 16784 16747
subst 16821 16867 16826 16907 16908
subst 16821 16826 16799 16865 16909
refl 16817
law 16911
subst 16820 16816 16799 16910 16912
spec 16756 16784 16757
subst 16797 16817 16800 16913 16914
subst 16797 16800 16547 16815 16915
refl 16793
law 16917
subst 16796 16792 16547 16916 16918
spec 16766 16784 16767
subst 16791 16793 16548 16919 16920
* 3748 16537
+ 16770 16922
* 3748 16540
+ 16773 16924
= 16925 1
+ 16537 16922
+ 16540 16924
= 16928 16764
= 16924 1
+ 16537 16537
+ 16540 16540
= 16932 1
+ 16536 16537
+ 127 16934
+ 16539 16540
+ 142 16936
= 16937 143
= 16936 1
+ 127 16781
+ 1227 16940
spec 12381 16781 12382
+ 13765 16537
+ 1227 16943
+ 13793 16540
+ 3018 16945
= 16946 8562
= 16945 1
+ 1227 13766
+ 127 16949
+ 1037 16950
+ 3018 13794
+ 142 16952
+ 13783 16953
= 16954 1
+ 1037 16949
+ 127 16956
+ 13783 16952
+ 142 16958
= 16959 143
spec 16647 13766 16648
refl 16957
law 16962
subst 16960 16956 16781 16961 16963
spec 14392 16949 14393
subst 16955 16957 16940 16964 16965
+ 1037 16537
+ 1037 16967
+ 13783 16540
+ 13783 16969
= 16970 13914
= 16969 1
+ 1037 16536
+ 127 16973
+ 13783 16539
+ 142 16975
= 16976 143
spec 16647 13765 16648
refl 16974
law 16979
subst 16977 16973 16949 16978 16980
spec 14392 16536 14393
subst 16972 16974 16950 16981 16982
refl 16968
law 16984
subst 16971 16967 16950 16983 16985
spec 16741 16537 16747
subst 16948 16968 16951 16986 16987
subst 16948 16951 16940 16966 16988
refl 16944
law 16990
subst 16947 16943 16940 16989 16991
spec 16756 16537 16757
subst 16939 16944 16941 16992 16993
subst 16939 16941 16783 16942 16994
refl 16935
law 16996
subst 16938 16934 16783 16995 16997
spec 16766 16537 16767
subst 16933 16935 16784 16998 16999
+ 16770 16770
+ 16773 16773
= 17002 1
+ 16537 16770
+ 16540 16773
= 17005 16764
= 16773 1
* 51 16536
+ 7023 17008
* 51 16539
+ 12478 17010
= 17011 1
+ 127 17008
+ 142 17010
= 17014 143
= 17010 1
* 51 1227
* 51 13765
+ 17017 17018
* 51 13793
+ 13308 17020
= 17021 1
+ 1227 17018
+ 3018 17020
= 17024 8562
= 17020 1
+ 14586 14586
+ 14589 14589
= 17028 1
+ 1037 14586
+ 13783 14589
= 17031 13914
refl 17030
law 17033
subst 17032 14586 1037 14595 17034
= 17028 14599
refl 17027
law 17037
subst 17036 14586 1037 14595 17038
subst 17029 17030 13765 17035 17039
* 51 13914
+ 14589 55
= 17041 17042
spec 3871 1037 3872
spec 17043 1037 17044
subst 17026 17027 13765 17040 17045
refl 17023
law 17047
subst 17025 17018 13765 17046 17048
+ 1 17020
= 17021 17050
spec 56 1227 3486
refl 17019
law 17053
subst 17051 17017 1227 17052 17054
subst 17022 17023 16536 17049 17055
* 51 8562
+ 13308 55
= 17057 17058
spec 3871 1227 3872
spec 17059 13765 17060
subst 17016 17019 16536 17056 17061
refl 17013
law 17063
subst 17015 17008 16536 17062 17064
+ 1 17010
= 17011 17066
refl 17009
law 17068
subst 17067 7023 127 7024 17069
subst 17012 17013 16537 17065 17070
spec 12495 16536 12496
subst 17007 17009 16537 17071 17072
refl 17004
law 17074
subst 17006 16770 16537 17073 17075
+ 1 16773
= 17002 17077
refl 17001
law 17079
subst 17078 16770 16537 17073 17080
subst 17003 17004 16931 17076 17081
spec 3887 16537 3893
subst 16930 17001 16931 17082 17083
subst 16930 16931 16784 17000 17084
refl 16927
law 17086
subst 16929 16922 16784 17085 17087
+ 1 16924
= 16925 17089
refl 16923
law 17091
subst 17090 16770 16537 17073 17092
subst 16926 16927 16785 17088 17093
spec 9679 16537 9680
subst 16780 16923 16785 17094 17095
subst 16780 16785 16548 16921 17096
refl 16777
law 17098
subst 16779 16771 16548 17097 17099
+ 1 16774
= 16775 17101
refl 16772
law 17103
subst 17102 16770 16537 17073 17104
subst 16776 16777 16549 17100 17105
spec 9695 16537 9696
subst 16542 16772 16549 17106 17107
subst 16542 16549 14775 16769 17108
* 3750 14708
* 3750 14713
= 17111 9693
= 14713 1
+ 127 13376
+ 51 17114
* 17115 127
+ 142 6579
+ 51 17117
* 17118 142
= 17119 1
* 17114 127
+ 7023 17121
* 17117 142
+ 12478 17123
= 17124 1
+ 127 17121
+ 142 17123
= 17127 143
= 17123 1
* 13376 127
+ 1227 17130
* 6579 142
+ 3018 17132
= 17133 8562
= 17132 1
+ 1485 1485
+ 1532 1532
= 17137 1
+ 1037 1485
+ 13783 1532
= 17140 13914
refl 17139
law 17142
subst 17141 1485 1037 14177 17143
= 17137 14181
refl 17136
law 17146
subst 17145 1485 1037 14177 17147
subst 17138 17139 13765 17144 17148
* 6579 1
+ 2430 2430
= 17150 17151
* 16484 1
+ 6493 59
= 17153 17154
all 17155
spec 80 255 3486
spec 17156 255 17157
spec 17152 127 17158
subst 17135 17136 13765 17149 17159
refl 17131
law 17161
subst 17134 17130 13765 17160 17162
* 17117 1
+ 2191 17150
= 17164 17165
spec 12219 13376 12220
spec 17166 127 17167
subst 17129 17131 16536 17163 17168
refl 17126
law 17170
subst 17128 17121 16536 17169 17171
+ 1 17123
= 17124 17173
refl 17122
law 17175
subst 17174 7023 127 7024 17176
subst 17125 17126 16537 17172 17177
* 17118 1
+ 55 17164
= 17179 17180
spec 3891 17114 3892
spec 17181 127 17182
subst 17120 17122 16537 17178 17183
= 14713 9202
= 14712 1
+ 17114 51
+ 17117 51
= 17188 1
+ 51 13376
+ 127 17190
spec 12273 13376 12274
+ 13376 51
+ 127 17193
+ 6579 51
+ 142 17195
= 17196 143
= 17195 1
+ 255 14216
+ 392 585
+ 51 8339
= 17200 17201
spec 14932 51 14933
spec 17202 255 17203
+ 255 14228
+ 392 14230
= 17206 8339
refl 17205
law 17208
subst 17207 14228 14216 14236 17209
+ 6579 1
+ 392 8339
= 17211 17212
spec 16487 255 16488
spec 17213 51 17214
subst 17198 17205 17199 17210 17215
subst 17198 17199 17190 17204 17216
refl 17194
law 17218
subst 17197 17193 17190 17217 17219
+ 17117 1
+ 142 17211
= 17221 17222
spec 11534 13376 11535
spec 17223 51 17224
subst 17189 17194 17191 17220 17225
subst 17189 17191 17115 17192 17226
= 14712 9282
= 14711 1
+ 127 255
+ 255 17230
spec 15000 255 15001
= 14711 8339
spec 14234 127 14235
refl 14706
law 17235
subst 17233 3001 17230 17234 17236
subst 17229 17231 17114 17232 17237
refl 14707
law 17239
subst 17228 14706 17114 17238 17240
subst 17186 17187 17115 17227 17241
refl 14708
law 17243
subst 17185 14707 17115 17242 17244
subst 17113 17116 16537 17184 17245
refl 17110
law 17247
subst 17112 14708 16537 17246 17248
* 1 14713
= 14714 17250
refl 14709
law 17252
subst 17251 2587 3750 3839 17253
subst 16535 17110 16538 17249 17254
subst 16535 16538 14775 17109 17255
refl 16532
law 17257
subst 16534 14709 14775 17256 17258
+ 1 14714
= 14760 17260
= 14759 1
* 17190 17190
+ 51 6579
* 17264 17264
= 17265 1
+ 17190 14739
+ 17264 14778
= 17268 1
+ 13376 14739
+ 51 17270
+ 6579 14778
+ 51 17272
= 17273 585
spec 17213 14739 17214
refl 17271
law 17276
subst 17274 17270 14741 17275 17277
+ 17264 1
+ 51 17211
= 17279 17280
spec 3765 13376 3766
spec 17281 14739 17282
subst 17269 17271 14763 17278 17283
* 51 17190
* 13376 17190
+ 17285 17286
* 51 17264
* 6579 17264
+ 17288 17289
= 17290 1
+ 17190 17286
+ 17264 17289
= 17293 17279
= 17289 1
+ 255 13380
+ 17296 17296
+ 392 6575
+ 17298 17298
= 17299 1
+ 13380 17296
+ 255 17301
+ 6575 17298
+ 392 17303
= 17304 8339
= 17303 1
+ 255 14736
+ 3568 17307
+ 3576 8339
+ 392 8582
= 17309 17310
spec 15773 255 15774
spec 17311 14736 17312
+ 3568 17296
+ 3568 17314
+ 3576 17298
+ 3576 17316
= 17317 8582
spec 17311 13380 17312
refl 17315
law 17320
subst 17318 17314 17307 17319 17321
spec 16448 17296 16454
subst 17306 17315 17308 17322 17323
subst 17306 17308 14738 17313 17324
refl 17302
law 17326
subst 17305 17301 14738 17325 17327
+ 17298 1
+ 392 16446
= 17329 17330
spec 16487 13380 16488
spec 17331 17296 17332
subst 17300 17302 14739 17328 17333
* 255 17190
+ 17335 17335
* 392 17264
+ 17337 17337
= 17338 1
+ 17296 17335
+ 17298 17337
= 17341 17329
= 17337 1
* 255 51
+ 17344 13393
* 392 51
+ 17346 6598
= 17347 1
+ 255 13393
+ 392 6598
= 17350 8339
* 392 8339
+ 3576 2430
= 17352 17353
spec 6496 255 6497
spec 17354 255 17355
refl 17349
law 17357
subst 17351 13393 13380 17356 17358
+ 1 6598
= 17347 17360
spec 53 255 3486
refl 17345
law 17363
subst 17361 17344 255 17362 17364
subst 17348 17349 17296 17359 17365
* 392 585
+ 17346 2430
= 17367 17368
spec 6496 51 6497
spec 17369 13376 17370
subst 17343 17345 17296 17366 17371
refl 17340
law 17373
subst 17342 17335 17296 17372 17374
+ 1 17337
= 17338 17376
refl 17336
law 17378
subst 17377 17335 17296 17372 17379
subst 17339 17340 17297 17375 17380
spec 17152 17190 17158
subst 17295 17336 17297 17381 17382
subst 17295 17297 14739 17334 17383
refl 17292
law 17385
subst 17294 17286 14739 17384 17386
+ 1 17289
= 17290 17388
= 17288 1
* 51 13376
+ 1849 17391
* 51 6579
+ 1849 17393
= 17394 1
+ 51 17391
+ 51 17393
= 17397 585
= 17393 1
= 6649 1
= 6653 8339
spec 56 255 3486
refl 13444
law 17403
subst 17401 7029 255 17402 17404
+ 1 6648
= 6649 17406
refl 13442
law 17408
subst 17407 7029 255 17402 17409
subst 17400 13444 13376 17405 17410
* 51 8339
+ 6648 55
= 17412 17413
spec 3871 255 3872
spec 17414 255 17415
subst 17399 13442 13376 17411 17416
refl 17396
law 17418
subst 17398 17391 13376 17417 17419
+ 1 17393
= 17394 17421
refl 17392
law 17423
subst 17422 1849 51 3855 17424
subst 17395 17396 17190 17420 17425
spec 3867 13376 3873
subst 17390 17392 17190 17426 17427
refl 17287
law 17429
subst 17389 17285 17190 17428 17430
subst 17291 17292 17267 17387 17431
* 17264 1
+ 55 17150
= 17433 17434
spec 3891 13376 3892
spec 17435 17190 17436
subst 17266 17287 17267 17432 17437
subst 17266 17267 14763 17284 17438
* 17190 14696
* 17264 14718
= 17441 17433
= 14718 1
= 14718 9282
= 4052 1
= 6645 1
spec 3887 255 3893
subst 17446 13442 13376 17411 17447
= 4052 6346
refl 13301
law 17450
subst 17449 371 3748 3829 17451
subst 17445 13440 13376 17448 17452
subst 17444 13301 13376 17453 14721
subst 17443 17193 17190 17217 17454
refl 17440
law 17456
subst 17442 14696 17190 17455 17457
* 1 14718
= 14759 17459
refl 14697
law 17461
subst 17460 14696 17190 17455 17462
subst 17262 17440 17263 17458 17463
subst 17262 17263 14763 17439 17464
refl 14710
law 17466
subst 17261 14697 14763 17465 17467
subst 14762 16532 14776 17259 17468
subst 14762 14776 14758 16531 17469
subst 14761 14710 14758 17470 17467
+ 127 17114
+ 51 17472
* 17473 17473
+ 142 17117
+ 51 17475
* 17476 17476
= 17477 1
+ 17473 15038
+ 17476 15055
= 17480 1
+ 17472 15038
+ 51 17482
+ 17475 15055
+ 51 17484
= 17485 585
= 17484 1
+ 17114 15038
+ 127 17488
+ 17117 15055
+ 142 17490
= 17491 143
= 17490 1
+ 13376 15038
+ 127 17494
+ 6579 15055
+ 142 17496
= 17497 143
= 17496 1
+ 255 15066
+ 392 15068
= 17501 8339
refl 17500
law 17503
subst 17502 15066 14815 15214 17504
spec 17213 15038 17214
subst 17499 17500 14843 17505 17506
subst 17499 14843 14755 15008 17507
refl 17495
law 17509
subst 17498 17494 14755 17508 17510
spec 17223 15038 17224
subst 17493 17495 14756 17511 17512
refl 17489
law 17514
subst 17492 17488 14756 17513 17515
+ 17475 1
+ 142 17221
= 17517 17518
spec 11534 17114 11535
spec 17519 15038 17520
subst 17487 17489 14757 17516 17521
refl 17483
law 17523
subst 17486 17482 14757 17522 17524
+ 17476 1
+ 51 17517
= 17526 17527
spec 3765 17472 3766
spec 17528 15038 17529
subst 17481 17483 14758 17525 17530
* 51 17473
* 17472 17473
+ 17532 17533
* 51 17476
* 17475 17476
+ 17535 17536
= 17537 1
+ 17473 17533
+ 17476 17536
= 17540 17526
= 17536 1
+ 1227 16536
+ 127 17543
+ 1227 15030
+ 1227 17545
+ 127 17546
+ 17544 17547
+ 3018 16539
+ 142 17549
+ 3018 15047
+ 3018 17551
+ 142 17552
+ 17550 17553
= 17554 1
+ 17543 17547
+ 127 17556
+ 17549 17553
+ 142 17558
= 17559 143
= 17558 1
+ 127 15035
+ 1227 17562
spec 12381 15035 12382
+ 16536 17547
+ 1227 17565
+ 16539 17553
+ 3018 17567
= 17568 8562
= 17567 1
+ 127 15034
+ 1227 17571
spec 12381 15034 12382
+ 13765 17547
+ 1227 17574
+ 13793 17553
+ 3018 17576
= 17577 8562
= 17576 1
+ 1227 15031
+ 1227 17580
+ 127 17581
+ 1037 17582
+ 3018 15048
+ 3018 17584
+ 142 17585
+ 13783 17586
= 17587 1
+ 1037 17581
+ 127 17589
+ 13783 17585
+ 142 17591
= 17592 143
= 17591 1
+ 1037 17580
+ 1227 17595
+ 13783 17584
+ 3018 17597
= 17598 8562
spec 16647 15031 16648
refl 17596
law 17601
subst 17599 17595 15033 17600 17602
spec 16647 17580 16648
subst 17594 17596 15034 17603 17604
refl 17590
law 17606
subst 17593 17589 15034 17605 17607
spec 14392 17581 14393
subst 17588 17590 17571 17608 17609
+ 1037 17547
+ 1037 17611
+ 13783 17553
+ 13783 17613
= 17614 13914
= 17613 1
+ 1037 17546
+ 127 17617
+ 13783 17552
+ 142 17619
= 17620 143
= 17619 1
+ 1037 17545
+ 1227 17623
+ 13783 17551
+ 3018 17625
= 17626 8562
spec 16647 15030 16648
refl 17624
law 17629
subst 17627 17623 17580 17628 17630
spec 16647 17545 16648
subst 17622 17624 17581 17631 17632
refl 17618
law 17634
subst 17621 17617 17581 17633 17635
spec 14392 17546 14393
subst 17616 17618 17582 17636 17637
refl 17612
law 17639
subst 17615 17611 17582 17638 17640
spec 16741 17547 16747
subst 17579 17612 17583 17641 17642
subst 17579 17583 17571 17610 17643
refl 17575
law 17645
subst 17578 17574 17571 17644 17646
spec 16756 17547 16757
subst 17570 17575 17572 17647 17648
subst 17570 17572 17562 17573 17649
refl 17566
law 17651
subst 17569 17565 17562 17650 17652
+ 17549 1
+ 3018 16754
= 17654 17655
spec 11500 16536 11501
spec 17656 17547 17657
subst 17561 17566 17563 17653 17658
subst 17561 17563 15037 17564 17659
refl 17557
law 17661
subst 17560 17556 15037 17660 17662
+ 17550 1
+ 142 17654
= 17664 17665
spec 11534 17543 11535
spec 17666 17547 17667
subst 17555 17557 15038 17663 17668
* 127 17473
* 17114 17473
+ 17670 17671
* 142 17476
* 17117 17476
+ 17673 17674
= 17675 1
+ 17544 17671
+ 17550 17674
= 17678 17664
= 17674 1
+ 17544 15028
+ 17550 15045
= 17682 1
+ 17543 15028
+ 127 17684
+ 17549 15045
+ 142 17686
= 17687 143
= 17686 1
+ 16536 15028
+ 1227 17690
+ 16539 15045
+ 3018 17692
= 17693 8562
= 17692 1
+ 13765 15028
+ 1227 17696
+ 13793 15045
+ 3018 17698
= 17699 8562
spec 16741 15028 16747
refl 17697
law 17702
subst 17700 17696 15030 17701 17703
spec 16756 15028 16757
subst 17695 17697 17545 17704 17705
refl 17691
law 17707
subst 17694 17690 17545 17706 17708
spec 17656 15028 17657
subst 17689 17691 17546 17709 17710
refl 17685
law 17712
subst 17688 17684 17546 17711 17713
spec 17666 15028 17667
subst 17683 17685 17547 17714 17715
* 13376 17473
+ 17670 17717
* 6579 17476
+ 17673 17719
= 17720 1
+ 17544 17717
+ 17550 17719
= 17723 17664
= 17719 1
+ 1037 17296
+ 1037 17726
+ 17727 17727
+ 13783 17298
+ 13783 17729
+ 17730 17730
= 17731 1
+ 17726 17727
+ 1037 17733
+ 17729 17730
+ 13783 17735
= 17736 13914
= 17735 1
+ 17296 17727
+ 1037 17739
+ 17298 17730
+ 13783 17741
= 17742 13914
= 17741 1
+ 13380 17727
+ 255 17745
+ 6575 17730
+ 392 17747
= 17748 8339
= 17747 1
+ 1037 17307
+ 1037 17751
+ 3568 17752
+ 392 6576
+ 13783 17754
+ 13783 17755
+ 3576 17756
= 17757 1
+ 3568 17751
+ 1037 17759
+ 3576 17755
+ 13783 17761
= 17762 13914
= 17761 1
+ 1037 17308
+ 3576 17754
+ 13783 17766
= 17767 13914
refl 17765
law 17769
subst 17768 17308 14738 17313 17770
spec 15769 17307 15775
subst 17764 17765 15231 17771 17772
refl 17760
law 17774
subst 17763 17759 15231 17773 17775
spec 15769 17751 15775
subst 17758 17760 15232 17776 17777
+ 3568 17727
+ 3568 17779
+ 3576 17730
+ 3576 17781
= 17782 8582
= 17781 1
+ 3568 17726
+ 1037 17785
+ 3576 17729
+ 13783 17787
= 17788 13914
= 17787 1
+ 1037 17314
+ 13783 17316
= 17792 13914
refl 17791
law 17794
subst 17793 17314 17307 17319 17795
spec 15769 17296 15775
subst 17790 17791 17751 17796 17797
refl 17786
law 17799
subst 17789 17785 17751 17798 17800
spec 15769 17726 15775
subst 17784 17786 17752 17801 17802
refl 17780
law 17804
subst 17783 17779 17752 17803 17805
spec 16448 17727 16454
subst 17750 17780 17753 17806 17807
subst 17750 17753 15232 17778 17808
refl 17746
law 17810
subst 17749 17745 15232 17809 17811
spec 17331 17727 17332
subst 17744 17746 15344 17812 17813
subst 17744 15344 15026 15360 17814
refl 17740
law 17816
subst 17743 17739 15026 17815 17817
+ 17729 1
+ 13783 17329
= 17819 17820
spec 16745 17296 16746
spec 17821 17727 17822
subst 17738 17740 15027 17818 17823
refl 17734
law 17825
subst 17737 17733 15027 17824 17826
+ 17730 1
+ 13783 17819
= 17828 17829
spec 16745 17726 16746
spec 17830 17727 17831
subst 17732 17734 15028 17827 17832
* 255 17473
+ 17834 17834
* 392 17476
+ 17836 17836
= 17837 1
+ 17727 17834
+ 17730 17836
= 17840 17828
= 17836 1
+ 255 15867
+ 392 15884
= 17844 1
+ 255 15866
+ 1037 17846
+ 392 15883
+ 13783 17848
= 17849 13914
spec 14928 13380 14934
refl 17847
law 17852
subst 17850 17846 17726 17851 17853
spec 14928 15866 14934
subst 17845 17847 17727 17854 17855
* 255 17472
+ 17344 17857
* 392 17475
+ 17346 17859
= 17860 1
+ 255 17857
+ 392 17859
= 17863 8339
= 17859 1
* 255 17114
+ 1485 17866
* 392 17117
+ 1532 17868
= 17869 1
+ 1037 17866
+ 13783 17868
= 17872 13914
= 17868 1
+ 1485 13393
+ 1532 6598
= 17876 1
+ 1037 13393
+ 13783 6598
= 17879 13914
refl 17878
law 17881
subst 17880 13393 13380 17356 17882
= 17876 17360
refl 17875
law 17885
subst 17884 1485 1037 14177 17886
subst 17877 17878 15866 17883 17887
* 392 143
+ 1532 2430
= 17889 17890
spec 6496 127 6497
spec 17891 13376 17892
subst 17874 17875 15866 17888 17893
refl 17871
law 17895
subst 17873 17866 15866 17894 17896
+ 1 17868
= 17869 17898
refl 17867
law 17900
subst 17899 1485 1037 14177 17901
subst 17870 17871 15867 17897 17902
spec 17891 17114 17892
subst 17865 17867 15867 17903 17904
refl 17862
law 17906
subst 17864 17857 15867 17905 17907
+ 1 17859
= 17860 17909
refl 17858
law 17911
subst 17910 17344 255 17362 17912
subst 17861 17862 17843 17908 17913
spec 17369 17472 17370
subst 17842 17858 17843 17914 17915
subst 17842 17843 17727 17856 17916
refl 17839
law 17918
subst 17841 17834 17727 17917 17919
+ 1 17836
= 17837 17921
refl 17835
law 17923
subst 17922 17834 17727 17917 17924
subst 17838 17839 17728 17920 17925
spec 17152 17473 17158
subst 17725 17835 17728 17926 17927
subst 17725 17728 15028 17833 17928
refl 17722
law 17930
subst 17724 17717 15028 17929 17931
+ 1 17719
= 17720 17933
= 17673 1
* 127 17472
+ 12414 17936
* 142 17475
+ 12417 17938
= 17939 1
+ 127 17936
+ 142 17938
= 17942 143
= 17938 1
* 127 17114
+ 1227 17945
* 142 17117
+ 3018 17947
= 17948 8562
= 17947 1
* 127 13376
+ 1227 17951
* 142 6579
+ 3018 17953
= 17954 8562
* 142 8339
+ 13783 2191
= 17956 17957
spec 12430 255 12431
spec 17958 255 17959
refl 17952
law 17961
subst 17955 17951 13765 17960 17962
spec 12426 13376 12432
subst 17950 17952 16536 17963 17964
refl 17946
law 17966
subst 17949 17945 16536 17965 17967
spec 12426 17114 12432
subst 17944 17946 17543 17968 17969
refl 17941
law 17971
subst 17943 17936 17543 17970 17972
+ 1 17938
= 17939 17974
refl 17937
law 17976
subst 17975 12414 127 12439 17977
subst 17940 17941 17544 17973 17978
spec 12446 17472 12447
subst 17935 17937 17544 17979 17980
refl 17718
law 17982
subst 17934 17670 17544 17981 17983
subst 17721 17722 17681 17932 17984
spec 17166 17473 17167
subst 17680 17718 17681 17985 17986
subst 17680 17681 17547 17716 17987
refl 17677
law 17989
subst 17679 17671 17547 17988 17990
+ 1 17674
= 17675 17992
refl 17672
law 17994
subst 17993 17670 17544 17981 17995
subst 17676 17677 17548 17991 17996
* 17475 1
+ 2191 17164
= 17998 17999
spec 12219 17114 12220
spec 18000 17473 18001
subst 17542 17672 17548 17997 18002
subst 17542 17548 15038 17669 18003
refl 17539
law 18005
subst 17541 17533 15038 18004 18006
+ 1 17536
= 17537 18008
= 17535 1
* 51 17472
+ 1849 18011
* 51 17475
+ 1849 18013
= 18014 1
+ 51 18011
+ 51 18013
= 18017 585
= 18013 1
* 51 17114
+ 7023 18020
* 51 17117
+ 12478 18022
= 18023 1
+ 127 18020
+ 142 18022
= 18026 143
= 18022 1
+ 7023 17391
+ 12478 17393
= 18030 1
+ 127 17391
+ 142 17393
= 18033 143
refl 18032
law 18035
subst 18034 17391 13376 17417 18036
= 18030 17421
refl 18029
law 18039
subst 18038 7023 127 7024 18040
subst 18031 18032 17114 18037 18041
spec 12495 13376 12496
subst 18028 18029 17114 18042 18043
refl 18025
law 18045
subst 18027 18020 17114 18044 18046
+ 1 18022
= 18023 18048
refl 18021
law 18050
subst 18049 7023 127 7024 18051
subst 18024 18025 17472 18047 18052
spec 12495 17114 12496
subst 18019 18021 17472 18053 18054
refl 18016
law 18056
subst 18018 18011 17472 18055 18057
+ 1 18013
= 18014 18059
refl 18012
law 18061
subst 18060 1849 51 3855 18062
subst 18015 18016 17473 18058 18063
spec 3867 17472 3873
subst 18010 18012 17473 18064 18065
refl 17534
law 18067
subst 18009 17532 17473 18066 18068
subst 17538 17539 17479 18007 18069
* 17476 1
+ 55 17998
= 18071 18072
spec 3891 17472 3892
spec 18073 17473 18074
subst 17478 17534 17479 18070 18075
subst 17478 17479 14758 17531 18076
* 17473 14700
* 17476 14703
= 18079 18071
= 14703 1
+ 17472 51
+ 17475 51
= 18083 1
+ 127 17115
spec 12273 17114 12274
+ 127 17187
+ 142 17188
= 18088 143
refl 18087
law 18090
subst 18089 17187 17115 17227 18091
spec 17519 51 17520
subst 18084 18087 18085 18092 18093
subst 18084 18085 17473 18086 18094
= 14703 9282
= 14702 1
* 3748 17230
+ 142 392
* 3748 18099
= 18100 1
+ 17230 17230
+ 18099 18099
= 18103 1
+ 127 17231
+ 392 18099
+ 142 18106
= 18107 143
refl 18105
law 18109
subst 18108 17231 17114 17232 18110
+ 18099 1
= 18112 14999
spec 11534 255 11535
spec 18113 17230 18114
subst 18104 18105 17472 18111 18115
* 51 17230
+ 18117 18117
* 51 18099
+ 18119 18119
= 18120 1
+ 17230 18117
+ 18099 18119
= 18123 18112
= 18119 1
+ 7023 7029
+ 12478 6648
= 18127 1
+ 127 7029
+ 142 6648
= 18130 143
refl 18129
law 18132
subst 18131 7029 255 17402 18133
= 18127 17406
refl 18126
law 18136
subst 18135 7023 127 7024 18137
subst 18128 18129 17230 18134 18138
spec 12495 255 12496
subst 18125 18126 17230 18139 18140
refl 18122
law 18142
subst 18124 18117 17230 18141 18143
+ 1 18119
= 18120 18145
refl 18118
law 18147
subst 18146 18117 17230 18141 18148
subst 18121 18122 18102 18144 18149
spec 3887 17230 3893
subst 18101 18118 18102 18150 18151
subst 18101 18102 17472 18116 18152
* 3748 3001
* 3748 1488
= 18155 3885
refl 18154
law 18157
subst 18156 3001 17230 17234 18158
* 1 1488
= 14702 18160
refl 14699
law 18162
subst 18161 371 3748 3829 18163
subst 18097 18154 18098 18159 18164
subst 18097 18098 17472 18153 18165
refl 14700
law 18167
subst 18096 14699 17472 18166 18168
subst 18081 18082 17473 18095 18169
refl 18078
law 18171
subst 18080 14700 17473 18170 18172
* 1 14703
= 14704 18174
refl 14701
law 18176
subst 18175 14700 17473 18170 18177
subst 14705 18078 17474 18173 18178
subst 14705 17474 14758 18077 18179
subst 14705 14758 14710 17471 18180
subst 14705 14710 14674 14735 18181
= 13269 14704
subst 5358 142 3001 14731 6557
subst 18183 3001 142 18184 18177
subst 14698 14701 14674 18182 18185
= 2606 14697
= 1 14696
refl 9760
law 18189
subst 18188 9760 836 3486 18190
subst 7682 836 9760 18191 13483
refl 9802
law 18193
subst 18187 9760 836 18192 18194
subst 13298 9802 14674 18186 18195
subst 14695 3585 14674 18196 3486
= 1 14694
+ 1 4021
= 7238 18199
spec 15 3954 3486
spec 18200 3910 18201
refl 7093
law 18203
subst 18198 7093 14692 18202 18204
subst 14693 7093 14674 18197 18205
= 7211 7219
= 1 13760
= 1 4021
= 4021 1
* 13641 13641
+ 6225 0
* 18212 18212
= 18213 1
* 3750 3576
* 3750 3585
= 18216 1
* 51 3576
* 3749 3576
+ 18218 18219
* 51 3585
* 3749 3585
+ 18221 18222
= 18223 1
+ 3576 18219
+ 3585 18222
= 18226 6587
= 18222 1
* 3748 3576
+ 18218 18229
* 3748 3585
+ 18221 18231
= 18232 1
+ 3576 18229
+ 3585 18231
= 18235 6587
= 18231 1
+ 18218 18218
+ 18221 18221
= 18239 1
+ 3576 18218
+ 3585 18221
= 18242 6587
spec 56 3576 3486
refl 18241
law 18245
subst 18243 18218 3576 18244 18246
+ 1 18221
= 18239 18248
refl 18238
law 18250
subst 18249 18218 3576 18244 18251
subst 18240 18241 6575 18247 18252
spec 3887 3576 3893
subst 18237 18238 6575 18253 18254
refl 18234
law 18256
subst 18236 18229 6575 18255 18257
+ 1 18231
= 18232 18259
refl 18230
law 18261
subst 18260 18218 3576 18244 18262
subst 18233 18234 6576 18258 18263
spec 9679 3576 9680
subst 18228 18230 6576 18264 18265
refl 18225
law 18267
subst 18227 18219 6576 18266 18268
+ 1 18222
= 18223 18270
refl 18220
law 18272
subst 18271 18218 3576 18244 18273
subst 18224 18225 6577 18269 18274
spec 9695 3576 9696
subst 18217 18220 6577 18275 18276
* 1 3585
= 13760 18278
refl 9722
law 18280
subst 18279 2587 3750 3839 18281
subst 13761 18215 6577 18277 18282
subst 18208 9722 6577 18283 18281
* 6579 13641
* 6581 18212
= 18286 6628
= 18212 1
+ 6579 0
add0 6579
law 18290
= 18212 7896
refl 13641
law 18293
subst 18292 4052 6579 6671 18294
subst 18288 18289 6579 18291 18295
refl 18285
law 18297
subst 18287 13641 6579 18296 18298
* 1 18212
= 18213 18300
refl 18211
law 18302
subst 18301 13641 6579 18296 18303
subst 18214 18285 6580 18299 18304
subst 18214 6580 6577 6640 18305
subst 18214 6577 9722 18284 18306
= 2606 18213
= 1 451
= 1 18212
subst 18310 13641 496 3486 18294
refl 496
law 18312
subst 18309 496 13641 18311 18313
subst 18308 13641 496 18314 18303
subst 18210 18211 9722 18307 18315
refl 3954
law 18317
subst 18209 3954 9722 18316 18318
subst 18208 9722 3954 18319 18281
refl 14692
law 18321
subst 18207 3954 9722 18320 18322
subst 14691 14692 14674 18206 18323
mp 14675 14689 18324
subst 13761 13762 13759 14672 18325
subst 6222 6577 9722 18284 6762
subst 6222 9722 13759 18326 18327
subst 13758 2587 208 3486 18328
mp 13749 13756 18329
mp 13747 3486 18330
intro 18331
gen 18332
mp 6171 6199 18333
intro 18334
dne 18335
subst 5651 3568 8778 18336 6774
* 8726 1
= 18338 13746
subst 2079 17 2606 3486 4628
subst 3135 2606 17 18340 6955
refl 8778
law 18342
subst 18339 17 2606 18341 18343
subst 13745 8778 3568 18337 18344
* 1 677
= 18346 13744
= 1 8726
refl 8705
law 18349
subst 18348 8705 677 3486 18350
subst 6944 677 8705 18351 6950
refl 13743
law 18353
subst 18347 8705 677 18352 18354
subst 13742 13743 3568 18345 18355
* 1 18346
= 1 13741
* 1 64
* 5 18359
* 5 6337
* 17 18361
= 18362 1
* 5 64
* 1 18364
* 17 6337
* 5 18366
= 18367 59
= 18366 1
* 64 5
* 6337 1
* 5 70
= 18371 18372
spec 86 1 3486
spec 85 5 18374
spec 18373 5 18375
* 59 5
* 69 17
= 18378 8480
= 70 8480
spec 66 5 3486
spec 18380 1 18381
refl 18377
law 18383
subst 18379 59 64 18382 18384
= 1 18378
spec 6361 1 6362
spec 84 5 18387
subst 18386 18377 18364 18388 18384
subst 18369 18377 18370 18385 18389
subst 18369 18370 18346 18376 18390
refl 18365
law 18392
subst 18368 18364 18346 18391 18393
* 64 64
spec 18373 64 18375
* 59 64
* 69 6337
* 1 6337
= 18398 18399
refl 18397
law 18401
subst 18400 59 64 18382 18402
= 1 18398
spec 84 64 18387
subst 18404 18397 18360 18405 18402
subst 18363 18397 18395 18403 18406
subst 18363 18395 18365 18396 18407
subst 18363 18365 18357 18394 18408
* 5 2606
* 5 18410
* 17 677
* 17 18412
= 18413 70
= 18412 1
* 1 59
* 5 69
= 18417 59
refl 18416
law 18419
subst 18418 59 64 18382 18420
* 64 1
spec 18373 1 18375
* 59 1
* 69 5
= 18425 64
refl 18424
law 18427
subst 18426 59 64 18382 18428
= 1 18425
spec 84 1 18387
subst 18430 18424 18410 18431 18428
subst 18415 18424 18422 18429 18432
subst 18415 18422 18416 18423 18433
subst 18415 18416 18359 18421 18434
refl 18411
law 18436
subst 18414 18410 18359 18435 18437
* 17 70
= 2869 18439
spec 6361 5 6362
spec 18440 2606 18441
subst 13742 18411 18360 18438 18442
subst 13742 18360 18357 18409 18443
refl 13740
law 18445
subst 18358 13740 18357 18444 18446
* 6337 6337
= 18448 1
subst 18449 18365 18357 18394 18396
* 64 59
* 6337 69
= 18452 18371
refl 18451
law 18454
subst 18453 59 64 18382 18455
* 1 69
= 13657 18457
refl 13738
law 18459
subst 18458 59 64 18382 18460
subst 13739 18451 18395 18456 18461
subst 13739 18395 18357 18450 18462
subst 13739 18357 13740 18447 18463
subst 13739 13740 3568 18356 18464
spec 1876 59 3486
subst 13737 13738 3568 18465 18466
mp 13670 13726 18467
spec 1876 255 3486
mp 13656 18468 18469
refl 59
law 18471
subst 13644 59 255 18470 18472
subst 6945 255 59 18473 6947
refl 3268
law 18475
subst 13643 59 255 18474 18476
= 1 4052
subst 18478 13301 13376 17453 17451
+ 13376 0
add0 13376
law 18481
= 13641 7896
refl 13302
law 18484
subst 18483 13301 13376 17453 18485
subst 13642 18480 13376 18482 18486
subst 13642 13376 13301 18479 18487
subst 13642 13301 3268 18477 18488
= 1 13641
subst 18490 13302 540 3486 18485
subst 13640 13302 3268 18489 18491
mp 8687 3486 18492
+ 540 677
= 18494 1
+ 836 17
+ 540 127
= 18497 1
+ 17 836
+ 127 540
= 18500 1
+ 17 9760
+ 127 14696
= 18503 1
+ 7006 51
= 18505 8726
= 1 3001
refl 148
law 18508
subst 18507 148 127 3486 18509
subst 18506 127 148 18510 18350
= 1 14707
= 14707 1
= 17187 1
+ 17 12334
spec 9251 12179 9257
= 17194 128
= 17193 1
+ 51 142
+ 142 18519
spec 14220 142 14226
= 17205 7006
+ 1 255
= 7006 18523
spec 15 142 3486
spec 18524 51 18525
refl 12277
law 18527
subst 18522 9261 18519 18526 18528
+ 13376 1
+ 255 7006
= 18530 18531
spec 14245 142 14246
spec 18532 51 18533
subst 18518 12277 18520 18529 18534
subst 18518 18520 12334 18521 18535
refl 12267
law 18537
subst 18517 12266 12334 18536 18538
+ 17114 1
+ 127 18530
= 18540 18541
spec 9276 12179 9277
spec 18542 51 18543
subst 18514 12267 18515 18539 18544
subst 18514 18515 12181 18516 18545
= 14707 9282
= 14706 1
+ 255 128
+ 127 7006
= 18549 18550
spec 14224 17 14225
spec 18551 142 18552
= 14706 7006
spec 18524 17 18525
refl 9753
law 18556
subst 18554 148 2270 18555 18557
subst 18548 13192 12180 18553 18558
refl 9754
law 18560
subst 18547 9753 12180 18559 18561
subst 18513 12251 12181 18546 18562
subst 18512 9754 12181 18563 18561
= 18503 128
= 14696 1
= 14696 9282
subst 18567 4060 12179 13463 18190
subst 18566 12266 12334 18536 18568
refl 18502
law 18570
subst 18565 9760 12334 18569 18571
subst 18504 18515 12181 18516 18572
subst 18504 12181 9754 18564 18573
subst 18504 9754 8705 18511 18574
= 128 18503
subst 18576 9760 836 18192 18571
subst 18501 18502 8705 18575 18577
subst 18501 8705 677 3486 18578
+ 540 1
+ 1 540
= 18580 18581
spec 15 836 3486
spec 18582 17 18583
subst 18498 18499 677 18579 18584
= 18580 18497
refl 18496
law 18587
subst 18586 17 2606 18341 18588
subst 18495 18496 677 18585 18589
mp 8689 3486 18590
+ 8705 17
+ 1 127
= 18593 3186
= 1959 3186
refl 2613
law 18596
subst 18595 2606 17 18340 18597
subst 18594 677 8705 18351 18598
+ 8726 127
= 1 18600
= 18600 1
+ 9754 17
+ 14707 127
= 18604 1
= 14700 1
= 2556 9760
subst 18607 127 148 18510 9763
subst 18606 9738 392 3486 18608
= 1 14700
= 18082 1
+ 17 12181
spec 9251 12180 9257
= 18087 128
refl 13175
law 18615
subst 18614 12251 12181 18546 18616
+ 17472 1
+ 127 18540
= 18618 18619
spec 9276 12180 9277
spec 18620 51 18621
subst 18611 13175 18612 18617 18622
subst 18611 18612 12559 18613 18623
= 14700 9282
= 14699 1
= 18098 1
= 18102 1
= 18105 128
refl 13193
law 18630
subst 18629 13192 12180 18553 18631
+ 17230 1
= 18633 18550
spec 9276 142 9277
spec 18634 2270 18635
subst 18628 13193 12558 18632 18636
= 18118 1
= 18122 18633
= 18117 1
= 18126 1
= 18129 128
refl 13216
law 18643
subst 18642 12478 142 13446 18644
= 18126 13450
spec 56 17 3486
refl 13213
law 18648
subst 18646 7041 17 18647 18649
subst 18641 13216 2270 18645 18650
* 51 128
+ 7023 55
= 18652 18653
spec 3871 17 3872
spec 18654 142 18655
subst 18640 13213 2270 18651 18656
refl 13209
law 18658
subst 18639 13205 2270 18657 18659
+ 1 18117
= 18118 18661
refl 13206
law 18663
subst 18662 13205 2270 18657 18664
subst 18638 13209 13189 18660 18665
spec 3887 2270 3893
subst 18627 13206 13189 18666 18667
subst 18627 13189 12558 18637 18668
= 18154 3885
refl 13241
law 18671
subst 18670 148 2270 18555 18672
* 1 3001
= 14699 18674
refl 9744
law 18676
subst 18675 371 3748 3829 18677
subst 18626 13241 13186 18673 18678
subst 18626 13186 12558 18669 18679
refl 9745
law 18681
subst 18625 9744 12558 18680 18682
subst 18606 13170 12559 18624 18683
subst 18610 9745 12559 18684 18682
+ 12181 17
+ 17115 127
= 18687 1
+ 12180 17
+ 51 18689
+ 17114 127
+ 51 18691
= 18692 585
= 18691 1
+ 12179 17
+ 17 18695
+ 13376 127
+ 127 18697
= 18698 128
= 18697 1
spec 18532 17 18533
subst 18700 9753 13192 18558 18701
subst 18700 13192 12180 18553 18702
refl 18696
law 18704
subst 18699 18695 12180 18703 18705
spec 18542 17 18543
subst 18694 18696 12558 18706 18707
refl 18690
law 18709
subst 18693 18689 12558 18708 18710
+ 17115 1
+ 51 18540
= 18712 18713
spec 3765 12180 3766
spec 18714 17 18715
subst 18688 18690 12559 18711 18716
= 18604 18593
refl 18603
law 18719
subst 18718 9754 12181 18563 18720
subst 18605 18686 12559 18717 18721
subst 18605 12559 9745 18685 18722
subst 18605 9745 392 18609 18723
+ 18505 127
= 18725 18604
refl 127
law 18727
subst 5214 127 148 18510 18728
subst 18726 148 127 18729 18720
subst 18602 18603 392 18724 18730
refl 18592
law 18732
subst 18601 18592 392 18731 18733
subst 7390 18592 2613 18599 18734
mp 7439 3486 18735
+ 836 392
+ 18737 51
= 59 18738
imp 18739 89
all 18740
imp 18741 89
imp 18742 3021
spec 18743 1 3486
= 1 8748
subst 18745 8726 1958 3486 14254
subst 1571 1958 8726 18746 8174
mp 8752 18744 18747
subst 5214 127 677 3486 18728
subst 1571 677 127 18749 8081
mp 815 18748 18750
intro 18751
intro 18752
gen 18753
mp 2635 18736 18754
intro 18755
mp 8691 18591 18756
intro 18757
mp 8694 18493 18758
intro 18759
mp 8697 13639 18760
intro 18761
mp 13637 13638 18762
intro 18763
intro 18764
mp 8713 3486 3486
intro 18766
intro 18767
mp 8715 3486 18768
intro 18769
dne 18770
mp 8713 18765 18771
intro 18772
mp 8712 3486 3486
intro 18774
intro 18775
mp 8715 3486 18776
intro 18777
dne 18778
mp 8712 18773 18779
intro 18780
mp 8716 18781 3486
mp 13622 3486 18782
intro 18783
gen 18784
mp 8718 3486 18785
intro 18786
dne 18787
mp 13606 3486 18788
intro 18789
gen 18790
mp 8721 13590 18791
intro 18792
dne 18793
intro 18794
imp 5311 5415
spec 18796 1 3486
= 59 18499
imp 18798 89
all 18799
imp 18800 89
= 70 150
imp 18802 89
all 18803
imp 18804 89
imp 18805 1571
imp 2487 18806
spec 2169 5 8070
spec 18807 392 18808
mp 637 18809 3486
+ 5 392
= 1 18499
= 18499 1
+ 5 9738
= 18502 1
= 9765 8705
subst 18816 17 150 9773 9286
= 1 9754
subst 18818 9749 12177 12312 12310
= 18502 25
refl 18814
law 18821
subst 18820 9738 12253 12538 18822
subst 18815 12254 12177 12263 18823
subst 18815 12177 9749 18819 18824
subst 18815 9749 8733 18817 18825
= 25 18502
refl 392
law 18828
subst 7644 392 9738 9764 18829
subst 18827 9738 392 18830 18822
subst 18813 18814 8733 18826 18831
refl 18811
law 18833
subst 18812 18811 8733 18832 18834
subst 1571 8733 18811 18835 3486
mp 18801 18810 18836
mp 5270 18797 18837
+ 8733 5
= 18592 1
+ 9749 5
= 18603 1
= 2556 9738
subst 18843 17 150 9773 13277
subst 13168 8349 255 3486 18844
= 1 9745
subst 18846 9742 12556 13256 13254
+ 12177 5
= 18686 1
+ 12176 5
+ 51 18850
= 18690 585
= 18689 1
+ 12175 5
+ 5 18854
= 18696 25
= 18695 1
spec 12284 5 12285
subst 18857 9748 12301 12307 18858
subst 18857 12301 12176 12302 18859
refl 18855
law 18861
subst 18856 18854 12176 18860 18862
spec 12294 5 12295
subst 18853 18855 12555 18863 18864
refl 18851
law 18866
subst 18852 18850 12555 18865 18867
+ 12181 1
+ 51 12292
= 18869 18870
spec 3765 12176 3766
spec 18871 5 18872
subst 18849 18851 12556 18868 18873
= 18603 42
refl 18841
law 18876
subst 18875 9749 12177 12312 18877
subst 18842 18848 12556 18874 18878
subst 18842 12556 9742 18847 18879
subst 18842 9742 255 18845 18880
+ 9765 17
= 18882 18603
subst 18883 150 17 13271 18877
subst 18840 18841 255 18881 18884
= 70 8726
imp 18886 89
all 18887
imp 18888 89
+ 8726 5
= 70 18890
imp 18891 89
all 18892
imp 18893 89
imp 1571 18894
imp 18889 18895
spec 2879 8733 8226
spec 18896 5 18897
mp 8709 18898 3486
mp 637 18899 3486
subst 1571 18839 255 18885 18900
mp 2785 18838 18901
intro 18902
intro 18903
gen 18904
mp 8711 18795 18905
mp 8703 3486 18906
intro 18907
gen 18908
mp 122 8686 18909
intro 18910
dne 18911
intro 18912
= 6938 2606
all 18796
imp 18915 5704
imp 18914 18916
imp 7773 2635
imp 7771 18918
all 18919
spec 3191 255 3486
spec 18920 142 18921
spec 18917 127 18922
mp 8674 18923 3486
mp 5273 18924 3486
mp 3023 18913 18925
intro 18926
mp 2013 3486 3486
mp 3168 18928 3486
intro 18929
mp 8303 18927 18930
mp 8321 3486 18931
intro 18932
gen 18933
mp 3170 3486 18934
intro 18935
dne 18936
intro 18937
mp 3171 3486 3486
intro 18939
intro 18940
mp 3173 3486 18941
intro 18942
dne 18943
mp 3171 18938 18944
intro 18945
intro 18928
intro 18947
mp 3173 3486 18948
intro 18949
dne 18950
mp 2013 18946 18951
intro 18952
mp 3175 3486 3486
intro 18954
intro 18955
mp 3177 3486 18956
intro 18957
dne 18958
mp 2121 18959 7946
mp 3174 18953 18960
intro 18961
mp 8303 18962 18930
mp 8301 3486 18963
intro 18964
gen 18965
mp 3170 3486 18966
intro 18967
dne 18968
intro 18969
mp 3171 18970 18944
intro 18971
mp 2013 18972 18951
intro 18973
mp 3174 18974 18960
intro 18975
mp 3244 7908 3486
intro 18977
mp 8287 18976 18978
mp 8285 3486 18979
intro 18980
gen 18981
mp 3246 3486 18982
intro 18983
dne 18984
intro 18985
mp 3247 3486 3486
intro 18987
intro 18988
mp 3249 3486 18989
intro 18990
dne 18991
mp 3247 18986 18992
intro 18993
mp 3249 3486 7928
intro 18995
dne 18996
mp 2121 18994 18997
intro 18998
mp 3251 3486 3486
intro 19000
intro 19001
mp 3253 3486 19002
intro 19003
dne 19004
mp 2121 19005 7946
mp 3250 18999 19006
intro 19007
imp 7589 441
imp 5408 19009
imp 5299 19010
imp 3020 19011
= 6937 677
imp 5263 2534
imp 5430 19014
imp 19013 19015
all 19016
+ 3576 1958
= 19018 677
= 0 392
imp 2116 19020
= 2946 836
imp 19022 89
all 19023
imp 19024 89
imp 19025 89
imp 2121 19026
imp 19027 89
imp 2121 19028
imp 19029 89
imp 19021 19030
imp 19031 89
imp 19032 3179
imp 19019 19033
all 19034
all 19035
spec 3184 127 3486
spec 19036 17 19037
spec 19017 5 19038
spec 19012 1 19039
mp 3152 19040 3486
mp 3165 19041 3486
mp 3178 19042 3486
mp 2138 19043 3486
subst 7589 1 51 19044 3486
mp 3267 3486 19045
intro 19046
gen 19047
mp 5930 5932 19048
intro 19049
dne 19050
mp 2931 19008 19051
intro 19052
intro 19053
intro 19054
intro 19055
gen 19056
gen 19057
gen 19058
mp 3293 8272 19059
intro 19060
imp 633 2233
imp 136 19062
spec 229 5 3486
spec 19063 1 19064
= 8083 142
imp 19066 89
all 19067
imp 19068 89
= 1869 142
imp 19070 89
all 19071
imp 19072 89
= 254 1863
imp 19074 89
all 19075
imp 19076 89
imp 19077 89
imp 19073 19078
imp 19079 89
imp 19080 136
imp 19069 19081
= 1959 255
imp 19083 89
all 19084
imp 19085 89
= 1869 255
imp 19087 89
all 19088
imp 19089 89
= 471 1863
imp 19091 89
all 19092
imp 19093 89
imp 19094 89
imp 19090 19095
imp 19096 89
imp 19097 123
imp 19086 19098
all 19099
spec 1978 17 3486
spec 19100 5 19101
spec 19082 1 19102
mp 1963 3486 3486
intro 19104
intro 19105
mp 3235 3486 19106
intro 19107
dne 19108
mp 1963 19103 19109
mp 1974 19110 3486
mp 123 19065 19111
= 1959 142
imp 19113 89
all 19114
imp 19115 89
imp 19080 123
imp 19116 19117
spec 19100 1 19101
spec 19118 5 19119
mp 1967 3486 3486
intro 19121
intro 19122
mp 1973 3486 19123
intro 19124
dne 19125
mp 1967 19120 19126
mp 3236 19127 3486
mp 219 19112 19128
intro 19129
intro 19130
gen 19131
gen 19132
gen 19133
mp 3241 19061 19134
intro 19135
imp 249 3227
all 19137
all 19138
imp 4968 3227
spec 19138 208 3486
spec 19140 1 19141
mp 4964 19142 4972
gen 19143
intro 19144
all 19140
imp 19138 19146
all 19147
imp 4982 3227
all 19149
ind 19138
mp 19150 19151 5010
imp 5582 89
imp 815 89
imp 1791 19154
imp 19155 89
imp 19156 89
all 19157
spec 2030 17 3486
mp 19153 19159 3486
imp 6830 89
= 392 2606
imp 19162 89
imp 6140 19163
imp 19164 89
imp 19165 89
all 19166
imp 19167 89
imp 19168 89
all 19169
imp 19170 89
= 836 2606
imp 19172 89
imp 6154 19173
imp 19174 89
imp 19175 89
all 19176
imp 19177 89
imp 19178 89
all 19179
imp 19180 89
= 17 677
imp 19182 19173
imp 19183 89
imp 19184 89
all 19185
imp 19186 89
imp 19187 89
all 19188
= 13458 677
imp 637 5415
all 19191
= 393 2606
= 127 677
= 540 2606
imp 19195 89
imp 19194 19196
imp 19197 89
imp 19198 89
all 19199
imp 19200 89
imp 19201 89
all 19202
imp 19203 89
imp 19193 19204
imp 5984 19205
imp 5936 3227
spec 19207 1 3486
= 128 836
imp 19209 89
all 19210
imp 19211 89
imp 878 201
imp 2724 19213
spec 4999 17 5000
spec 19214 392 19215
= 7 6341
imp 19217 89
all 19218
imp 19219 89
= 372 142
imp 19221 89
all 19222
imp 19223 89
= 372 255
imp 19225 89
all 19226
imp 19227 89
s 7041
+ 19229 1
= 19230 2271
imp 19231 89
all 19232
imp 19233 89
imp 123 19234
imp 594 19235
imp 19228 19236
= 372 392
imp 19238 89
all 19239
imp 19240 89
= 19230 2428
imp 19242 89
all 19243
imp 19244 89
imp 123 19245
imp 594 19246
imp 19241 19247
all 19248
= 372 127
imp 19250 89
all 19251
imp 19252 89
= 19230 163
imp 19254 89
all 19255
imp 19256 89
imp 123 19257
imp 594 19258
imp 19253 19259
all 19260
all 19261
spec 1943 51 3486
spec 19262 127 19263
spec 19249 1 19264
spec 19237 1 19265
imp 1784 5214
imp 705 19267
all 19268
imp 19269 89
imp 19224 19270
mp 19224 3486 3486
intro 19272
intro 19273
mp 19271 3486 19274
intro 19275
dne 19276
mp 19224 19266 19277
spec 7068 1 7069
mp 112 19279 5004
= 2217 1
* 127 607
* 142 2189
= 19283 1
* 127 0
* 127 19285
* 142 0
* 142 19287
= 19288 1
mul0 127
law 19290
= 19288 2191
refl 19286
law 19293
subst 19292 19285 0 19291 19294
subst 19289 19285 0 19291 19295
* 142 2191
= 19297 19288
subst 19298 0 1 7336 19294
subst 19284 19286 0 19296 19299
= 2191 19283
= 1 2189
refl 607
law 19303
subst 19302 607 17 3486 19304
subst 2079 17 607 19305 4628
refl 19282
law 19307
subst 19301 607 17 19306 19308
subst 19281 19282 0 19300 19309
= 1 2217
refl 686
law 19312
subst 19311 686 392 3486 19313
subst 7390 686 0 19310 19314
mp 3574 3486 19315
intro 19316
subst 206 0 1 3486 7074
mp 206 19317 19318
intro 19319
mp 6180 19280 19320
mp 598 19278 19321
spec 107 1 3486
mp 107 19322 19323
subst 19220 55 1 7875 19324
subst 201 607 17 3486 19325
mp 756 19216 19326
+ 7023 1
= 19328 2217
imp 19329 89
all 19330
imp 19331 89
= 128 7023
imp 19333 89
all 19334
imp 19335 89
= 143 12478
imp 19337 89
all 19338
imp 19339 89
+ 12478 1
= 19341 5
imp 19342 89
all 19343
imp 19344 89
imp 19345 878
imp 19340 19346
= 7006 17
imp 19348 89
all 19349
imp 19350 89
imp 123 7010
imp 19351 19352
all 19353
spec 140 17 3486
spec 19354 7041 19355
spec 19347 686 19356
= 17 7041
imp 4276 878
spec 125 17 3486
spec 19359 7041 19360
= 1 7023
refl 7041
law 19363
subst 19362 7041 17 18647 19364
mp 19358 19361 19365
mp 19336 19357 19366
+ 2217 1
= 19368 2217
imp 19369 89
all 19370
imp 19371 89
= 19341 6229
imp 19373 89
all 19374
imp 19375 89
+ 6229 1
= 19377 5
imp 19378 89
all 19379
imp 19380 89
imp 19381 19345
imp 19376 19382
= 7030 17
imp 19384 89
all 19385
imp 19386 89
= 7030 5
imp 19388 89
all 19389
imp 19390 89
imp 123 19391
imp 19387 19392
all 19393
spec 140 7041 3486
spec 19394 686 19395
spec 19383 686 19396
= 128 127
imp 19398 89
all 19399
imp 19400 89
= 19341 2271
imp 19402 89
all 19403
imp 19404 89
imp 878 19405
imp 2402 19406
spec 7049 17 7059
spec 19407 17 19408
imp 1783 598
imp 2121 19410
imp 123 598
imp 594 19412
all 19413
spec 140 51 3486
spec 19414 371 19415
spec 19411 127 19416
spec 117 51 3486
mp 2121 19417 19418
mp 19224 19419 19277
mp 697 19409 19420
spec 107 17 3486
mp 19401 19421 19422
mp 19332 19397 19423
= 686 686
imp 19281 19381
spec 125 686 3486
spec 19426 686 19427
mp 19425 19428 19313
mp 19372 19424 19429
mp 19332 19367 19430
subst 878 686 392 3486 19431
mp 19212 19327 19432
mp 5048 19208 19433
spec 3226 255 19434
spec 19206 5 19435
= 70 540
imp 19437 89
all 19438
imp 19439 89
imp 5992 2633
all 19441
imp 19442 2635
imp 19440 19443
spec 3210 1 3486
spec 3209 392 19445
spec 19444 255 19446
* 1 1227
= 19448 392
spec 5268 1227 3486
* 5 3018
= 19451 1
= 2191 2217
subst 19453 17 607 19305 19313
subst 19284 686 392 3486 19454
= 1 19283
* 127 1416
* 5 142
* 142 19458
= 19459 1
* 1416 127
* 19458 1
* 5 2191
= 19462 19463
spec 85 127 18374
spec 19464 127 19465
* 607 127
* 2189 142
= 19468 9202
spec 9203 1 9204
refl 19467
law 19471
subst 19469 607 1416 19470 19472
= 1 19468
* 2189 1
= 19475 6129
* 2271 1
* 255 59
= 19477 19478
all 19479
spec 86 127 3486
spec 19480 1 19481
spec 19476 127 19482
subst 19474 19467 19457 19483 19472
subst 19460 19467 19461 19473 19484
subst 19460 19461 19448 19466 19485
= 19283 2191
subst 19487 607 1416 19470 19308
subst 19284 19457 19448 19486 19488
subst 19456 19282 19448 19489 19308
subst 19452 19282 392 19455 19490
mp 19449 19450 19491
intro 19492
mp 5270 19447 19493
mp 18915 19494 3486
mp 19192 19436 19495
= 142 208
imp 19497 89
all 19498
spec 213 127 3486
spec 6181 127 6182
imp 598 598
imp 7597 19502
spec 19414 51 19415
spec 19503 127 19504
mp 7597 19505 7602
mp 697 19506 19420
mp 697 19501 19507
subst 5214 127 0 3486 18728
mp 3153 19508 19509
intro 19510
mp 450 19500 19511
= 393 1958
* 393 208
* 1958 208
= 19514 19515
* 17 836
* 19517 208
* 1227 208
= 19518 19519
= 19517 1227
imp 19520 19521
* 127 540
* 19523 208
= 19524 236
= 19523 5
imp 19525 19526
all 19527
spec 244 393 3486
spec 19528 1958 19529
spec 19522 1 19530
* 19517 1
* 1227 1
= 19532 19533
* 19517 255
= 19535 1
* 2189 392
* 1958 142
* 6341 836
= 19539 1
= 6294 1
* 142 1958
* 255 1227
= 19543 1
* 17 2800
* 1227 255
= 1 19546
= 19533 19282
all 19476
spec 86 17 3486
spec 19549 17 19550
spec 19548 142 19551
refl 19538
law 19553
subst 19547 19538 19545 19552 19554
* 17 161
* 127 1485
= 19557 607
spec 14183 17 14184
refl 19556
law 19560
subst 19558 161 2800 19559 19561
* 2800 17
* 127 2274
= 8990 19564
spec 19549 142 19550
spec 19565 17 19566
* 161 17
* 1485 127
= 19569 1416
refl 19568
law 19571
subst 19570 161 2800 19559 19572
= 1 19569
* 1485 1
* 255 607
= 19575 19576
* 2428 1
* 392 59
= 19578 19579
all 19580
spec 86 142 3486
spec 19581 17 19582
spec 19577 17 19583
subst 19574 19568 19542 19584 19572
subst 19544 19568 19563 19573 19585
subst 19544 19563 19556 19567 19586
subst 19544 19556 19545 19562 19587
subst 19544 19545 19538 19555 19588
= 255 208
imp 19590 89
all 19591
spec 213 142 3486
spec 6181 142 6182
spec 19503 142 19504
mp 7597 19595 7602
spec 19411 142 19416
mp 2121 19597 19418
imp 1784 5358
imp 2785 19599
all 19600
imp 19601 89
imp 19228 19602
mp 19228 3486 3486
intro 19604
intro 19605
mp 19603 3486 19606
intro 19607
dne 19608
mp 19228 19598 19609
mp 2402 19596 19610
mp 2402 19594 19611
subst 5358 142 0 3486 6557
mp 5287 19612 19613
intro 19614
mp 448 19593 19615
= 6294 19543
* 6294 208
* 19543 208
= 19618 19619
* 255 540
* 19621 208
* 392 3018
* 19623 208
= 19622 19624
= 19621 19623
imp 19625 19626
* 392 496
* 19628 208
= 19629 236
= 19628 5
imp 19630 19631
all 19632
spec 244 6294 3486
spec 19633 19543 19634
spec 19627 1 19635
* 19621 1
* 19623 1
= 19637 19638
* 19621 392
= 19640 1
* 6229 836
* 19543 255
* 6231 540
= 19644 1
* 540 836
* 496 540
= 19647 1
= 3585 1
* 1485 1485
* 1532 1532
= 19651 1
* 127 3568
* 127 19653
* 19623 392
= 1 19655
= 19655 1
* 127 1037
* 19658 255
* 142 13783
* 19660 392
= 19661 1
* 1037 255
* 127 19663
* 13783 392
* 142 19665
= 19666 2191
* 142 2430
= 13943 19668
spec 19480 255 19481
spec 19669 255 19670
refl 19664
law 19672
subst 19667 19663 19653 19671 19673
* 19660 1
* 142 13943
= 19675 19676
spec 19480 1037 19481
spec 19677 255 19678
subst 19662 19664 19654 19674 19679
= 19655 6346
= 19623 1
* 142 1532
= 19683 2191
refl 19557
law 19685
subst 19684 1485 1037 14177 19686
* 1037 127
spec 19669 127 19670
* 1532 142
= 19690 9202
refl 19569
law 19692
subst 19691 1485 1037 14177 19693
= 1 19690
* 1532 1
* 392 2191
= 19696 19697
spec 6381 127 6382
spec 19698 127 19699
subst 19695 19569 19543 19700 19693
subst 19682 19569 19688 19694 19701
subst 19682 19688 19557 19689 19702
subst 19682 19557 19658 19687 19703
refl 19643
law 19705
subst 19681 19543 19658 19704 19706
subst 19657 19659 19654 19680 19707
subst 19656 19643 19654 19708 19706
* 1037 1037
* 13783 13783
= 19711 1
* 255 1037
* 127 19713
* 392 13783
* 142 19715
= 19716 2191
= 19715 1
* 1485 255
* 1532 392
= 19720 6346
refl 19719
law 19722
subst 19721 1485 1037 14177 19723
= 1 19720
spec 19698 255 19699
subst 19725 19719 19713 19726 19723
subst 19718 19719 19663 19724 19727
subst 19718 19663 19653 19671 19728
refl 19714
law 19730
subst 19717 19713 19653 19729 19731
spec 19669 1037 19670
subst 19712 19714 19654 19732 19733
* 1037 1485
* 13783 1532
= 19736 13943
refl 19735
law 19738
subst 19737 1485 1037 14177 19739
* 1 1532
= 19651 19741
refl 19650
law 19743
subst 19742 1485 1037 14177 19744
subst 19652 19735 19710 19740 19745
subst 19652 19710 19654 19734 19746
subst 19652 19654 19643 19709 19747
= 2606 19651
= 1 1532
refl 1485
law 19751
subst 19750 1485 392 3486 19752
subst 7644 392 1485 19753 18829
subst 19749 1485 392 19754 19744
subst 19649 19650 19643 19748 19755
subst 19648 3576 19643 19756 3486
* 1 540
= 19758 19647
= 1 6231
refl 6229
law 19761
subst 19760 6229 540 3486 19762
refl 19646
law 19764
subst 19759 540 6229 19763 19765
subst 19645 19646 19643 19757 19766
* 142 13946
= 1 19644
* 13782 836
* 255 2430
= 14027 19771
spec 19581 255 19582
spec 19772 836 19773
= 19644 19758
spec 6347 142 6348
refl 19642
law 19777
subst 19775 6229 13782 19776 19778
subst 19645 19770 19768 19774 19779
subst 19769 19642 19768 19780 19778
* 836 255
* 142 19782
* 255 1524
= 19784 2274
= 6612 19758
spec 66 836 3486
spec 19786 255 19787
refl 19783
law 19789
subst 19785 19782 13946 19788 19790
* 255 6612
= 19637 19792
spec 19581 836 19582
spec 19793 255 19794
subst 19641 19783 19768 19791 19795
subst 19641 19768 19642 19781 19796
subst 19641 19642 19643 19767 19797
subst 19639 255 208 3486 19798
mp 19620 19636 19799
mp 19617 3486 19800
intro 19801
gen 19802
mp 19592 19616 19803
intro 19804
dne 19805
subst 19541 19542 19538 19589 19806
= 6668 6294
= 1 6341
refl 2189
law 19810
subst 19809 2189 127 3486 19811
refl 6249
law 19813
subst 19808 127 2189 19812 19814
subst 19540 6249 19538 19807 19815
* 5 13783
= 1 19539
* 19458 392
* 2795 1
* 17 2274
= 19820 19821
spec 6361 142 6362
spec 19822 392 19823
= 19539 6668
spec 14183 5 14184
refl 19537
law 19827
subst 19825 2189 19458 19826 19828
subst 19540 19819 19817 19824 19829
subst 19818 19537 19817 19830 19828
* 5 1532
* 17 19782
= 19833 70
= 6493 6668
spec 66 392 3486
spec 19835 142 19836
refl 19832
law 19838
subst 19834 1532 13783 19837 19839
* 17 6493
= 19532 19841
spec 6361 392 6362
spec 19842 142 19843
subst 19536 19832 19817 19840 19844
subst 19536 19817 19537 19831 19845
subst 19536 19537 19538 19816 19846
subst 19534 142 208 3486 19847
mp 19516 19531 19848
mp 19513 3486 19849
intro 19850
gen 19851
mp 19499 19512 19852
intro 19853
dne 19854
mp 19190 19496 19855
= 496 677
imp 19857 19196
imp 19858 89
imp 19859 89
all 19860
imp 19861 89
imp 19862 89
all 19863
imp 19864 89
= 451 677
= 496 2606
imp 19867 89
imp 19866 19868
imp 19869 89
imp 19870 89
all 19871
imp 19872 89
imp 19873 89
all 19874
imp 19875 89
* 6366 6366
= 496 19877
imp 19878 19196
imp 19879 89
imp 19880 89
all 19881
imp 19882 89
spec 19874 2271 3486
* 2271 2271
= 540 19885
imp 19886 19173
imp 19887 89
spec 19881 1 3486
= 6231 1
* 255 6341
* 392 6343
= 19892 1
* 255 677
* 255 19894
* 392 1958
* 392 19896
= 19897 1
* 5 3568
* 5 19899
= 1 19877
= 19877 1
* 1072 1072
* 6354 6354
= 19904 1
* 255 1072
* 5 19906
* 392 6354
* 17 19908
= 19909 70
= 19908 1
* 1072 255
spec 6357 255 6363
* 2271 255
* 6366 392
= 19915 6346
refl 19914
law 19917
subst 19916 2271 1072 6369 19918
= 1 19915
spec 6376 255 6383
subst 19920 19914 19906 19921 19918
subst 19911 19914 19912 19919 19922
subst 19911 19912 19899 19913 19923
refl 19907
law 19925
subst 19910 19906 19899 19924 19926
spec 6357 1072 6363
subst 19905 19907 19900 19927 19928
* 1072 2271
* 6354 6366
= 19931 6355
refl 19930
law 19933
subst 19932 2271 1072 6369 19934
* 1 6366
= 19877 19936
refl 19885
law 19938
subst 19937 2271 1072 6369 19939
subst 19902 19930 19903 19935 19940
subst 19902 19903 19900 19929 19941
subst 19901 19885 19900 19942 19939
* 5 1072
* 255 19944
* 17 6354
* 392 19946
= 19947 1
* 2271 1072
* 6366 6354
* 1 6354
= 19950 19951
refl 19949
law 19953
subst 19952 2271 1072 6369 19954
= 1 19950
spec 6376 1072 6383
subst 19956 19949 19945 19957 19954
subst 19948 19949 19903 19955 19958
subst 19948 19903 19907 19928 19959
subst 19948 19907 19900 19927 19960
= 19897 2430
= 19896 1
* 5 2271
* 17 6366
= 19965 70
refl 19964
law 19967
subst 19966 2271 1072 6369 19968
* 1072 5
spec 6357 5 6363
* 2271 5
* 6366 17
= 19973 8480
refl 19972
law 19975
subst 19974 2271 1072 6369 19976
= 1 19973
spec 6376 5 6383
subst 19978 19972 19894 19979 19976
subst 19963 19972 19970 19977 19980
subst 19963 19970 19964 19971 19981
subst 19963 19964 19944 19969 19982
refl 19895
law 19984
subst 19962 19894 19944 19983 19985
subst 19898 19945 19900 19961 19986
subst 19898 19900 19885 19943 19987
* 392 2430
= 19989 19897
subst 2079 17 677 3486 4628
subst 19990 677 17 19991 19985
subst 19893 19895 19885 19988 19992
= 2430 19892
= 1 6343
refl 6341
law 19996
subst 19995 6341 142 3486 19997
subst 5358 142 6341 19998 6557
refl 19891
law 20000
subst 19994 6341 142 19999 20001
subst 19890 19891 19885 19993 20002
subst 13640 6229 19885 20003 19763
mp 19886 3486 20004
mp 19172 20005 3486
intro 20006
mp 19888 19889 20007
intro 20008
mp 19883 19884 20009
intro 20010
intro 20011
mp 19172 3486 3486
intro 20013
intro 20014
mp 19183 3486 20015
intro 20016
dne 20017
mp 19172 20012 20018
intro 20019
mp 19182 3486 3486
intro 20021
intro 20022
mp 19183 3486 20023
intro 20024
dne 20025
mp 19182 20020 20026
intro 20027
mp 19184 20028 3486
mp 19876 3486 20029
intro 20030
gen 20031
mp 19186 3486 20032
intro 20033
dne 20034
mp 19865 3486 20035
intro 20036
gen 20037
mp 19189 19856 20038
intro 20039
dne 20040
mp 19181 3486 20041
intro 20042
gen 20043
mp 610 3486 20044
intro 20045
dne 20046
intro 20047
= 607 2795
imp 20049 89
all 20050
imp 20051 89
imp 611 89
spec 7981 17 7982
imp 1784 2079
imp 815 20055
all 20056
imp 20057 89
imp 19253 20058
mp 19253 3486 3486
intro 20060
intro 20061
mp 20059 3486 20062
intro 20063
dne 20064
mp 19253 20054 20065
subst 2079 17 51 3486 4628
mp 3166 20066 20067
intro 20068
= 607 392
imp 20070 89
all 20071
imp 20072 89
spec 5272 17 3486
mp 20073 20074 3486
mp 2777 20075 3486
mp 5582 20069 20076
intro 20077
imp 20052 2777
imp 2777 20052
imp 20080 89
imp 20079 20081
= 59 6249
imp 20083 89
all 20084
imp 20085 89
imp 20086 2785
imp 2785 20086
imp 20088 89
imp 20087 20089
imp 20090 89
imp 2859 20091
spec 8132 142 8133
spec 20092 17 20093
mp 19269 3486 3486
intro 20095
intro 20096
mp 19271 3486 20097
intro 20098
dne 20099
spec 19268 1 20100
mp 815 20101 3486
mp 1784 20102 3486
subst 815 1 127 20103 3486
mp 2689 3486 20104
intro 20105
dne 20106
intro 20107
intro 20108
gen 20109
mp 2890 20094 20110
mp 20079 3486 3486
intro 20112
intro 20113
mp 20082 20111 20114
intro 20115
dne 20116
mp 20052 20117 3486
mp 2777 20078 20118
intro 20119
dne 20120
mp 611 3486 20121
intro 20122
mp 611 3486 3486
intro 20124
mp 20053 20123 20125
intro 20126
dne 20127
intro 20128
* 17 2606
= 20130 19458
spec 20050 2606 3486
= 1 2795
= 127 208
imp 20134 89
all 20135
spec 213 17 3486
spec 6181 17 6182
spec 19503 17 19504
mp 7597 20139 7602
spec 19411 17 19416
mp 2121 20141 19418
mp 19253 20142 20065
mp 811 20140 20143
mp 811 20138 20144
subst 2079 17 0 3486 4628
mp 3242 20145 20146
intro 20147
mp 2620 20137 20148
* 127 677
= 2795 20150
* 2795 208
* 20150 208
= 20152 20153
* 6249 208
* 19542 208
= 20155 20156
= 6249 19542
imp 20157 20158
= 19618 236
= 6294 5
imp 20160 20161
all 20162
spec 244 2795 3486
spec 20163 20150 20164
spec 20159 1 20165
* 6249 1
* 19542 1
= 20167 20168
* 6249 142
= 20170 1
* 686 255
* 20150 127
* 2217 392
= 20174 1
* 836 392
= 20176 1
* 163 163
* 161 161
= 20179 1
* 5 1227
* 5 20181
* 19542 142
= 1 20183
= 20183 1
* 5 8802
* 20186 127
* 19545 142
= 20188 1
* 8802 127
* 5 20190
* 2800 142
* 17 20192
= 20193 70
* 17 2191
= 8985 20195
spec 6361 127 6362
spec 20196 127 20197
refl 20191
law 20199
subst 20194 20190 20181 20198 20200
* 19545 1
* 17 8985
= 20202 20203
spec 6361 8802 6362
spec 20204 127 20205
subst 20189 20191 20182 20201 20206
= 20183 9202
= 19542 1
* 5 163
= 19556 70
refl 20210
law 20212
subst 20211 163 8802 9205 20213
* 8802 5
spec 20196 5 20197
* 163 5
= 19568 8480
refl 20217
law 20219
subst 20218 163 8802 9205 20220
= 1 19568
* 161 1
* 142 70
= 20223 20224
spec 19480 5 19481
spec 20225 5 20226
subst 20222 20217 20150 20227 20220
subst 20209 20217 20215 20221 20228
subst 20209 20215 20210 20216 20229
subst 20209 20210 20186 20214 20230
refl 20173
law 20232
subst 20208 20150 20186 20231 20233
subst 20185 20187 20182 20207 20234
subst 20184 20173 20182 20235 20233
* 8802 8802
* 2800 2800
= 20238 1
* 127 8802
* 5 20240
* 142 2800
* 17 20242
= 20243 70
= 20242 1
* 163 127
* 161 142
= 20247 9202
refl 20246
law 20249
subst 20248 163 8802 9205 20250
= 1 20247
spec 20225 127 20226
subst 20252 20246 20240 20253 20250
subst 20245 20246 20190 20251 20254
subst 20245 20190 20181 20198 20255
refl 20241
law 20257
subst 20244 20240 20181 20256 20258
spec 20196 8802 20197
subst 20239 20241 20182 20259 20260
* 8802 163
* 2800 161
= 20263 8985
refl 20262
law 20265
subst 20264 163 8802 9205 20266
* 1 161
= 20179 20268
refl 20178
law 20270
subst 20269 163 8802 9205 20271
subst 20180 20262 20237 20267 20272
subst 20180 20237 20182 20261 20273
subst 20180 20182 20173 20236 20274
= 2606 20179
= 1 161
refl 163
law 20278
subst 20277 163 142 3486 20279
subst 5358 142 163 20280 6557
subst 20276 163 142 20281 20271
subst 7788 20178 20173 20275 20282
subst 20177 3018 20173 20283 3486
= 6346 20176
refl 6231
law 20286
subst 20285 392 686 19314 20287
subst 20175 6231 20173 20284 20288
* 17 1037
= 1 20174
* 2805 255
* 127 2191
= 9068 20293
spec 19549 127 19550
spec 20294 255 20295
= 20174 6346
spec 9203 17 9204
refl 20172
law 20299
subst 20297 686 2805 20298 20300
subst 20175 20292 20290 20296 20301
subst 20291 20172 20290 20302 20300
* 17 1485
* 127 1532
= 20305 607
refl 20304
law 20307
subst 20306 1485 1037 14177 20308
* 127 2430
= 20167 20310
spec 19549 255 19550
spec 20311 127 20312
subst 20171 20304 20290 20309 20313
subst 20171 20290 20172 20303 20314
subst 20171 20172 20173 20289 20315
subst 20169 127 208 3486 20316
mp 20154 20166 20317
mp 20151 3486 20318
intro 20319
gen 20320
mp 20136 20149 20321
intro 20322
dne 20323
refl 19458
law 20325
subst 20133 19458 20130 20324 20326
mp 20131 20132 20327
intro 20328
mp 20052 20129 20329
mp 611 20048 20330
mp 19171 3486 20331
intro 20332
gen 20333
mp 2486 3486 20334
intro 20335
dne 20336
intro 20337
imp 2487 89
imp 8062 2487
imp 2487 8062
imp 20341 89
imp 20340 20342
all 8209
spec 8010 5 8025
mp 20057 3486 3486
intro 20346
intro 20347
mp 20059 3486 20348
intro 20349
dne 20350
spec 20056 1 20351
mp 749 20352 3486
mp 1784 20353 3486
subst 705 1 17 20354 3486
mp 2781 3486 20355
intro 20356
dne 20357
intro 20358
intro 20359
gen 20360
mp 20344 20345 20361
mp 20340 3486 3486
intro 20363
intro 20364
mp 20343 20362 20365
intro 20366
dne 20367
mp 8062 20368 3486
mp 2487 3486 20369
intro 20370
mp 2487 3486 3486
intro 20372
mp 20339 20371 20373
intro 20374
dne 20375
intro 20376
= 607 2428
imp 20378 89
all 20379
imp 20380 89
imp 20073 20381
= 2191 17
imp 20383 89
all 20384
imp 20385 89
= 2191 69
imp 20387 89
all 20388
imp 20389 89
imp 20386 20390
all 20391
spec 618 5 3486
spec 20392 142 20393
spec 20382 127 20394
mp 8232 20395 3486
subst 1837 2217 1958 3486 20396
mp 8062 20377 20397
mp 2487 20338 20398
mp 6840 3486 20399
intro 20400
gen 20401
mp 814 3486 20402
intro 20403
dne 20404
intro 20405
mp 815 3486 3486
intro 20407
intro 20408
mp 19155 3486 20409
intro 20410
dne 20411
mp 815 20406 20412
intro 20413
mp 19155 3486 3537
intro 20415
dne 20416
mp 1791 20414 20417
intro 20418
mp 19156 20419 3486
mp 19161 3486 20420
intro 20421
gen 20422
mp 19158 19160 20423
intro 20424
dne 20425
mp 3223 3486 20426
intro 20427
= 127 1849
imp 20429 8714
imp 20430 89
imp 20431 89
all 20432
imp 20433 89
spec 3221 51 3486
= 17 1849
= 5 2606
imp 20437 89
imp 20436 20438
imp 20439 89
spec 20432 1 3486
= 1 1849
refl 1849
law 20443
subst 20442 1849 51 3855 20444
subst 4276 51 1849 20445 3486
mp 20436 3486 20446
= 17 8480
= 1 7041
refl 373
law 20450
subst 20449 373 5 8468 20451
subst 20448 51 17 20067 20452
subst 2233 69 2606 3486 20453
mp 20437 20447 20454
intro 20455
mp 20440 20441 20456
intro 20457
mp 20434 20435 20458
intro 20459
mp 3223 3486 20460
intro 20461
mp 19153 20428 20462
intro 20463
dne 20464
mp 3223 3486 20465
intro 20466
= 127 1843
imp 20468 8714
imp 20469 89
imp 20470 89
all 20471
imp 20472 89
spec 3221 0 3486
= 17 1843
= 5 1849
imp 20476 89
imp 20475 20477
imp 20478 89
spec 20471 51 3486
= 1 1843
subst 20481 1843 0 7332 7338
subst 4276 0 1843 20482 3486
mp 20475 3486 20483
= 70 17
imp 20485 89
all 20486
imp 20487 89
spec 2889 5 3486
spec 102 5 3486
subst 1837 0 17 20146 20490
mp 2487 20489 20491
spec 92 5 3486
mp 20488 20492 20493
subst 2233 51 1849 20445 20494
mp 20476 20484 20495
intro 20496
mp 20479 20480 20497
intro 20498
mp 20473 20474 20499
intro 20500
mp 3223 3486 20501
intro 20502
mp 2620 20467 20503
intro 20504
dne 20505
intro 20506
intro 20507
gen 20508
gen 20509
intro 20510
imp 2051 3227
spec 20512 1 3486
mp 756 20513 5146
intro 20514
gen 20515
mp 19138 20511 20516
intro 20517
gen 20518
intro 20519
gen 20520
mp 19148 19152 20521
mp 19139 19145 20522
mp 3228 19136 20523
intro 20524
= 2274 5
imp 20526 89
all 20527
imp 20528 89
imp 20529 1571
imp 8232 20530
spec 1841 1 3486
spec 1840 127 20532
spec 20531 17 20533
mp 815 20534 3486
mp 2689 20535 3486
mp 749 7994 20536
mp 637 20537 3486
intro 20538
intro 20539
gen 20540
intro 20541
intro 20542
gen 20543
gen 20544
gen 20545
mp 3211 20525 20546
intro 20547
+ 253 17
+ 20549 1
= 20550 150
imp 20551 89
all 20552
imp 20553 89
= 3194 20549
imp 20555 89
all 20556
imp 20557 89
s 3001
+ 20559 1
+ 256 127
= 20560 20561
imp 20562 89
all 20563
imp 20564 89
+ 20561 1
= 20566 5
imp 20567 89
all 20568
imp 20569 89
= 20560 5
imp 20571 89
all 20572
imp 20573 89
imp 20570 20574
imp 20565 20575
+ 1489 1
= 20577 17
imp 20578 89
all 20579
imp 20580 89
= 20577 5
imp 20582 89
all 20583
imp 20584 89
imp 123 20585
imp 20581 20586
all 20587
+ 276 5
s 150
spec 140 20590 3486
spec 20588 20589 20591
spec 20576 25 20592
= 20590 20589
= 3193 1
imp 20595 20574
spec 125 20590 3486
spec 20596 20589 20597
= 1 20549
s 143
= 254 20600
spec 11 127 3486
spec 20601 5 20602
refl 20589
law 20604
subst 20599 20589 20590 20603 20605
mp 20594 20598 20606
mp 20558 20593 20607
= 471 142
imp 20609 89
all 20610
imp 20611 89
= 20566 9218
imp 20613 89
all 20614
imp 20615 89
imp 136 20616
imp 20612 20617
= 4240 255
imp 20619 89
all 20620
imp 20621 89
+ 1029 17
+ 20623 1
= 20624 793
imp 20625 89
all 20626
imp 20627 89
imp 123 20628
imp 20622 20629
all 20630
s 836
+ 20632 1
= 20633 127
imp 20634 89
all 20635
imp 20636 89
+ 20632 17
+ 20638 1
= 20639 150
imp 20640 89
all 20641
imp 20642 89
imp 123 20643
imp 20637 20644
all 20645
all 20646
spec 159 276 3486
spec 20647 17 20648
spec 20631 5 20649
spec 20618 1 20650
mp 1931 20651 3486
mp 123 20652 3486
mp 20554 20608 20653
intro 20654
intro 20655
gen 20656
gen 20657
gen 20658
gen 20659
mp 3204 20548 20660
intro 20661
spec 5159 1 3486
* 677 1
= 20664 3018
imp 20665 89
all 20666
imp 20667 89
spec 2875 1 3486
spec 2874 127 20669
= 20664 3019
imp 20671 89
all 20672
imp 20673 89
= 20664 1227
imp 20675 89
all 20676
imp 20677 89
= 2869 5
imp 20679 89
all 20680
imp 20681 89
= 2869 8219
imp 20683 89
all 20684
imp 20685 89
= 2869 3568
imp 20687 89
all 20688
imp 20689 89
imp 20686 20690
imp 20682 20691
= 19533 5
imp 20693 89
all 20694
imp 20695 89
= 19533 18
imp 20697 89
all 20698
imp 20699 89
= 19533 17
imp 20701 89
all 20702
imp 20703 89
imp 20700 20704
imp 20696 20705
all 20706
spec 2175 2606 3486
spec 20707 1227 20708
spec 20692 1958 20709
spec 2883 1 3486
spec 2882 17 20711
mp 749 20712 3486
mp 20678 20710 20713
= 1 3019
refl 3151
law 20716
subst 20715 3151 677 3486 20717
spec 2882 5 20711
mp 637 20719 3486
subst 20682 677 3151 20718 20720
mp 20674 20714 20721
mp 20668 20670 20722
mp 815 20663 20723
mp 749 20724 3486
intro 20725
intro 20726
gen 20727
intro 20728
intro 20729
gen 20730
gen 20731
gen 20732
mp 3192 20662 20733
intro 20734
+ 17 1111
+ 51 2126
= 20736 20737
imp 20738 89
all 20739
imp 20740 89
imp 20741 89
all 20742
imp 20743 89
+ 127 1111
= 20745 3124
imp 20746 89
all 20747
imp 20748 89
imp 20749 89
all 20750
imp 20751 89
imp 2125 119
imp 1223 20753
imp 20752 20754
all 20755
spec 2346 371 3486
spec 20756 1 20757
spec 20755 51 20758
= 3123 20737
imp 20760 89
all 20761
imp 20762 89
imp 20763 89
all 20764
imp 20765 89
+ 1227 2126
= 20736 20767
imp 20768 89
all 20769
imp 20770 89
imp 20771 89
all 20772
imp 20773 89
+ 3018 2126
= 20745 20775
imp 20776 89
all 20777
imp 20778 89
imp 20779 89
all 20780
imp 20781 89
+ 3018 1111
= 20783 3124
imp 20784 89
all 20785
imp 20786 89
imp 20787 89
all 20788
imp 20789 89
imp 20790 20752
imp 20782 20791
+ 142 1111
+ 127 2126
= 20793 20794
imp 20795 89
all 20796
imp 20797 89
imp 20798 89
all 20799
imp 20800 89
= 20793 3124
imp 20802 89
all 20803
imp 20804 89
imp 20805 89
all 20806
imp 20807 89
imp 20752 20808
imp 20801 20809
all 20810
all 20811
spec 2368 371 3486
spec 20812 1 20813
spec 20811 677 20814
spec 20792 51 20815
= 20736 20775
imp 20817 89
all 20818
imp 20819 89
imp 20820 89
all 20821
imp 20822 89
imp 20790 20823
= 20736 20794
imp 20825 89
all 20826
imp 20827 89
imp 20828 89
all 20829
imp 20830 89
imp 20752 20831
all 20832
spec 2211 371 3486
spec 20833 677 20834
spec 20824 1 20835
imp 7589 20790
spec 3133 5 3486
spec 20837 1 20838
mp 2138 20839 3486
mp 3131 20836 20840
mp 20774 20816 20841
+ 6938 1111
= 20843 3124
imp 20844 89
all 20845
imp 20846 89
imp 20847 89
all 20848
imp 20849 89
+ 0 51
spec 3 51 3486
= 20783 20737
imp 20853 89
all 20854
imp 20855 89
imp 20856 89
all 20857
imp 20858 89
+ 3568 1111
+ 0 2126
= 20860 20861
imp 20862 89
all 20863
imp 20864 89
imp 20865 89
all 20866
imp 20867 89
+ 3576 1111
= 20869 20861
imp 20870 89
all 20871
imp 20872 89
imp 20873 89
all 20874
imp 20875 89
= 20860 3124
imp 20877 89
all 20878
imp 20879 89
imp 20880 89
all 20881
imp 20882 89
+ 7257 2126
= 20843 20884
imp 20885 89
all 20886
imp 20887 89
imp 20888 89
all 20889
imp 20890 89
imp 20883 20891
imp 20876 20892
+ 3585 1111
= 20894 20861
imp 20895 89
all 20896
imp 20897 89
imp 20898 89
all 20899
imp 20900 89
+ 3585 127
+ 20902 1111
= 20903 20884
imp 20904 89
all 20905
imp 20906 89
imp 20907 89
all 20908
imp 20909 89
imp 20752 20910
imp 20901 20911
all 20912
+ 3910 1111
+ 142 2126
= 20914 20915
imp 20916 89
all 20917
imp 20918 89
imp 20919 89
all 20920
imp 20921 89
+ 3910 127
+ 20923 1111
+ 148 2126
= 20924 20925
imp 20926 89
all 20927
imp 20928 89
imp 20929 89
all 20930
imp 20931 89
imp 20752 20932
imp 20922 20933
all 20934
all 20935
+ 255 1111
= 20937 20915
imp 20938 89
all 20939
imp 20940 89
imp 20941 89
all 20942
imp 20943 89
+ 3001 1111
= 20945 20925
imp 20946 89
all 20947
imp 20948 89
imp 20949 89
all 20950
imp 20951 89
imp 20752 20952
imp 20944 20953
all 20954
all 20955
all 20956
spec 3016 371 3486
spec 20957 1227 20958
spec 20936 0 20959
spec 20913 1958 20960
spec 20893 51 20961
= 20869 3124
imp 20963 89
all 20964
imp 20965 89
imp 20966 89
all 20967
imp 20968 89
imp 5354 20969
spec 3133 127 3486
spec 20970 0 20971
mp 3165 20972 3486
mp 20868 20962 20973
imp 3049 20883
spec 3133 17 3486
spec 20975 51 20976
mp 3178 20977 3486
mp 20859 20974 20978
subst 20850 20851 51 20852 20979
subst 20744 3151 677 3486 20980
mp 20766 20842 20981
mp 20744 20759 20982
mp 2135 3486 3486
intro 20984
intro 20985
mp 2137 3486 20986
intro 20987
dne 20988
mp 2121 20989 7946
mp 2125 3486 3486
intro 20991
intro 20992
mp 2133 20990 20993
intro 20994
dne 20995
mp 2125 20983 20996
+ 371 0
= 20998 371
spec 2011 0 3486
= 20998 1
= 20998 7896
refl 20998
law 21003
subst 21002 371 3748 3829 21004
subst 21001 3799 3748 3803 21005
subst 21001 3748 371 7944 21006
mp 20999 21000 21007
intro 21008
mp 2013 20997 21009
intro 21010
intro 21011
intro 21012
intro 21013
gen 21014
gen 21015
gen 21016
gen 21017
mp 3185 20735 21018
intro 21019
imp 2116 6944
= 2127 1227
imp 21022 89
all 21023
imp 21024 89
imp 21025 89
imp 2125 21026
imp 21027 89
imp 2121 21028
imp 21029 89
imp 21021 21030
imp 21031 89
imp 21032 89
all 21033
imp 1812 5503
= 2099 3018
imp 21036 89
all 21037
imp 21038 89
imp 21039 89
imp 249 21040
imp 21041 89
imp 594 21042
imp 21043 89
imp 21035 21044
imp 21045 89
imp 21046 89
all 21047
imp 21048 89
spec 2114 677 3486
spec 21049 371 21050
= 5 1958
imp 2116 21052
= 3026 1227
imp 21054 89
all 21055
imp 21056 89
imp 21057 89
imp 1223 21058
imp 21059 89
imp 2121 21060
imp 21061 89
imp 21053 21062
imp 21063 89
spec 20755 5 20758
= 20783 20794
imp 21066 89
all 21067
imp 21068 89
imp 21069 89
all 21070
imp 21071 89
+ 3568 2126
= 20745 21073
imp 21074 89
all 21075
imp 21076 89
imp 21077 89
all 21078
imp 21079 89
imp 20883 20752
imp 21080 21081
spec 20811 1958 20814
spec 21082 5 21083
= 20736 21073
imp 21085 89
all 21086
imp 21087 89
imp 21088 89
all 21089
imp 21090 89
imp 5515 21091
imp 1812 5566
= 2099 3568
imp 21094 89
all 21095
imp 21096 89
imp 21097 89
imp 249 21098
imp 21099 89
imp 594 21100
imp 21101 89
imp 21093 21102
imp 21103 89
+ 3576 607
= 2177 21105
imp 21106 89
all 21107
imp 21108 89
imp 21109 89
all 21110
imp 21111 89
imp 21104 21112
all 21113
spec 2268 1958 3486
spec 21114 371 21115
spec 21092 1 21116
mp 21032 21117 3486
mp 20823 21084 21118
spec 20975 5 20976
mp 7643 21120 3486
mp 21072 21119 21121
mp 20831 21065 21122
mp 21029 3486 3486
intro 21124
intro 21125
mp 21031 3486 21126
intro 21127
dne 21128
mp 2121 21129 7946
mp 21027 21130 20993
intro 21131
dne 21132
mp 2125 21123 21133
mp 7640 3486 3486
intro 21135
intro 21136
mp 7642 3486 21137
intro 21138
dne 21139
mp 2121 21140 7946
mp 1223 3486 3486
intro 21142
intro 21143
mp 7638 21141 21144
intro 21145
dne 21146
mp 1223 21134 21147
subst 5515 1 5 21148 3486
mp 21064 3486 21149
intro 21150
gen 21151
mp 21034 21051 21152
intro 21153
dne 21154
intro 21155
gen 21156
gen 21157
mp 3150 21020 21158
intro 21159
= 1849 1
subst 21161 51 1 7991 3855
+ 1958 2126
= 20783 21163
imp 21164 89
all 21165
imp 21166 89
imp 21167 89
all 21168
imp 21169 89
+ 686 2126
= 20783 21171
imp 21172 89
all 21173
imp 21174 89
imp 21175 89
all 21176
imp 21177 89
imp 20808 21178
imp 20801 21179
+ 1485 1111
+ 161 2126
= 21181 21182
imp 21183 89
all 21184
imp 21185 89
imp 21186 89
all 21187
imp 21188 89
imp 20752 21189
imp 20944 21190
all 21191
+ 392 1111
= 21193 20915
imp 21194 89
all 21195
imp 21196 89
imp 21197 89
all 21198
imp 21199 89
+ 6343 1111
= 21201 21182
imp 21202 89
all 21203
imp 21204 89
imp 21205 89
all 21206
imp 21207 89
imp 20752 21208
imp 21200 21209
all 21210
all 21211
all 21192
all 21213
spec 3121 371 3486
spec 21214 5 21215
spec 21212 1 21216
spec 21192 5 21217
spec 21180 1 21218
spec 20833 1 20834
spec 20832 5 21220
= 20736 20915
imp 21222 89
all 21223
imp 21224 89
imp 21225 89
all 21226
imp 21227 89
imp 7589 21228
+ 255 607
= 2177 21230
imp 21231 89
all 21232
imp 21233 89
imp 21234 89
all 21235
imp 21236 89
imp 2517 21237
all 21238
spec 2268 5 3486
spec 21239 371 21240
spec 21229 1 21241
mp 2138 21242 3486
mp 20831 21221 21243
mp 20752 21219 21244
mp 20752 21245 21244
subst 21170 1 51 3486 21246
subst 20790 1849 1 21162 21247
intro 21248
spec 2917 1 3486
mp 2125 21250 20996
mp 207 21251 3486
mp 441 21249 21252
mp 3131 3486 21253
intro 21254
= 1843 1
subst 21256 0 1 7336 7332
subst 21170 1 0 3486 21246
subst 20790 1843 1 21257 21258
mp 3131 3486 21259
intro 21260
mp 207 21255 21261
intro 21262
dne 21263
intro 21264
gen 21265
gen 21266
mp 3134 21160 21267
intro 21268
+ 2217 2428
= 21270 3108
imp 21271 89
all 21272
imp 21273 89
imp 21274 89
all 21275
imp 21276 89
+ 2217 2430
= 3107 21278
imp 21279 89
all 21280
imp 21281 89
imp 21282 89
all 21283
imp 21284 89
+ 1532 6377
+ 6229 6493
= 21286 21287
imp 21288 89
all 21289
imp 21290 89
imp 21291 89
all 21292
imp 21293 89
+ 6229 6377
+ 17 6493
= 21295 21296
imp 21297 89
all 21298
imp 21299 89
imp 21300 89
all 21301
imp 21302 89
= 21286 21296
imp 21304 89
all 21305
imp 21306 89
imp 21307 89
all 21308
imp 21309 89
imp 21303 21310
imp 21294 21311
+ 19782 6611
+ 127 6612
= 21313 21314
imp 21315 89
all 21316
imp 21317 89
imp 21318 89
all 21319
imp 21320 89
+ 127 6611
+ 17 6612
= 21322 21323
imp 21324 89
all 21325
imp 21326 89
imp 21327 89
all 21328
imp 21329 89
= 21313 21323
imp 21331 89
all 21332
imp 21333 89
imp 21334 89
all 21335
imp 21336 89
imp 21330 21337
imp 21321 21338
all 21339
+ 142 7284
* 496 1
+ 127 21342
= 21341 21343
imp 21344 89
all 21345
imp 21346 89
imp 21347 89
all 21348
imp 21349 89
+ 127 7284
+ 17 21342
= 21351 21352
imp 21353 89
all 21354
imp 21355 89
imp 21356 89
all 21357
imp 21358 89
= 21341 21352
imp 21360 89
all 21361
imp 21362 89
imp 21363 89
all 21364
imp 21365 89
imp 21359 21366
imp 21350 21367
all 21368
all 21369
spec 2368 142 3486
spec 21370 163 21371
spec 21340 69 21372
spec 21312 70 21373
+ 392 6377
+ 255 6493
= 21375 21376
imp 21377 89
all 21378
imp 21379 89
imp 21380 89
all 21381
imp 21382 89
+ 6366 6377
+ 6341 6493
= 21384 21385
imp 21386 89
all 21387
imp 21388 89
imp 21389 89
all 21390
imp 21391 89
imp 21383 21392
+ 836 6611
= 21394 21314
imp 21395 89
all 21396
imp 21397 89
imp 21398 89
all 21399
imp 21400 89
* 836 17
+ 21402 6611
+ 686 6612
= 21403 21404
imp 21405 89
all 21406
imp 21407 89
imp 21408 89
all 21409
imp 21410 89
imp 21401 21411
all 21412
+ 161 7284
+ 686 21342
= 21414 21415
imp 21416 89
all 21417
imp 21418 89
imp 21419 89
all 21420
imp 21421 89
imp 21350 21422
all 21423
all 21424
spec 3091 142 3486
spec 21425 127 21426
spec 21413 17 21427
spec 21393 5 21428
mp 2438 21429 3486
mp 21285 21374 21430
+ 142 6377
+ 127 6493
= 21432 21433
imp 21434 89
all 21435
imp 21436 89
imp 21437 89
all 21438
imp 21439 89
+ 2800 6377
+ 2805 6493
= 21441 21442
imp 21443 89
all 21444
imp 21445 89
imp 21446 89
all 21447
imp 21448 89
imp 21440 21449
+ 255 6611
= 21451 21314
imp 21452 89
all 21453
imp 21454 89
imp 21455 89
all 21456
imp 21457 89
+ 2795 6611
+ 2805 6612
= 21459 21460
imp 21461 89
all 21462
imp 21463 89
imp 21464 89
all 21465
imp 21466 89
imp 21458 21467
all 21468
+ 2800 7284
+ 2805 21342
= 21470 21471
imp 21472 89
all 21473
imp 21474 89
imp 21475 89
all 21476
imp 21477 89
imp 21350 21478
all 21479
all 21480
spec 3105 142 3486
spec 21481 5 21482
spec 21469 1 21483
spec 21450 17 21484
mp 3000 21485 3486
mp 21277 21431 21486
intro 21487
intro 21488
gen 21489
gen 21490
gen 21491
gen 21492
gen 21493
mp 3122 21269 21494
intro 21495
+ 1037 2428
+ 8909 2430
= 21497 21498
imp 21499 89
all 21500
imp 21501 89
imp 21502 89
all 21503
imp 21504 89
+ 13783 6377
+ 13782 6493
= 21506 21507
imp 21508 89
all 21509
imp 21510 89
imp 21511 89
all 21512
imp 21513 89
+ 1037 6205
= 21515 21498
imp 21516 89
all 21517
imp 21518 89
spec 21512 69 3486
+ 2800 6138
* 255 70
+ 2805 21522
= 21521 21523
spec 21517 70 3486
= 21515 1
* 17 2283
+ 255 6366
* 127 21528
= 21529 1
* 17 2284
+ 142 2428
* 127 21532
= 21533 1
* 1 2795
+ 21535 2805
* 392 163
+ 8909 21537
= 1 21538
= 21538 1
+ 2805 21535
+ 1 8909
= 9346 21542
spec 15 2805 3486
spec 21543 21535 21544
= 21538 9346
= 21537 1
* 255 8480
* 392 8802
= 21549 1
* 1 6341
* 5 6343
= 21552 59
refl 21551
law 21554
subst 21553 6341 2795 6349 21555
* 13458 17
* 393 1
* 5 2430
= 21558 21559
spec 85 255 18374
spec 21560 17 21561
* 2274 17
* 2428 127
= 21564 1416
spec 6347 1 6348
refl 21563
law 21567
subst 21565 2274 13458 21566 21568
= 1 21564
spec 6381 1 6382
spec 19580 17 21571
subst 21570 21563 21548 21572 21568
subst 21550 21563 21557 21569 21573
subst 21550 21557 21551 21562 21574
subst 21550 21551 21535 21556 21575
= 21537 2430
spec 6390 1 6391
refl 21522
law 21579
subst 21577 70 8480 21578 21580
subst 21547 21548 21535 21576 21581
refl 21523
law 21583
subst 21546 21522 21535 21582 21584
subst 21540 21541 21536 21545 21585
subst 21539 21523 21536 21586 21584
+ 13458 127
* 17 21588
+ 393 142
* 127 21590
= 21591 1
* 17 13458
+ 21593 2805
* 127 393
+ 21595 8909
= 21596 21542
= 21595 1
* 8480 255
* 8802 1
* 5 607
= 21600 21601
spec 85 17 18374
spec 21602 255 21603
* 70 255
* 163 392
= 21606 6346
refl 21605
law 21608
subst 21607 70 8480 21578 21609
= 1 21606
spec 19549 1 19550
spec 6360 255 21612
subst 21611 21605 21593 21613 21609
subst 21598 21605 21599 21610 21614
subst 21598 21599 21535 21604 21615
refl 21594
law 21617
subst 21597 21593 21535 21616 21618
+ 393 1
* 127 21620
+ 21595 607
= 21621 21622
* 142 8
+ 2189 2191
= 21624 21625
all 21626
spec 74 17 3486
spec 21627 13458 21628
spec 21623 127 21629
subst 21592 21594 21536 21619 21630
= 21533 607
= 21532 1
+ 127 13458
spec 9265 13458 9266
= 21532 143
refl 2284
law 21637
subst 21636 2274 13458 21566 21638
subst 21633 21634 21588 21635 21639
refl 21531
law 21641
subst 21632 2284 21588 21640 21642
subst 21534 21589 21536 21631 21643
subst 21534 21536 21523 21587 21644
= 21529 607
refl 21527
law 21647
subst 21646 2283 2284 3486 21648
subst 21530 21531 21523 21645 21649
+ 6241 2800
= 1 21529
+ 1072 142
* 17 21653
+ 6354 255
* 127 21655
= 21656 1
* 17 1072
+ 21658 2800
* 127 6354
+ 21660 1037
+ 1 1037
= 21661 21662
= 21660 1
* 6337 255
* 17 607
= 9063 21666
spec 6361 17 6362
spec 21667 255 21668
* 69 255
* 686 392
= 21671 6346
refl 21670
law 21673
subst 21672 69 6337 6392 21674
= 1 21671
* 127 70
= 2760 21677
spec 19549 5 19550
spec 21678 255 21679
subst 21676 21670 21658 21680 21674
subst 21664 21670 21665 21675 21681
subst 21664 21665 6241 21669 21682
refl 21659
law 21684
subst 21663 21658 6241 21683 21685
+ 6354 1
* 127 21687
+ 21660 607
= 21688 21689
spec 21627 1072 21628
spec 21690 142 21691
subst 21657 21659 21651 21686 21692
= 21528 1
+ 142 1072
spec 18524 1072 18525
= 21528 7006
refl 2283
law 21698
subst 21697 2271 1072 6369 21699
subst 21694 21695 21653 21696 21700
subst 21646 2283 21653 21701 21648
subst 21530 21654 21651 21693 21702
subst 21652 21527 21651 21703 21648
+ 2800 6241
= 9402 21662
spec 15 2800 3486
spec 21706 6241 21707
= 21515 9402
refl 21521
law 21710
subst 21709 6138 6241 6396 21711
subst 21526 21705 21651 21708 21712
subst 21526 21651 21527 21704 21713
subst 21526 21527 21523 21650 21714
mp 21524 21525 21715
intro 21716
mp 21519 21520 21717
intro 21718
mp 21514 3486 21719
intro 21720
gen 21721
mp 2287 3486 21722
intro 21723
dne 21724
mp 21505 3486 21725
intro 21726
gen 21727
mp 2290 3486 21728
intro 21729
dne 21730
intro 21731
gen 21732
gen 21733
gen 21734
gen 21735
mp 3106 21496 21736
intro 21737
+ 1485 6205
= 21739 21278
imp 21740 89
all 21741
imp 21742 89
spec 21292 69 3486
+ 161 6138
+ 686 21522
= 21745 21746
spec 21741 70 3486
= 21739 1
* 2283 17
* 21528 127
= 21751 1
* 2284 17
* 21532 127
= 21754 1
+ 2217 21537
= 1 21756
= 21756 1
+ 1 21537
= 21756 21759
refl 21746
law 21761
subst 21760 686 2805 20298 21762
subst 21758 21523 21541 21585 21763
subst 21758 21541 21536 21545 21764
subst 21757 21746 21536 21765 21762
* 21588 17
* 21590 127
= 21768 1
+ 21557 686
* 393 127
+ 21771 2217
= 21772 1
+ 21535 686
* 5 6249
+ 21775 2217
+ 21775 1
= 21776 21777
refl 21774
law 21779
subst 21778 686 2805 20298 21780
+ 1 2217
= 21772 21782
= 21771 1
subst 21784 21551 21535 21556 21562
refl 21770
law 21786
subst 21783 21557 21535 21785 21787
subst 21773 21774 21536 21781 21788
* 21590 1
+ 21558 2191
= 21790 21791
+ 19517 5
* 21793 1
+ 19532 59
= 21794 21795
all 21796
spec 80 13458 3486
spec 21797 127 21798
spec 21792 17 21799
subst 21769 21770 21536 21789 21800
= 21754 1416
refl 21753
law 21803
subst 21802 2284 21588 21640 21804
subst 21755 21767 21536 21801 21805
subst 21755 21536 21746 21766 21806
= 21751 1416
refl 21750
law 21809
subst 21808 2283 2284 3486 21810
subst 21752 21753 21746 21807 21811
= 1 21751
* 21653 17
* 21655 127
= 21815 1
+ 6353 161
* 6354 127
+ 21818 1485
= 21819 1
+ 6241 161
+ 6250 1485
= 21822 6262
refl 21821
law 21824
subst 21823 161 2800 19559 21825
+ 1 1485
= 21819 21827
= 21818 1
subst 21829 6342 6241 6352 6364
refl 21817
law 21831
subst 21828 6353 6241 21830 21832
subst 21820 21821 21651 21826 21833
* 21655 1
+ 6355 2274
= 21835 21836
* 127 836
+ 21838 5
* 21839 1
* 21838 1
+ 21841 59
= 21840 21842
all 21843
spec 80 1072 3486
spec 21844 142 21845
spec 21837 17 21846
subst 21816 21817 21651 21834 21847
subst 21808 2283 21653 21701 21810
subst 21752 21814 21651 21848 21849
subst 21813 21750 21651 21850 21810
+ 1 6205
= 21739 21852
refl 21745
law 21854
subst 21853 161 2800 19559 21855
subst 21749 21521 21705 21712 21856
subst 21749 21705 21651 21708 21857
subst 21749 21651 21750 21851 21858
subst 21749 21750 21746 21812 21859
mp 21747 21748 21860
intro 21861
mp 21743 21744 21862
intro 21863
mp 21294 3486 21864
intro 21865
gen 21866
mp 2287 3486 21867
intro 21868
dne 21869
mp 21285 3486 21870
intro 21871
gen 21872
mp 2290 3486 21873
intro 21874
dne 21875
intro 21876
gen 21877
gen 21878
gen 21879
gen 21880
mp 3092 21738 21881
intro 21882
imp 3072 89
imp 3068 21884
imp 1791 21885
all 21886
imp 5747 1981
imp 1791 21888
all 21889
imp 5747 2633
all 21891
imp 21890 21892
spec 2637 677 3486
spec 21893 2606 21894
mp 3072 8149 3486
mp 637 3486 21896
intro 21897
mp 1981 21898 3520
intro 21899
dne 21900
mp 637 7998 21901
intro 21902
mp 3068 8053 3486
mp 749 3486 21904
intro 21905
mp 1994 21906 8095
intro 21907
dne 21908
mp 749 21903 21909
intro 21910
intro 21911
intro 21912
gen 21913
mp 21887 21895 21914
intro 21915
gen 21916
gen 21917
mp 3078 21883 21918
intro 21919
imp 1813 1912
+ 3018 2932
= 21922 2968
imp 21923 89
all 21924
imp 21925 89
imp 21926 89
all 21927
imp 21928 89
spec 2976 17 3486
+ 17 2932
= 21931 2968
imp 21932 89
all 21933
imp 21934 89
imp 21935 89
all 21936
imp 21937 89
+ 8632 2932
+ 17 2588
= 21939 21940
imp 21941 89
all 21942
imp 21943 89
imp 21944 89
all 21945
imp 21946 89
+ 3568 2932
= 21948 2934
imp 21949 89
all 21950
imp 21951 89
imp 21952 89
all 21953
imp 21954 89
+ 3576 2932
= 21956 2934
imp 21957 89
all 21958
imp 21959 89
imp 21960 89
all 21961
imp 21962 89
+ 3585 2932
= 21964 2934
imp 21965 89
all 21966
imp 21967 89
imp 21968 89
all 21969
imp 21970 89
= 21956 21940
imp 21972 89
all 21973
imp 21974 89
imp 21975 89
all 21976
imp 21977 89
+ 51 17
+ 21979 2588
= 21939 21980
imp 21981 89
all 21982
imp 21983 89
imp 21984 89
all 21985
imp 21986 89
imp 21978 21987
imp 21971 21988
+ 3910 2932
= 21990 2934
imp 21991 89
all 21992
imp 21993 89
imp 21994 89
all 21995
imp 21996 89
+ 127 2932
= 21998 21940
imp 21999 89
all 22000
imp 22001 89
imp 22002 89
all 22003
imp 22004 89
+ 20923 2932
= 22006 21980
imp 22007 89
all 22008
imp 22009 89
imp 22010 89
all 22011
imp 22012 89
imp 22005 22013
imp 21997 22014
all 22015
+ 3954 2932
+ 142 2588
= 22017 22018
imp 22019 89
all 22020
imp 22021 89
imp 22022 89
all 22023
imp 22024 89
+ 3954 127
+ 22026 2932
+ 148 2588
= 22027 22028
imp 22029 89
all 22030
imp 22031 89
imp 22032 89
all 22033
imp 22034 89
imp 22005 22035
imp 22025 22036
all 22037
all 22038
+ 255 2932
= 22040 22018
imp 22041 89
all 22042
imp 22043 89
imp 22044 89
all 22045
imp 22046 89
+ 3001 2932
= 22048 22028
imp 22049 89
all 22050
imp 22051 89
imp 22052 89
all 22053
imp 22054 89
imp 22005 22055
imp 22047 22056
all 22057
all 22058
all 22059
spec 3016 2587 3486
spec 22060 3018 22061
spec 22039 51 22062
spec 22016 1227 22063
spec 21989 51 22064
spec 2942 142 3486
mp 5263 22066 3486
mp 21963 22065 22067
spec 2942 127 3486
mp 5408 22069 3486
mp 21955 22068 22070
subst 21947 3748 371 7944 22071
subst 21938 3019 1958 3486 22072
mp 21929 21930 22073
intro 22074
mp 5408 22075 5474
intro 22076
mp 5263 22077 5371
intro 22078
dne 22079
intro 22080
mp 441 22081 6935
mp 3055 3486 22082
intro 22083
mp 206 5382 3486
intro 22085
intro 22086
mp 3055 3486 22087
intro 22088
mp 207 22084 22089
intro 22090
dne 22091
intro 22092
mp 1912 22093 5082
mp 3055 3486 22094
intro 22095
mp 441 5488 6935
intro 22097
mp 3051 3486 22098
intro 22099
dne 22100
intro 22101
mp 3055 3486 22102
intro 22103
= 51 371
spec 7981 371 7982
mp 2013 22106 21009
= 2126 142
imp 22108 89
all 22109
imp 22110 89
= 2126 255
imp 22112 89
all 22113
imp 22114 89
spec 3022 371 3486
= 2126 392
imp 22117 89
all 22118
imp 22119 89
imp 2121 5290
imp 22121 89
spec 22118 1 3486
subst 7903 2946 2143 7901 7899
subst 7867 2143 2946 22124 7891
subst 7867 2946 255 3486 22125
mp 22112 22123 22126
intro 22127
intro 22128
mp 5289 7908 3486
intro 22130
mp 22122 22129 22131
mp 22120 3486 22132
intro 22133
gen 22134
mp 5291 3486 22135
intro 22136
dne 22137
intro 22138
mp 5292 3486 3486
intro 22140
intro 22141
mp 5294 3486 22142
intro 22143
dne 22144
mp 5292 22139 22145
intro 22146
mp 5294 3486 7928
intro 22148
dne 22149
mp 2121 22147 22150
intro 22151
mp 5296 3486 3486
intro 22153
intro 22154
mp 5298 3486 22155
intro 22156
dne 22157
mp 2121 22158 7946
mp 5295 22152 22159
mp 22115 22116 22160
imp 2121 3156
imp 22162 89
spec 22113 1 3486
subst 7867 2946 142 3486 22125
mp 22108 22164 22165
intro 22166
intro 22167
mp 3155 7908 3486
intro 22169
mp 22163 22168 22170
mp 22115 3486 22171
intro 22172
gen 22173
mp 3157 3486 22174
intro 22175
dne 22176
intro 22177
mp 3158 3486 3486
intro 22179
intro 22180
mp 3160 3486 22181
intro 22182
dne 22183
mp 3158 22178 22184
intro 22185
mp 3160 3486 7928
intro 22187
dne 22188
mp 2121 22186 22189
intro 22190
mp 3162 3486 3486
intro 22192
intro 22193
mp 3164 3486 22194
intro 22195
dne 22196
mp 2121 22197 7946
mp 3161 22191 22198
mp 22111 22161 22199
subst 2018 371 51 22200 7943
mp 22105 22107 22201
intro 22202
mp 3165 22203 5355
intro 22204
mp 5299 22205 5477
intro 22206
dne 22207
mp 3055 3486 22208
intro 22209
mp 207 22104 22210
intro 22211
dne 22212
mp 3055 3486 22213
intro 22214
mp 1813 22096 22215
intro 22216
dne 22217
intro 22218
imp 1223 3040
imp 22220 89
spec 2917 5 3486
mp 1223 22222 3486
intro 22223
mp 3039 21142 3486
intro 22225
mp 22221 22224 22226
mp 21921 3486 22227
intro 22228
gen 22229
mp 3041 3486 22230
intro 22231
dne 22232
intro 22233
mp 3042 3486 3486
intro 22235
intro 22236
mp 3044 3486 22237
intro 22238
dne 22239
mp 3042 22234 22240
intro 22241
mp 3044 3486 20993
intro 22243
dne 22244
mp 2125 22242 22245
intro 22246
mp 3046 3486 3486
intro 22248
intro 22249
mp 3048 3486 22250
intro 22251
dne 22252
mp 2121 22253 7946
mp 3045 22247 22254
mp 2139 22219 22255
intro 22256
imp 2620 5582
imp 5553 3028
imp 22259 89
spec 2917 17 3486
mp 5553 22261 3486
intro 22262
mp 5553 3486 3486
mp 3027 22264 3486
intro 22265
mp 22260 22263 22266
mp 22258 3486 22267
intro 22268
gen 22269
mp 3029 3486 22270
intro 22271
dne 22272
intro 22273
mp 3030 3486 3486
intro 22275
intro 22276
mp 3032 3486 22277
intro 22278
dne 22279
mp 3030 22274 22280
intro 22281
mp 3032 3486 21144
intro 22283
dne 22284
mp 1223 22282 22285
intro 22286
mp 3034 3486 3486
intro 22288
intro 22289
mp 3036 3486 22290
intro 22291
dne 22292
mp 2121 22293 7946
mp 3033 22287 22294
mp 21921 22257 22295
intro 22296
intro 22297
intro 22298
intro 22299
gen 22300
gen 22301
gen 22302
gen 22303
gen 22304
mp 3064 21920 22305
intro 22306
+ 8704 2428
= 22308 3003
imp 22309 89
all 22310
imp 22311 89
imp 22312 89
all 22313
imp 22314 89
+ 8704 2430
= 3002 22316
imp 22317 89
all 22318
imp 22319 89
imp 22320 89
all 22321
imp 22322 89
+ 1488 6377
+ 8725 6493
= 22324 22325
imp 22326 89
all 22327
imp 22328 89
imp 22329 89
all 22330
imp 22331 89
+ 8725 6377
= 22333 21296
imp 22334 89
all 22335
imp 22336 89
imp 22337 89
all 22338
imp 22339 89
= 22324 21296
imp 22341 89
all 22342
imp 22343 89
imp 22344 89
all 22345
imp 22346 89
imp 22340 22347
imp 22332 22348
+ 836 255
+ 22350 6611
= 22351 21314
imp 22352 89
all 22353
imp 22354 89
imp 22355 89
all 22356
imp 22357 89
= 22351 21323
imp 22359 89
all 22360
imp 22361 89
imp 22362 89
all 22363
imp 22364 89
imp 21330 22365
imp 22358 22366
all 22367
spec 21370 150 21371
spec 22368 18 22369
spec 22349 25 22370
+ 392 17
+ 22372 6377
+ 255 17
+ 22374 6493
= 22373 22375
imp 22376 89
all 22377
imp 22378 89
imp 22379 89
all 22380
imp 22381 89
imp 21383 22382
+ 18496 6611
+ 2305 6612
= 22384 22385
imp 22386 89
all 22387
imp 22388 89
imp 22389 89
all 22390
imp 22391 89
imp 21401 22392
all 22393
+ 148 7284
+ 2305 21342
= 22395 22396
imp 22397 89
all 22398
imp 22399 89
imp 22400 89
all 22401
imp 22402 89
imp 21350 22403
all 22404
all 22405
spec 2990 142 3486
spec 22406 127 22407
spec 22394 17 22408
spec 22383 5 22409
mp 2438 22410 3486
mp 22323 22371 22411
+ 2270 6377
+ 2273 6493
= 22413 22414
imp 22415 89
all 22416
imp 22417 89
imp 22418 89
all 22419
imp 22420 89
imp 21440 22421
+ 17 255
+ 22423 6611
+ 2273 6612
= 22424 22425
imp 22426 89
all 22427
imp 22428 89
imp 22429 89
all 22430
imp 22431 89
imp 21458 22432
all 22433
+ 2270 7284
+ 2273 21342
= 22435 22436
imp 22437 89
all 22438
imp 22439 89
imp 22440 89
all 22441
imp 22442 89
imp 21350 22443
all 22444
all 22445
spec 2300 142 3486
spec 22446 5 22447
spec 22434 1 22448
spec 22422 17 22449
mp 3000 22450 3486
mp 22315 22412 22451
intro 22452
intro 22453
gen 22454
gen 22455
gen 22456
gen 22457
gen 22458
mp 3017 22307 22459
intro 22460
+ 3001 6366
= 22462 22316
imp 22463 89
all 22464
imp 22465 89
spec 22330 5 3486
spec 22464 1 3486
= 22462 1
+ 2283 17
+ 21528 127
= 22471 1
+ 2284 17
+ 21532 127
= 22474 1
+ 13458 2273
= 1 22308
= 22308 1
+ 2273 13458
+ 9183 393
= 22480 1
+ 17 21588
+ 127 21620
+ 393 128
= 22483 22484
spec 9255 13458 9256
spec 22485 127 22486
+ 17 21634
+ 142 393
+ 127 22489
= 22490 128
refl 22488
law 22492
subst 22491 21634 21588 21635 22493
spec 9273 13458 9278
subst 22481 22488 22482 22494 22495
subst 22481 22482 22476 22487 22496
+ 9183 2428
= 22498 9271
refl 2275
law 22500
subst 22499 2274 13458 21566 22501
+ 1 2428
= 22308 22503
refl 2979
law 22505
subst 22504 2305 2273 9284 22506
subst 22478 2275 22479 22502 22507
subst 22478 22479 22476 22497 22508
subst 22477 2979 22476 22509 22506
+ 21588 17
+ 21590 127
= 22512 1
+ 13458 2305
+ 393 8704
= 22515 21620
refl 22514
law 22517
subst 22516 2305 2273 9284 22518
+ 21590 1
+ 393 143
= 22520 22521
+ 21793 1
+ 19517 8
= 22523 22524
all 22525
spec 23 13458 3486
spec 22526 127 22527
spec 22522 17 22528
subst 22513 22514 22476 22519 22529
= 22474 18593
refl 22473
law 22532
subst 22531 2284 21588 21640 22533
subst 22475 22511 22476 22530 22534
subst 22475 22476 2979 22510 22535
= 22471 18593
refl 22470
law 22538
subst 22537 2283 2284 3486 22539
subst 22472 22473 2979 22536 22540
+ 1072 2270
= 1 22471
+ 21653 17
+ 21655 127
= 22545 1
+ 1072 148
+ 6354 3001
= 22548 21687
refl 22547
law 22550
subst 22549 148 2270 18555 22551
+ 21655 1
+ 6354 7006
= 22553 22554
+ 21839 1
+ 21838 8
= 22556 22557
all 22558
spec 23 1072 3486
spec 22559 142 22560
spec 22555 17 22561
subst 22546 22547 22542 22552 22562
subst 22537 2283 21653 21701 22539
subst 22472 22544 22542 22563 22564
subst 22543 22470 22542 22565 22539
+ 2270 1072
+ 17230 6354
= 22568 1
+ 17 21653
+ 127 21687
+ 6354 128
= 22571 22572
spec 9255 1072 9256
spec 22573 142 22574
+ 17 21695
+ 255 6354
+ 127 22577
= 22578 128
refl 22576
law 22580
subst 22579 21695 21653 21696 22581
spec 18634 1072 18635
subst 22569 22576 22570 22582 22583
subst 22569 22570 22542 22575 22584
+ 17230 6366
= 22586 18633
refl 2272
law 22588
subst 22587 2271 1072 6369 22589
+ 1 6366
= 22462 22591
refl 2978
law 22593
subst 22592 148 2270 18555 22594
subst 22469 2272 22567 22590 22595
subst 22469 22567 22542 22585 22596
subst 22469 22542 22470 22566 22597
subst 22469 22470 2979 22541 22598
mp 2980 22468 22599
intro 22600
mp 22466 22467 22601
intro 22602
mp 22332 3486 22603
intro 22604
gen 22605
mp 2287 3486 22606
intro 22607
dne 22608
mp 22323 3486 22609
intro 22610
gen 22611
mp 2290 3486 22612
intro 22613
dne 22614
intro 22615
gen 22616
gen 22617
gen 22618
gen 22619
mp 2991 22461 22620
intro 22621
+ 1111 1
= 22623 17
imp 22624 89
imp 2125 22625
imp 22626 89
imp 22627 89
all 22628
imp 22629 89
imp 22630 89
all 22631
spec 2044 1 3486
spec 2043 371 22633
mp 2121 22634 7946
= 2582 2587
imp 22636 89
all 22637
imp 22638 89
= 372 2587
imp 22640 89
all 22641
imp 22642 89
+ 51 2932
= 22644 2968
imp 22645 89
all 22646
imp 22647 89
imp 22648 89
all 22649
imp 22650 89
= 22644 21940
imp 22652 89
all 22653
imp 22654 89
imp 22655 89
all 22656
imp 22657 89
= 7 2587
imp 22659 89
all 22660
imp 22661 89
imp 22662 2919
imp 22643 22663
imp 22658 22664
imp 22662 119
imp 3373 22666
imp 22005 22667
all 22668
spec 2346 2587 3486
spec 22669 51 22670
spec 22665 371 22671
+ 3018 2588
= 22644 22673
imp 22674 89
all 22675
imp 22676 89
imp 22677 89
all 22678
imp 22679 89
+ 3568 2588
= 22644 22681
imp 22682 89
all 22683
imp 22684 89
imp 22685 89
all 22686
imp 22687 89
= 21948 21940
imp 22689 89
all 22690
imp 22691 89
imp 22692 89
all 22693
imp 22694 89
imp 22695 22658
imp 22688 22696
+ 127 2588
= 22644 22698
imp 22699 89
all 22700
imp 22701 89
imp 22702 89
all 22703
imp 22704 89
imp 22005 22658
imp 22705 22706
all 22707
+ 142 2932
= 22709 22698
imp 22710 89
all 22711
imp 22712 89
imp 22713 89
all 22714
imp 22715 89
= 22709 21940
imp 22717 89
all 22718
imp 22719 89
imp 22720 89
all 22721
imp 22722 89
imp 22005 22723
imp 22716 22724
all 22725
all 22726
spec 2368 2587 3486
spec 22727 51 22728
spec 22708 1958 22729
spec 22697 371 22730
= 21922 2934
imp 22732 89
all 22733
imp 22734 89
imp 22735 89
all 22736
imp 22737 89
= 21931 22681
imp 22739 89
all 22740
imp 22741 89
imp 22742 89
all 22743
imp 22744 89
imp 22695 22745
= 21931 22698
imp 22747 89
all 22748
imp 22749 89
imp 22750 89
all 22751
imp 22752 89
imp 22005 22753
all 22754
spec 2211 2587 3486
spec 22755 1958 22756
spec 22746 51 22757
spec 2942 17 3486
mp 3178 22759 3486
mp 22738 22758 22760
mp 22680 22731 22761
mp 21929 22762 3486
mp 22651 22672 22763
+ 371 371
= 22765 2587
spec 22641 371 3486
= 22765 1
+ 3748 371
= 22769 3758
refl 22769
law 22771
subst 22770 371 3748 3829 22772
+ 1 371
= 22765 22774
refl 22765
law 22776
subst 22775 371 3748 3829 22777
subst 22768 22769 3843 22773 22778
subst 22768 3843 3750 3844 22779
subst 22768 3750 2587 3840 22780
mp 22766 22767 22781
intro 22782
mp 22643 22764 22783
+ 1230 51
= 22785 2587
spec 22637 51 3486
= 22785 1
= 22785 9282
refl 22785
law 22790
subst 22789 1230 3749 3834 22791
subst 22788 3753 3750 3777 22792
subst 22788 3750 2587 3840 22793
mp 22786 22787 22794
intro 22795
mp 22639 22784 22796
mp 22105 22107 22797
intro 22798
+ 8348 1
= 22800 127
imp 22801 89
imp 2125 22802
imp 22803 89
imp 22804 3049
= 22623 142
imp 22806 89
imp 2125 22807
imp 22808 89
imp 22809 5354
all 22810
= 2032 255
imp 22812 89
imp 756 22813
imp 22814 89
imp 2046 5358
= 2081 392
imp 22817 89
all 22818
imp 22819 89
imp 22820 89
imp 756 22821
imp 22822 89
imp 811 22823
imp 22824 89
imp 22816 22825
imp 22826 89
imp 22815 22827
all 22828
all 22829
spec 2096 17 3486
spec 22830 371 22831
spec 22811 5 22832
spec 22805 1 22833
mp 22627 22834 3486
subst 3049 1 51 3486 22835
mp 3178 22799 22836
intro 22837
mp 2125 21250 3486
mp 207 22839 3486
mp 441 22838 22840
mp 89 3486 22841
intro 22842
= 0 371
spec 6181 371 6182
mp 2121 22845 7946
+ 0 2932
= 22847 2968
imp 22848 89
all 22849
imp 22850 89
imp 22851 89
all 22852
imp 22853 89
= 22847 21940
imp 22855 89
all 22856
imp 22857 89
imp 22858 89
all 22859
imp 22860 89
imp 22662 2944
imp 6179 22862
imp 22861 22863
spec 22669 0 22670
spec 22864 371 22865
= 22847 22673
imp 22867 89
all 22868
imp 22869 89
imp 22870 89
all 22871
imp 22872 89
= 22847 22681
imp 22874 89
all 22875
imp 22876 89
imp 22877 89
all 22878
imp 22879 89
imp 22695 22861
imp 22880 22881
= 22847 22698
imp 22883 89
all 22884
imp 22885 89
imp 22886 89
all 22887
imp 22888 89
imp 22005 22861
imp 22889 22890
all 22891
spec 22727 0 22728
spec 22892 1958 22893
spec 22882 371 22894
= 21922 2958
imp 22896 89
all 22897
imp 22898 89
imp 22899 89
all 22900
imp 22901 89
spec 22746 0 22757
spec 2966 17 3486
mp 3254 22904 3486
mp 22902 22903 22905
mp 22873 22895 22906
mp 21929 22907 3486
mp 22854 22866 22908
mp 6179 22909 6194
mp 22639 22910 22796
mp 22844 22846 22911
intro 22912
subst 3049 1 0 3486 22835
mp 3254 22913 22914
mp 89 3486 22915
intro 22916
mp 207 22843 22917
intro 22918
dne 22919
intro 22920
mp 22624 3486 3486
intro 22922
intro 22923
mp 22626 3486 22924
intro 22925
dne 22926
mp 22624 22921 22927
intro 22928
mp 22626 3486 20993
intro 22930
dne 22931
mp 2125 22929 22932
intro 22933
mp 22627 22934 3486
mp 89 3486 22935
intro 22936
gen 22937
mp 22629 3486 22938
intro 22939
dne 22940
mp 89 3486 22941
intro 22942
gen 22943
mp 22632 22635 22944
intro 22945
dne 22946
intro 22947
gen 22948
mp 2977 22622 22949
intro 22950
+ 1227 2932
= 22952 2958
imp 22953 89
all 22954
imp 22955 89
imp 22956 89
all 22957
imp 22958 89
imp 2121 2948
imp 22960 89
* 2587 0
+ 1958 22962
= 22963 2958
imp 22964 89
all 22965
imp 22966 89
spec 22957 0 3486
+ 677 22962
* 2587 2606
+ 0 22970
= 22969 22971
spec 22965 2606 3486
= 22963 1
* 2946 2946
* 7864 7864
= 22976 1
+ 2606 2606
+ 2606 22978
+ 2606 22979
* 2587 677
+ 0 22981
= 1 22982
= 22982 1
+ 0 22980
spec 3 22980 3486
= 22982 2
= 22981 1
* 3750 2606
* 3750 677
= 22990 1
* 51 2606
* 3749 2606
+ 22992 22993
* 3749 677
+ 12077 22995
= 22996 1
+ 2606 22993
+ 677 22995
= 22999 1869
= 22995 1
* 3748 2606
+ 22992 23002
* 3748 677
+ 12077 23004
= 23005 1
+ 2606 23002
+ 677 23004
= 23008 1869
= 23004 1
+ 22992 22992
+ 12077 12077
= 23012 1
+ 2606 22992
+ 677 12077
= 23015 1869
spec 56 2606 3486
refl 23014
law 23018
subst 23016 22992 2606 23017 23019
+ 1 12077
= 23012 23021
refl 23011
law 23023
subst 23022 22992 2606 23017 23024
subst 23013 23014 22978 23020 23025
spec 3887 2606 3893
subst 23010 23011 22978 23026 23027
refl 23007
law 23029
subst 23009 23002 22978 23028 23030
+ 1 23004
= 23005 23032
refl 23003
law 23034
subst 23033 22992 2606 23017 23035
subst 23006 23007 22979 23031 23036
spec 9679 2606 9680
subst 23001 23003 22979 23037 23038
refl 22998
law 23040
subst 23000 22993 22979 23039 23041
+ 1 22995
= 22996 23043
refl 22994
law 23045
subst 23044 22992 2606 23017 23046
subst 22997 22998 22980 23042 23047
spec 9695 2606 9696
subst 22991 22994 22980 23048 23049
= 22981 18346
refl 22970
law 23052
subst 23051 2587 3750 3839 23053
subst 22988 22989 22980 23050 23054
refl 22971
law 23056
subst 22987 22970 22980 23055 23057
subst 22984 22985 22980 22986 23058
subst 22983 22971 22980 23059 23057
* 2143 2143
* 8459 8459
= 23062 1
+ 22978 22978
+ 677 677
+ 23065 1
+ 677 1869
= 23066 23067
+ 1958 5
+ 23069 1
+ 1958 8
= 23070 23071
all 23072
spec 23 2606 3486
spec 23073 2606 23074
spec 23068 22978 23075
* 1 2143
+ 23077 23077
* 5 8459
+ 23079 23079
= 23080 1
+ 22978 23077
+ 23065 23079
= 23083 23066
* 5 8
+ 677 59
= 23085 23086
spec 73 1 8441
spec 23087 1 23088
refl 23082
law 23090
subst 23084 23077 22978 23089 23091
+ 1 23079
= 23080 23093
refl 23078
law 23095
subst 23094 23077 22978 23089 23096
subst 23081 23082 23064 23092 23097
* 8459 1
+ 59 59
= 23099 23100
spec 80 1 3486
spec 79 1 23102
spec 23101 2143 23103
subst 23063 23078 23064 23098 23104
subst 23063 23064 22980 23076 23105
* 2143 2946
* 8459 7864
= 23108 23099
refl 23107
law 23110
subst 23109 2946 2143 7901 23111
* 1 7864
= 22976 23113
refl 22975
law 23115
subst 23114 2946 2143 7901 23116
subst 22977 23107 23061 23112 23117
subst 22977 23061 22980 23106 23118
subst 22977 22980 22971 23060 23119
+ 2606 22962
= 23121 22976
subst 7903 2946 5 3486 7899
subst 1998 5 2946 23123 4888
+ 22976 22962
= 23125 1
= 1 22976
subst 23127 22975 22980 23119 23116
+ 22980 0
add0 22980
law 23130
+ 22980 22962
+ 677 23065
+ 677 23133
+ 23134 22962
+ 23134 1
= 23135 23136
= 22962 1
* 3750 0
mul0 3750
law 23140
* 1 0
= 22962 23142
refl 22962
law 23144
subst 23143 2587 3750 3839 23145
subst 23138 23139 0 23141 23146
refl 23132
law 23148
subst 23137 22962 0 23147 23149
+ 1 22962
= 23125 23151
+ 22975 22962
refl 23153
law 23154
subst 23152 22975 22980 23119 23155
subst 23126 23132 23129 23150 23156
subst 23126 23129 22980 23131 23157
subst 23126 22980 22975 23128 23158
subst 23122 2946 5 23124 23159
subst 22974 22975 22971 23120 23160
mp 22972 22973 23161
intro 23162
mp 22967 22968 23163
intro 23164
intro 23165
mp 2947 7908 3486
intro 23167
mp 22961 23166 23168
mp 22959 3486 23169
intro 23170
gen 23171
mp 2949 3486 23172
intro 23173
dne 23174
intro 23175
mp 2950 3486 3486
intro 23177
intro 23178
mp 2952 3486 23179
intro 23180
dne 23181
mp 2950 23176 23182
intro 23183
mp 2952 3486 7928
intro 23185
dne 23186
mp 2121 23184 23187
intro 23188
mp 2954 3486 3486
intro 23190
intro 23191
mp 2956 3486 23192
intro 23193
dne 23194
mp 2121 23195 7946
mp 2953 23189 23196
intro 23197
gen 23198
mp 2967 22951 23199
intro 23200
= 22952 2934
imp 23202 89
all 23203
imp 23204 89
imp 23205 89
all 23206
imp 23207 89
imp 2013 2922
imp 23209 89
= 22963 2934
imp 23211 89
all 23212
imp 23213 89
spec 23206 0 3486
+ 2606 1
* 2587 23216
+ 51 23217
= 22969 23218
spec 23212 23216 3486
* 2542 2542
= 23221 1
+ 1 22980
+ 1 23223
+ 1 23224
+ 1 23225
+ 51 23226
+ 677 5
* 2587 23228
+ 51 23229
= 1 23230
= 23230 585
= 23229 1
+ 1 2606
* 3750 23234
+ 5 677
* 3750 23236
= 23237 1
+ 1 22979
+ 1 23239
+ 1 23240
+ 23234 23241
+ 5 23133
+ 5 23243
+ 5 23244
+ 23236 23245
= 23246 1
+ 2606 23241
+ 1 23248
+ 677 23245
+ 5 23250
= 23251 8
= 23250 1
+ 2606 23240
+ 1 23254
+ 677 23244
+ 5 23256
= 23257 8
= 23256 1
+ 2606 23239
+ 1 23260
+ 677 23243
+ 5 23262
= 23263 8
+ 677 8
+ 5 1869
= 23265 23266
+ 5 1959
= 23071 23268
all 23269
spec 34 2606 3486
spec 23270 1 23271
spec 23267 22979 23272
refl 23261
law 23274
subst 23264 23260 23223 23273 23275
spec 23267 23239 23272
subst 23259 23261 23224 23276 23277
refl 23255
law 23279
subst 23258 23254 23224 23278 23280
spec 23267 23240 23272
subst 23253 23255 23225 23281 23282
refl 23249
law 23284
subst 23252 23248 23225 23283 23285
+ 23236 1
= 23287 23266
spec 23 1 3486
spec 22 2606 23289
spec 23288 23241 23290
subst 23247 23249 23226 23286 23291
* 51 23234
* 3749 23234
+ 23293 23294
* 51 23236
* 3749 23236
+ 23296 23297
= 23298 1
+ 23234 23294
+ 23236 23297
= 23301 23287
= 23297 1
+ 1 22978
+ 1 23304
+ 23234 23305
+ 5 23065
+ 5 23307
+ 23236 23308
= 23309 1
+ 2606 23305
+ 1 23311
+ 677 23308
+ 5 23313
= 23314 8
= 23313 1
+ 2606 23304
+ 1 23317
+ 677 23307
+ 5 23319
= 23320 8
spec 23267 22978 23272
refl 23318
law 23323
subst 23321 23317 23239 23322 23324
spec 23267 23304 23272
subst 23316 23318 23240 23325 23326
refl 23312
law 23328
subst 23315 23311 23240 23327 23329
spec 23288 23305 23290
subst 23310 23312 23241 23330 23331
* 3748 23234
+ 23293 23333
* 3748 23236
+ 23296 23335
= 23336 1
+ 23234 23333
+ 23236 23335
= 23339 23287
= 23335 1
+ 23234 23234
+ 23236 23236
= 23343 1
+ 2606 23234
+ 1 23345
+ 677 23236
+ 5 23347
= 23348 8
spec 23267 2606 23272
refl 23346
law 23351
subst 23349 23345 23304 23350 23352
spec 23288 23234 23290
subst 23344 23346 23305 23353 23354
+ 23293 23293
+ 23296 23296
= 23357 1
+ 23234 23293
+ 23236 23296
= 23360 23287
= 23296 1
+ 55 22992
+ 373 12077
= 23364 1
+ 1 22992
+ 5 12077
= 23367 8
refl 23366
law 23369
subst 23368 22992 2606 23017 23370
= 23364 23021
refl 23363
law 23373
subst 23372 55 1 7875 23374
subst 23365 23366 23234 23371 23375
spec 3871 1 3872
spec 3870 2606 23377
subst 23362 23363 23234 23376 23378
refl 23359
law 23380
subst 23361 23293 23234 23379 23381
+ 1 23296
= 23357 23383
refl 23356
law 23385
subst 23384 23293 23234 23379 23386
subst 23358 23359 23342 23382 23387
spec 3887 23234 3893
subst 23341 23356 23342 23388 23389
subst 23341 23342 23305 23355 23390
refl 23338
law 23392
subst 23340 23333 23305 23391 23393
+ 1 23335
= 23336 23395
refl 23334
law 23397
subst 23396 23293 23234 23379 23398
subst 23337 23338 23306 23394 23399
spec 9679 23234 9680
subst 23303 23334 23306 23400 23401
subst 23303 23306 23241 23332 23402
refl 23300
law 23404
subst 23302 23294 23241 23403 23405
+ 1 23297
= 23298 23407
refl 23295
law 23409
subst 23408 23293 23234 23379 23410
subst 23299 23300 23242 23406 23411
spec 9695 23234 9696
subst 23238 23295 23242 23412 23413
subst 23238 23242 23226 23292 23414
* 3750 23216
* 3750 23228
= 23417 9693
+ 1 677
= 1869 23419
spec 15 2606 3486
spec 23420 1 23421
refl 23416
law 23423
subst 23418 23216 23234 23422 23424
* 1 23228
= 23229 23426
refl 23217
law 23428
subst 23427 2587 3750 3839 23429
subst 23233 23416 23235 23425 23430
subst 23233 23235 23226 23415 23431
refl 23218
law 23433
subst 23232 23217 23226 23432 23434
subst 23231 23218 23227 23435 23434
+ 51 2143
* 23437 23437
+ 51 8459
* 23439 23439
= 23440 1
+ 23437 23224
+ 5 23134
+ 5 23443
+ 23439 23444
= 23445 1
+ 2143 23224
+ 51 23447
+ 8459 23444
+ 51 23449
= 23450 585
+ 8459 1
+ 5 8
= 23452 23453
spec 22 1 23289
spec 23454 23224 23455
refl 23448
law 23457
subst 23451 23447 23226 23456 23458
+ 23439 1
+ 51 23452
= 23460 23461
spec 3765 2143 3766
spec 23462 23224 23463
subst 23446 23448 23227 23459 23464
* 51 23437
* 2143 23437
+ 23466 23467
* 51 23439
* 8459 23439
+ 23469 23470
= 23471 1
+ 23437 23467
+ 23439 23470
= 23474 23460
= 23470 1
+ 23304 23304
+ 23307 23307
= 23478 1
+ 22978 23304
+ 1 23480
+ 23065 23307
+ 5 23482
= 23483 8
= 23482 1
+ 2606 23317
+ 677 23319
= 23487 1869
refl 23486
law 23489
subst 23488 23317 23239 23322 23490
spec 23068 23304 23075
subst 23485 23486 23260 23491 23492
subst 23485 23260 23223 23273 23493
refl 23481
law 23495
subst 23484 23480 23223 23494 23496
+ 23307 1
+ 5 23066
= 23498 23499
spec 22 22978 23289
spec 23500 23304 23501
subst 23479 23481 23224 23497 23502
* 1 23437
+ 23504 23504
* 5 23439
+ 23506 23506
= 23507 1
+ 23304 23504
+ 23307 23506
= 23510 23498
= 23506 1
+ 52 23077
+ 8422 23079
= 23514 1
+ 1 23077
+ 5 23079
= 23517 8
refl 23516
law 23519
subst 23518 23077 22978 23089 23520
= 23514 23093
refl 23513
law 23523
subst 23522 52 1 8428 23524
subst 23515 23516 23304 23521 23525
spec 8440 2143 8442
subst 23512 23513 23304 23526 23527
refl 23509
law 23529
subst 23511 23504 23304 23528 23530
+ 1 23506
= 23507 23532
refl 23505
law 23534
subst 23533 23504 23304 23528 23535
subst 23508 23509 23477 23531 23536
spec 23101 23437 23103
subst 23476 23505 23477 23537 23538
subst 23476 23477 23224 23503 23539
refl 23473
law 23541
subst 23475 23467 23224 23540 23542
+ 1 23470
= 23471 23544
= 23469 1
* 51 2143
+ 1849 23547
* 51 8459
+ 1849 23549
= 23550 1
+ 51 23547
+ 51 23549
= 23553 585
= 23549 1
spec 3870 1 23377
subst 23555 3886 2143 7884 23556
refl 23552
law 23558
subst 23554 23547 2143 23557 23559
+ 1 23549
= 23550 23561
refl 23548
law 23563
subst 23562 1849 51 3855 23564
subst 23551 23552 23437 23560 23565
spec 3867 2143 3873
subst 23546 23548 23437 23566 23567
refl 23468
law 23569
subst 23545 23466 23437 23568 23570
subst 23472 23473 23442 23543 23571
* 23439 1
+ 55 23099
= 23573 23574
spec 3891 2143 3892
spec 23575 23437 23576
subst 23441 23468 23442 23572 23577
subst 23441 23442 23227 23465 23578
* 23437 2556
* 23439 2542
= 23581 23573
= 2542 1
+ 2143 51
+ 8459 51
= 23585 1
+ 1 585
+ 5 585
= 23588 3763
spec 34 1 3486
spec 33 51 23590
spec 23589 1 23591
+ 1 9282
+ 5 51
+ 5 23594
= 23595 8
spec 15 1 3486
spec 14 51 23597
refl 23593
law 23599
subst 23596 9282 585 23598 23600
spec 23454 51 23455
subst 23586 23593 23587 23601 23602
subst 23586 23587 23437 23592 23603
= 2542 9282
refl 2556
law 23606
subst 23605 2126 2143 7891 23607
subst 23583 23584 23437 23604 23608
refl 23580
law 23610
subst 23582 2556 23437 23609 23611
* 1 2542
= 23221 23613
refl 13269
law 23615
subst 23614 2556 23437 23609 23616
subst 23222 23580 23438 23612 23617
subst 23222 23438 23227 23579 23618
subst 23222 23227 23218 23436 23619
= 23121 23221
= 1 2542
subst 23622 2556 5 3486 23607
subst 1998 5 2556 23623 4888
+ 23221 22962
= 23625 1
= 1 23221
subst 23627 13269 23227 23619 23616
+ 23227 0
add0 23227
law 23630
+ 23227 22962
+ 5 23444
+ 5 23633
+ 51 23634
+ 23635 22962
+ 23635 1
= 23636 23637
refl 23632
law 23639
subst 23638 22962 0 23147 23640
= 23625 23151
+ 13269 22962
refl 23643
law 23644
subst 23642 13269 23227 23619 23645
subst 23626 23632 23629 23641 23646
subst 23626 23629 23227 23631 23647
subst 23626 23227 13269 23628 23648
subst 23621 2556 5 23624 23649
subst 22974 13269 23218 23620 23650
mp 23219 23220 23651
intro 23652
mp 23214 23215 23653
intro 23654
intro 23655
mp 2921 18928 3486
intro 23657
mp 23210 23656 23658
mp 23208 3486 23659
intro 23660
gen 23661
mp 2923 3486 23662
intro 23663
dne 23664
intro 23665
mp 2924 3486 3486
intro 23667
intro 23668
mp 2926 3486 23669
intro 23670
dne 23671
mp 2924 23666 23672
intro 23673
mp 2926 3486 18948
intro 23675
dne 23676
mp 2013 23674 23677
intro 23678
mp 2928 3486 3486
intro 23680
intro 23681
mp 2930 3486 23682
intro 23683
dne 23684
mp 2121 23685 7946
mp 2927 23679 23686
intro 23687
gen 23688
mp 2943 23201 23689
intro 23690
imp 1783 201
imp 1223 23692
spec 4999 371 5000
spec 23693 1 23694
mp 2125 23695 3486
imp 7980 1783
imp 598 23697
spec 225 51 3486
spec 23698 1 23699
mp 206 3486 19318
intro 23701
mp 6180 19280 23702
mp 598 23700 23703
subst 441 51 1 3486 7605
mp 441 3486 23705
intro 23706
mp 7980 23704 23707
mp 1783 23696 23708
mp 195 4986 23709
intro 23710
dne 23711
mp 441 3486 23712
intro 23713
mp 1784 23714 5481
intro 23715
dne 23716
intro 23717
intro 23718
gen 23719
mp 2918 23691 23720
intro 23721
imp 8205 89
imp 23723 89
imp 1791 23724
imp 23725 89
imp 23726 89
all 23727
imp 23728 89
imp 2891 23729
imp 23729 2891
imp 23731 89
imp 23730 23732
imp 7951 89
imp 7974 89
imp 23735 89
imp 1791 23736
imp 23737 89
imp 23738 89
all 23739
imp 23740 89
imp 23734 23741
imp 23741 23734
imp 23743 89
imp 23742 23744
imp 23745 89
spec 2652 17 3486
spec 23746 5 23747
mp 23730 3486 3486
intro 23749
intro 23750
mp 23733 23748 23751
intro 23752
dne 23753
mp 2891 23754 3486
= 19533 142
imp 23756 89
all 23757
* 3572 1
= 23759 3018
imp 23760 89
all 23761
imp 23762 89
* 3570 1
= 23764 677
imp 23765 89
all 23766
imp 23767 89
* 3018 1
= 23769 5
imp 23770 89
all 23771
imp 23772 89
imp 23768 23773
spec 2875 1958 3486
spec 23774 127 23775
= 23764 5
imp 23777 89
all 23778
imp 23779 89
= 23759 3569
imp 23781 89
all 23782
imp 23783 89
= 23759 3577
imp 23785 89
all 23786
imp 23787 89
= 23764 3586
imp 23789 89
all 23790
imp 23791 89
+ 3586 5
= 23764 23793
imp 23794 89
all 23795
imp 23796 89
imp 23780 23797
imp 23792 23798
* 3569 1
= 23800 17
imp 23801 89
all 23802
imp 23803 89
= 23800 5
imp 23805 89
all 23806
imp 23807 89
= 23800 18
imp 23809 89
all 23810
imp 23811 89
imp 23808 23812
imp 23804 23813
all 23814
spec 2880 2621 3486
spec 23815 3569 23816
spec 23799 3570 23817
= 19533 3576
imp 23819 89
all 23820
imp 23821 89
imp 23773 23768
spec 2883 1958 3486
spec 23823 3568 23824
= 2191 5
imp 23826 89
all 23827
imp 23828 89
= 23769 677
imp 23830 89
all 23831
imp 23832 89
imp 23829 23833
spec 2883 17 3486
spec 23834 255 23835
mp 20073 23836 3486
mp 23822 23825 23837
mp 23788 23818 23838
= 19533 3568
imp 23840 89
all 23841
imp 23842 89
spec 23823 3018 23824
spec 23834 142 23835
mp 2777 23845 3486
mp 23843 23844 23846
mp 23784 23839 23847
subst 23780 3571 1227 3486 23848
mp 23763 23776 23849
imp 4920 5911
imp 23851 89
imp 23852 89
imp 1813 23853
imp 23854 89
imp 23855 89
imp 448 23856
imp 23857 89
imp 23858 89
all 23859
imp 23860 89
imp 23861 89
all 23862
imp 23863 89
spec 5952 17 3486
imp 4915 5016
imp 23866 89
imp 23867 89
imp 2620 23868
imp 23869 89
imp 23870 89
imp 450 23871
imp 23872 89
imp 23873 89
all 23874
imp 23875 89
spec 23862 5 3486
spec 23874 1 3486
= 3570 208
imp 23879 89
all 23880
= 3572 0
imp 23882 89
spec 213 3572 3486
= 1227 0
imp 23885 89
spec 2609 1227 3486
spec 2609 127 3486
imp 19271 89
spec 2885 127 3486
mp 23889 23890 3486
mp 450 23888 23891
mp 23886 23887 23892
mp 23883 23884 23893
* 4914 208
* 677 208
= 23895 23896
* 5264 208
= 23898 19515
imp 23899 5265
* 3571 208
= 23901 236
= 3571 5
imp 23902 23903
all 23904
spec 244 4914 3486
spec 23905 677 23906
spec 23900 1 23907
* 5264 1
= 23909 2869
* 5264 3569
= 23911 1
* 2217 2217
* 23913 23913
* 20179 20179
+ 23914 23915
* 677 3570
* 6229 6229
* 23918 23918
* 19650 19650
+ 23919 23920
= 23921 1
+ 4210 3586
= 23923 1
* 3018 5
* 23925 23925
* 3568 17
* 23927 23927
= 23928 1
* 142 3018
* 142 23930
* 5 23931
* 5 23932
* 1958 3569
= 1 23934
= 23934 1
* 677 23931
spec 18440 23931 18441
= 23934 2869
* 255 2274
= 8790 23940
spec 19581 142 19582
spec 23941 3018 23942
refl 23917
law 23944
subst 23939 3570 23931 23943 23945
subst 23936 23937 23933 23938 23946
subst 23935 23917 23933 23947 23945
* 19451 19451
* 17 3568
* 23950 23950
= 23951 1
* 3018 19451
* 5 23953
* 3568 23950
* 17 23955
= 23956 70
= 23955 1
* 5 23930
* 142 23959
* 255 3568
* 17 23961
* 255 23962
= 23963 1
* 19458 23930
spec 19822 23930 19823
* 2189 23930
* 6341 23961
* 1 23961
= 23968 23969
refl 23967
law 23971
subst 23970 2189 19458 19826 23972
= 1 23968
* 6341 1
= 23975 21522
spec 19581 5 19582
spec 23976 23930 23977
subst 23974 23967 23960 23978 23972
subst 23964 23967 23965 23973 23979
subst 23964 23965 23932 23966 23980
* 142 19451
* 142 23982
* 255 23950
* 255 23984
= 23985 2274
= 23984 1
* 19458 3018
spec 19822 3018 19823
* 2189 3018
* 6341 3568
= 23991 13368
refl 23990
law 23993
subst 23992 2189 19458 19826 23994
= 1 23991
spec 23976 3018 23977
subst 23996 23990 23982 23997 23994
subst 23987 23990 23988 23995 23998
subst 23987 23988 23959 23989 23999
refl 23983
law 24001
subst 23986 23982 23959 24000 24002
spec 23941 19451 23942
subst 23958 23983 23960 24003 24004
subst 23958 23960 23932 23981 24005
refl 23954
law 24007
subst 23957 23953 23932 24006 24008
* 23950 1
* 17 8790
= 24010 24011
spec 6361 3018 6362
spec 24012 19451 24013
subst 23952 23954 23933 24009 24014
* 19451 23925
* 23950 23927
= 24017 24010
= 23927 1
* 255 2795
= 24020 1
* 19458 142
spec 19822 142 19823
* 6341 255
= 24024 13458
refl 19468
law 24026
subst 24025 2189 19458 19826 24027
= 1 24024
spec 23976 142 23977
subst 24029 19468 19459 24030 24027
subst 24021 19468 24022 24028 24031
subst 24021 24022 19451 24023 24032
= 19891 2274
refl 19283
law 24035
subst 24034 2189 19458 19826 24036
spec 23941 5 23942
subst 24019 19283 19459 24037 24038
subst 24019 19459 19451 24033 24039
refl 24016
law 24041
subst 24018 23925 19451 24040 24042
* 1 23927
= 23928 24044
refl 23926
law 24046
subst 24045 23925 19451 24040 24047
subst 23929 24016 23949 24043 24048
subst 23929 23949 23933 24015 24049
subst 23929 23933 23917 23948 24050
= 2606 23928
= 1 23927
refl 23925
law 24054
subst 24053 23925 255 3486 24055
subst 6945 255 23925 24056 6947
subst 24052 23925 255 24057 24047
subst 9736 23926 23917 24051 24058
subst 23924 3568 23917 24059 3486
+ 3348 23920
= 24061 23923
= 1 6229
refl 2217
law 24064
subst 24063 2217 836 3486 24065
+ 4210 3348
= 24067 23923
= 1 1485
refl 161
law 24070
subst 24069 161 392 3486 24071
refl 5629
law 24073
subst 24068 392 161 24072 24074
subst 24062 836 2217 24066 24075
subst 23922 5629 23917 24060 24076
* 17 23931
* 17 24078
* 17 24079
* 17 24080
* 127 23931
* 127 24082
* 127 24083
* 127 24084
+ 24081 24085
= 1 23921
+ 24085 24081
* 255 23961
* 142 24089
* 142 24090
* 142 24091
* 142 24092
+ 24093 1
+ 1 24093
= 24094 24095
spec 15 24085 3486
spec 24096 24081 24097
+ 24085 23915
+ 24093 23920
= 24100 24094
= 23920 1
* 17 3018
* 17 24103
* 24104 24104
* 19654 19654
= 24106 1
* 24103 24104
* 17 24108
* 19653 19654
* 127 24110
= 24111 607
= 24110 1
* 3018 24104
* 17 24114
* 3568 19654
* 127 24116
= 24117 607
= 24116 1
* 17 23930
* 17 24120
* 142 24121
* 127 23961
* 127 24123
* 255 24124
= 24125 1
* 142 24120
* 17 24127
* 255 24123
* 127 24129
= 24130 607
= 24129 1
* 2800 23930
spec 19565 23930 19566
* 161 23930
* 1485 23961
= 24136 23969
refl 24135
law 24138
subst 24137 161 2800 19559 24139
= 1 24136
spec 19577 23930 19583
subst 24141 24135 24127 24142 24139
subst 24132 24135 24133 24140 24143
subst 24132 24133 24078 24134 24144
refl 24128
law 24146
subst 24131 24127 24078 24145 24147
* 2800 24120
spec 19565 24120 19566
* 161 24120
* 1485 24123
* 1 24123
= 24152 24153
refl 24151
law 24155
subst 24154 161 2800 19559 24156
= 1 24152
spec 19577 24120 19583
subst 24158 24151 24122 24159 24156
subst 24126 24151 24149 24157 24160
subst 24126 24149 24128 24150 24161
subst 24126 24128 24079 24148 24162
* 142 24104
* 142 24164
* 255 19654
* 255 24166
= 24167 2274
= 24166 1
* 142 24103
* 17 24170
* 255 19653
* 127 24172
= 24173 607
= 24172 1
* 2800 3018
spec 19565 3018 19566
* 161 3018
* 1485 3568
= 24179 13368
refl 24178
law 24181
subst 24180 161 2800 19559 24182
= 1 24179
spec 19577 3018 19583
subst 24184 24178 24170 24185 24182
subst 24175 24178 24176 24183 24186
subst 24175 24176 24120 24177 24187
refl 24171
law 24189
subst 24174 24170 24120 24188 24190
* 2800 24103
spec 19565 24103 19566
* 161 24103
* 1485 19653
* 1 19653
= 24195 24196
refl 24194
law 24198
subst 24197 161 2800 19559 24199
= 1 24195
spec 19577 24103 19583
subst 24201 24194 24164 24202 24199
subst 24169 24194 24192 24200 24203
subst 24169 24192 24171 24193 24204
subst 24169 24171 24121 24191 24205
refl 24165
law 24207
subst 24168 24164 24121 24206 24208
spec 23941 24104 23942
subst 24119 24165 24122 24209 24210
subst 24119 24122 24079 24163 24211
refl 24115
law 24213
subst 24118 24114 24079 24212 24214
* 19653 1
* 127 8790
= 24216 24217
spec 19549 3018 19550
spec 24218 24104 24219
subst 24113 24115 24080 24215 24220
refl 24109
law 24222
subst 24112 24108 24080 24221 24223
* 19654 1
* 127 24216
= 24225 24226
spec 19549 24103 19550
spec 24227 24104 24228
subst 24107 24109 24081 24224 24229
* 24104 20179
* 19654 19650
= 24232 24225
= 19650 1
= 19710 1
= 19714 607
= 19713 1
spec 19565 142 19566
= 19719 13458
refl 20247
law 24240
subst 24239 161 2800 19559 24241
= 1 19719
spec 19577 142 19583
subst 24243 20247 20242 24244 24241
subst 24237 20247 20192 24242 24245
subst 24237 20192 24103 24238 24246
refl 20243
law 24248
subst 24236 20242 24103 24247 24249
spec 19565 2800 19566
subst 24235 20243 24104 24250 24251
= 19735 8990
refl 20263
law 24254
subst 24253 161 2800 19559 24255
* 1 1485
= 19650 24257
refl 20179
law 24259
subst 24258 161 2800 19559 24260
subst 24234 20263 20238 24256 24261
subst 24234 20238 24104 24252 24262
refl 24231
law 24264
subst 24233 20179 24104 24263 24265
* 1 19650
= 23920 24267
refl 23915
law 24269
subst 24268 20179 24104 24263 24270
subst 24102 24231 24105 24266 24271
subst 24102 24105 24081 24230 24272
refl 24099
law 24274
subst 24101 23915 24081 24273 24275
+ 1 23920
= 23921 24277
= 23919 1
* 127 3018
* 127 24280
* 24281 24281
* 142 3568
* 142 24283
* 24284 24284
= 24285 1
* 24280 24281
* 127 24287
* 24283 24284
* 142 24289
= 24290 2191
= 24289 1
* 3018 24281
* 127 24293
* 3568 24284
* 142 24295
= 24296 2191
= 24295 1
* 127 23930
* 127 24299
* 142 24300
* 142 23961
* 142 24302
* 255 24303
= 24304 1
* 142 24299
* 127 24306
* 255 24302
* 142 24308
= 24309 2191
= 24308 1
* 8909 23930
* 142 2274
= 14022 24313
spec 19480 142 19481
spec 24314 23930 24315
* 2217 23930
* 6229 23961
= 24318 23969
refl 24317
law 24320
subst 24319 2217 8909 14185 24321
= 1 24318
* 6229 1
* 255 2191
= 24324 24325
spec 19581 127 19582
spec 24326 23930 24327
subst 24323 24317 24306 24328 24321
subst 24311 24317 24312 24322 24329
subst 24311 24312 24082 24316 24330
refl 24307
law 24332
subst 24310 24306 24082 24331 24333
* 8909 24299
spec 24314 24299 24315
* 2217 24299
* 6229 24302
* 1 24302
= 24338 24339
refl 24337
law 24341
subst 24340 2217 8909 14185 24342
= 1 24338
spec 24326 24299 24327
subst 24344 24337 24301 24345 24342
subst 24305 24337 24335 24343 24346
subst 24305 24335 24307 24336 24347
subst 24305 24307 24083 24334 24348
* 142 24281
* 142 24350
* 255 24284
* 255 24352
= 24353 2274
= 24352 1
* 142 24280
* 127 24356
* 255 24283
* 142 24358
= 24359 2191
= 24358 1
* 8909 3018
spec 24314 3018 24315
* 2217 3018
* 6229 3568
= 24365 13368
refl 24364
law 24367
subst 24366 2217 8909 14185 24368
= 1 24365
spec 24326 3018 24327
subst 24370 24364 24356 24371 24368
subst 24361 24364 24362 24369 24372
subst 24361 24362 24299 24363 24373
refl 24357
law 24375
subst 24360 24356 24299 24374 24376
* 8909 24280
spec 24314 24280 24315
* 2217 24280
* 6229 24283
* 1 24283
= 24381 24382
refl 24380
law 24384
subst 24383 2217 8909 14185 24385
= 1 24381
spec 24326 24280 24327
subst 24387 24380 24350 24388 24385
subst 24355 24380 24378 24386 24389
subst 24355 24378 24357 24379 24390
subst 24355 24357 24300 24377 24391
refl 24351
law 24393
subst 24354 24350 24300 24392 24394
spec 23941 24281 23942
subst 24298 24351 24301 24395 24396
subst 24298 24301 24083 24349 24397
refl 24294
law 24399
subst 24297 24293 24083 24398 24400
* 24283 1
* 142 8790
= 24402 24403
spec 19480 3018 19481
spec 24404 24281 24405
subst 24292 24294 24084 24401 24406
refl 24288
law 24408
subst 24291 24287 24084 24407 24409
* 24284 1
* 142 24402
= 24411 24412
spec 19480 24280 19481
spec 24413 24281 24414
subst 24286 24288 24085 24410 24415
* 24281 23913
* 24284 23918
= 24418 24411
= 23918 1
* 8909 8909
* 13782 13782
= 24422 1
* 142 8909
* 127 24424
* 255 13782
* 142 24426
= 24427 2191
= 24426 1
* 8909 142
spec 24314 142 24315
* 2217 142
* 6229 255
= 24433 13458
refl 24432
law 24435
subst 24434 2217 8909 14185 24436
= 1 24433
spec 24326 142 24327
subst 24438 24432 24424 24439 24436
subst 24429 24432 24430 24437 24440
subst 24429 24430 24280 24431 24441
refl 24425
law 24443
subst 24428 24424 24280 24442 24444
spec 24314 8909 24315
subst 24423 24425 24281 24445 24446
* 8909 2217
* 13782 6229
= 24449 14022
refl 24448
law 24451
subst 24450 2217 8909 14185 24452
* 1 6229
= 23918 24454
refl 23913
law 24456
subst 24455 2217 8909 14185 24457
subst 24420 24448 24421 24453 24458
subst 24420 24421 24281 24447 24459
refl 24417
law 24461
subst 24419 23913 24281 24460 24462
* 1 23918
= 23919 24464
refl 23914
law 24466
subst 24465 23913 24281 24460 24467
subst 24279 24417 24282 24463 24468
subst 24279 24282 24085 24416 24469
refl 23916
law 24471
subst 24278 23914 24085 24470 24472
subst 23922 24099 24088 24276 24473
subst 23922 24088 24086 24098 24474
subst 24087 23916 24086 24475 24472
* 17 1958
* 17 24477
* 127 1227
* 127 24479
+ 24478 24480
* 24481 23931
+ 24480 23931
* 24483 24089
= 24484 1
* 24478 23931
* 24480 23931
+ 24486 24487
* 24480 24089
* 23931 24089
+ 24489 24490
= 24491 1
+ 24081 24487
* 127 24089
* 127 24494
* 127 24495
* 127 24496
+ 24497 24490
+ 24497 1
= 24498 24499
= 24490 1
* 24479 23931
* 127 24502
* 23930 24089
* 142 24504
= 24505 2191
= 24504 1
* 1227 23931
* 127 24508
* 3018 24089
* 142 24510
= 24511 2191
= 23769 19297
spec 19480 127 19481
spec 24513 23931 24514
refl 24509
law 24516
subst 24512 24508 24083 24515 24517
* 23930 1
* 142 23769
= 24519 24520
spec 19480 1227 19481
spec 24521 23931 24522
subst 24507 24509 24084 24518 24523
refl 24503
law 24525
subst 24506 24502 24084 24524 24526
* 23931 1
* 142 24519
= 24528 24529
spec 19480 24479 19481
spec 24530 23931 24531
subst 24501 24503 24085 24527 24532
refl 24493
law 24534
subst 24500 24487 24085 24533 24535
+ 1 24490
= 24491 24537
= 24489 1
* 24477 23931
* 17 24540
* 24479 24089
* 127 24542
= 24543 607
= 24542 1
* 1958 23931
* 17 24546
* 1227 24089
* 127 24548
= 24549 607
spec 19548 23931 19551
refl 24547
law 24552
subst 24550 24546 24079 24551 24553
* 24479 1
* 127 19533
= 24555 24556
spec 19549 1958 19550
spec 24557 23931 24558
subst 24545 24547 24080 24554 24559
refl 24541
law 24561
subst 24544 24540 24080 24560 24562
* 24480 1
* 127 24555
= 24564 24565
spec 19549 24477 19550
spec 24566 23931 24567
subst 24539 24541 24081 24563 24568
refl 24488
law 24570
subst 24538 24486 24081 24569 24571
subst 24492 24493 24086 24536 24572
* 24483 1
+ 24564 24528
= 24574 24575
+ 23931 5
* 24577 1
+ 24528 59
= 24578 24579
all 24580
spec 80 24478 3486
spec 24581 24480 24582
spec 24576 23931 24583
subst 24485 24488 24086 24573 24584
* 24481 3570
* 24483 3569
= 24587 24574
refl 24586
law 24589
subst 24588 3570 23931 23943 24590
* 1 3569
= 23911 24592
= 5264 1
+ 24480 24478
+ 23931 1
+ 1 23931
= 24596 24597
spec 15 24480 3486
spec 24598 24478 24599
+ 24480 2621
+ 23931 3572
= 24602 24596
spec 19548 1958 19551
refl 24601
law 24605
subst 24603 2621 24478 24604 24606
+ 1 3572
= 5264 24608
spec 24513 1227 24514
refl 4914
law 24611
subst 24609 3572 24480 24610 24612
subst 24594 24601 24595 24607 24613
subst 24594 24595 24481 24600 24614
* 4914 3570
refl 24616
law 24617
subst 24593 4914 24481 24615 24618
subst 23912 24586 24482 24591 24619
subst 23912 24482 24086 24585 24620
subst 23912 24086 23916 24476 24621
subst 23912 23916 23917 24077 24622
subst 23910 3570 208 3486 24623
mp 23897 23908 24624
mp 5882 3486 24625
intro 24626
gen 24627
mp 23881 23894 24628
intro 24629
dne 24630
mp 2624 3486 24631
= 7 23927
imp 24633 89
all 24634
imp 24635 89
= 372 3018
imp 24637 89
all 24638
imp 24639 89
= 372 3568
imp 24641 89
all 24642
imp 24643 89
* 3568 5
= 19230 24645
imp 24646 89
all 24647
imp 24648 89
imp 123 24649
imp 594 24650
imp 24644 24651
= 372 3576
imp 24653 89
all 24654
imp 24655 89
= 19230 13540
imp 24657 89
all 24658
imp 24659 89
imp 123 24660
imp 594 24661
imp 24656 24662
all 24663
spec 19262 1227 19263
spec 24664 1 24665
spec 24652 1 24666
= 143 3018
imp 24668 89
all 24669
imp 24670 89
imp 7010 1783
imp 19228 24672
imp 123 1783
imp 1922 24674
all 24675
spec 140 371 3486
spec 24676 127 24677
spec 24673 1227 24678
spec 2887 127 3486
mp 23889 24680 3486
mp 19224 24679 24681
mp 449 23891 7075
intro 24683
mp 7062 7072 24684
mp 697 7061 24685
mp 7028 24686 7080
subst 7022 7023 127 7024 24687
mp 24671 24682 24688
mp 24640 24667 24689
mp 598 24690 23703
mp 107 24691 19323
subst 24636 55 1 7875 24692
subst 201 19533 142 3486 24693
mp 2226 24632 24694
intro 24695
mp 5234 5082 24696
intro 24697
mp 5237 5098 24698
intro 24699
mp 5240 23878 24700
intro 24701
mp 23876 23877 24702
intro 24703
mp 23864 23865 24704
intro 24705
intro 24706
= 23925 1
* 1227 0
mul0 1227
law 24710
* 3018 0
= 23769 24712
refl 24709
law 24714
subst 24713 0 1 7336 24715
subst 24708 24709 0 24711 24716
= 1 23925
refl 19533
law 24719
subst 24718 19533 142 3486 24720
subst 7329 19533 0 24717 24721
mp 447 3486 24722
intro 24723
mp 448 24724 3486
intro 24725
mp 207 24707 24726
intro 24727
= 161 1
= 2191 19287
refl 19285
law 24731
subst 24730 0 5 7350 24732
subst 24729 19285 0 19291 24733
subst 20277 163 255 3486 20279
subst 7348 163 0 24734 24735
mp 445 3486 24736
intro 24737
mp 446 24738 3486
intro 24739
mp 1813 24728 24740
intro 24741
subst 24730 0 17 20146 24732
subst 19281 19285 0 19291 24743
subst 7390 686 0 24744 19314
mp 3574 3486 24745
intro 24746
mp 3575 24747 3486
intro 24748
mp 2620 24742 24749
mp 5954 3486 24750
intro 24751
gen 24752
mp 23758 23850 24753
intro 24754
dne 24755
mp 5928 3486 24756
intro 24757
gen 24758
mp 8029 3486 24759
intro 24760
dne 24761
mp 5250 3486 24762
intro 24763
gen 24764
mp 814 3486 24765
intro 24766
dne 24767
intro 24768
intro 8095
mp 8205 3486 24770
intro 24771
dne 24772
mp 749 24769 24773
intro 24774
mp 8205 3486 20409
intro 24776
dne 24777
mp 815 24775 24778
intro 24779
mp 23723 3486 3486
intro 24781
intro 24782
mp 23725 3486 24783
intro 24784
dne 24785
mp 23723 24780 24786
intro 24787
mp 23725 3486 3537
intro 24789
dne 24790
mp 1791 24788 24791
intro 24792
mp 23726 24793 3486
mp 5249 3486 24794
intro 24795
gen 24796
mp 23728 23755 24797
intro 24798
dne 24799
intro 24800
imp 4915 207
imp 450 24802
imp 4920 207
imp 448 24804
all 24805
spec 2628 17 3486
spec 24806 5 24807
spec 24803 1 24808
mp 2620 24809 3486
mp 2624 24810 3486
mp 207 24801 24811
intro 24812
intro 24813
intro 24814
intro 24815
gen 24816
gen 24817
gen 24818
mp 2916 23722 24819
intro 24820
intro 7989
gen 24822
mp 2888 24821 24823
intro 24824
spec 6181 1 6182
spec 19411 1 19416
mp 2121 24827 19418
mp 1783 24828 7989
mp 598 24826 24829
mp 2944 24830 7336
intro 24831
intro 24832
gen 24833
mp 2886 24825 24834
intro 24835
= 19533 1958
imp 24837 89
all 24838
imp 24839 89
* 1958 2606
= 24841 677
spec 24838 2606 3486
* 1227 677
= 24844 1
* 70 70
= 2606 1958
= 1 163
refl 70
law 24849
subst 24848 70 5 3486 24850
subst 24847 5 70 24851 6950
* 1 1958
* 1 24853
= 1 20178
= 20178 1
* 8480 8480
= 20237 1
* 17 8480
* 1 24859
= 20241 59
= 20240 1
* 8480 17
spec 21602 17 21603
* 70 17
= 20246 1416
refl 24865
law 24867
subst 24866 70 8480 21578 24868
= 1 20246
spec 6360 17 21612
subst 24870 24865 24859 24871 24868
subst 24862 24865 24863 24869 24872
subst 24862 24863 24853 24864 24873
refl 24860
law 24875
subst 24861 24859 24853 24874 24876
spec 21602 8480 21603
subst 24858 24860 24854 24877 24878
* 8480 70
= 20262 21600
refl 24880
law 24882
subst 24881 70 8480 21578 24883
* 1 163
= 20178 24885
refl 24846
law 24887
subst 24886 70 8480 21578 24888
subst 24856 24880 24857 24884 24889
subst 24856 24857 24854 24879 24890
subst 24855 24846 24854 24891 24888
* 1 8480
* 17 24893
* 127 20186
= 24895 1
* 70 8480
* 163 8802
* 1 8802
= 24898 24899
refl 24897
law 24901
subst 24900 70 8480 21578 24902
= 1 24898
spec 6360 8480 21612
subst 24904 24897 24894 24905 24902
subst 24896 24897 24857 24903 24906
subst 24896 24857 24860 24878 24907
subst 24896 24860 24854 24877 24908
* 17 20130
* 127 20150
= 24911 607
= 20150 1
* 1 70
= 20210 59
refl 24914
law 24916
subst 24915 70 8480 21578 24917
* 8480 1
spec 21602 1 21603
* 70 1
= 20217 64
refl 24921
law 24923
subst 24922 70 8480 21578 24924
= 1 20217
spec 6360 1 21612
subst 24926 24921 20130 24927 24924
subst 24913 24921 24919 24925 24928
subst 24913 24919 24914 24920 24929
subst 24913 24914 24893 24918 24930
refl 24910
law 24932
subst 24912 20130 24893 24931 24933
spec 19548 2606 19551
subst 24845 24910 24894 24934 24935
subst 24845 24894 24854 24909 24936
subst 24845 24854 24846 24892 24937
subst 24845 24846 677 24852 24938
mp 24842 24843 24939
intro 24940
mp 24840 3486 24941
intro 24942
gen 24943
mp 1570 3486 24944
intro 24945
dne 24946
intro 24947
gen 24948
gen 24949
mp 2884 24836 24950
intro 24951
= 2191 2305
imp 24953 89
all 24954
imp 24955 89
= 2274 8704
imp 24957 89
all 24958
imp 24959 89
= 21624 2305
spec 24958 8 3486
* 255 18
= 24963 1
+ 6341 2271
= 24965 1
= 2283 143
refl 2201
law 24968
subst 24967 2191 17 3486 24969
+ 1 2271
= 24965 24971
refl 21625
law 24973
subst 24972 2189 127 3486 24974
subst 24966 2201 2305 24970 24975
* 255 25
+ 6341 2274
= 24977 24978
spec 13405 5 13406
spec 24979 1 24980
subst 24964 21625 2305 24976 24981
mp 24961 24962 24982
intro 24983
mp 24960 3486 24984
intro 24985
gen 24986
mp 20385 3486 24987
intro 24988
dne 24989
mp 24956 3486 24990
intro 24991
gen 24992
mp 610 3486 24993
intro 24994
dne 24995
intro 24996
intro 24997
gen 24998
gen 24999
gen 25000
mp 2881 24952 25001
intro 25002
imp 249 2875
all 25004
all 25005
imp 4968 2875
spec 25005 208 3486
spec 25007 1 25008
mp 4964 25009 4972
gen 25010
intro 25011
all 25007
imp 25005 25013
all 25014
imp 4982 2875
all 25016
ind 25005
mp 25017 25018 5010
imp 1791 1994
imp 25020 89
imp 25021 89
all 25022
spec 2030 5 3486
mp 1913 25024 3486
= 2274 142
imp 25026 89
all 25027
imp 25028 89
= 2430 5
imp 25030 89
all 25031
imp 25032 89
* 2217 1
= 25034 2189
imp 25035 89
all 25036
imp 25037 89
imp 1837 25038
= 23975 2271
imp 25040 89
all 25041
imp 25042 89
imp 1571 25043
all 25044
spec 2767 17 3486
spec 25045 5 25046
spec 25039 1 25047
= 19533 677
imp 25049 89
all 25050
imp 25051 89
imp 25052 1837
imp 5015 2875
spec 25054 5 3486
= 7 2217
imp 25056 89
all 25057
imp 25058 89
= 25 17
imp 25060 89
all 25061
imp 25062 89
s 7023
+ 25064 1
= 25065 2189
imp 25066 89
all 25067
imp 25068 89
imp 136 25069
imp 811 25070
imp 19224 25071
all 19237
spec 19262 17 19263
spec 25073 5 25074
spec 25072 5 25075
mp 19253 25076 20065
imp 3313 89
= 2 17
imp 25079 89
all 25080
imp 25081 89
spec 7068 5 7069
spec 112 5 3486
mp 25082 25083 25084
= 686 1
mul0 17
law 25087
= 607 19285
refl 7456
law 25090
subst 25089 0 5 7350 25091
subst 25086 7456 0 25088 25092
= 1 686
refl 69
law 25095
subst 25094 69 142 3486 25096
subst 7329 69 0 25093 25097
mp 447 3486 25098
intro 25099
subst 206 0 5 3486 7074
mp 1812 25100 25101
intro 25102
mp 25078 25085 25103
mp 594 25077 25104
spec 107 5 3486
mp 25063 25105 25106
subst 25059 373 5 8468 25107
subst 4996 69 142 3486 25108
mp 829 25055 25109
spec 25053 1 25110
* 1227 1958
* 25112 1
= 25113 24844
imp 25114 89
all 25115
imp 25116 89
= 1958 0
imp 25118 89
* 3018 1227
* 25120 1
= 25121 23925
imp 25122 89
all 25123
imp 25124 89
imp 25125 20696
imp 23886 25126
imp 7786 89
* 23927 1
= 25129 24645
imp 25130 89
all 25131
imp 25132 89
imp 25133 1571
imp 25128 25134
all 25135
spec 2772 1958 3486
spec 25136 677 25137
spec 25127 2606 25138
spec 2609 17 3486
mp 2620 25140 20148
mp 25119 25139 25141
= 25121 5
imp 25143 89
all 25144
imp 25145 89
= 3018 1
= 1 24844
refl 24841
law 25149
subst 25148 24841 24854 24937 25150
subst 24856 24854 24841 25151 24891
= 2606 20178
subst 24848 70 127 3486 24850
subst 5214 127 70 25154 18728
subst 25153 70 127 25155 24888
subst 25147 24846 24841 25152 25156
= 13671 1
* 5 1958
* 5 25159
= 1 25112
= 25112 1
* 17 2805
* 127 25163
= 25164 1
* 127 2805
* 17 25166
= 25167 70
= 25166 1
* 6337 17
spec 21667 17 21668
* 686 127
= 25172 1416
refl 18378
law 25174
subst 25173 69 6337 6392 25175
= 1 25172
spec 21678 17 21679
subst 25177 18378 18366 25178 25175
subst 25169 18378 25170 25176 25179
subst 25169 25170 25159 25171 25180
refl 18367
law 25182
subst 25168 18366 25159 25181 25183
spec 21667 6337 21668
* 686 2805
* 1 2805
= 25186 25187
refl 18398
law 25189
subst 25188 69 6337 6392 25190
= 1 25186
spec 21678 6337 21679
subst 25192 18398 18362 25193 25190
subst 25165 18398 18448 25191 25194
subst 25165 18448 18367 25185 25195
subst 25165 18367 25160 25184 25196
* 127 1958
* 127 25198
= 25199 607
= 25198 1
* 17 686
= 25202 70
refl 18417
law 25204
subst 25203 69 6337 6392 25205
* 6337 5
spec 21667 5 21668
* 686 17
= 25209 8480
refl 18425
law 25211
subst 25210 69 6337 6392 25212
= 1 25209
spec 21678 5 21679
subst 25214 18425 18412 25215 25212
subst 25201 18425 25207 25213 25216
subst 25201 25207 18417 25208 25217
subst 25201 18417 18361 25206 25218
refl 18413
law 25220
subst 25200 18412 18361 25219 25221
spec 19548 677 19551
subst 25162 18413 18362 25222 25223
subst 25162 18362 25160 25197 25224
refl 13741
law 25226
subst 25161 13741 25160 25225 25227
* 2805 2805
= 25229 1
subst 25230 18367 25160 25184 25185
* 2805 686
= 25232 9063
refl 18452
law 25234
subst 25233 69 6337 6392 25235
= 13671 6532
refl 13657
law 25238
subst 25237 69 6337 6392 25239
subst 25158 18452 18448 25236 25240
subst 25158 18448 25160 25231 25241
subst 25158 25160 13741 25228 25242
= 2606 13671
subst 5358 142 69 25097 6557
subst 25244 69 142 25245 25239
subst 7788 13657 13741 25243 25246
subst 5536 3018 13741 25247 3486
subst 25146 1227 24841 25157 25248
mp 25117 25142 25249
mp 2873 25111 25250
mp 1571 25048 25251
subst 7433 69 142 3486 25252
subst 25033 70 127 3486 25253
mp 25029 3486 25254
intro 25255
gen 25256
mp 2486 3486 25257
intro 25258
dne 25259
intro 25260
= 23769 1227
imp 25262 89
all 25263
imp 25264 89
= 607 3568
imp 25266 89
all 25267
imp 25268 89
= 8790 5
imp 25270 89
all 25271
imp 25272 89
imp 25273 1837
imp 25269 25274
imp 1571 23829
imp 20386 25276
all 25277
spec 1841 5 3486
spec 25278 1227 25279
spec 25275 1958 25280
= 607 2271
imp 25282 89
all 25283
imp 25284 89
imp 2777 25285
spec 20392 127 20393
spec 25286 127 25287
mp 8030 25288 3486
mp 8157 25281 25289
mp 25265 25290 3486
mp 8062 20377 25291
mp 2487 25261 25292
mp 2689 3486 25293
intro 25294
gen 25295
mp 748 3486 25296
intro 25297
dne 25298
intro 25299
mp 25020 3486 24770
intro 25301
dne 25302
mp 749 25300 25303
intro 25304
mp 25020 3486 3537
intro 25306
dne 25307
mp 1791 25305 25308
intro 25309
mp 25021 25310 3486
mp 611 3486 25311
intro 25312
gen 25313
mp 25023 25025 25314
intro 25315
dne 25316
mp 1571 3486 25317
intro 25318
subst 1998 5 51 3486 4888
spec 97 1 3486
subst 637 51 5 25320 25321
mp 1571 3486 25322
intro 25323
mp 1913 25319 25324
intro 25325
dne 25326
mp 1571 3486 25327
intro 25328
= 48 677
imp 25330 89
all 25331
imp 25332 89
= 7454 1
spec 1569 0 3486
= 7456 1
spec 2611 1 3486
mp 2607 25337 3486
subst 1785 1 0 25338 7335
subst 25336 0 1 25339 7466
mp 25334 25335 25340
intro 25341
intro 25342
spec 1810 2606 3486
mp 25333 25344 3486
mp 2607 25343 25345
intro 25346
subst 3072 677 0 7352 3486
mp 25333 25347 25348
mp 1571 3486 25349
intro 25350
mp 1813 25329 25351
intro 25352
dne 25353
intro 25354
gen 25355
intro 25356
imp 2051 2875
spec 25358 1 3486
mp 756 25359 5146
intro 25360
gen 25361
mp 25005 25357 25362
intro 25363
gen 25364
intro 25365
gen 25366
mp 25015 25019 25367
mp 25006 25012 25368
mp 2876 25003 25369
intro 25370
imp 2809 637
imp 637 2809
imp 25373 89
imp 25372 25374
= 59 8909
imp 25376 89
all 25377
imp 25378 89
imp 25379 749
imp 749 25379
imp 25381 89
imp 25380 25382
imp 25383 89
imp 8004 25384
imp 7433 815
imp 815 7433
imp 25387 89
imp 25386 25388
imp 25389 89
imp 2843 25390
all 25391
spec 2855 5 3486
spec 25392 17 25393
spec 25385 1 25394
mp 2859 25395 3486
mp 25372 3486 3486
intro 25397
intro 25398
mp 25375 25396 25399
intro 25400
dne 25401
subst 1571 69 6337 6392 3486
mp 2809 25402 25403
intro 25404
mp 2860 3486 25405
subst 25094 69 6337 6392 25096
spec 8077 17 8079
mp 637 25408 3486
subst 1571 6337 69 25407 25409
intro 25410
mp 2861 25406 25411
intro 25412
intro 25413
gen 25414
gen 25415
gen 25416
mp 2868 25371 25417
intro 25418
spec 53 17 3486
= 59 163
imp 25421 89
all 25422
imp 25423 89
imp 749 2828
imp 637 25425
all 25426
imp 25427 89
imp 2824 25428
imp 25429 89
imp 25430 89
imp 97 25431
imp 25432 89
= 55 127
imp 25434 89
all 25435
imp 25436 89
imp 815 2828
imp 749 25438
all 25439
imp 25440 89
imp 25437 25441
imp 25442 89
imp 25443 89
imp 2824 25444
imp 25445 89
= 59 12417
imp 25447 89
all 25448
imp 25449 89
imp 6134 25450
imp 7433 25451
imp 25446 25452
= 55 142
imp 25454 89
all 25455
imp 25456 89
imp 705 2828
imp 815 25458
all 25459
imp 25460 89
imp 25457 25461
imp 25462 89
imp 25463 89
imp 25437 25464
imp 25465 89
= 59 8489
imp 25467 89
all 25468
imp 25469 89
imp 2804 25470
imp 2809 25471
imp 25466 25472
all 25473
imp 2785 815
imp 705 25475
all 25476
imp 25477 89
imp 2777 25478
imp 25479 89
imp 25480 89
imp 2781 25481
imp 25482 89
imp 2799 2809
imp 2804 25484
imp 25483 25485
all 25486
all 25487
spec 2816 1 3486
spec 2815 5 25489
spec 25488 51 25490
spec 25474 17 25491
spec 25453 1 25492
spec 2839 1 3486
spec 2838 5 25494
mp 2843 25495 3486
mp 25433 25493 25496
= 8480 70
spec 25422 17 3486
subst 24848 70 8480 21578 24850
mp 25498 25499 25500
intro 25501
mp 25424 25497 25502
mp 2847 25503 3486
subst 1571 8489 17 25420 25504
intro 25505
mp 2848 3486 25506
spec 8171 5 8172
mp 749 25508 3486
intro 25509
mp 2849 25507 25510
intro 25511
intro 25512
gen 25513
gen 25514
gen 25515
mp 2856 25419 25516
intro 25517
spec 97 5 3486
mp 2824 3486 25519
mp 97 3486 25321
spec 2819 1 3486
spec 2818 51 25522
mp 441 25523 7996
intro 25524
intro 25525
gen 25526
mp 2831 25521 25527
intro 25528
mp 2834 25520 25529
intro 25530
intro 25531
gen 25532
gen 25533
mp 2840 25518 25534
intro 25535
subst 1837 5 1 3486 20493
intro 25537
gen 25538
gen 25539
mp 2820 25536 25540
intro 25541
= 59 1037
imp 25543 89
all 25544
imp 25545 89
= 59 6294
imp 25547 89
all 25548
imp 25549 89
= 59 13783
imp 25551 89
all 25552
imp 25553 89
imp 25554 637
imp 25550 25555
all 25556
imp 25557 89
imp 25546 25558
imp 25559 89
imp 25560 89
imp 20086 25561
imp 25562 89
imp 25563 89
all 25564
= 59 19621
imp 25566 89
all 25567
imp 25568 89
imp 25569 2664
all 25570
imp 25571 89
imp 637 25572
imp 25573 89
imp 25574 89
imp 25550 25575
imp 25576 89
imp 25577 89
all 25578
imp 25579 89
spec 2758 19458 3486
spec 25580 8802 25581
= 70 8909
imp 25583 89
all 25584
imp 25585 89
= 607 1037
imp 25587 89
all 25588
imp 25589 89
= 607 6249
imp 25591 89
all 25592
imp 25593 89
mp 25560 3486 3486
intro 25595
intro 25596
mp 25562 3486 25597
intro 25598
dne 25599
mp 25557 3486 3486
intro 25601
intro 25602
mp 25559 25600 25603
intro 25604
dne 25605
spec 25556 17 25606
= 2795 2795
spec 25592 255 3486
refl 2795
law 25610
mp 25608 25609 25611
intro 25612
mp 25594 25607 25613
= 2800 2800
spec 25588 142 3486
refl 2800
law 25617
mp 25615 25616 25618
intro 25619
mp 25590 25614 25620
= 607 13782
imp 25622 89
all 25623
imp 25624 89
= 70 13782
imp 25626 89
all 25627
imp 25628 89
imp 1837 23829
imp 2689 25630
= 2274 17
imp 25632 89
all 25633
imp 25634 89
imp 1571 20529
imp 25635 25636
all 25637
spec 1841 17 3486
spec 25638 5 25639
spec 25631 8909 25640
= 607 13783
imp 25642 89
all 25643
imp 25644 89
= 607 6294
imp 25646 89
all 25647
imp 25648 89
= 59 13946
imp 25650 89
all 25651
imp 25652 89
imp 25653 749
imp 25569 25654
= 70 13783
imp 25656 89
all 25657
imp 25658 89
all 25655
imp 25660 89
imp 25659 25661
= 70 6294
imp 25663 89
all 25664
imp 25665 89
imp 25662 89
imp 25667 89
imp 25666 25668
mp 25667 3486 3486
intro 25670
intro 25671
mp 25669 3486 25672
intro 25673
dne 25674
mp 25660 3486 3486
intro 25676
intro 25677
mp 25662 25675 25678
intro 25679
dne 25680
spec 25655 17 25681
mp 25649 25682 3486
mp 25645 25683 3486
mp 611 25641 25684
= 59 13867
imp 25686 89
all 25687
imp 25688 89
= 6374 2428
imp 25690 89
all 25691
imp 25692 89
imp 1571 25693
all 25694
spec 2767 127 3486
spec 25695 1 25696
spec 25044 142 25697
imp 5270 2785
imp 5311 25699
= 2274 392
imp 25701 89
all 25702
imp 25703 89
all 25700
imp 25705 89
imp 25704 25706
= 2274 836
imp 25708 89
all 25709
imp 25710 89
imp 25707 89
imp 25712 89
imp 25711 25713
mp 25712 3486 3486
intro 25715
intro 25716
mp 25714 3486 25717
intro 25718
dne 25719
mp 25705 3486 3486
intro 25721
intro 25722
mp 25707 25720 25723
intro 25724
dne 25725
spec 25700 1 25726
= 19475 6294
imp 25728 89
all 25729
imp 25730 89
imp 25043 1571
imp 448 25732
imp 25693 1571
imp 446 25734
all 25735
spec 2772 127 3486
spec 25736 1 25737
spec 25733 392 25738
mp 450 25739 3486
subst 19302 607 5 3486 19304
mp 25666 3486 3486
intro 25742
intro 25743
mp 25669 3486 25744
intro 25745
dne 25746
subst 25569 5 607 25741 25747
mp 25731 25740 25748
mp 5270 25727 25749
= 19475 13783
imp 25751 89
all 25752
imp 25753 89
spec 25733 255 25738
mp 450 25755 3486
mp 25659 3486 3486
intro 25757
intro 25758
mp 25662 25675 25759
intro 25760
dne 25761
subst 25653 5 607 25741 25762
mp 25754 25756 25763
mp 2785 25750 25764
mp 705 25698 25765
subst 25689 607 5 3486 25766
mp 25629 25685 25767
mp 25625 3486 25768
intro 25769
gen 25770
mp 1836 25621 25771
intro 25772
dne 25773
mp 25586 3486 25774
intro 25775
gen 25776
mp 25565 25582 25777
intro 25778
dne 25779
mp 2809 3486 25780
intro 25781
= 1 2805
= 1416 0
spec 49 17 3486
subst 25784 0 5 7350 25785
refl 6337
law 25787
subst 25783 6337 0 25786 25788
spec 102 1 3486
subst 1571 0 6337 25789 25790
mp 2809 3486 25791
intro 25792
mp 1813 25782 25793
intro 25794
dne 25795
intro 25796
intro 25797
intro 25798
gen 25799
gen 25800
gen 25801
gen 25802
gen 25803
mp 2817 25542 25804
intro 25805
spec 609 1 3486
mp 450 19500 3486
= 163 17
* 163 208
= 25810 235
* 161 208
* 127 208
= 25812 25813
= 161 127
imp 25814 25815
* 1485 208
= 25817 236
= 1485 5
imp 25818 25819
all 25820
spec 244 163 3486
spec 25821 17 25822
spec 25816 1 25823
= 20223 607
* 161 255
= 25826 1
* 2217 5
* 6229 17
= 25829 1
subst 25830 161 2800 19559 3486
* 5 8909
= 1 25829
* 13782 17
= 25834 1
* 127 19458
* 142 2795
= 25837 1
* 8802 142
spec 20196 142 20197
* 163 142
= 25826 13458
refl 25841
law 25843
subst 25842 163 8802 9205 25844
= 1 25826
spec 20225 142 20226
subst 25846 25841 25836 25847 25844
subst 25838 25841 25839 25845 25848
subst 25838 25839 25832 25840 25849
* 127 2189
* 142 6341
= 25852 2191
refl 25851
law 25854
subst 25853 2189 19458 19826 25855
spec 24314 5 24315
subst 25835 25851 25836 25856 25857
subst 25835 25836 25832 25850 25858
= 25829 8480
refl 25828
law 25861
subst 25860 2217 8909 14185 25862
subst 25830 9067 25832 25859 25863
subst 25833 25828 25832 25864 25862
subst 25827 25839 25832 25840 25845
subst 25827 25832 25828 25865 25866
subst 25827 25828 2800 25831 25867
subst 25825 142 208 3486 25868
mp 25811 25824 25869
mp 25809 3486 25870
intro 25871
gen 25872
mp 19499 25808 25873
intro 25874
dne 25875
mp 1568 25807 25876
intro 25877
mp 611 3486 25878
intro 25879
gen 25880
mp 2763 3486 25881
intro 25882
dne 25883
intro 25884
intro 25885
gen 25886
gen 25887
gen 25888
mp 2773 25806 25889
intro 25890
= 25034 161
imp 25892 89
all 25893
imp 25894 89
spec 25893 1 3486
= 25828 1
* 142 163
= 25898 2191
refl 21677
law 25900
subst 25899 70 5 3486 25901
= 1 25898
= 25898 1
* 127 8480
* 142 8802
= 25906 1
* 5 2217
= 25908 59
refl 6532
law 25910
subst 25909 686 2805 20298 25911
* 1416 17
spec 19464 17 19465
* 607 17
* 2189 127
= 25916 1416
refl 25915
law 25918
subst 25917 607 1416 19470 25919
= 1 25916
spec 19476 17 19482
subst 25921 25915 25905 25922 25919
subst 25907 25915 25913 25920 25923
subst 25907 25913 6532 25914 25924
subst 25907 6532 25187 25912 25925
subst 25899 70 8480 21578 25901
subst 25904 25905 25187 25926 25927
subst 25903 21677 25187 25928 25901
= 9067 1
* 17 1416
= 25836 1
* 8480 127
spec 21602 127 21603
* 70 127
= 25841 9202
refl 25935
law 25937
subst 25936 70 8480 21578 25938
= 1 25841
spec 6360 127 21612
subst 25940 25935 25931 25941 25938
subst 25932 25935 25933 25939 25942
subst 25932 25933 25187 25934 25943
= 25851 607
refl 21666
law 25946
subst 25945 607 1416 19470 25947
spec 20294 1 20295
subst 25930 21666 25931 25948 25949
subst 25930 25931 25187 25944 25950
= 25828 64
refl 2760
law 25953
subst 25952 686 2805 20298 25954
subst 25897 9063 25187 25951 25955
subst 25897 25187 21677 25929 25956
subst 25897 21677 163 25902 25957
mp 2761 25896 25958
intro 25959
mp 25895 3486 25960
intro 25961
gen 25962
mp 1570 3486 25963
intro 25964
dne 25965
intro 25966
gen 25967
gen 25968
gen 25969
mp 2768 25891 25970
intro 25971
imp 705 2664
all 25973
imp 25974 89
imp 637 25975
imp 25976 89
imp 25977 89
imp 815 25978
imp 25979 89
imp 25980 89
all 25981
imp 25982 89
imp 19401 25983
= 25 142
imp 25985 89
all 25986
imp 25987 89
imp 25988 2753
all 25989
spec 2756 5 3486
spec 25990 5 25991
spec 25984 1 25992
mp 25063 25993 25106
gen 25994
gen 25995
mp 2759 25972 25996
intro 25997
= 25 276
imp 25999 89
all 26000
imp 26001 89
imp 26002 2753
all 26003
all 26004
imp 2756 26005
all 26006
= 25 0
imp 26008 89
all 26009
imp 26010 89
imp 26011 2753
all 26012
all 26013
ind 2756
imp 749 2654
all 26016
imp 26017 89
imp 92 26018
imp 26019 89
imp 26020 89
imp 637 26021
imp 26022 89
spec 2751 1 3486
imp 749 749
imp 637 26025
all 26026
imp 26027 89
imp 20488 26028
imp 26029 89
imp 26030 89
imp 1571 26031
imp 26032 89
spec 2161 5 3486
mp 26011 26034 3486
subst 1998 5 0 26035 4888
spec 2662 1 3486
subst 26033 0 5 26036 26037
mp 26023 26024 26038
intro 26039
intro 26040
gen 26041
gen 26042
mp 26014 26015 26043
imp 2046 1785
= 2081 17
imp 26046 89
all 26047
imp 26048 89
imp 26049 89
imp 756 26050
imp 26051 89
imp 811 26052
imp 26053 89
imp 26045 26054
imp 26055 89
imp 26056 89
all 26057
spec 2113 5 5931
imp 2744 89
all 26060
imp 26061 89
imp 2712 89
all 26063
= 25 255
imp 26065 89
all 26066
imp 26067 89
imp 26068 2753
= 25 392
imp 26070 89
all 26071
imp 26072 89
imp 26073 2753
all 26074
spec 26075 1 3486
spec 26069 17 26076
= 7 253
imp 26078 89
all 26079
imp 26080 89
spec 621 1 3486
spec 620 127 26082
= 128 253
imp 26084 89
all 26085
imp 26086 89
spec 19214 276 19215
mp 26053 3486 3486
intro 26089
intro 26090
mp 26055 3486 26091
intro 26092
dne 26093
imp 3242 89
= 2 127
imp 26096 89
all 26097
imp 26098 89
spec 7068 17 7069
spec 112 17 3486
mp 26099 26100 26101
subst 206 0 17 3486 7074
mp 2046 3486 26103
intro 26104
mp 26095 26102 26105
mp 811 26094 26106
mp 756 3486 3486
intro 26108
intro 26109
mp 26051 26107 26110
intro 26111
dne 26112
mp 756 26088 26113
mp 26087 26114 3486
mp 26081 26083 26115
mp 701 26077 26116
imp 2785 2696
all 26118
imp 26119 89
imp 815 26120
imp 26121 89
imp 26122 89
imp 705 26123
imp 26124 89
imp 26125 89
all 26126
imp 26127 89
spec 26126 1 3486
= 17 127
imp 447 26130
+ 2274 127
= 26132 142
imp 26133 89
all 26134
imp 26135 89
imp 26136 89
imp 2216 26137
imp 26138 89
imp 2402 26139
imp 26140 89
imp 26131 26141
imp 26142 89
imp 2785 637
imp 815 26144
all 26145
imp 26146 89
imp 705 26147
imp 26148 89
imp 26149 89
imp 749 26150
imp 26151 89
imp 26152 26125
imp 26143 26153
imp 445 3024
+ 2430 17
= 26156 255
imp 26157 89
all 26158
imp 26159 89
imp 26160 89
imp 925 26161
imp 26162 89
imp 7040 26163
imp 26164 89
imp 26155 26165
imp 26166 89
imp 5270 637
imp 749 26168
all 26169
imp 26170 89
imp 2785 26171
imp 26172 89
imp 26173 89
imp 637 26174
imp 26175 89
imp 5270 26144
all 26177
imp 26178 89
imp 705 26179
imp 26180 89
imp 26181 89
imp 2785 26182
imp 26183 89
imp 26176 26184
imp 26167 26185
all 26186
imp 3574 2719
= 585 836
imp 26189 89
all 26190
imp 26191 89
+ 6493 17
= 26193 127
imp 26194 89
all 26195
imp 26196 89
imp 26197 89
imp 1385 26198
imp 26199 89
imp 26192 26200
imp 26201 89
imp 26188 26202
imp 26203 89
imp 5311 637
imp 749 26205
all 26206
imp 26207 89
imp 5270 26208
imp 26209 89
imp 26210 89
imp 637 26211
imp 26212 89
imp 5311 2673
all 26214
imp 26215 89
imp 749 26216
imp 26217 89
imp 26218 89
imp 5270 26219
imp 26220 89
imp 26213 26221
imp 26204 26222
all 26223
all 26224
spec 2749 127 3486
spec 26225 17 26226
spec 26187 5 26227
spec 26154 1 26228
mp 2736 26229 3486
mp 2712 26230 3486
mp 2744 26129 26231
intro 26232
mp 26128 3486 26233
intro 26234
gen 26235
mp 26064 26117 26236
intro 26237
dne 26238
mp 26062 3486 26239
intro 26240
gen 26241
mp 26058 26059 26242
intro 26243
dne 26244
mp 2753 3486 26245
intro 26246
subst 26033 0 5 7350 26037
mp 26023 26024 26248
intro 26249
mp 2753 3486 26250
intro 26251
mp 1813 26247 26252
intro 26253
dne 26254
intro 26255
gen 26256
gen 26257
intro 26258
gen 26259
mp 26007 26044 26260
mp 2757 25998 26261
intro 26262
imp 705 26144
all 26264
imp 26265 89
imp 705 26266
imp 26267 89
imp 26268 89
imp 815 26269
imp 26270 89
imp 26271 26125
imp 2785 2664
all 26273
imp 26274 89
imp 637 26275
imp 26276 89
imp 26277 89
imp 705 26278
imp 26279 89
imp 749 26144
all 26281
imp 26282 89
imp 705 26283
imp 26284 89
imp 26285 89
imp 637 26286
imp 26287 89
imp 26280 26288
all 26289
spec 2684 17 3486
spec 26290 127 26291
spec 26272 1 26292
+ 142 2274
= 2348 26294
imp 26295 89
all 26296
imp 26297 89
imp 26298 89
all 26299
imp 26300 89
+ 255 2430
= 21532 26302
imp 26303 89
all 26304
imp 26305 89
imp 26306 89
all 26307
imp 26308 89
imp 26152 26271
imp 26309 26310
+ 255 6377
= 26312 21433
imp 26313 89
all 26314
imp 26315 89
imp 26316 89
all 26317
imp 26318 89
imp 705 26168
all 26320
imp 26321 89
imp 2785 26322
imp 26323 89
imp 26324 89
imp 815 26325
imp 26326 89
imp 26327 26176
imp 26319 26328
all 26329
+ 142 6611
= 26331 21314
imp 26332 89
all 26333
imp 26334 89
imp 26335 89
all 26336
imp 26337 89
imp 815 26205
all 26339
imp 26340 89
imp 5270 26341
imp 26342 89
imp 26343 89
imp 749 26344
imp 26345 89
imp 26346 26213
imp 26338 26347
all 26348
all 26349
spec 2717 127 3486
spec 26350 5 26351
spec 26330 17 26352
spec 26311 1 26353
imp 447 2079
= 2416 142
imp 26356 89
all 26357
imp 26358 89
imp 26359 89
imp 2226 26360
imp 26361 89
imp 2402 26362
imp 26363 89
imp 26355 26364
imp 26365 89
+ 17 2428
= 26367 26302
imp 26368 89
all 26369
imp 26370 89
imp 26371 89
all 26372
imp 26373 89
imp 26366 26374
+ 392 607
= 2177 26376
imp 26377 89
all 26378
imp 26379 89
imp 26380 89
all 26381
imp 26382 89
imp 5226 26383
all 26384
spec 2268 17 3486
spec 26385 127 26386
spec 26375 5 26387
mp 2736 26388 3486
mp 26301 26354 26389
mp 2712 26390 3486
mp 2704 26293 26391
intro 26392
intro 26393
gen 26394
gen 26395
gen 26396
gen 26397
mp 2750 26263 26398
intro 26399
+ 127 69
+ 0 70
= 26401 26402
imp 26403 89
all 26404
imp 26405 89
imp 26406 89
all 26407
imp 26408 89
spec 2187 1 3486
spec 2186 5 26410
= 2497 26402
imp 26412 89
all 26413
imp 26414 89
imp 26415 89
all 26416
imp 26417 89
+ 142 70
= 26401 26419
imp 26420 89
all 26421
imp 26422 89
imp 26423 89
all 26424
imp 26425 89
+ 142 163
= 26427 21230
imp 26428 89
all 26429
imp 26430 89
imp 26431 89
all 26432
imp 26433 89
+ 255 163
= 26435 2370
imp 26436 89
all 26437
imp 26438 89
imp 26439 89
all 26440
imp 26441 89
= 26427 2370
imp 26443 89
all 26444
imp 26445 89
imp 26446 89
all 26447
imp 26448 89
imp 26442 26449
imp 26434 26450
+ 255 2189
= 26452 2201
imp 26453 89
all 26454
imp 26455 89
imp 26456 89
all 26457
imp 26458 89
= 26452 2192
imp 26460 89
all 26461
imp 26462 89
imp 26463 89
all 26464
imp 26465 89
imp 2199 26466
imp 26459 26467
all 26468
spec 2368 1 3486
spec 2367 5 26470
spec 26469 17 26471
spec 26451 0 26472
imp 26442 21237
spec 2211 1 3486
spec 2210 17 26475
spec 26474 5 26476
= 2429 2993
imp 26478 89
all 26479
imp 26480 89
imp 26481 89
all 26482
imp 26483 89
imp 26484 26442
imp 8232 26485
+ 127 6377
= 26487 21296
imp 26488 89
all 26489
imp 26490 89
imp 26491 89
all 26492
imp 26493 89
imp 26494 2199
imp 20073 26495
all 26496
spec 2694 1 3486
spec 2693 127 26498
spec 26497 17 26499
spec 26486 5 26500
mp 2701 3486 3486
intro 26502
intro 26503
mp 2703 3486 26504
intro 26505
dne 26506
mp 2700 26507 20409
intro 26508
dne 26509
mp 815 26501 26510
mp 2291 26511 3486
mp 2505 26477 26512
mp 26426 26473 26513
spec 2303 1 3486
spec 2302 17 26515
mp 2703 3486 24770
intro 26517
dne 26518
mp 749 26516 26519
mp 26418 26514 26520
mp 26409 26411 26521
mp 637 3486 26522
mp 815 3486 26510
imp 2785 749
imp 705 26525
all 26526
imp 26527 89
imp 8232 26528
imp 26529 89
imp 26530 89
imp 8030 26531
mp 26530 3486 3486
intro 26533
intro 26534
mp 26532 3486 26535
intro 26536
dne 26537
mp 26527 3486 3486
intro 26539
intro 26540
mp 26529 26538 26541
intro 26542
dne 26543
spec 26526 1 26544
+ 255 69
= 26546 26402
imp 26547 89
all 26548
imp 26549 89
imp 26550 89
all 26551
imp 26552 89
spec 2186 127 26410
= 26546 26419
imp 26555 89
all 26556
imp 26557 89
imp 26558 89
all 26559
imp 26560 89
+ 392 163
= 26562 21230
imp 26563 89
all 26564
imp 26565 89
imp 26566 89
all 26567
imp 26568 89
= 26562 2370
imp 26570 89
all 26571
imp 26572 89
imp 26573 89
all 26574
imp 26575 89
imp 26442 26576
imp 26569 26577
+ 836 2189
= 26579 2201
imp 26580 89
all 26581
imp 26582 89
imp 26583 89
all 26584
imp 26585 89
= 26579 2192
imp 26587 89
all 26588
imp 26589 89
imp 26590 89
all 26591
imp 26592 89
imp 2199 26593
imp 26586 26594
all 26595
spec 2367 127 26470
spec 26596 17 26597
spec 26578 0 26598
+ 255 70
= 2497 26600
imp 26601 89
all 26602
imp 26603 89
imp 26604 89
all 26605
imp 26606 89
spec 26474 127 26476
= 70 392
imp 26609 89
all 26610
imp 26611 89
= 26312 21296
imp 26613 89
all 26614
imp 26615 89
imp 26616 89
all 26617
imp 26618 89
imp 26619 26442
imp 26612 26620
= 607 836
imp 26622 89
all 26623
imp 26624 89
imp 21330 2199
imp 26625 26626
all 26627
spec 2693 142 26498
spec 26628 17 26629
spec 26621 127 26630
mp 705 26631 3486
= 21375 21296
imp 26633 89
all 26634
imp 26635 89
imp 26636 89
all 26637
imp 26638 89
+ 17 6377
+ 392 6493
= 26640 26641
imp 26642 89
all 26643
imp 26644 89
imp 26645 89
all 26646
imp 26647 89
imp 26639 26648
+ 17 6611
= 26650 21314
imp 26651 89
all 26652
imp 26653 89
imp 26654 89
all 26655
imp 26656 89
imp 21330 26657
all 26658
spec 2211 142 3486
spec 26659 127 26660
spec 26649 17 26661
mp 2438 26662 3486
mp 26309 26632 26663
mp 26607 26608 26664
mp 26561 26599 26665
mp 749 26516 3486
mp 26418 26666 26667
mp 26553 26554 26668
mp 815 26545 26669
mp 705 26670 3486
intro 26671
intro 26672
gen 26673
mp 2706 26524 26674
intro 26675
mp 2709 26523 26676
intro 26677
intro 26678
intro 26679
gen 26680
gen 26681
gen 26682
gen 26683
mp 2718 26400 26684
intro 26685
+ 127 2430
= 21532 26687
imp 26688 89
all 26689
imp 26690 89
imp 26691 89
all 26692
imp 26693 89
+ 142 6493
= 26312 26695
imp 26696 89
all 26697
imp 26698 89
imp 26699 89
all 26700
imp 26701 89
+ 392 6611
+ 255 6612
= 26703 26704
imp 26705 89
all 26706
imp 26707 89
imp 26708 89
all 26709
imp 26710 89
* 836 686
+ 255 26712
= 26713 26695
imp 26714 89
all 26715
imp 26716 89
spec 26709 69 3486
* 392 69
+ 142 26719
+ 127 6375
= 26720 26721
spec 26715 70 3486
= 26713 1
* 6366 5
+ 142 26725
* 836 127
* 26727 17
+ 255 26728
= 26729 1
+ 127 6374
* 26727 5
+ 142 26732
= 26733 1
+ 19951 127
* 836 163
+ 142 26736
= 1 26737
= 26737 1
+ 127 19951
spec 9265 19951 9266
= 26737 143
= 26736 1
* 392 8480
* 836 8802
= 26745 1
* 5 26727
= 26747 59
spec 19835 17 19836
refl 19936
law 26750
subst 26748 6366 6354 26749 26751
* 6346 17
* 998 1
* 5 6493
= 26754 26755
spec 85 392 18374
spec 26756 17 26757
* 2430 17
* 6377 127
= 26760 1416
spec 19835 1 19836
refl 26759
law 26763
subst 26761 2430 6346 26762 26764
= 1 26760
* 6611 1
* 540 59
= 26767 26768
all 26769
spec 86 392 3486
spec 26770 1 26771
spec 6380 17 26772
subst 26766 26759 26744 26773 26764
subst 26746 26759 26753 26765 26774
subst 26746 26753 19936 26758 26775
subst 26746 19936 19951 26752 26776
= 26736 6493
refl 6375
law 26779
subst 26778 70 8480 21578 26780
subst 26743 26744 19951 26777 26781
refl 26721
law 26783
subst 26742 6375 19951 26782 26784
subst 26739 26740 26735 26741 26785
subst 26738 26721 26735 26786 26784
= 26733 143
= 26732 1
* 21838 5
= 26790 1
* 17 6346
* 127 998
= 26793 1
* 8480 392
spec 21602 392 21603
* 70 392
* 163 836
= 26798 6668
refl 26797
law 26800
subst 26799 70 8480 21578 26801
= 1 26798
spec 6360 392 21612
subst 26803 26797 26792 26804 26801
subst 26794 26797 26795 26802 26805
subst 26794 26795 19951 26796 26806
* 127 6377
= 26808 607
refl 6356
law 26810
subst 26809 2430 6346 26762 26811
* 127 6493
= 21841 26813
spec 19549 392 19550
spec 26814 1 26815
subst 26791 6356 26792 26812 26816
subst 26791 26792 19951 26807 26817
= 26732 64
refl 6374
law 26820
subst 26819 6366 6354 26749 26821
subst 26789 6355 19951 26818 26822
refl 26731
law 26824
subst 26788 6374 19951 26823 26825
subst 26734 26740 26735 26741 26826
subst 26734 26735 26721 26787 26827
+ 142 64
= 21532 26829
= 1 26727
refl 6366
law 26832
subst 26831 6366 255 3486 26833
subst 26830 255 6366 26834 21638
subst 21633 26731 26721 26828 26835
subst 21694 2284 26721 26836 3486
+ 255 8480
= 26729 26838
refl 26726
law 26840
subst 26839 6366 255 3486 26841
subst 26730 2283 26721 26837 26842
* 5 6354
+ 26844 142
= 1 26729
+ 142 26844
spec 18524 26844 18525
= 26729 7006
= 26728 1
* 6354 5
* 21838 17
= 26852 1
* 17 393
* 127 19517
= 26855 1
* 6337 392
spec 21667 392 21668
* 69 392
* 686 836
= 26860 6668
refl 26859
law 26862
subst 26861 69 6337 6392 26863
= 1 26860
spec 21678 392 21679
subst 26865 26859 26854 26866 26863
subst 26856 26859 26857 26864 26867
subst 26856 26857 26844 26858 26868
* 17 2428
* 127 21402
= 26871 607
spec 19835 5 19836
refl 26870
law 26874
subst 26872 2428 393 26873 26875
spec 26814 5 26815
subst 26853 26870 26854 26876 26877
subst 26853 26854 26844 26869 26878
= 26728 8480
refl 26725
law 26881
subst 26880 6366 6354 26749 26882
subst 26850 26851 26844 26879 26883
subst 26849 26725 26844 26884 26841
subst 26730 26847 26845 26848 26885
subst 26846 26726 26845 26886 26841
= 26713 7006
= 26712 1
* 392 6337
* 836 2805
= 26891 1
* 5 6366
* 17 26727
= 26894 70
refl 26893
law 26896
subst 26895 6366 6354 26749 26897
* 393 17
spec 19842 17 19843
* 2428 17
* 21402 127
= 26902 1416
refl 26901
law 26904
subst 26903 2428 393 26873 26905
= 1 26902
* 21402 1
* 836 70
= 26908 26909
spec 26770 5 26771
spec 26910 17 26911
subst 26907 26901 26890 26912 26905
subst 26892 26901 26899 26906 26913
subst 26892 26899 26893 26900 26914
subst 26892 26893 26844 26898 26915
= 26712 6493
refl 26719
law 26918
subst 26917 69 6337 6392 26919
subst 26889 26890 26844 26916 26920
refl 26720
law 26922
subst 26888 26719 26844 26921 26923
subst 26724 26847 26845 26848 26924
subst 26724 26845 26726 26887 26925
subst 26724 26726 26721 26843 26926
mp 26722 26723 26927
intro 26928
mp 26717 26718 26929
intro 26930
mp 26711 3486 26931
intro 26932
gen 26933
mp 2287 3486 26934
intro 26935
dne 26936
mp 26702 3486 26937
intro 26938
gen 26939
mp 2290 3486 26940
intro 26941
dne 26942
mp 26694 3486 26943
intro 26944
gen 26945
mp 2688 3486 26946
intro 26947
dne 26948
intro 26949
intro 26950
gen 26951
gen 26952
gen 26953
gen 26954
mp 2695 26686 26955
intro 26956
mp 2669 3486 3486
intro 26958
intro 26959
mp 2671 3486 26960
intro 26961
dne 26962
mp 2668 26963 3521
intro 26964
dne 26965
mp 637 3486 26966
mp 2671 3486 24770
intro 26968
dne 26969
mp 749 3486 26970
imp 815 749
imp 705 26972
all 26973
imp 26974 89
imp 2487 26975
imp 26976 89
imp 26977 89
imp 8030 26978
mp 26977 3486 3486
intro 26980
intro 26981
mp 26979 3486 26982
intro 26983
dne 26984
mp 26974 3486 3486
intro 26986
intro 26987
mp 26976 26985 26988
intro 26989
dne 26990
spec 26973 1 26991
mp 815 26992 3486
mp 749 26993 3486
intro 26994
intro 26995
gen 26996
mp 2675 26971 26997
intro 26998
mp 2678 26967 26999
intro 27000
intro 27001
gen 27002
gen 27003
gen 27004
mp 2685 26957 27005
intro 27006
mp 102 3486 25790
spec 92 1 3486
mp 92 3486 27009
intro 3486
intro 27011
gen 27012
mp 2656 27010 27013
intro 27014
mp 2659 27008 27015
intro 27016
gen 27017
mp 2663 27007 27018
intro 27019
imp 815 1981
imp 1791 27021
all 27022
imp 27023 3206
spec 2637 5 3486
spec 27024 1 27025
spec 23727 1 3486
mp 637 8094 3486
intro 27028
mp 2640 3535 27029
intro 27030
mp 2643 27027 27031
intro 27032
mp 23729 3486 27033
intro 27034
intro 27035
intro 27036
gen 27037
mp 2632 27026 27038
mp 2635 3486 27039
intro 27040
dne 27041
intro 27042
mp 2647 3486 27043
intro 7998
mp 2630 3486 3521
intro 27046
dne 27047
mp 637 27045 27048
intro 27049
mp 2630 3486 24770
intro 27051
dne 27052
mp 749 27050 27053
intro 27054
mp 2640 3486 3486
intro 27056
intro 27057
mp 2642 3486 27058
intro 27059
dne 27060
mp 2640 27055 27061
intro 27062
mp 2642 3486 3537
intro 27064
dne 27065
mp 1791 27063 27066
intro 27067
mp 2643 27068 3486
mp 2891 3486 27069
intro 27070
gen 27071
mp 2645 3486 27072
intro 27073
dne 27074
intro 27075
mp 2648 27044 27076
intro 27077
gen 27078
gen 27079
mp 2653 27020 27080
intro 27081
spec 2030 1 3486
mp 1784 27083 3486
imp 705 19154
imp 1791 27085
spec 27086 1 3486
mp 1791 27087 3486
imp 1837 1571
imp 2487 27089
spec 1840 5 20532
spec 27090 127 27091
mp 637 27092 3486
mp 8030 27093 3486
mp 815 27088 27094
spec 27090 17 27091
mp 637 27096 3486
mp 2487 27097 3486
mp 749 27095 27098
intro 27099
mp 2025 3486 3521
intro 27101
dne 27102
mp 637 27100 27103
intro 27104
mp 2025 3486 3537
intro 27106
dne 27107
mp 1791 27105 27108
intro 27109
mp 2026 27110 3486
mp 89 3486 27111
intro 27112
gen 27113
mp 2028 27084 27114
intro 27115
dne 27116
intro 27117
dne 27118
intro 27119
intro 27120
gen 27121
intro 27122
gen 27123
gen 27124
mp 2638 27082 27125
intro 27126
spec 2611 17 3486
= 677 0
imp 27129 89
imp 25118 27130
= 2623 1843
+ 3572 2606
= 27133 1843
imp 23885 207
imp 27135 89
imp 27134 27136
spec 2618 1958 3486
spec 27137 677 27138
subst 4915 1 0 3486 3486
mp 27132 27139 27140
mp 25118 3486 3486
intro 27142
intro 27143
mp 27131 27141 27144
intro 27145
dne 27146
mp 25118 27128 27147
mp 2046 3486 27148
intro 27149
intro 27150
intro 27151
gen 27152
gen 27153
gen 27154
mp 2629 27127 27155
intro 27156
spec 2611 5 3486
= 2 1958
imp 27159 89
all 27160
imp 27161 89
= 1959 0
imp 27163 89
all 27164
imp 27165 89
= 8083 5
imp 27167 89
all 27168
imp 27169 89
= 8 1227
imp 27171 89
all 27172
imp 27173 89
imp 27174 7349
imp 27170 27175
spec 229 677 3486
spec 27176 0 27177
+ 3186 1
= 27179 0
imp 27180 89
all 27181
imp 27182 89
imp 18595 89
all 27184
imp 27185 89
= 8083 3151
imp 27187 89
all 27188
imp 27189 89
+ 3151 1
= 27191 5
imp 27192 89
all 27193
imp 27194 89
imp 27195 27170
imp 27190 27196
= 8562 17
imp 27198 89
all 27199
imp 27200 89
= 8562 5
imp 27202 89
all 27203
imp 27204 89
imp 123 27205
imp 27201 27206
all 27207
spec 140 677 3486
spec 27208 2613 27209
spec 27197 0 27210
= 2613 2613
spec 27184 2606 3486
mp 27212 27213 18597
intro 27214
mp 27186 27211 27215
= 2613 0
= 3186 1
imp 27218 27195
spec 125 2613 3486
spec 27219 0 27220
subst 27218 1843 0 7332 3486
mp 27217 27221 27222
mp 27183 27216 27223
mp 27166 27178 27224
spec 112 677 3486
mp 27162 27225 27226
mp 27129 27158 27227
mp 1812 3486 27228
= 2 677
imp 27230 89
all 27231
imp 27232 89
= 1869 0
imp 27234 89
all 27235
imp 27236 89
= 1959 5
imp 27238 89
all 27239
imp 27240 89
= 8 1958
imp 27242 89
all 27243
imp 27244 89
imp 27245 7330
imp 27241 27246
spec 229 2606 3486
spec 27247 0 27248
= 1869 3186
imp 27250 89
all 27251
imp 27252 89
= 1959 3151
imp 27254 89
all 27255
imp 27256 89
imp 27195 27241
imp 27257 27258
= 8083 17
imp 27260 89
all 27261
imp 27262 89
imp 123 27170
imp 27263 27264
all 27265
spec 140 2606 3486
spec 27266 2613 27267
spec 27259 0 27268
+ 2606 677
= 27270 2613
spec 27251 677 3486
= 1 3186
+ 1 1958
= 1959 27274
spec 15 677 3486
spec 27275 2606 27276
subst 27273 2613 27270 27277 18597
mp 27271 27272 27278
intro 27279
mp 27253 27269 27280
mp 27183 27281 27223
mp 27237 27249 27282
spec 112 2606 3486
mp 27233 27283 27284
mp 2607 25337 27285
mp 206 27229 27286
intro 27287
intro 27288
gen 27289
gen 27290
mp 2619 27157 27291
intro 27292
spec 2609 1 3486
mp 207 27294 3486
mp 2607 27295 3486
intro 27296
dne 27297
mp 206 3486 27298
intro 27299
mp 207 27300 5375
intro 27301
dne 27302
intro 27303
gen 27304
mp 2612 27293 27305
intro 27306
= 0 2606
= 585 677
imp 27309 89
all 27310
imp 27311 89
spec 6181 2606 6182
spec 605 1 3486
spec 604 1 27314
mp 598 27315 23703
mp 598 27316 23703
mp 27312 27313 27317
subst 3135 2606 0 3486 6955
mp 27308 27318 27319
intro 27320
intro 27321
gen 27322
mp 2610 27307 27323
intro 27324
= 372 1230
imp 27326 89
all 27327
imp 27328 89
imp 2586 1783
imp 27329 27330
spec 24676 1230 24677
spec 27331 1 27332
= 372 6
imp 27334 89
all 27335
imp 27336 89
imp 598 27337
spec 190 51 3486
spec 27338 371 27339
mp 2121 27340 19418
mp 27329 27333 27341
mp 2586 27342 3486
mp 1783 7983 27343
mp 2919 27344 7991
intro 27345
mp 1784 27083 27346
imp 749 2594
imp 27348 89
imp 27349 89
imp 1791 27350
imp 27351 89
imp 27352 89
all 27353
imp 27354 89
spec 27353 1 3486
spec 2576 1 3486
spec 2575 5 27357
= 17 2143
imp 27359 89
all 27360
imp 27361 89
imp 27362 89
imp 27363 2573
imp 2573 27363
imp 27365 89
imp 27364 27366
spec 2565 5 3486
mp 27364 3486 3486
intro 27369
intro 27370
mp 27367 27368 27371
intro 27372
dne 27373
= 2126 17
imp 27375 89
all 27376
imp 27377 89
imp 27362 27378
imp 27378 27362
imp 27380 89
imp 27379 27381
spec 2156 5 3486
mp 27379 3486 3486
intro 27384
intro 27385
mp 27382 27383 27386
intro 27387
dne 27388
mp 27362 27389 3486
mp 27378 3486 27390
intro 27391
mp 27363 27374 27392
mp 2573 27358 27393
mp 637 27394 3486
mp 2560 3519 27395
intro 27396
mp 2596 3535 27397
intro 27398
mp 2599 27356 27399
intro 27400
intro 27401
mp 637 27402 27103
intro 27403
mp 1791 27404 27108
intro 27405
mp 2026 27406 3486
mp 27355 3486 27407
intro 27408
gen 27409
mp 2028 27347 27410
intro 27411
dne 27412
mp 2602 3486 27413
intro 27414
= 371 5
= 2582 17
imp 27417 89
all 27418
imp 27419 89
= 371 1
imp 27421 89
imp 2586 27422
spec 204 371 3486
spec 27423 5 27424
mp 27420 27425 3486
= 2126 371
* 371 51
= 27428 1
* 3748 51
= 27430 1
spec 3887 51 3893
subst 27431 3851 3748 3864 27432
= 27428 52
refl 27428
law 27435
subst 27434 371 3748 3829 27436
subst 27429 27430 3748 27433 27437
subst 27429 3748 371 7944 27438
subst 27427 51 1 7991 27439
subst 7866 2126 371 27440 7889
subst 27421 2126 5 3486 27441
mp 27416 27426 27442
intro 27443
mp 1784 27083 27444
imp 815 2594
imp 27446 89
imp 27447 89
imp 1791 27448
imp 27449 89
imp 27450 89
all 27451
imp 27452 89
spec 27451 1 3486
= 8416 17
spec 2485 371 3486
subst 8458 1111 17 3486 8520
mp 27455 27456 27457
intro 27458
mp 2487 27097 27459
mp 749 3486 27460
spec 2580 1 3486
mp 1791 27462 3486
= 2588 127
imp 27464 89
all 27465
imp 27466 89
= 2588 142
imp 27468 89
all 27469
imp 27470 89
spec 27469 1 3486
= 2932 1
= 6234 2126
subst 27474 59 17 3486 18476
subst 7453 8348 127 3486 27475
= 1 6234
= 7505 2932
subst 1998 5 371 3486 4888
* 371 1111
= 27480 1
+ 1 2143
+ 1 27482
= 1 2932
* 3750 5
= 27485 1
* 3749 5
+ 373 27487
= 27488 1
+ 1 9677
+ 5 27487
= 27491 8
= 27487 1
+ 373 7868
= 27494 1
+ 1 3885
+ 5 7868
= 27497 8
refl 27496
law 27499
subst 27498 3885 2143 7886 27500
+ 1 7868
= 27494 27502
refl 9678
law 27504
subst 27503 55 1 7875 27505
subst 27495 27496 27482 27501 27506
spec 9679 1 9680
subst 27493 9678 27482 27507 27508
refl 27490
law 27510
subst 27492 9677 27482 27509 27511
+ 1 27487
= 27488 27513
refl 9694
law 27515
subst 27514 55 1 7875 27516
subst 27489 27490 27483 27512 27517
spec 9695 1 9696
subst 27486 9694 27483 27518 27519
= 2932 64
refl 2588
law 27522
subst 27521 2587 3750 3839 27523
subst 27473 9693 27483 27520 27524
subst 27484 2588 27483 27525 27523
* 3748 2143
* 3748 8459
= 27528 1
+ 2143 2143
spec 23454 2143 23455
+ 23547 23547
+ 23549 23549
= 27533 1
+ 2143 23547
+ 8459 23549
= 27536 23452
refl 27535
law 27538
subst 27537 23547 2143 23557 27539
= 27533 23561
refl 27532
law 27542
subst 27541 23547 2143 23557 27543
subst 27534 27535 27530 27540 27544
spec 3887 2143 3893
subst 27529 27532 27530 27545 27546
subst 27529 27530 27483 27531 27547
* 3748 2126
* 3748 1111
= 27550 3885
refl 27549
law 27552
subst 27551 2126 2143 7891 27553
* 1 1111
= 27480 27555
* 371 2126
refl 27557
law 27558
subst 27556 371 3748 3829 27559
subst 27481 27549 27527 27554 27560
subst 27481 27527 27483 27548 27561
subst 27481 27483 2588 27526 27562
subst 27478 371 5 27479 27563
subst 27477 3268 2588 27564 18476
subst 27473 3268 127 27476 27565
mp 27464 27472 27566
intro 27567
mp 27471 3486 27568
intro 27569
gen 27570
mp 636 3486 27571
intro 27572
dne 27573
mp 27467 3486 27574
intro 27575
mp 2578 27463 27576
mp 2560 27461 27577
intro 27578
mp 27349 3535 27579
intro 27580
mp 27352 27454 27581
intro 27582
intro 27583
mp 637 27584 27103
intro 27585
mp 1791 27586 27108
intro 27587
mp 2026 27588 3486
mp 27453 3486 27589
intro 27590
gen 27591
mp 2028 27445 27592
intro 27593
dne 27594
mp 27355 3486 27595
intro 27596
gen 27597
mp 2150 3486 27598
intro 27599
dne 27600
mp 2602 3486 27601
intro 27602
mp 2567 27415 27603
intro 27604
dne 27605
intro 27606
intro 27607
gen 27608
mp 2605 27325 27609
intro 27610
spec 2565 1 3486
mp 2561 3486 3486
intro 27613
intro 27614
mp 2564 27612 27615
intro 27616
dne 27617
= 371 51
imp 27619 89
mp 1788 3486 3486
intro 27621
intro 27622
mp 1790 3486 27623
intro 27624
dne 27625
spec 1787 371 27626
spec 2156 1 3486
mp 2152 3486 3486
intro 27629
intro 27630
mp 2155 27628 27631
intro 27632
dne 27633
mp 2147 27634 3486
mp 2151 27627 27635
mp 2023 3486 18948
intro 27637
dne 27638
mp 2013 22106 27639
subst 2018 371 51 3486 7943
mp 22105 27640 27641
intro 27642
mp 27620 27636 27643
subst 2018 371 1 27644 7943
mp 2018 3486 27645
intro 27646
mp 2533 27618 27647
intro 27648
intro 27649
gen 27650
mp 2581 27611 27651
intro 27652
spec 2568 1 3486
mp 2560 27654 3486
= 2126 127
imp 27656 89
all 27657
imp 27658 89
imp 1837 2151
imp 27659 27660
imp 1571 2151
imp 27378 27662
all 27663
spec 1841 371 3486
spec 27664 5 27665
spec 27661 1 27666
mp 27378 27667 27390
mp 1571 27668 3486
mp 2151 27655 27669
intro 27670
mp 27363 27374 27671
intro 27672
intro 27673
gen 27674
gen 27675
mp 2577 27653 27676
intro 27677
mp 2562 3486 3486
intro 27679
intro 27680
mp 2564 27612 27681
intro 27682
dne 27683
mp 2560 27684 3486
mp 2153 3486 3486
intro 27686
intro 27687
mp 2155 27628 27688
intro 27689
dne 27690
mp 2151 27691 3486
mp 2147 27685 27692
intro 27693
intro 27694
gen 27695
mp 2569 27678 27696
intro 27697
imp 2116 206
imp 2121 22630
imp 27700 89
imp 27699 27701
imp 27702 89
imp 27703 89
all 27704
spec 2077 1 3486
spec 2076 371 27706
imp 7589 89
all 27708
imp 2517 89
all 27710
imp 27711 89
spec 2114 5 3486
spec 27712 371 27713
= 127 2556
imp 27715 89
all 27716
imp 27717 89
= 17 2542
spec 27716 5 3486
= 1 8349
= 8349 1
imp 2116 1812
imp 22804 89
all 27724
imp 27725 89
imp 2121 27726
imp 27727 89
imp 27723 27728
imp 27729 89
imp 2116 2046
+ 8363 1
= 27732 142
imp 27733 89
imp 2125 27734
imp 27735 89
imp 27736 89
all 27737
imp 27738 89
imp 2121 27739
imp 27740 89
imp 27731 27741
imp 27742 89
imp 3049 22801
imp 27743 27744
= 22800 255
imp 27746 89
imp 2125 27747
imp 27748 89
imp 27749 89
all 27750
imp 27751 89
imp 2121 27752
imp 27753 89
imp 27723 27754
imp 27755 89
imp 5354 22806
imp 27756 27757
all 27758
= 2052 392
imp 27760 89
imp 2051 27761
imp 27762 89
imp 27763 89
all 27764
imp 27765 89
imp 811 27766
imp 27767 89
imp 2047 27768
imp 27769 89
imp 22827 22812
imp 27770 27771
all 27772
all 27773
spec 2256 17 3486
spec 27774 371 27775
spec 27759 5 27776
spec 27745 1 27777
mp 27730 27778 3486
mp 7589 27779 3486
= 8349 22800
imp 3049 441
= 127 2143
imp 27783 89
all 27784
imp 27785 89
imp 27786 89
all 27782
imp 27787 27788
imp 27788 27787
imp 27790 89
imp 27789 27791
spec 2540 17 3486
mp 27789 3486 3486
intro 27794
intro 27795
mp 27792 27793 27796
intro 27797
dne 27798
mp 27787 27799 3486
spec 27782 1 27800
mp 7589 27801 3486
subst 1785 1 51 27802 7335
refl 2542
law 27804
subst 27781 51 1 27803 27805
subst 27722 22623 17 27780 27806
subst 27721 2542 17 27807 27805
mp 27719 27720 27808
intro 27809
mp 27718 3486 27810
intro 27811
gen 27812
mp 27709 27714 27813
intro 27814
dne 27815
mp 2573 3486 27816
intro 27817
gen 27818
mp 27705 27707 27819
intro 27820
dne 27821
intro 27822
mp 2561 3486 27823
subst 1998 5 2556 3486 4888
spec 2554 1 3486
subst 2533 2556 5 27825 27826
mp 27363 3486 27827
intro 27828
gen 27829
mp 2559 3486 27830
intro 27831
dne 27832
intro 27833
mp 2562 27824 27834
intro 27835
gen 27836
mp 2566 27698 27837
intro 27838
spec 2548 1 3486
imp 2553 2547
imp 2547 2553
imp 27842 89
imp 27841 27843
spec 2156 2556 3486
mp 27841 3486 3486
intro 27846
intro 27847
mp 27844 27845 27848
intro 27849
dne 27850
mp 2553 27851 3486
mp 2547 27840 27852
intro 27853
gen 27854
mp 2555 27839 27855
intro 27856
= 2126 8349
imp 27858 89
spec 2545 5 3486
spec 27859 1 27860
mp 2543 27861 3486
mp 89 3486 27862
intro 27863
gen 27864
mp 2545 3486 27865
intro 27866
dne 27867
intro 27868
gen 27869
mp 2549 27857 27870
intro 27871
imp 219 89
= 8351 8349
imp 27874 89
all 27875
imp 27876 89
spec 196 2542 3486
+ 8349 1
= 27879 8349
imp 27880 89
all 27881
imp 27882 89
s 9738
+ 27884 1
= 27885 9738
imp 27886 89
all 27887
imp 27888 89
+ 9738 1
= 27890 5
imp 27891 89
all 27892
imp 27893 89
= 27885 5
imp 27895 89
all 27896
imp 27897 89
imp 27894 27898
imp 27889 27899
s 9760
+ 27901 1
= 27902 17
imp 27903 89
all 27904
imp 27905 89
= 27902 5
imp 27907 89
all 27908
imp 27909 89
imp 123 27910
imp 27906 27911
all 27912
s 2542
spec 140 27914 3486
spec 27913 2542 27915
spec 27900 2542 27916
* 371 183
+ 27918 1
= 27919 8349
imp 27920 89
all 27921
imp 27922 89
= 8351 27918
imp 27924 89
all 27925
imp 27926 89
* 371 276
= 27885 27928
imp 27929 89
all 27930
imp 27931 89
+ 27928 1
= 27933 5
imp 27934 89
all 27935
imp 27936 89
imp 27937 27898
imp 27932 27938
* 371 6
spec 27913 27940 27915
spec 27939 2542 27941
= 27914 27940
= 8350 1
imp 27944 27898
spec 125 27914 3486
spec 27945 27940 27946
+ 51 23439
= 1 27918
= 27918 1
* 3748 3761
* 3748 21979
= 27952 1
+ 3761 3761
+ 21979 21979
= 27955 1
+ 5 3761
+ 51 27957
+ 17 21979
+ 51 27959
= 27960 585
spec 12257 5 12262
refl 27958
law 27963
subst 27961 27957 23439 27962 27964
+ 21979 1
= 27966 12256
spec 3765 5 3766
spec 27967 3761 27968
subst 27956 27958 27948 27965 27969
* 51 3761
+ 27971 27971
* 51 21979
+ 27973 27973
= 27974 1
+ 3761 27971
+ 21979 27973
= 27977 27966
= 27973 1
+ 1849 373
+ 1849 7041
= 27981 1
+ 51 373
+ 51 7041
= 27984 585
refl 27983
law 27986
subst 27985 373 5 8468 27987
= 27981 8472
refl 27980
law 27990
subst 27989 1849 51 3855 27991
subst 27982 27983 3761 27988 27992
spec 3867 5 3873
subst 27979 27980 3761 27993 27994
refl 27976
law 27996
subst 27978 27971 3761 27995 27997
+ 1 27973
= 27974 27999
refl 27972
law 28001
subst 28000 27971 3761 27995 28002
subst 27975 27976 27954 27998 28003
spec 3887 3761 3893
subst 27953 27972 27954 28004 28005
subst 27953 27954 27948 27970 28006
* 3748 6
* 3748 183
= 28009 3885
= 183 1
= 25 42
spec 15 5 3486
spec 28012 51 28013
+ 17 51
= 1 28015
= 28015 1
+ 5 0
s 28018
+ 17 0
s 28020
= 28021 208
add0 5
law 28023
refl 28019
law 28025
subst 28022 28018 5 28024 28026
addS 5 0
law 28028
subst 28017 28019 6 28027 28029
refl 23594
law 28031
subst 28016 23594 6 28030 28032
subst 28011 23594 3761 28014 28033
refl 28008
law 28035
subst 28010 6 3761 28034 28036
* 1 183
= 27918 28038
refl 27940
law 28040
subst 28039 371 3748 3829 28041
subst 27950 28008 27951 28037 28042
subst 27950 27951 27948 28007 28043
subst 27949 27940 27948 28044 28041
+ 23439 51
+ 51 8827
+ 28047 51
= 28048 1
+ 51 23585
+ 8827 51
+ 51 28051
= 28052 585
= 28051 1
+ 17 28015
= 28055 25
refl 23595
law 28057
subst 28056 23594 3761 28014 28058
spec 8852 51 8857
subst 28054 23595 27957 28059 28060
subst 28054 27957 23439 27962 28061
refl 28050
law 28063
subst 28053 23585 23439 28062 28064
+ 28047 1
+ 51 8850
= 28066 28067
spec 3765 8459 3766
spec 28068 51 28069
subst 28049 28050 27948 28065 28070
s 23439
= 1 28048
+ 23439 0
s 28074
+ 28047 0
s 28076
= 28077 208
add0 23439
law 28079
refl 28075
law 28081
subst 28078 28074 23439 28080 28082
addS 23439 0
law 28084
subst 28049 28075 28072 28083 28085
refl 28046
law 28087
subst 28073 28046 28072 28086 28088
= 8350 208
= 8349 9282
subst 28091 1111 8459 8485 27805
subst 27722 23585 23439 28062 28092
refl 27914
law 28094
subst 28090 2542 23439 28093 28095
subst 27944 28072 28046 28089 28096
subst 27944 28046 27948 28071 28097
subst 27944 27948 27940 28045 28098
mp 27943 27947 28099
mp 27927 27942 28100
= 22623 8349
imp 28102 89
all 28103
imp 28104 89
= 27919 1111
imp 28106 89
all 28107
imp 28108 89
= 27933 8348
imp 28110 89
all 28111
imp 28112 89
= 22800 5
imp 28114 89
all 28115
imp 28116 89
imp 28117 27937
imp 28113 28118
* 371 253
+ 28120 1
= 28121 17
imp 28122 89
all 28123
imp 28124 89
= 28121 5
imp 28126 89
all 28127
imp 28128 89
imp 123 28129
imp 28125 28130
all 28131
spec 140 27940 3486
spec 28132 2126 28133
spec 28119 2542 28134
= 27933 1111
imp 28136 89
all 28137
imp 28138 89
imp 4996 28139
imp 2013 28140
= 22800 1111
imp 28142 89
all 28143
imp 28144 89
imp 123 28145
imp 2013 28146
all 28147
= 22800 163
imp 28149 89
all 28150
imp 28151 89
imp 123 28152
imp 19253 28153
all 28154
all 28155
spec 172 371 3486
spec 28156 371 28157
spec 28148 6 28158
spec 28141 1 28159
mp 2013 28160 8552
spec 251 1 3486
spec 250 5 28162
mp 27873 28163 3486
mp 201 28161 28164
mp 28109 28135 28165
imp 7867 28117
spec 125 2126 3486
spec 28167 2542 28168
mp 2543 28169 3486
mp 28105 28166 28170
mp 27923 28101 28171
mp 27877 27917 28172
spec 107 2542 3486
mp 27883 28173 28174
mp 27877 27878 28175
mp 89 3486 28176
intro 28177
= 8362 8348
imp 28179 89
all 28180
imp 28181 89
spec 196 1111 3486
= 22800 8348
imp 28184 89
all 28185
imp 28186 89
= 8376 8363
imp 28188 89
all 28189
imp 28190 89
= 27732 5
imp 28192 89
all 28193
imp 28194 89
= 8376 5
imp 28196 89
all 28197
imp 28198 89
imp 28195 28199
imp 28191 28200
= 8392 17
imp 28202 89
all 28203
imp 28204 89
= 8392 5
imp 28206 89
all 28207
imp 28208 89
imp 123 28209
imp 28205 28210
all 28211
spec 140 1112 3486
spec 28212 1111 28213
spec 28201 1111 28214
= 22623 8348
imp 28216 89
all 28217
imp 28218 89
= 8362 1111
imp 28220 89
all 28221
imp 28222 89
= 8376 8348
imp 28224 89
all 28225
imp 28226 89
imp 28117 28199
imp 28227 28228
spec 28212 2126 28213
spec 28229 1111 28230
= 1112 2126
= 8361 1
imp 28233 28199
spec 125 1112 3486
spec 28234 2126 28235
subst 7866 2126 2542 3486 7889
subst 27721 2542 23439 28093 27805
s 8459
= 1 28051
+ 8459 0
s 28241
+ 8827 0
s 28243
= 28244 208
add0 8459
law 28246
refl 28242
law 28248
subst 28245 28241 8459 28247 28249
addS 8459 0
law 28251
subst 28054 28242 28239 28250 28252
refl 23585
law 28254
subst 28240 23585 28239 28253 28255
= 8361 208
refl 1112
law 28258
subst 28257 1111 8459 8485 28259
subst 28233 28239 23585 28256 28260
subst 28233 23585 23439 28062 28261
subst 28233 23439 2542 28238 28262
subst 28233 2542 2126 28237 28263
mp 28232 28236 28264
mp 28223 28231 28265
spec 28148 1 28158
spec 28147 5 28267
mp 2013 28268 8552
mp 219 28269 3486
mp 28219 28266 28270
mp 28182 28215 28271
spec 107 1111 3486
mp 28187 28272 28273
mp 28182 28183 28274
mp 89 3486 28275
intro 28276
mp 27873 28178 28277
intro 28278
dne 28279
intro 28280
gen 28281
gen 28282
mp 2546 27872 28283
intro 28284
imp 7589 2139
spec 2141 5 3486
spec 28286 1 28287
mp 2138 28288 3486
mp 27380 3486 3486
intro 28290
intro 28291
mp 27382 27383 28292
intro 28293
dne 28294
imp 206 27378
imp 27378 206
imp 28297 89
imp 28296 28298
imp 206 27659
imp 27659 206
imp 28301 89
imp 28300 28302
imp 28303 89
imp 7589 28304
imp 206 8030
imp 8030 206
imp 28307 89
imp 28306 28308
imp 28309 89
imp 2517 28310
all 28311
spec 2495 5 3486
spec 28312 371 28313
spec 28305 1 28314
mp 2138 28315 3486
mp 28296 3486 3486
intro 28317
intro 28318
mp 28299 28316 28319
intro 28320
dne 28321
mp 206 28322 3486
mp 27378 28295 28323
mp 27362 3486 28324
intro 28325
mp 207 28289 28326
intro 28327
gen 28328
intro 28329
mp 2536 3486 28330
spec 589 0 3486
mp 7597 7598 28332
spec 19009 1 3486
mp 2138 28334 3486
imp 7589 206
all 28336
imp 27362 28337
imp 28337 27362
imp 28339 89
imp 28338 28340
spec 2531 5 3486
mp 28338 3486 3486
intro 28343
intro 28344
mp 28341 28342 28345
intro 28346
dne 28347
mp 27362 28348 3486
spec 28336 1 28349
mp 2138 28350 3486
subst 1785 1 0 28351 7335
subst 2944 1 51 28335 28352
mp 7593 28333 28353
mp 89 3486 28354
intro 28355
gen 28356
mp 5930 5932 28357
intro 28358
dne 28359
intro 28360
intro 28361
mp 2537 28331 28362
intro 28363
gen 28364
mp 2541 28285 28365
intro 28366
= 20736 20861
imp 28368 89
all 28369
imp 28370 89
imp 28371 89
all 28372
imp 28373 89
imp 2110 206
all 28375
imp 598 28376
imp 26409 28377
spec 2523 1 3486
spec 2522 0 28379
spec 28378 371 28380
imp 2151 28374
spec 2303 371 3486
spec 28382 1 28383
mp 2151 28384 27635
mp 28374 28381 28385
mp 2121 28386 7946
intro 28387
mp 2527 3486 28388
imp 28374 2151
spec 2187 371 3486
spec 28390 1 28391
= 20745 20861
imp 28393 89
all 28394
imp 28395 89
imp 28396 89
all 28397
imp 28398 89
spec 28336 1 3486
mp 2138 28400 3486
subst 20808 1 0 28401 21244
mp 28399 3486 28402
intro 28403
gen 28404
mp 5930 5932 28405
intro 28406
dne 28407
mp 28374 28392 28408
mp 2151 27691 28409
intro 28410
mp 2528 28389 28411
intro 28412
gen 28413
mp 2532 28367 28414
intro 28415
imp 2051 119
imp 2724 28417
imp 2356 28418
all 28419
spec 2346 5 3486
spec 28420 1 28421
spec 2344 17 28422
= 26435 2258
imp 28424 89
all 28425
imp 28426 89
imp 28427 89
all 28428
imp 28429 89
+ 392 2191
= 2190 28431
imp 28432 89
all 28433
imp 28434 89
imp 28435 89
all 28436
imp 28437 89
+ 392 2189
= 28439 2192
imp 28440 89
all 28441
imp 28442 89
imp 28443 89
all 28444
imp 28445 89
imp 28446 2199
imp 28438 28447
= 21532 2993
imp 28449 89
all 28450
imp 28451 89
imp 28452 89
all 28453
imp 28454 89
imp 3000 28455
imp 26694 28456
all 28457
all 28458
spec 2368 5 3486
spec 28459 1 28460
spec 2366 127 28461
spec 28448 17 28462
imp 2046 5214
= 2081 255
imp 28465 89
all 28466
imp 28467 89
imp 28468 89
imp 756 28469
imp 28470 89
imp 811 28471
imp 28472 89
imp 28464 28473
imp 28474 89
= 2200 28431
imp 28476 89
all 28477
imp 28478 89
imp 28479 89
all 28480
imp 28481 89
imp 28475 28482
imp 1812 5358
= 2099 392
imp 28485 89
all 28486
imp 28487 89
imp 28488 89
imp 249 28489
imp 28490 89
imp 594 28491
imp 28492 89
imp 28484 28493
imp 28494 89
+ 836 607
= 2177 28496
imp 28497 89
all 28498
imp 28499 89
imp 28500 89
all 28501
imp 28502 89
imp 28495 28503
all 28504
spec 2268 127 3486
spec 28505 5 28506
spec 28483 1 28507
mp 2517 28508 3486
mp 21237 28463 28509
mp 28430 28510 3486
mp 2265 28423 28511
mp 2514 3486 3486
intro 28513
intro 28514
mp 2516 3486 28515
intro 28516
dne 28517
= 585 276
imp 28519 89
all 28520
imp 28521 89
= 585 253
imp 28523 89
all 28524
imp 28525 89
= 254 5
imp 28527 89
all 28528
imp 28529 89
imp 28530 598
imp 28526 28531
spec 19414 183 19415
spec 28532 5 28533
imp 112 589
spec 190 0 3486
spec 28535 17 28536
mp 26099 28537 26101
mp 28522 28534 28538
mp 4992 28539 3486
mp 594 28518 28540
mp 249 3486 3486
intro 28542
intro 28543
mp 2512 28541 28544
intro 28545
dne 28546
mp 249 28512 28547
mp 4992 28548 3486
intro 28549
gen 28550
intro 28551
intro 28552
gen 28553
gen 28554
gen 28555
mp 2524 28416 28556
intro 28557
= 26427 2178
imp 28559 89
all 28560
imp 28561 89
imp 28562 89
all 28563
imp 28564 89
+ 0 2191
= 2200 28566
imp 28567 89
all 28568
imp 28569 89
imp 28570 89
all 28571
imp 28572 89
imp 28573 1837
spec 2187 5 3486
spec 28574 17 28575
+ 17 2271
= 28577 2284
imp 28578 89
all 28579
imp 28580 89
imp 28581 89
all 28582
imp 28583 89
imp 2356 28584
all 28585
spec 2211 5 3486
spec 28586 1 28587
spec 2209 17 28588
+ 255 2191
= 2200 28590
imp 28591 89
all 28592
imp 28593 89
imp 28594 89
all 28595
imp 28596 89
imp 2092 28597
spec 26385 5 26386
spec 28598 1 28599
mp 2110 28600 3486
mp 2265 28589 28601
subst 26466 1 0 3486 28602
mp 28565 28576 28603
intro 28604
mp 2488 3486 28605
imp 2046 206
= 2081 0
imp 28608 89
all 28609
imp 28610 89
imp 28611 89
imp 756 28612
imp 28613 89
imp 811 28614
imp 28615 89
imp 28607 28616
imp 28617 89
imp 28618 89
all 28619
imp 2480 89
all 28621
imp 28622 89
spec 2114 0 3486
spec 28623 5 28624
imp 449 206
+ 2191 5
= 28627 0
imp 28628 89
all 28629
imp 28630 89
imp 28631 89
imp 2051 28632
imp 28633 89
imp 697 28634
imp 28635 89
imp 28626 28636
imp 28637 89
imp 28638 206
spec 2482 17 3486
spec 28639 1 28640
mp 28618 28641 3486
= 26452 28566
imp 28643 89
all 28644
imp 28645 89
imp 28646 89
all 28647
imp 28648 89
imp 28649 119
imp 119 28649
imp 28651 89
imp 28650 28652
= 17 142
imp 449 28654
+ 2191 127
= 28656 255
imp 28657 89
all 28658
imp 28659 89
imp 28660 89
imp 8531 28661
imp 28662 89
imp 697 28663
imp 28664 89
imp 28655 28665
imp 28666 89
+ 392 2271
+ 0 2274
= 28668 28669
imp 28670 89
all 28671
imp 28672 89
imp 28673 89
all 28674
imp 28675 89
imp 28676 2233
imp 2233 28676
imp 28678 89
imp 28677 28679
imp 28680 89
imp 28638 28681
imp 28667 28682
imp 447 7731
= 2403 392
imp 28685 89
all 28686
imp 28687 89
imp 28688 89
imp 829 28689
imp 28690 89
imp 2402 28691
imp 28692 89
imp 28684 28693
imp 28694 89
imp 447 206
= 2416 0
imp 28697 89
all 28698
imp 28699 89
imp 28700 89
imp 2226 28701
imp 28702 89
imp 2402 28703
imp 28704 89
imp 28696 28705
imp 28706 89
+ 836 2428
+ 0 2430
= 28708 28709
imp 28710 89
all 28711
imp 28712 89
imp 28713 89
all 28714
imp 28715 89
imp 28716 119
imp 119 28716
imp 28718 89
imp 28717 28719
imp 28720 89
imp 28707 28721
imp 28695 28722
all 28723
= 5 392
imp 445 28725
= 26156 836
imp 28727 89
all 28728
imp 28729 89
imp 28730 89
imp 925 28731
imp 28732 89
imp 7040 28733
imp 28734 89
imp 28726 28735
imp 28736 89
imp 445 1998
+ 2430 5
= 28739 127
imp 28740 89
all 28741
imp 28742 89
imp 28743 89
imp 5015 28744
imp 28745 89
imp 7040 28746
imp 28747 89
imp 28738 28748
imp 28749 89
+ 540 6377
= 28751 26695
imp 28752 89
all 28753
imp 28754 89
imp 28755 89
all 28756
imp 28757 89
imp 28758 119
imp 119 28758
imp 28760 89
imp 28759 28761
imp 28762 89
imp 28750 28763
imp 28737 28764
all 28765
all 28766
imp 3574 2397
= 26193 142
imp 28769 89
all 28770
imp 28771 89
imp 28772 89
imp 1385 28773
imp 28774 89
imp 26192 28775
imp 28776 89
imp 28768 28777
imp 28778 89
imp 3574 1998
+ 6493 5
= 28781 127
imp 28782 89
all 28783
imp 28784 89
imp 28785 89
imp 5048 28786
imp 28787 89
imp 26192 28788
imp 28789 89
imp 28780 28790
imp 28791 89
+ 142 6612
= 21451 28793
imp 28794 89
all 28795
imp 28796 89
imp 28797 89
all 28798
imp 28799 89
imp 28800 119
imp 119 28800
imp 28802 89
imp 28801 28803
imp 28804 89
imp 28792 28805
imp 28779 28806
all 28807
all 28808
all 28809
spec 2449 17 3486
spec 28810 127 28811
spec 28767 0 28812
spec 28724 5 28813
spec 28683 1 28814
mp 2463 28815 3486
mp 28618 28816 3486
mp 28650 3486 3486
intro 28818
intro 28819
mp 28653 28817 28820
intro 28821
dne 28822
= 28577 28669
imp 28824 89
all 28825
imp 28826 89
imp 28827 89
all 28828
imp 28829 89
imp 23829 28830
spec 2303 17 3486
spec 28831 127 28832
mp 2781 28833 3486
mp 28649 28823 28834
subst 2233 1 0 28642 28835
mp 1812 3486 28836
intro 28837
gen 28838
mp 28620 28625 28839
intro 28840
dne 28841
intro 28842
mp 2489 28606 28843
intro 28844
intro 28845
gen 28846
gen 28847
gen 28848
mp 2496 28558 28849
intro 28850
= 0 0
imp 1812 28852
+ 70 0
= 28854 0
imp 28855 89
all 28856
imp 28857 89
imp 28858 89
imp 594 28859
imp 28860 89
imp 594 28861
imp 28862 89
imp 28853 28863
imp 28864 89
= 2452 0
imp 28866 89
all 28867
imp 28868 89
imp 28869 89
imp 980 28870
imp 28871 89
imp 811 28872
imp 28873 89
imp 2047 28874
imp 28875 89
imp 28618 119
imp 28876 28877
imp 449 1812
= 2725 0
imp 28880 89
all 28881
imp 28882 89
imp 28883 89
imp 2724 28884
imp 28885 89
imp 697 28886
imp 28887 89
imp 28879 28888
imp 28889 89
imp 28638 119
imp 28890 28891
all 28892
all 28878
all 28894
spec 2468 0 3486
spec 28895 5 28896
spec 28893 1 28897
spec 28878 0 28898
mp 2480 28899 3486
intro 7074
mp 28853 3486 28901
mp 594 3486 3486
+ 7454 0
= 28904 0
spec 28856 0 3486
+ 7456 0
= 28907 1
+ 0 0
add0 0
law 28910
= 28907 7896
refl 28904
law 28913
subst 28912 7454 0 7466 28914
subst 28908 28909 0 28911 28915
mp 28905 28906 28916
intro 28917
mp 28858 28903 28918
intro 28919
intro 28920
mp 28862 28902 28921
intro 28922
mp 28865 28900 28923
intro 28924
gen 28925
gen 28926
mp 2483 28851 28927
intro 28928
imp 8531 2454
imp 28930 89
= 2725 255
imp 28932 89
all 28933
imp 28934 89
imp 28935 89
imp 2724 28936
imp 28937 89
= 127 17
imp 2216 28933
imp 28940 89
imp 28939 89
imp 119 28942
+ 2189 127
= 28944 255
imp 28945 89
imp 8334 28946
imp 28947 89
+ 6341 142
= 28949 392
imp 28950 89
imp 8338 28951
imp 28952 89
+ 2271 1
= 28954 392
imp 28955 89
imp 5015 28956
imp 28957 89
imp 7452 89
imp 37 28959
imp 28960 89
imp 28958 28961
imp 28953 28962
= 4240 836
imp 28964 89
all 28965
imp 28966 89
+ 6343 255
= 28968 836
imp 28969 89
imp 28967 28970
imp 28971 89
+ 2428 1
= 28973 836
imp 28974 89
imp 5048 28975
imp 28976 89
imp 7329 89
imp 2232 28978
imp 28979 89
imp 28977 28980
imp 28972 28981
all 28982
= 416 540
imp 28984 89
all 28985
imp 28986 89
* 836 142
+ 28988 17
= 28989 540
imp 28990 89
imp 28987 28991
imp 28992 89
+ 6377 1
= 28994 540
imp 28995 89
imp 5936 28996
imp 28997 89
= 142 5
imp 28999 2234
imp 29000 89
imp 28998 29001
imp 28993 29002
all 29003
all 29004
= 416 496
imp 29006 89
all 29007
imp 29008 89
* 540 127
+ 29010 17
= 29011 496
imp 29012 89
imp 29009 29013
imp 29014 89
+ 6611 1
= 29016 496
imp 29017 89
imp 6076 29018
imp 29019 89
imp 29020 2236
imp 29015 29021
all 29022
all 29023
all 29024
= 2218 451
imp 29026 89
imp 2216 29027
imp 29028 89
= 2227 451
imp 29030 89
imp 2226 29031
imp 29032 89
imp 29033 2236
imp 29029 29034
all 29035
all 29036
all 29037
all 29038
spec 2243 255 3486
spec 29039 142 29040
spec 29025 5 29041
spec 29005 127 29042
spec 28983 1 29043
spec 28963 17 29044
mp 28948 29045 3486
mp 28941 29046 3486
mp 28939 3486 3486
intro 29048
intro 29049
mp 28943 29047 29050
intro 29051
dne 29052
intro 29053
mp 2216 3486 3486
mp 28932 29055 3486
intro 29056
mp 28941 29054 29057
mp 28939 3486 29058
intro 29059
gen 29060
mp 28934 3486 29061
intro 29062
dne 29063
intro 29064
mp 28935 3486 3486
intro 29066
intro 29067
mp 28937 3486 29068
intro 29069
dne 29070
mp 28935 29065 29071
intro 29072
mp 2724 3486 3486
intro 29074
intro 29075
mp 28937 3486 29076
intro 29077
dne 29078
mp 2724 29073 29079
intro 29080
imp 449 3024
imp 697 28938
imp 29083 89
imp 29082 29084
mp 29083 3486 3486
intro 29086
intro 29087
mp 29085 3486 29088
intro 29089
dne 29090
mp 697 29091 7078
mp 28938 29081 29092
intro 29093
mp 8531 3486 3486
mp 2453 29095 3486
intro 29096
mp 28931 29094 29097
mp 37 3486 29098
intro 29099
gen 29100
mp 2455 3486 29101
intro 29102
dne 29103
intro 29104
mp 2456 3486 3486
intro 29106
intro 29107
mp 2458 3486 29108
intro 29109
dne 29110
mp 2456 29105 29111
intro 29112
mp 980 3486 3486
intro 29114
intro 29115
mp 2458 3486 29116
intro 29117
dne 29118
mp 980 29113 29119
intro 29120
mp 2460 3486 3486
intro 29122
intro 29123
mp 2462 3486 29124
intro 29125
dne 29126
mp 811 29127 26106
mp 2459 29121 29128
mp 119 3486 29129
intro 29130
mp 2080 3486 3486
intro 29132
intro 29133
mp 2091 3486 29134
intro 29135
dne 29136
mp 2046 29137 3486
subst 1785 1 127 29138 7335
mp 2451 3486 3486
intro 29140
intro 29141
mp 2462 3486 29142
intro 29143
dne 29144
mp 2046 29145 3486
subst 2233 127 1 29139 29146
mp 119 3486 29147
intro 29148
mp 2620 29131 29149
intro 29150
dne 29151
intro 29152
intro 29153
gen 29154
gen 29155
gen 29156
gen 29157
mp 2469 28929 29158
intro 29159
= 21432 21296
imp 29161 89
all 29162
imp 29163 89
imp 29164 89
all 29165
imp 29166 89
= 416 392
imp 29168 89
all 29169
imp 29170 89
imp 5015 2233
imp 29171 29172
imp 29167 29173
imp 5048 119
imp 1385 29175
imp 21330 29176
all 29177
spec 2346 142 3486
spec 29178 5 29179
spec 29174 1 29180
= 2992 26302
imp 29182 89
all 29183
imp 29184 89
imp 29185 89
all 29186
imp 29187 89
= 21432 26641
imp 29189 89
all 29190
imp 29191 89
imp 29192 89
all 29193
imp 29194 89
imp 26639 29167
imp 29195 29196
= 21451 21323
imp 29198 89
all 29199
imp 29200 89
imp 29201 89
all 29202
imp 29203 89
imp 21330 29204
imp 21458 29205
all 29206
spec 21370 5 21371
spec 29207 127 29208
spec 29197 1 29209
imp 445 5214
= 28739 255
imp 29212 89
all 29213
imp 29214 89
imp 29215 89
imp 5015 29216
imp 29217 89
imp 7040 29218
imp 29219 89
imp 29211 29220
imp 29221 89
imp 29222 26648
spec 28505 142 28506
spec 29223 5 29224
mp 2414 29225 3486
mp 29188 29210 29226
imp 26619 26639
imp 21383 29228
= 21394 21323
imp 29230 89
all 29231
imp 29232 89
imp 29233 89
all 29234
imp 29235 89
imp 21330 29236
imp 21401 29237
all 29238
spec 21370 127 21371
spec 29239 17 29240
spec 29229 1 29241
mp 2438 29242 3486
= 26367 2431
imp 29244 89
all 29245
imp 29246 89
imp 29247 89
all 29248
imp 29249 89
= 26640 21433
imp 29251 89
all 29252
imp 29253 89
imp 29254 89
all 29255
imp 29256 89
imp 26494 29257
spec 26659 1 26660
spec 29258 17 29259
imp 445 2079
= 28739 142
imp 29262 89
all 29263
imp 29264 89
imp 29265 89
imp 5015 29266
imp 29267 89
imp 7040 29268
imp 29269 89
imp 29261 29270
imp 29271 89
= 26640 21376
imp 29273 89
all 29274
imp 29275 89
imp 29276 89
all 29277
imp 29278 89
imp 29272 29279
spec 26385 142 26386
spec 29280 1 29281
mp 2427 29282 3486
mp 29250 29260 29283
mp 28455 29243 29284
mp 26484 29227 29285
mp 3000 29181 29286
mp 2411 3486 3486
intro 29288
intro 29289
mp 2413 3486 29290
intro 29291
dne 29292
imp 5287 89
= 2 255
imp 29295 89
all 29296
imp 29297 89
spec 7068 142 7069
spec 112 142 3486
mp 29298 29299 29300
subst 206 0 142 3486 7074
mp 447 3486 29302
intro 29303
mp 29294 29301 29304
mp 2402 29293 29305
mp 829 3486 3486
intro 29307
intro 29308
mp 2409 29306 29309
intro 29310
dne 29311
mp 829 29287 29312
mp 2424 3486 3486
intro 29314
intro 29315
mp 2426 3486 29316
intro 29317
dne 29318
mp 2402 29319 29305
mp 2226 3486 3486
intro 29321
intro 29322
mp 2422 29320 29323
intro 29324
dne 29325
mp 2226 29313 29326
mp 119 3486 29327
intro 29328
mp 2415 3486 3486
intro 29330
intro 29331
mp 2426 3486 29332
intro 29333
dne 29334
mp 447 29335 3486
subst 1785 1 17 29336 7335
+ 255 2380
+ 142 48
= 29338 29339
imp 29340 89
all 29341
imp 29342 89
imp 29343 89
all 29344
imp 29345 89
imp 29346 28939
imp 28939 29346
imp 29348 89
imp 29347 29349
+ 392 2380
= 29351 2382
imp 29352 89
all 29353
imp 29354 89
imp 29355 89
all 29356
imp 29357 89
imp 29358 7452
imp 7452 29358
imp 29360 89
imp 29359 29361
imp 29362 89
spec 2395 127 3486
spec 29363 17 29364
mp 29347 3486 3486
intro 29366
intro 29367
mp 29350 29365 29368
intro 29369
dne 29370
+ 392 69
= 29372 26600
imp 29373 89
all 29374
imp 29375 89
imp 29376 89
all 29377
imp 29378 89
subst 29379 142 0 3486 3486
mp 29346 29371 29380
subst 7452 17 1 29337 29381
mp 2398 3486 3486
intro 29383
intro 29384
mp 2413 3486 29385
intro 29386
dne 29387
mp 447 29388 3486
subst 2233 127 1 29382 29389
mp 119 3486 29390
intro 29391
mp 448 29329 29392
intro 29393
dne 29394
intro 29395
mp 2439 3486 29396
= 2992 2431
imp 29398 89
all 29399
imp 29400 89
imp 29401 89
all 29402
imp 29403 89
= 2429 26687
imp 29405 89
all 29406
imp 29407 89
imp 29408 89
all 29409
imp 29410 89
= 21375 26695
imp 29412 89
all 29413
imp 29414 89
imp 29415 89
all 29416
imp 29417 89
imp 29167 26639
imp 29418 29419
spec 29239 5 29240
spec 29420 17 29421
= 26640 26695
imp 29423 89
all 29424
imp 29425 89
imp 29426 89
all 29427
imp 29428 89
imp 29167 29429
spec 26659 5 26660
spec 29430 127 29431
mp 29188 29432 29226
mp 29411 29422 29433
subst 1998 5 1 3486 4888
subst 29279 1 5 29435 29283
mp 29404 29434 29436
intro 29437
mp 2440 29397 29438
intro 29439
intro 29440
intro 29441
gen 29442
gen 29443
gen 29444
gen 29445
gen 29446
mp 2450 29160 29447
intro 29448
* 0 17
+ 142 29450
= 29451 1
= 2381 1
add0 17
law 29454
= 2381 128
refl 2382
law 29457
subst 29456 48 0 7494 29458
subst 29453 28020 17 29455 29459
subst 29452 2382 17 29460 3486
= 1 29451
+ 127 0
add0 127
law 29464
= 29451 143
spec 49 5 3486
refl 2381
law 29468
subst 29466 2380 0 29467 29469
subst 29452 29463 127 29465 29470
subst 29462 2381 127 29471 29469
subst 7452 2381 17 29461 29472
mp 28939 3486 29473
intro 29474
gen 29475
mp 2385 3486 29476
intro 29477
dne 29478
mp 37 3486 29479
intro 29480
gen 29481
mp 2388 3486 29482
intro 29483
dne 29484
intro 29485
mp 2390 3486 29486
+ 142 2380
= 29488 2382
imp 29489 89
all 29490
imp 29491 89
imp 29492 89
all 29493
imp 29494 89
+ 17 2380
= 29496 2382
imp 29497 89
all 29498
imp 29499 89
imp 29500 89
all 29501
imp 29502 89
spec 2378 0 3486
spec 29503 5 29504
subst 29495 5 1 3486 29505
intro 29506
mp 2391 29487 29507
intro 29508
gen 29509
gen 29510
mp 2396 29449 29511
intro 29512
+ 5 7456
+ 5 70
= 29514 29515
imp 29516 89
all 29517
imp 29518 89
spec 2375 0 3486
+ 1 7454
= 29521 29521
spec 29517 0 3486
refl 29521
law 29524
mp 29522 29523 29525
intro 29526
mp 29519 29520 29527
intro 29528
gen 29529
gen 29530
mp 2379 29513 29531
intro 29532
= 21394 26704
imp 29534 89
all 29535
imp 29536 89
imp 29537 89
all 29538
imp 29539 89
+ 540 7284
+ 392 21342
= 29541 29542
imp 29543 89
all 29544
imp 29545 89
imp 29546 89
all 29547
imp 29548 89
* 540 148
+ 836 29550
= 29551 26704
imp 29552 89
all 29553
imp 29554 89
spec 29547 150 3486
* 836 150
+ 392 29557
* 836 25
+ 142 29559
= 29558 29560
spec 29553 25 3486
= 29551 1
+ 392 26727
+ 29564 6377
* 540 142
+ 836 29566
* 540 17
+ 29567 29568
= 29569 1
+ 255 21402
+ 29571 6377
+ 392 29010
+ 29573 29568
= 29574 1
+ 26312 21402
+ 392 29568
+ 29577 29010
= 29578 1
+ 26695 21402
+ 21451 29010
= 29581 1
+ 19517 142
+ 6668 29583
* 540 150
+ 255 29585
= 1 29586
= 29586 1
+ 6668 19517
+ 142 29589
+ 541 19523
+ 255 29591
= 29592 1
+ 142 19517
+ 6668 29594
+ 255 19523
+ 541 29596
+ 541 1
= 29597 29598
spec 18524 19517 18525
refl 29595
law 29601
subst 29599 29594 29583 29600 29602
+ 255 29598
+ 541 7006
= 29604 29605
spec 14224 6668 14225
spec 29606 19517 29607
subst 29593 29595 29584 29603 29608
= 29586 7006
= 29585 1
* 836 42
* 540 2332
= 29613 1
+ 6493 21402
+ 6611 29010
= 29616 1
+ 6668 21402
+ 541 29010
= 29619 29598
spec 19786 17 19787
refl 29618
law 29622
subst 29620 21402 19517 29621 29623
+ 1 29010
= 29616 29625
spec 19786 1 19787
refl 29615
law 29628
subst 29626 6493 6668 29627 29629
subst 29617 29618 29589 29624 29630
* 496 8
+ 7284 21342
= 29632 29633
all 29634
spec 74 836 3486
spec 29635 1 29636
spec 6614 17 29637
subst 29614 29615 29589 29631 29638
= 29585 6612
= 128 18593
spec 15 17 3486
spec 29641 1 29642
refl 29559
law 29644
subst 29640 25 42 29643 29645
subst 29611 29612 29589 29639 29646
refl 29560
law 29648
subst 29610 29559 29589 29647 29649
subst 29588 29590 29584 29609 29650
subst 29587 29560 29584 29651 29649
+ 6668 142
+ 29653 19517
+ 541 255
+ 29655 19523
= 29656 1
+ 29655 1
= 29658 29605
* 17 496
+ 29660 5
+ 29661 1
+ 29660 8
= 29662 29663
all 29664
spec 23 6668 3486
spec 29665 142 29666
spec 29659 19517 29667
subst 29657 29595 29584 29603 29668
+ 29653 21402
+ 29655 29010
= 29671 29658
refl 29670
law 29673
subst 29672 21402 19517 29621 29674
= 29581 29625
= 21451 1
+ 142 6668
spec 18524 6668 18525
= 21451 7006
refl 26695
law 29681
subst 29680 6493 6668 29627 29682
subst 29677 29678 29653 29679 29683
refl 29580
law 29685
subst 29676 26695 29653 29684 29686
subst 29582 29670 29654 29675 29687
subst 29582 29654 29584 29669 29688
subst 29582 29584 29560 29652 29689
= 29578 29625
refl 29576
law 29692
subst 29691 26312 26695 3486 29693
subst 29579 29580 29560 29690 29694
+ 19517 255
+ 998 29696
= 1 29578
+ 998 255
+ 29699 19517
* 17 540
+ 29701 392
+ 29702 19523
= 29703 1
+ 255 19517
+ 998 29705
+ 392 19523
+ 29701 29707
+ 29701 1
= 29708 29709
spec 14234 19517 14235
refl 29706
law 29712
subst 29710 29705 29696 29711 29713
+ 29702 1
+ 29701 8339
= 29715 29716
* 127 496
+ 29718 5
+ 29719 1
+ 29718 8
= 29720 29721
all 29722
spec 23 998 3486
spec 29723 255 29724
spec 29717 19517 29725
subst 29704 29706 29697 29714 29726
+ 29699 21402
+ 29702 29010
= 29729 29715
refl 29728
law 29731
subst 29730 21402 19517 29621 29732
= 29577 1
+ 255 998
spec 14234 998 14235
= 29577 8339
spec 19786 5 19787
refl 26312
law 29739
subst 29737 6377 998 29738 29740
subst 29734 29735 29699 29736 29741
subst 29691 26312 29699 29742 29693
subst 29579 29728 29700 29733 29743
subst 29579 29700 29697 29727 29744
subst 29698 29576 29697 29745 29693
+ 29696 998
+ 19523 392
+ 29748 29701
= 29749 1
+ 19517 29699
+ 19523 29709
+ 19523 1
+ 29701 29753
= 29752 29754
* 142 496
+ 29756 8
+ 29756 1
+ 5 29758
= 29757 29759
all 29760
spec 34 19517 3486
spec 29761 998 29762
spec 29755 255 29763
+ 19517 29735
+ 392 29701
+ 19523 29766
= 29767 29753
refl 29765
law 29769
subst 29768 29735 29699 29736 29770
+ 29748 1
+ 19523 8339
= 29772 29773
+ 29756 5
+ 29775 1
= 29776 29757
all 29777
spec 23 19517 3486
spec 29778 255 29779
spec 29774 998 29780
subst 29750 29765 29751 29771 29781
subst 29750 29751 29697 29764 29782
+ 29696 6377
+ 29748 29568
= 29785 29772
refl 29784
law 29787
subst 29786 6377 998 29738 29788
+ 1 29568
= 29574 29790
= 29573 1
= 29573 8339
refl 29571
law 29794
subst 29793 21402 19517 29621 29795
subst 29792 29705 29696 29711 29796
refl 29572
law 29798
subst 29791 29571 29696 29797 29799
subst 29575 29784 29747 29789 29800
subst 29575 29747 29697 29783 29801
subst 29575 29697 29576 29746 29802
subst 29575 29576 29560 29695 29803
= 29569 29790
refl 29565
law 29806
subst 29805 29564 29571 3486 29807
subst 29570 29572 29560 29804 29808
+ 21838 392
+ 998 29810
= 1 29569
+ 29810 998
* 142 540
+ 29814 836
+ 29815 29701
= 29816 1
+ 998 392
+ 21838 29818
+ 29814 29709
+ 29814 1
+ 29701 29821
= 29820 29822
* 255 496
+ 29824 8
+ 29824 1
+ 5 29826
= 29825 29827
all 29828
spec 34 21838 3486
spec 29829 998 29830
spec 29823 392 29831
+ 392 998
+ 21838 29833
+ 836 29701
+ 29814 29835
= 29836 29821
+ 1 836
= 6606 29838
spec 15 392 3486
spec 29839 998 29840
refl 29834
law 29842
subst 29837 29833 29818 29841 29843
+ 29815 1
+ 29814 6606
= 29845 29846
+ 29824 5
+ 29848 1
= 29849 29825
all 29850
spec 23 21838 3486
spec 29851 392 29852
spec 29847 998 29853
subst 29817 29834 29819 29844 29854
subst 29817 29819 29811 29832 29855
+ 29810 6377
+ 29815 29568
= 29858 29845
refl 29857
law 29860
subst 29859 6377 998 29738 29861
= 29567 1
+ 392 21838
spec 29839 21838 29840
= 29567 6606
spec 19786 127 19787
refl 29564
law 29868
subst 29866 26727 21838 29867 29869
subst 29863 29864 29810 29865 29870
subst 29805 29564 29810 29871 29807
subst 29570 29857 29813 29862 29872
subst 29570 29813 29811 29856 29873
subst 29812 29565 29811 29874 29807
+ 998 21838
+ 392 29876
+ 29701 29814
+ 836 29878
= 29879 1
+ 998 29864
+ 836 29814
+ 29701 29882
= 29883 29709
refl 29881
law 29885
subst 29884 29864 29810 29865 29886
+ 836 29709
+ 29701 6606
= 29888 29889
+ 540 8
+ 5 18580
= 29891 29892
all 29893
spec 34 392 3486
spec 29894 998 29895
spec 29890 21838 29896
subst 29880 29881 29811 29887 29897
= 29551 6606
= 29550 1
* 836 2332
* 540 2270
= 29902 1
+ 6377 26727
+ 29568 29566
= 29905 1
+ 998 26727
+ 29701 29566
= 29908 29709
refl 29907
law 29910
subst 29909 26727 21838 29867 29911
+ 1 29566
= 29905 29913
refl 29904
law 29915
subst 29914 6377 998 29738 29916
subst 29906 29907 29876 29912 29917
* 540 25
+ 29568 6612
= 29919 29920
spec 29635 5 29636
spec 29921 127 29922
subst 29903 29904 29876 29918 29923
= 29550 6612
refl 29557
law 29926
subst 29925 150 2332 12304 29927
subst 29900 29901 29876 29924 29928
refl 29558
law 29930
subst 29899 29557 29876 29929 29931
subst 29563 29877 29811 29898 29932
subst 29563 29811 29565 29875 29933
subst 29563 29565 29560 29809 29934
mp 29561 29562 29935
intro 29936
mp 29555 29556 29937
intro 29938
mp 29549 3486 29939
intro 29940
gen 29941
mp 26698 3486 29942
intro 29943
dne 29944
mp 29540 3486 29945
intro 29946
gen 29947
mp 26701 3486 29948
intro 29949
dne 29950
mp 29418 3486 29951
intro 29952
gen 29953
mp 2287 3486 29954
intro 29955
dne 29956
mp 29411 3486 29957
intro 29958
gen 29959
mp 2290 3486 29960
intro 29961
dne 29962
intro 29963
intro 29964
gen 29965
gen 29966
gen 29967
gen 29968
mp 2369 29533 29969
intro 29970
+ 5 142
= 416 29972
imp 29973 89
all 29974
imp 29975 89
imp 29976 136
imp 2363 29977
+ 5 255
= 184 29979
imp 29980 89
all 29981
imp 29982 89
imp 29983 123
imp 3000 29984
all 29985
spec 2340 17 3486
spec 29986 5 29987
spec 29978 1 29988
mp 2199 29989 3486
= 128 2332
imp 29991 89
all 29992
imp 29993 89
imp 878 4996
imp 8531 29995
= 254 17
imp 29997 89
all 29998
imp 29999 89
imp 123 28530
imp 30000 30001
all 30002
spec 140 6 3486
spec 30003 17 30004
spec 29996 42 30005
mp 980 30006 3486
spec 29992 1 3486
mp 28012 30008 29643
intro 30009
mp 29994 30007 30010
mp 2336 29990 30011
mp 123 19065 30012
= 7 2273
imp 30014 89
all 30015
imp 30016 89
= 184 29972
imp 30018 89
all 30019
imp 30020 89
imp 30021 123
imp 2356 30022
spec 29986 1 29987
spec 30023 5 30024
= 28577 26294
imp 30026 89
all 30027
imp 30028 89
imp 30029 89
all 30030
imp 30031 89
imp 2363 30032
= 26367 26687
imp 30034 89
all 30035
imp 30036 89
imp 30037 89
all 30038
imp 30039 89
imp 3000 30040
all 30041
spec 2211 17 3486
spec 30042 5 30043
spec 30033 1 30044
mp 2199 30045 3486
mp 2208 30025 30046
= 128 2273
imp 30048 89
all 30049
imp 30050 89
+ 5 17
spec 19214 30052 19215
mp 756 30053 3486
= 18 30052
spec 30049 5 3486
spec 29641 5 29642
mp 30055 30056 30057
intro 30058
mp 30051 30054 30059
mp 30017 30047 30060
mp 219 30013 30061
intro 30062
intro 30063
intro 30064
gen 30065
gen 30066
gen 30067
mp 2347 29971 30068
intro 30069
= 184 17
imp 30071 89
all 30072
imp 30073 89
spec 196 5 3486
+ 2332 1
= 30076 17
imp 30077 89
all 30078
imp 30079 89
= 416 2270
imp 30081 89
all 30082
imp 30083 89
= 13198 5
imp 30085 89
all 30086
imp 30087 89
imp 30088 4996
imp 30084 30089
spec 30003 42 30004
spec 30090 5 30091
mp 2336 30092 3486
imp 201 30088
imp 2356 30094
+ 22423 1
= 30096 5
imp 30097 89
all 30098
imp 30099 89
imp 201 30100
imp 3000 30101
all 30102
spec 2330 17 3486
spec 30103 1 30104
spec 30095 5 30105
mp 2208 30106 30046
mp 249 30107 8549
mp 30080 30093 30108
mp 30074 30075 30109
intro 30110
dne 30111
intro 30112
intro 30113
gen 30114
gen 30115
gen 30116
mp 2341 30070 30117
intro 30118
= 25 183
imp 30120 89
all 30121
imp 30122 89
= 128 276
imp 30124 89
all 30125
imp 30126 89
imp 4996 136
imp 30127 30128
= 143 17
imp 30130 89
all 30131
imp 30132 89
imp 123 878
imp 30133 30134
all 30135
spec 140 5 3486
spec 30136 6 30137
spec 30129 1 30138
spec 117 5 3486
mp 30123 30139 30140
mp 201 30141 3486
= 9271 17
imp 30143 89
all 30144
imp 30145 89
= 174 17
imp 30147 89
all 30148
imp 30149 89
= 9271 150
imp 30151 89
all 30152
imp 30153 89
+ 14155 1
= 30155 148
imp 30156 89
all 30157
imp 30158 89
= 149 5
imp 30160 89
all 30161
imp 30162 89
= 30155 5
imp 30164 89
all 30165
imp 30166 89
imp 30163 30167
imp 30159 30168
= 14240 17
imp 30170 89
all 30171
imp 30172 89
= 14240 5
imp 30174 89
all 30175
imp 30176 89
imp 123 30177
imp 30173 30178
all 30179
spec 140 2273 3486
spec 30180 25 30181
spec 30169 5 30182
= 30155 9218
imp 30184 89
all 30185
imp 30186 89
imp 7010 30187
imp 7028 30188
= 7006 255
imp 30190 89
all 30191
imp 30192 89
+ 22374 1
= 30194 793
imp 30195 89
all 30196
imp 30197 89
imp 123 30198
imp 30193 30199
all 30200
= 8339 127
imp 30202 89
all 30203
imp 30204 89
+ 22372 1
= 30206 150
imp 30207 89
all 30208
imp 30209 89
imp 123 30210
imp 30205 30211
all 30212
all 30213
spec 159 17 3486
spec 30214 17 30215
spec 30201 127 30216
spec 30189 1 30217
mp 19401 30218 19422
imp 207 7010
imp 20529 30220
spec 1820 127 3486
spec 30221 1 30222
+ 148 2274
= 2283 30224
imp 30225 89
all 30226
imp 30227 89
imp 30228 89
all 30229
imp 30230 89
imp 30231 23829
imp 23829 30231
imp 30233 89
imp 30232 30234
+ 22374 2430
= 2429 30236
imp 30237 89
all 30238
imp 30239 89
imp 30240 89
all 30241
imp 30242 89
imp 30243 20529
imp 20529 30243
imp 30245 89
imp 30244 30246
imp 30247 89
+ 2305 6493
= 26487 30249
imp 30250 89
all 30251
imp 30252 89
imp 30253 89
all 30254
imp 30255 89
imp 30256 25033
imp 25033 30256
imp 30258 89
imp 30257 30259
imp 30260 89
all 30261
spec 2320 127 3486
spec 30262 17 30263
spec 30248 1 30264
mp 30232 3486 3486
intro 30266
intro 30267
mp 30235 30265 30268
intro 30269
dne 30270
= 1 150
refl 25
law 30273
subst 30272 25 5 3486 30274
subst 26484 5 25 30275 3486
mp 30231 30271 30276
mp 23829 30223 30277
mp 207 30278 3486
mp 878 30219 30279
mp 30154 30183 30280
= 150 1
imp 30282 30163
spec 125 25 3486
spec 30283 5 30284
mp 120 30285 3486
mp 30150 30281 30286
intro 30287
imp 4276 89
imp 28530 30289
spec 204 17 3486
spec 30290 5 30291
mp 4992 30292 3486
= 29463 1
= 29463 128
refl 28020
law 30296
subst 30295 0 1 7336 30297
subst 30294 25 5 3486 30298
= 1 29463
subst 30300 28020 17 29455 30297
subst 4276 28020 5 30299 30301
mp 37 30293 30302
intro 30303
mp 207 30288 30304
mp 30146 3486 30305
intro 30306
gen 30307
mp 122 30142 30308
intro 30309
dne 30310
intro 30311
intro 30312
gen 30313
gen 30314
gen 30315
mp 2331 30119 30316
intro 30317
imp 28830 23829
spec 2187 17 3486
spec 30319 1 30320
+ 2305 2189
+ 29463 2191
= 30322 30323
imp 30324 89
all 30325
imp 30326 89
imp 30327 89
all 30328
imp 30329 89
+ 2273 2271
+ 28020 2274
= 30331 30332
imp 30333 89
all 30334
imp 30335 89
imp 30336 89
all 30337
imp 30338 89
= 2348 28669
imp 30340 89
all 30341
imp 30342 89
imp 30343 89
all 30344
imp 30345 89
imp 30339 30346
+ 2270 2428
+ 2273 2430
= 30348 30349
imp 30350 89
all 30351
imp 30352 89
imp 30353 89
all 30354
imp 30355 89
imp 30356 26694
all 30357
imp 22421 21440
all 30359
all 30360
spec 2295 17 3486
spec 30361 1 30362
spec 30358 0 30363
spec 30347 5 30364
+ 8704 2271
= 30366 2349
imp 30367 89
all 30368
imp 30369 89
imp 30370 89
all 30371
imp 30372 89
= 1 28020
refl 28018
law 30375
subst 30374 28018 5 28024 30376
refl 8
law 30378
spec 30033 8 30044
mp 2313 30380 3486
subst 30032 8 8 30379 30381
subst 30373 5 28018 30377 30382
mp 30330 30365 30383
mp 28573 30321 30384
intro 30385
mp 2314 3486 30386
= 30322 2201
imp 30388 89
all 30389
imp 30390 89
imp 30391 89
all 30392
imp 30393 89
+ 8704 2274
= 28577 30395
imp 30396 89
all 30397
imp 30398 89
imp 30399 89
all 30400
imp 30401 89
imp 30373 30402
spec 30042 8 30043
spec 30403 5 30404
+ 142 0
+ 30406 2274
= 28577 30407
imp 30408 89
all 30409
imp 30410 89
imp 30411 89
all 30412
imp 30413 89
imp 30346 30339
imp 26694 30356
all 30416
all 22422
all 30418
spec 2300 17 3486
spec 30419 1 30420
spec 30417 0 30421
spec 30415 5 30422
spec 28831 1 28832
mp 1837 30424 3486
mp 28573 30423 30425
subst 30414 8 8 30379 30426
subst 30373 28018 5 28024 30427
mp 30394 30405 30428
intro 30429
mp 2315 30387 30430
intro 30431
gen 30432
gen 30433
gen 30434
mp 2321 30318 30435
intro 30436
= 2190 28566
imp 30438 89
all 30439
imp 30440 89
imp 30441 89
all 30442
imp 30443 89
+ 17 19285
= 30445 2178
imp 30446 89
all 30447
imp 30448 89
spec 30442 0 3486
= 29514 26402
spec 30447 1 3486
= 30445 1
= 163 1
+ 0 163
= 1 30455
= 30455 1
+ 0 8480
spec 3 8480 3486
= 30455 2
refl 26402
law 30461
subst 30460 70 8480 21578 30462
subst 30457 30458 8480 30459 30463
subst 30456 26402 8480 30464 30462
subst 30454 8480 26402 30465 21578
subst 2233 70 26402 30466 24851
= 30445 25
refl 29514
law 30469
subst 30468 7456 0 25088 30470
subst 30453 28018 5 28024 30471
subst 30453 5 26402 30467 30472
mp 30451 30452 30473
intro 30474
mp 30449 30450 30475
intro 30476
mp 30444 3486 30477
intro 30478
gen 30479
mp 1570 3486 30480
intro 30481
dne 30482
intro 30483
gen 30484
gen 30485
mp 2304 30437 30486
intro 30487
+ 17230 2428
+ 9183 2430
= 30489 30490
imp 30491 89
all 30492
imp 30493 89
imp 30494 89
all 30495
imp 30496 89
+ 18099 6377
+ 14155 6493
= 30498 30499
imp 30500 89
all 30501
imp 30502 89
imp 30503 89
all 30504
imp 30505 89
= 22586 30490
imp 30507 89
all 30508
imp 30509 89
spec 30504 5 3486
spec 30508 1 3486
= 22586 1
+ 17 2283
+ 127 21528
= 30515 1
+ 17 2284
+ 127 21532
= 30518 1
= 1 22498
= 22498 1
subst 30521 22479 22476 22497 22502
subst 30520 2275 22476 30522 22501
= 30518 128
refl 30517
law 30525
subst 30524 2284 21588 21640 30526
subst 30519 22482 22476 22487 30527
subst 30519 22476 2275 30523 30528
= 30515 128
refl 30514
law 30531
subst 30530 2283 2284 3486 30532
subst 30516 30517 2275 30529 30533
= 1 30515
subst 30530 2283 21653 21701 30532
subst 30516 22570 22542 22575 30536
subst 30535 30514 22542 30537 30532
subst 30513 22567 22542 22585 22590
subst 30513 22542 30514 30538 30539
subst 30513 30514 2275 30534 30540
mp 2276 30512 30541
intro 30542
mp 30510 30511 30543
intro 30544
mp 30506 3486 30545
intro 30546
gen 30547
mp 2287 3486 30548
intro 30549
dne 30550
mp 30497 3486 30551
intro 30552
gen 30553
mp 2290 3486 30554
intro 30555
dne 30556
intro 30557
gen 30558
gen 30559
gen 30560
gen 30561
mp 2301 30488 30562
intro 30563
= 21528 2431
imp 30565 89
all 30566
imp 30567 89
spec 21381 5 3486
spec 30566 1 3486
= 30514 30517
+ 1 21528
+ 1 21532
= 30572 30573
= 21528 21532
imp 30574 30575
+ 1 29564
= 30577 13
= 29564 5
imp 30578 30579
all 30580
spec 46 2283 3486
spec 30581 2284 30582
spec 30576 17 30583
= 1 30518
subst 30585 30517 22476 30528 30526
subst 30521 22476 30517 30586 30522
subst 30513 2275 30517 30587 3486
= 1 22586
subst 30589 2272 22542 30539 22589
subst 30516 22542 2272 30590 30537
subst 30516 2272 30517 30588 30591
mp 30571 30584 30592
mp 2285 30570 30593
intro 30594
mp 30568 30569 30595
intro 30596
mp 21383 3486 30597
intro 30598
gen 30599
mp 2278 3486 30600
intro 30601
dne 30602
mp 2438 3486 30603
intro 30604
gen 30605
mp 2281 3486 30606
intro 30607
dne 30608
intro 30609
gen 30610
gen 30611
gen 30612
gen 30613
mp 2296 30564 30614
intro 30615
+ 163 1
= 30617 142
imp 30618 89
imp 2051 30619
imp 30620 89
imp 30621 89
all 30622
imp 30623 89
imp 811 30624
imp 30625 89
imp 28607 30626
imp 30627 89
imp 30628 89
all 30629
imp 22815 89
all 30631
imp 30632 89
imp 594 30633
imp 30634 89
imp 2069 30635
imp 30636 89
imp 30637 89
all 30638
imp 30639 89
spec 2077 17 3486
spec 30640 5 30641
= 2190 28590
imp 30643 89
all 30644
imp 30645 89
imp 30646 89
all 30647
imp 30648 89
spec 30647 1 3486
+ 127 7456
= 29515 30651
spec 2260 0 3486
= 2177 1
+ 163 17
= 30655 1
+ 142 19285
= 1 30657
= 30657 1
= 30657 143
refl 30651
law 30661
subst 30660 7456 0 25088 30662
subst 30659 29463 127 29465 30663
subst 30658 30651 127 30664 30662
= 162 255
imp 30666 89
imp 2226 30667
imp 30668 89
imp 30669 89
all 30670
imp 30671 89
imp 697 30672
imp 30673 89
imp 28879 30674
imp 30675 89
imp 449 5214
= 28627 255
imp 30678 89
all 30679
imp 30680 89
imp 30681 89
imp 2051 30682
imp 30683 89
imp 697 30684
imp 30685 89
imp 30677 30686
imp 30687 89
imp 30688 30618
imp 30676 30689
imp 447 1812
+ 6341 1
= 30692 392
imp 30693 89
imp 5015 30694
imp 30695 89
imp 30696 89
all 30697
imp 30698 89
imp 2402 30699
imp 30700 89
imp 30691 30701
imp 30702 89
imp 447 5358
= 2416 392
imp 30705 89
all 30706
imp 30707 89
imp 30708 89
imp 2226 30709
imp 30710 89
imp 2402 30711
imp 30712 89
imp 30704 30713
imp 30714 89
imp 30715 2228
imp 30703 30716
all 30717
= 2052 836
imp 30719 89
imp 2051 30720
imp 30721 89
imp 30722 89
all 30723
imp 30724 89
imp 811 30725
imp 30726 89
imp 2047 30727
imp 30728 89
imp 2046 6945
= 2081 836
imp 30731 89
all 30732
imp 30733 89
imp 30734 89
imp 756 30735
imp 30736 89
imp 811 30737
imp 30738 89
imp 30730 30739
imp 30740 89
= 2032 392
imp 30741 30742
imp 30729 30743
all 30744
all 30745
spec 2256 127 3486
spec 30746 17 30747
spec 30718 1 30748
spec 30690 5 30749
mp 30628 30750 3486
mp 2463 30751 3486
subst 30656 127 30651 30665 30752
+ 8480 5
= 1 30655
= 30655 42
refl 2099
law 30757
subst 30756 70 8480 21578 30758
subst 30755 2099 30754 30759 30758
+ 5 8480
spec 28012 8480 28013
= 2177 25
refl 29515
law 30764
subst 30763 70 8480 21578 30765
subst 30654 30761 30754 30762 30766
subst 30654 30754 2099 30760 30767
subst 30654 2099 30651 30753 30768
mp 30652 30653 30769
intro 30770
mp 2262 30650 30771
intro 30772
mp 30649 3486 30773
intro 30774
gen 30775
mp 30630 30642 30776
intro 30777
dne 30778
intro 30779
gen 30780
gen 30781
gen 30782
mp 2269 30616 30783
intro 30784
imp 449 2046
= 19368 255
imp 30787 89
imp 2226 30788
imp 30789 89
imp 30790 89
all 30791
imp 30792 89
imp 697 30793
imp 30794 89
imp 30786 30795
imp 30796 89
imp 30688 2056
imp 30797 30798
imp 697 30799
imp 30715 2231
imp 30703 30801
imp 2402 30802
all 30803
imp 30742 89
imp 756 30805
imp 30806 89
imp 30741 30807
imp 30729 30808
imp 811 30809
all 30810
all 30811
spec 2250 127 3486
spec 30812 17 30813
spec 30804 5 30814
spec 30800 1 30815
mp 811 30816 26106
mp 2063 30817 3486
mp 2092 30818 3486
mp 2033 3486 3486
intro 30820
intro 30821
mp 2035 30819 30822
intro 30823
dne 30824
mp 2033 3486 30825
intro 30826
= 776 1
spec 3 1 3486
= 776 13
= 686 8480
subst 30831 17 0 3486 25096
subst 25086 2380 0 29467 30832
refl 2032
law 30834
subst 30830 69 0 30833 30835
subst 30828 2 1 30829 30836
subst 30828 1 127 29138 30837
mp 2033 3486 30838
intro 30839
mp 2620 30827 30840
intro 30841
dne 30842
intro 30843
intro 30844
gen 30845
gen 30846
gen 30847
gen 30848
mp 2257 30785 30849
intro 30850
mp 2060 3486 3486
intro 30852
intro 30853
mp 2062 3486 30854
intro 30855
dne 30856
mp 811 30857 3486
= 776 142
imp 30859 89
imp 2724 30860
imp 30861 89
= 19377 392
imp 30863 89
imp 5015 30864
imp 30865 89
imp 2719 89
imp 4276 30867
+ 2217 5
= 30869 255
imp 30870 89
imp 829 30871
imp 30872 89
+ 6229 17
= 30874 392
imp 30875 89
imp 29171 30876
imp 30877 89
imp 28958 29001
imp 30878 30879
= 254 836
imp 30881 89
all 30882
imp 30883 89
+ 6231 127
= 30885 836
imp 30886 89
imp 30884 30887
imp 30888 89
= 255 5
imp 30890 30289
imp 30891 89
imp 28977 30892
imp 30889 30893
all 30894
+ 20176 17
= 30896 540
imp 30897 89
imp 28987 30898
imp 30899 89
= 392 5
imp 30901 2234
imp 30902 89
imp 28998 30903
imp 30900 30904
all 30905
all 30906
spec 29025 127 29041
spec 30907 5 30908
spec 30895 1 30909
spec 30880 17 30910
mp 30873 30911 3486
mp 28941 30912 3486
mp 2719 3486 3486
intro 30914
intro 30915
mp 30868 30913 30916
intro 30917
dne 30918
subst 30866 5 17 30919 3486
intro 30920
mp 28941 30921 29057
mp 2222 3486 30922
intro 30923
gen 30924
mp 28934 3486 30925
intro 30926
dne 30927
intro 30928
mp 28935 30929 29071
intro 30930
mp 2724 30931 29079
intro 30932
mp 697 29091 3486
mp 28938 30933 30934
intro 30935
mp 2053 3486 3486
intro 30937
intro 30938
mp 2055 3486 30939
intro 30940
dne 30941
mp 2053 30936 30942
intro 30943
mp 2051 3486 3486
intro 30945
intro 30946
mp 2055 3486 30947
intro 30948
dne 30949
mp 2051 30944 30950
intro 30951
mp 2056 30952 3486
mp 30862 3486 30953
intro 30954
gen 30955
mp 2058 30858 30956
intro 30957
dne 30958
intro 30959
intro 30960
intro 30961
gen 30962
gen 30963
gen 30964
gen 30965
mp 2251 30851 30966
intro 30967
spec 675 142 3486
spec 28532 142 28533
mp 28522 30970 28538
intro 29055
intro 30972
mp 2221 3486 30973
intro 30974
dne 30975
mp 2216 30971 30976
mp 2402 30969 30977
= 142 17
imp 2232 89
imp 30979 30980
imp 30981 89
= 254 6
imp 30983 89
all 30984
imp 30985 89
* 208 142
+ 30987 127
= 30988 392
imp 30989 89
imp 30986 30990
imp 30991 89
* 208 17
+ 30993 5
= 30994 392
imp 30995 89
imp 188 30996
imp 30997 89
= 128 255
imp 30999 89
all 31000
imp 31001 89
= 7006 127
imp 31003 89
all 31004
imp 31005 89
= 8 392
imp 31007 89
all 31008
imp 31009 89
imp 31010 7329
imp 8343 31011
spec 229 142 3486
spec 31012 17 31013
= 416 183
imp 31015 89
all 31016
imp 31017 89
* 6 127
+ 31019 17
= 31020 836
+ 58 142
= 31022 836
imp 31023 701
imp 31021 31024
imp 31018 31025
= 254 276
imp 31027 89
all 31028
imp 31029 89
* 183 5
+ 31031 127
= 31032 540
* 183 1
+ 31034 255
= 31035 540
imp 31036 219
imp 31033 31037
imp 31030 31038
all 31039
= 471 253
imp 31041 89
all 31042
imp 31043 89
+ 3719 142
= 31045 496
= 282 496
imp 31047 219
imp 31046 31048
imp 31044 31049
all 31050
all 31051
= 262 451
= 265 451
imp 31054 219
imp 31053 31055
imp 260 31056
all 31057
all 31058
all 31059
= 262 1674
= 265 1674
imp 31062 219
imp 31061 31063
imp 260 31064
all 31065
all 31066
all 31067
all 31068
spec 274 392 3486
spec 31069 1 31070
spec 31060 5 31071
spec 31052 127 31072
spec 31040 17 31073
spec 31026 142 31074
mp 188 31075 3486
mp 30995 31076 3486
mp 30989 31077 3486
mp 31006 31014 31078
= 471 183
imp 31080 89
all 31081
imp 31082 89
* 6 255
+ 31084 142
= 31085 836
+ 58 17
= 31087 836
imp 31088 31010
imp 31086 31089
imp 31083 31090
= 4240 276
imp 31092 89
all 31093
imp 31094 89
+ 31031 255
= 31096 540
+ 31034 127
= 31098 540
imp 31099 219
imp 31097 31100
imp 31095 31101
all 31102
= 20633 253
imp 31104 89
all 31105
imp 31106 89
+ 3719 392
= 31108 496
imp 31109 31048
imp 31107 31110
all 31111
all 31112
spec 31060 127 31071
spec 31113 5 31114
spec 31103 142 31115
spec 31091 17 31116
mp 30986 31117 3486
mp 30989 31118 3486
mp 30995 31119 3486
mp 31002 31079 31120
mp 30979 3486 31121
+ 30987 5
= 30988 31123
= 9264 42
imp 31125 30979
= 18523 13
imp 31127 30890
all 31128
spec 46 127 3486
spec 31129 5 31130
spec 31126 30987 31131
= 31085 1
= 31020 31087
subst 5358 142 17 31121 6557
refl 30994
law 31136
subst 31134 17 142 31135 31137
= 1 31020
subst 31139 30994 392 3486 31137
subst 7390 30994 31123 31138 31140
subst 31133 392 31123 31141 3486
mp 31124 31132 31142
mp 2232 31122 31143
intro 31144
intro 31145
mp 30995 3486 3486
intro 31147
intro 31148
mp 30997 3486 31149
intro 31150
dne 31151
mp 30995 31146 31152
intro 31153
mp 188 3486 3486
intro 31155
intro 31156
mp 30997 3486 31157
intro 31158
dne 31159
mp 188 31154 31160
intro 31161
+ 1416 17
= 31163 836
imp 31164 89
imp 4996 31165
imp 31166 89
subst 31167 255 208 3486 3486
mp 30998 31162 31168
intro 31169
mp 30989 3486 3486
intro 31171
intro 31172
mp 30991 3486 31173
intro 31174
dne 31175
mp 30989 31170 31176
intro 31177
mp 30986 3486 3486
intro 31179
intro 31180
mp 30991 3486 31181
intro 31182
dne 31183
mp 30986 31178 31184
intro 31185
+ 13458 142
= 31187 836
imp 31188 89
imp 6984 31189
imp 31190 89
subst 31191 255 208 3486 3486
mp 30992 31186 31192
mp 30982 3486 31193
intro 31194
gen 31195
mp 19592 30978 31196
intro 31197
dne 31198
intro 31199
intro 31200
gen 31201
gen 31202
gen 31203
gen 31204
gen 31205
gen 31206
mp 2244 30968 31207
intro 31208
spec 26307 1 3486
= 2192 2190
spec 26296 5 3486
+ 142 6341
= 1 31213
refl 2190
law 31215
subst 31214 2190 2192 3486 31216
mp 31211 31212 31217
intro 31218
mp 26298 31210 31219
intro 31220
mp 26309 3486 31221
intro 31222
gen 31223
mp 2195 3486 31224
intro 31225
dne 31226
mp 26301 3486 31227
intro 31228
gen 31229
mp 2198 3486 31230
intro 31231
dne 31232
intro 31233
gen 31234
gen 31235
gen 31236
mp 2212 31209 31237
intro 31238
+ 127 161
= 2191 31240
imp 31241 89
all 31242
imp 31243 89
= 2191 161
imp 31245 89
all 31246
imp 31247 89
= 2274 9218
imp 31249 89
all 31250
imp 31251 89
imp 31252 25029
imp 20529 31253
= 2430 18
imp 31255 89
all 31256
imp 31257 89
= 2430 17
imp 31259 89
all 31260
imp 31261 89
imp 31258 31262
imp 25033 31263
all 31264
spec 2175 127 3486
spec 31265 17 31266
spec 31254 163 31267
= 163 163
spec 31246 5 3486
mp 31269 31270 20279
intro 31271
mp 31248 31268 31272
= 607 2177
spec 31242 1 3486
= 2189 1
= 1 31240
refl 2177
law 31278
subst 31277 2177 2178 3486 31279
+ 0 2189
= 1 31281
= 31281 1
+ 0 1416
spec 3 1416 3486
= 31281 2
refl 2178
law 31287
subst 31286 607 1416 19470 31288
subst 31283 31284 1416 31285 31289
subst 31282 2178 1416 31290 31288
subst 31276 1416 2178 31291 19470
subst 31276 2178 2177 31280 31292
mp 31274 31275 31293
intro 31294
mp 31244 31273 31295
mp 2689 3486 31296
intro 31297
gen 31298
mp 2181 3486 31299
intro 31300
dne 31301
mp 611 3486 31302
intro 31303
gen 31304
mp 2184 3486 31305
intro 31306
dne 31307
intro 31308
gen 31309
gen 31310
mp 2188 31239 31311
intro 31312
= 607 30052
imp 31314 89
all 31315
imp 31316 89
= 2191 18
imp 31318 89
all 31319
imp 31320 89
imp 31321 23829
imp 20386 31322
= 2274 18
imp 31324 89
all 31325
imp 31326 89
imp 31327 20529
imp 25635 31328
all 31329
spec 2170 17 3486
spec 31330 1 31331
spec 31323 5 31332
mp 1837 31333 3486
spec 28012 1 28013
subst 23829 8 13 31335 3486
mp 31317 31334 31336
intro 31337
intro 31338
gen 31339
gen 31340
gen 31341
mp 2176 31313 31342
intro 31343
= 2274 127
imp 31345 89
all 31346
imp 31347 89
+ 8704 1
= 31349 142
imp 31350 89
all 31351
imp 31352 89
spec 102 142 3486
subst 25033 0 17 20146 31354
intro 31355
= 128 0
imp 31357 89
all 31358
imp 31359 89
spec 2161 17 3486
+ 0 142
= 9271 31362
imp 31363 89
all 31364
imp 31365 89
+ 0 5
= 9274 31367
imp 31368 89
all 31369
imp 31370 89
= 143 0
imp 31372 89
all 31373
imp 31374 89
imp 31371 31375
= 11532 18
imp 31377 89
all 31378
imp 31379 89
imp 31380 19351
all 31381
spec 181 17 3486
spec 31382 0 31383
spec 31376 127 31384
= 31349 31362
imp 31386 89
all 31387
imp 31388 89
= 9271 8704
imp 31390 89
all 31391
imp 31392 89
= 30155 8725
imp 31394 89
all 31395
imp 31396 89
+ 8725 1
= 31398 5
imp 31399 89
all 31400
imp 31401 89
imp 31402 30167
imp 31397 31403
+ 0 127
spec 30180 2305 30181
spec 31404 31405 31406
= 2273 2305
= 9183 1
imp 31409 30167
spec 125 2273 3486
spec 31410 2305 31411
= 1 8704
refl 2305
law 31414
subst 31413 2305 2273 9284 31415
mp 31408 31412 31416
mp 31393 31407 31417
= 143 31362
imp 31419 89
all 31420
imp 31421 89
= 31398 255
imp 31423 89
all 31424
imp 31425 89
imp 7010 31402
imp 31426 31427
+ 8747 1
= 31429 17
imp 31430 89
all 31431
imp 31432 89
= 31429 5
imp 31434 89
all 31435
imp 31436 89
imp 123 31437
imp 31433 31438
all 31439
spec 140 2305 3486
spec 31440 127 31441
spec 31428 31405 31442
mp 31353 31443 3486
= 127 31405
imp 7452 7010
spec 125 127 3486
spec 31446 31405 31447
= 1 31362
spec 3 127 3486
refl 31405
law 31451
subst 31449 31405 127 31450 31452
mp 31445 31448 31453
mp 31422 31444 31454
mp 31389 31418 31455
mp 31366 31385 31456
mp 31360 31361 31457
mp 2046 31356 31458
intro 31459
= 28954 142
imp 31461 89
all 31462
imp 31463 89
= 31349 2271
imp 31465 89
all 31466
imp 31467 89
= 31398 6366
imp 31469 89
all 31470
imp 31471 89
+ 6366 1
= 31473 5
imp 31474 89
all 31475
imp 31476 89
imp 31477 31402
imp 31472 31478
spec 31440 2191 31441
spec 31479 127 31480
= 2305 2191
= 8704 1
imp 31483 31402
spec 125 2305 3486
spec 31484 2191 31485
= 1 2271
refl 2191
law 31488
subst 31487 2191 2305 3486 31489
mp 31482 31486 31490
mp 31468 31481 31491
= 30692 142
imp 31493 89
all 31494
imp 31495 89
= 28954 6341
imp 31497 89
all 31498
imp 31499 89
= 31473 6343
imp 31501 89
all 31502
imp 31503 89
+ 6343 1
= 31505 5
imp 31506 89
all 31507
imp 31508 89
imp 31509 31477
imp 31504 31510
+ 26727 1
= 31512 17
imp 31513 89
all 31514
imp 31515 89
= 31512 5
imp 31517 89
all 31518
imp 31519 89
imp 123 31520
imp 31516 31521
all 31522
spec 140 2191 3486
spec 31523 2189 31524
spec 31511 127 31525
= 8339 392
imp 31527 89
all 31528
imp 31529 89
= 31473 2428
imp 31531 89
all 31532
imp 31533 89
imp 123 31534
imp 31530 31535
= 6606 836
imp 31537 89
all 31538
imp 31539 89
+ 21402 1
= 31541 6377
imp 31542 89
all 31543
imp 31544 89
imp 123 31545
imp 31540 31546
all 31547
= 18580 127
imp 31549 89
all 31550
imp 31551 89
+ 29568 1
= 31553 163
imp 31554 89
all 31555
imp 31556 89
imp 123 31557
imp 31552 31558
all 31559
all 31560
spec 172 142 3486
spec 31561 142 31562
spec 31548 1 31563
spec 31536 5 31564
spec 107 142 3486
mp 30193 31565 31566
imp 641 633
spec 221 5 3486
spec 31568 1 31569
mp 215 31570 3486
mp 219 31567 31571
mp 31500 31526 31572
= 2189 127
= 6341 1
imp 31575 31509
spec 125 2189 3486
spec 31576 127 31577
mp 31574 31578 3486
mp 31496 31573 31579
mp 31464 31492 31580
mp 31353 31460 31581
mp 31348 3486 31582
intro 31583
= 2430 142
imp 31585 89
all 31586
imp 31587 89
spec 31586 1 3486
= 26294 8704
= 22503 9264
= 2428 142
imp 31591 31592
+ 1 21402
= 31594 13
= 21402 5
imp 31595 31596
all 31597
spec 46 2274 3486
spec 31598 127 31599
spec 31593 142 31600
= 2429 1
+ 6343 2428
= 31603 1
* 392 150
= 31605 1
= 31605 2430
refl 24977
law 31608
subst 31607 25 5 3486 31609
subst 31606 2271 8704 3486 31610
= 1 31605
* 392 128
+ 6343 2430
= 31613 31614
spec 6496 17 6497
spec 31615 1 31616
subst 31612 24977 24978 31617 31609
subst 31604 24977 8704 31611 31618
= 2429 22503
refl 26294
law 31621
subst 31620 142 6341 19998 31622
subst 31602 24978 8704 31619 31623
mp 31590 31601 31624
mp 31345 31589 31625
intro 31626
mp 31588 3486 31627
intro 31628
gen 31629
mp 122 3486 31630
intro 31631
dne 31632
mp 31348 3486 31633
intro 31634
mp 215 31584 31635
intro 31636
dne 31637
mp 31348 3486 31638
intro 31639
gen 31640
mp 24955 3486 31641
intro 31642
dne 31643
mp 20386 3486 31644
intro 31645
gen 31646
mp 610 3486 31647
intro 31648
dne 31649
intro 31650
intro 31651
gen 31652
gen 31653
gen 31654
mp 2171 31344 31655
intro 31656
spec 229 1 3486
spec 228 0 31658
mp 2160 31659 3486
mp 112 31660 5004
intro 31661
gen 31662
mp 2162 31657 31663
intro 31664
spec 27376 1 3486
subst 1998 5 2143 3486 4888
subst 7867 2143 5 31667 7891
mp 2148 31666 31668
intro 31669
mp 27378 3486 31670
intro 31671
gen 31672
mp 2146 3486 31673
intro 31674
dne 31675
intro 31676
mp 2152 3486 31677
spec 27360 1 3486
subst 7866 2126 5 3486 7889
subst 2233 2126 2143 7891 31680
mp 2144 31679 31681
intro 31682
mp 27362 3486 31683
intro 31684
gen 31685
mp 2150 3486 31686
intro 31687
dne 31688
intro 31689
mp 2153 31678 31690
intro 31691
gen 31692
mp 2157 31665 31693
intro 31694
= 8 51
imp 31696 89
all 31697
imp 31698 89
spec 228 51 31658
spec 620 51 26082
spec 589 51 3486
mp 2121 20989 31702
mp 2133 31703 20993
intro 31704
dne 31705
mp 2125 31701 31706
mp 31699 31700 31707
mp 598 31708 23703
intro 31709
intro 31710
gen 31711
gen 31712
mp 2142 31695 31713
intro 31714
= 2032 142
imp 31716 89
imp 756 31717
imp 31718 89
imp 31719 89
all 31720
imp 31721 89
imp 31722 89
all 31723
imp 31724 89
imp 598 31725
spec 2044 5 3486
spec 31726 1 31727
mp 598 31728 23703
imp 2092 89
all 31730
imp 31731 89
imp 30688 89
all 31733
imp 31734 89
spec 31733 1 3486
imp 2056 30688
imp 2231 30715
all 31738
imp 30807 30741
all 31740
all 31741
spec 2096 127 3486
spec 31742 17 31743
spec 31739 5 31744
spec 31737 1 31745
mp 2036 31746 3486
mp 2092 31736 31747
intro 31748
mp 31735 3486 31749
intro 31750
gen 31751
mp 2038 3486 31752
intro 31753
dne 31754
mp 31732 3486 31755
intro 31756
gen 31757
mp 2041 31729 31758
intro 31759
dne 31760
mp 2113 3486 31761
intro 31762
= 5 5
imp 206 31764
+ 59 17
= 31766 17
imp 31767 89
all 31768
imp 31769 89
imp 31770 89
imp 201 31771
imp 31772 89
imp 598 31773
imp 31774 89
imp 31765 31775
imp 31776 89
spec 2111 5 3486
intro 4888
mp 31765 3486 31779
mp 598 24826 3486
mp 2944 31781 7336
intro 31782
dne 31783
intro 31784
mp 31774 31780 31785
intro 31786
mp 31777 31778 31787
intro 31788
mp 2113 3486 31789
intro 31790
mp 207 31763 31791
intro 31792
dne 31793
gen 31794
gen 31795
mp 2115 31715 31796
intro 31797
= 585 183
imp 31799 89
all 31800
imp 31801 89
imp 201 598
imp 31802 31803
spec 19414 208 19415
spec 31804 17 31805
spec 28535 1 28536
mp 112 31807 5004
mp 589 31806 31808
mp 2035 3486 26110
intro 31810
dne 31811
mp 756 31809 31812
mp 811 20138 31813
mp 3242 31814 20146
intro 31815
dne 31816
intro 31817
mp 2080 3486 31818
mp 756 3486 31812
spec 2083 5 3486
mp 2035 3486 30822
intro 31822
dne 31823
mp 2033 31821 31824
intro 31825
mp 2085 31820 31826
intro 31827
intro 31828
mp 2089 31819 31829
intro 31830
intro 31831
gen 31832
gen 31833
gen 31834
gen 31835
mp 2097 31798 31836
intro 31837
imp 30630 89
imp 2231 89
all 31840
imp 31841 89
imp 697 31842
imp 31843 89
imp 28626 31844
imp 31845 89
imp 31846 89
all 31847
imp 31848 89
spec 31847 5 3486
imp 2056 30797
imp 2231 30703
all 31852
imp 30807 30729
all 31854
all 31855
spec 2067 127 3486
spec 31856 17 31857
spec 31853 5 31858
spec 31851 1 31859
mp 2036 31860 3486
mp 2063 31850 31861
intro 31862
mp 31849 3486 31863
intro 31864
gen 31865
mp 2038 3486 31866
intro 31867
dne 31868
mp 31839 3486 31869
intro 31870
gen 31871
mp 2041 31729 31872
intro 31873
dne 31874
mp 2076 3486 31875
intro 31876
imp 206 28852
+ 7454 1
= 31879 17
imp 31880 89
imp 249 31881
imp 31882 89
imp 31883 89
all 31884
imp 31885 89
imp 598 31886
imp 31887 89
imp 31878 31888
imp 31889 89
spec 2074 0 3486
mp 31878 3486 28901
mp 31887 31892 31785
intro 31893
mp 31890 31891 31894
intro 31895
mp 2076 3486 31896
intro 31897
mp 207 31877 31898
intro 31899
dne 31900
gen 31901
gen 31902
mp 2078 31838 31903
intro 31904
mp 2047 3486 31818
spec 2057 1 3486
mp 2036 31907 3486
intro 31908
intro 31909
mp 2060 31906 31910
intro 31911
intro 31912
gen 31913
gen 31914
gen 31915
gen 31916
mp 2068 31905 31917
intro 31918
spec 675 1 3486
mp 598 31920 3486
imp 30624 89
all 31922
imp 31923 89
imp 30633 89
all 31925
imp 31926 89
subst 1998 5 208 3486 4888
+ 31034 5
= 31929 142
imp 31930 89
all 31931
imp 31932 89
imp 31933 89
imp 4968 31934
imp 31935 89
imp 31936 89
all 31937
spec 662 1 3486
spec 661 17 31939
+ 3719 1
= 31941 255
imp 31942 89
imp 26081 31943
imp 31944 89
imp 31945 89
all 31946
imp 31947 89
imp 31948 89
all 31949
imp 31950 89
= 7 256
imp 31952 89
all 31953
imp 31954 89
+ 261 1
= 31956 392
imp 31957 89
imp 31955 31958
imp 31959 89
imp 31960 89
all 31961
imp 31962 89
imp 31963 89
all 31964
imp 31965 89
spec 31964 1 3486
imp 280 31931
imp 31968 89
spec 31946 5 3486
mp 280 3486 3486
mp 31930 31971 3486
intro 31972
mp 31969 31970 31973
intro 31974
mp 31948 31967 31975
intro 31976
mp 31966 3486 31977
intro 31978
gen 31979
mp 31932 3486 31980
intro 31981
dne 31982
intro 31983
mp 31933 3486 3486
intro 31985
intro 31986
mp 31935 3486 31987
intro 31988
dne 31989
mp 31933 31984 31990
intro 31991
mp 4968 3486 3486
intro 31993
intro 31994
mp 31935 3486 31995
intro 31996
dne 31997
mp 4968 31992 31998
intro 31999
mp 31936 32000 3486
mp 31951 3486 32001
intro 32002
gen 32003
mp 31938 31940 32004
intro 32005
dne 32006
subst 31927 208 5 31928 32007
mp 31924 3486 32008
intro 32009
gen 32010
mp 211 31921 32011
intro 32012
dne 32013
intro 32014
gen 32015
gen 32016
mp 2045 31919 32017
intro 32018
imp 249 2030
all 32020
all 32021
imp 4968 2030
spec 32021 208 3486
spec 32023 1 32024
mp 4964 32025 4972
gen 32026
intro 32027
all 32023
imp 32021 32029
all 32030
imp 4982 2030
all 32032
ind 32021
mp 32033 32034 5010
spec 1832 1 3486
mp 1783 32036 23708
mp 1792 32037 3486
imp 25023 89
imp 756 2030
spec 32040 1 3486
mp 249 32041 3486
mp 1783 7983 3486
mp 2919 32043 7991
intro 32044
mp 1784 32042 32045
imp 19158 89
spec 19157 1 3486
mp 749 3535 27098
intro 32049
mp 25021 32048 32050
intro 32051
intro 32052
mp 637 32053 27103
intro 32054
mp 1791 32055 27108
intro 32056
mp 2026 32057 3486
mp 32047 3486 32058
intro 32059
gen 32060
mp 2028 32046 32061
intro 32062
dne 32063
intro 32064
mp 1823 3486 28544
intro 32066
dne 32067
mp 249 32065 32068
intro 32069
mp 1823 3486 7986
intro 32071
dne 32072
mp 1783 32070 32073
intro 32074
mp 1824 3486 3486
intro 32076
intro 32077
mp 1826 3486 32078
intro 32079
dne 32080
mp 1824 32075 32081
intro 32082
mp 1826 3486 3521
intro 32084
dne 32085
mp 637 32083 32086
intro 32087
mp 1827 32088 3486
mp 32039 3486 32089
intro 32090
gen 32091
mp 1829 32038 32092
intro 32093
dne 32094
mp 2029 3486 32095
intro 32096
imp 92 89
imp 1791 32098
imp 32099 89
spec 2027 1 3486
mp 92 3535 27009
intro 32102
mp 32100 32101 32103
intro 32104
mp 2029 3486 32105
intro 32106
mp 1792 32097 32107
intro 32108
dne 32109
mp 2029 3486 32110
intro 32111
imp 2024 2567
imp 32113 89
spec 2027 371 3486
mp 2024 3486 3486
spec 102 371 3486
subst 2151 0 1 7336 32117
mp 2151 32116 32118
intro 32119
mp 32114 32115 32120
intro 32121
mp 2029 3486 32122
intro 32123
mp 207 32112 32124
intro 32125
dne 32126
intro 32127
intro 32128
imp 2051 2030
spec 32130 1 3486
mp 756 32131 5146
intro 32132
gen 32133
mp 32021 32129 32134
intro 32135
gen 32136
intro 32137
gen 32138
mp 32031 32035 32139
mp 32022 32028 32140
mp 2031 32019 32141
intro 32142
imp 2017 89
imp 31699 32144
imp 1783 32145
all 32146
= 2582 3746
imp 32148 89
all 32149
imp 32150 89
= 2582 1863
imp 32152 89
all 32153
imp 32154 89
imp 219 32144
imp 1783 32156
all 32157
imp 32158 2024
imp 32155 32159
imp 2013 32160
spec 2008 371 3486
spec 32161 51 32162
mp 2013 32163 21009
= 22785 3746
spec 32149 51 3486
= 1 3746
subst 32167 3746 3750 3908 3905
subst 22788 3750 3746 32168 22793
mp 32165 32166 32169
intro 32170
mp 32151 32164 32171
= 372 51
imp 32173 89
all 32174
imp 32175 89
spec 196 51 3486
spec 24676 1 24677
spec 24675 51 32178
mp 1783 32179 3486
mp 31699 32180 3486
mp 32176 32177 32181
intro 32182
intro 32183
intro 32184
gen 32185
mp 32147 32172 32186
mp 2024 32143 32187
intro 32188
all 19117
imp 32190 1994
imp 1783 32191
all 32192
imp 32193 89
imp 1922 32194
imp 32195 89
imp 2004 32196
imp 32196 2004
imp 32198 89
imp 32197 32199
spec 1992 5 3486
mp 32198 3486 3486
intro 32202
intro 32203
mp 32200 32201 32204
intro 32205
dne 32206
mp 1922 3486 3486
imp 633 19154
imp 1783 32209
spec 32210 1 3486
mp 1783 32211 3486
imp 4996 89
imp 32213 633
spec 1859 5 3486
spec 32214 1 32215
imp 19080 89
all 32217
spec 1910 17 3486
* 276 276
+ 32220 1
= 32221 142
imp 32222 89
all 32223
imp 32224 89
= 254 32220
imp 32226 89
all 32227
imp 32228 89
= 471 8569
imp 32230 89
all 32231
imp 32232 89
+ 8569 1
= 32234 5
imp 32235 89
all 32236
imp 32237 89
imp 32238 6984
imp 32233 32239
spec 6997 3229 6999
spec 32240 127 32241
mp 32229 32242 3486
= 32221 677
imp 32244 89
all 32245
imp 32246 89
= 32234 1958
imp 32248 89
all 32249
imp 32250 89
imp 27241 32238
imp 32251 32252
* 256 256
+ 32254 1
= 32255 17
imp 32256 89
all 32257
imp 32258 89
= 32255 5
imp 32260 89
all 32261
imp 32262 89
imp 123 32263
imp 32259 32264
all 32265
spec 140 3229 3486
spec 32266 2606 32267
spec 32253 127 32268
= 32234 69
imp 32270 89
all 32271
imp 32272 89
imp 28530 32273
imp 30000 32274
= 471 127
imp 32276 89
all 32277
imp 32278 89
* 256 17
+ 32280 1
= 32281 163
imp 32282 89
all 32283
imp 32284 89
imp 123 32285
imp 32279 32286
all 32287
= 4240 127
imp 32289 89
all 32290
imp 32291 89
* 1029 17
+ 32293 1
= 32294 163
imp 32295 89
all 32296
imp 32297 89
imp 123 32298
imp 32292 32299
all 32300
all 32301
spec 172 183 3486
spec 32302 1 32303
spec 32288 183 32304
spec 32275 1 32305
imp 136 28530
imp 1931 32307
= 471 17
imp 32309 89
all 32310
imp 32311 89
imp 123 6984
imp 32312 32313
all 32314
spec 140 183 3486
spec 32315 5 32316
spec 32308 1 32317
mp 4992 32318 3486
imp 19097 136
spec 32320 1 3486
mp 19080 32321 3486
mp 123 32319 32322
mp 4996 32306 32323
mp 4996 32324 32323
mp 32247 32269 32325
mp 19073 3486 3486
intro 32327
intro 32328
mp 19079 3486 32329
intro 32330
dne 32331
mp 19073 32326 32332
mp 32225 32243 32333
mp 8325 8326 32334
mp 89 3486 32335
intro 32336
gen 32337
mp 32218 32219 32338
intro 32339
dne 32340
intro 32341
mp 1857 32216 32342
mp 219 32212 32343
mp 749 32344 3486
intro 32345
intro 32346
intro 32347
gen 32348
mp 32193 32208 32349
intro 32350
mp 32196 32207 32351
intro 32352
intro 32353
intro 32354
gen 32355
gen 32356
mp 2009 32189 32357
intro 32358
mp 1783 3486 7989
imp 1974 89
all 32361
spec 1910 5 3486
imp 20059 89
imp 4996 1792
imp 19253 32365
imp 1837 32366
spec 1926 5 3486
spec 32367 17 32368
mp 2487 32369 3486
mp 1922 32370 3486
imp 201 4996
imp 31018 32372
spec 30003 208 30004
spec 32373 17 32374
imp 136 5141
spec 190 5 3486
spec 32376 1 32377
spec 19081 1 3486
mp 1974 32379 3486
mp 123 32378 32380
mp 188 32375 32381
imp 19080 2051
spec 1956 17 3486
mp 19253 32384 20065
spec 32383 1 32385
mp 1974 32386 3486
mp 756 32382 32387
mp 980 32371 32388
mp 32364 32389 3486
mp 89 3486 32390
intro 32391
gen 32392
mp 32362 32363 32393
intro 32394
dne 32395
intro 32396
intro 32397
intro 32398
gen 32399
mp 1984 32360 32400
intro 32401
intro 32402
mp 1988 3486 32403
mp 1783 32036 3486
mp 1792 32405 3486
all 19098
imp 32407 19154
imp 1783 32408
spec 32409 1 3486
spec 1816 1 3486
spec 1815 17 32411
= 64 17
spec 747 5 3486
= 6337 1
subst 13644 59 64 18382 18472
subst 32415 59 17 3486 32416
mp 32413 32414 32417
intro 32418
mp 749 32412 32419
mp 19253 20142 3486
mp 811 20138 32421
mp 3242 32422 20146
intro 32423
mp 2620 32420 32424
mp 206 32425 19318
intro 32426
mp 6180 19280 32427
mp 598 23700 32428
imp 4996 2234
spec 204 5 3486
spec 32430 17 32431
mp 980 32432 3486
subst 20485 51 1 7991 8494
subst 13644 59 5 32434 18472
subst 2233 59 17 3486 32435
mp 2719 32433 32436
intro 32437
mp 441 32438 23705
intro 32439
mp 7980 32429 32440
mp 1783 32410 32441
= 8083 255
imp 32443 89
all 32444
imp 32445 89
imp 32446 32320
= 1959 392
imp 32448 89
all 32449
imp 32450 89
= 1869 392
imp 32452 89
all 32453
imp 32454 89
= 4240 1863
imp 32456 89
all 32457
imp 32458 89
imp 32459 89
imp 32455 32460
imp 32461 89
imp 32462 123
imp 32451 32463
all 32464
spec 1978 127 3486
spec 32465 5 32466
spec 32447 1 32467
all 2054
imp 32469 89
= 1959 686
imp 32471 89
all 32472
imp 32473 89
= 8083 2217
imp 32475 89
all 32476
imp 32477 89
= 19368 5
imp 32479 89
all 32480
imp 32481 89
imp 32482 27170
imp 32478 32483
spec 27208 69 27209
spec 32484 127 32485
= 128 142
imp 32487 89
all 32488
imp 32489 89
= 8083 2189
imp 32491 89
all 32492
imp 32493 89
imp 136 32494
imp 32490 32495
= 143 255
imp 32497 89
all 32498
imp 32499 89
= 162 2271
imp 32501 89
all 32502
imp 32503 89
imp 123 32504
imp 32500 32505
all 32506
= 30692 163
imp 32508 89
all 32509
imp 32510 89
imp 123 32511
imp 31006 32512
all 32513
all 32514
spec 172 5 3486
spec 32515 17 32516
spec 32507 5 32517
spec 32496 5 32518
imp 132 89
imp 878 89
imp 32521 701
spec 221 17 3486
spec 32522 5 32523
mp 32520 32524 3486
mp 712 32519 32525
mp 25063 32526 25106
mp 32474 32486 32527
= 69 127
imp 25086 32482
spec 125 69 3486
spec 32530 127 32531
mp 32529 32532 3486
mp 32470 32528 32533
mp 19116 32468 32534
mp 19080 32535 3486
intro 32536
gen 32537
mp 32190 32442 32538
mp 749 32539 32419
mp 89 3486 32540
intro 32541
all 19081
spec 32409 5 3486
mp 1922 32544 3486
= 8562 255
imp 32546 89
all 32547
imp 32548 89
imp 19097 878
imp 32549 32550
spec 32465 17 32466
spec 32551 1 32552
= 8083 686
imp 32554 89
all 32555
imp 32556 89
= 8562 2217
imp 32558 89
all 32559
imp 32560 89
imp 32482 27205
imp 32561 32562
= 8577 17
imp 32564 89
all 32565
imp 32566 89
= 8577 5
imp 32568 89
all 32569
imp 32570 89
imp 123 32571
imp 32567 32572
all 32573
spec 140 1958 3486
spec 32574 69 32575
spec 32563 127 32576
= 8562 2189
imp 32578 89
all 32579
imp 32580 89
imp 878 32581
imp 7028 32582
= 30692 2271
imp 32584 89
all 32585
imp 32586 89
imp 123 32587
imp 30193 32588
all 32589
= 31473 163
imp 32591 89
all 32592
imp 32593 89
imp 123 32594
imp 30205 32595
all 32596
all 32597
spec 172 17 3486
spec 32598 17 32599
spec 32590 17 32600
spec 32583 5 32601
mp 19401 32602 19422
mp 132 32603 3486
mp 32557 32577 32604
mp 32470 32605 32533
mp 19069 32553 32606
mp 19080 32607 3486
intro 32608
gen 32609
mp 32543 32545 32610
mp 2487 32611 3486
mp 89 3486 32612
intro 32613
mp 215 32542 32614
intro 32615
dne 32616
mp 89 3486 32617
intro 32618
gen 32619
mp 636 3486 32620
intro 32621
dne 32622
intro 32623
mp 249 32624 32068
intro 32625
mp 1783 32626 32073
intro 32627
mp 1824 32628 32081
intro 32629
mp 637 32630 32086
intro 32631
mp 1827 32632 3486
mp 89 3486 32633
intro 32634
gen 32635
mp 1829 32406 32636
intro 32637
dne 32638
intro 32639
dne 32640
intro 32641
mp 1984 3486 3486
intro 32643
intro 32644
mp 1986 3486 32645
intro 32646
dne 32647
mp 1984 32642 32648
intro 32649
mp 1986 3486 7986
intro 32651
dne 32652
mp 1783 32650 32653
intro 32654
mp 1987 32655 3486
intro 32656
mp 1989 32404 32657
intro 32658
gen 32659
mp 1993 32359 32660
intro 32661
spec 1859 1 3486
spec 1858 5 32663
= 416 127
imp 32665 89
all 32666
imp 32667 89
spec 196 17 3486
+ 1863 1
= 32670 127
imp 32671 89
all 32672
imp 32673 89
= 254 3229
imp 32675 89
all 32676
imp 32677 89
+ 3229 1
= 32679 5
imp 32680 89
all 32681
imp 32682 89
imp 32683 28530
imp 32678 32684
* 208 208
spec 32315 32686 32316
spec 32685 17 32687
mp 1971 3486 3486
intro 32689
intro 32690
mp 1973 3486 32691
intro 32692
dne 32693
mp 1971 32688 32694
= 32670 1958
imp 32696 89
all 32697
imp 32698 89
= 32679 1227
imp 32700 89
all 32701
imp 32702 89
imp 27170 32683
imp 32703 32704
= 32221 17
imp 32706 89
all 32707
imp 32708 89
= 32221 5
imp 32710 89
all 32711
imp 32712 89
imp 123 32713
imp 32709 32714
all 32715
spec 140 32686 3486
spec 32716 677 32717
spec 32705 17 32718
= 32679 163
imp 32720 89
all 32721
imp 32722 89
imp 201 32723
imp 980 32724
* 276 17
+ 32726 1
= 32727 2189
imp 32728 89
all 32729
imp 32730 89
imp 123 32731
imp 8531 32732
all 32733
* 253 17
+ 32735 1
= 32736 163
imp 32737 89
all 32738
imp 32739 89
imp 123 32740
imp 1931 32741
all 32742
all 32743
spec 172 208 3486
spec 32744 5 32745
spec 32734 208 32746
spec 32725 5 32747
mp 249 32748 3486
mp 249 32749 3486
mp 32699 32719 32750
mp 1963 32751 3486
mp 32674 32695 32752
mp 32668 32669 32753
intro 32754
mp 1822 32664 32755
intro 32756
intro 32757
gen 32758
gen 32759
gen 32760
mp 1979 32662 32761
intro 32762
imp 1974 756
imp 19253 32764
spec 1953 5 3486
spec 32765 1 32766
mp 1922 32767 3486
mp 1888 32768 3486
intro 32769
gen 32770
intro 32771
gen 32772
mp 1957 32763 32773
intro 32774
= 1959 17
imp 32776 89
all 32777
imp 32778 89
= 184 1958
imp 32780 89
all 32781
imp 32782 89
= 416 1227
imp 32784 89
all 32785
imp 32786 89
imp 27170 4996
imp 32787 32788
spec 30003 677 30004
spec 32789 5 32790
spec 1949 5 3486
mp 1922 32792 3486
mp 32783 32791 32793
= 1959 677
imp 32795 89
all 32796
imp 32797 89
= 8083 1958
imp 32799 89
all 32800
imp 32801 89
imp 27241 27170
imp 32802 32803
spec 27208 2606 27209
spec 32804 5 32805
= 8083 69
imp 32807 89
all 32808
imp 32809 89
imp 136 32810
imp 132 32811
spec 32515 1 32516
spec 170 5 32813
spec 32812 1 32814
mp 123 32815 3486
mp 123 32816 3486
mp 32798 32806 32817
mp 1881 3486 3486
intro 32819
intro 32820
mp 1887 3486 32821
intro 32822
dne 32823
mp 1881 32818 32824
mp 32779 32794 32825
mp 30074 30075 32826
intro 32827
mp 215 8548 32828
intro 32829
intro 32830
gen 32831
gen 32832
mp 1954 32775 32833
intro 32834
+ 374 1
= 32836 677
imp 32837 89
all 32838
imp 32839 89
= 7 374
imp 32841 89
all 32842
imp 32843 89
= 184 19229
imp 32845 89
all 32846
imp 32847 89
= 19230 5
imp 32849 89
all 32850
imp 32851 89
imp 32852 201
imp 32848 32853
s 55
spec 4999 32855 5000
spec 32854 2606 32856
= 208 32855
= 6 1
imp 32859 201
spec 125 208 3486
spec 32860 32855 32861
= 1 374
= 374 1
= 1 23594
= 23594 1
s 7896
= 28019 208
add0 1
law 32869
refl 32867
law 32871
subst 32868 7896 1 32870 32872
addS 1 0
law 32874
subst 32866 32867 208 32873 32875
refl 9282
law 32877
subst 32865 9282 208 32876 32878
= 374 208
refl 32855
law 32881
subst 32880 55 1 7875 32882
subst 32864 208 9282 32879 32883
subst 32864 9282 585 23598 32884
subst 32863 32855 585 32885 32882
subst 32859 9282 585 23598 32879
subst 32859 585 32855 32886 32887
mp 32858 32862 32888
mp 32844 32857 32889
= 19230 1958
imp 32891 89
all 32892
imp 32893 89
imp 27241 32852
imp 32894 32895
= 25065 17
imp 32897 89
all 32898
imp 32899 89
= 25065 5
imp 32901 89
all 32902
imp 32903 89
imp 123 32904
imp 32900 32905
all 32906
spec 140 32855 3486
spec 32907 2606 32908
spec 32896 2606 32909
= 19230 69
imp 32911 89
all 32912
imp 32913 89
imp 123 32914
imp 594 32915
imp 1922 32916
spec 19262 1 19263
spec 19261 1 32918
spec 32917 1 32919
mp 1783 32920 3486
mp 1783 24828 3486
mp 598 32921 32922
mp 107 32923 19323
mp 32840 32910 32924
= 2606 2606
imp 7330 27241
spec 125 2606 3486
spec 32927 2606 32928
mp 32926 32929 6955
mp 1873 32925 32930
mp 32840 32890 32931
intro 32932
gen 32933
mp 1950 32835 32934
intro 32935
= 1933 32735
imp 32937 89
all 32938
imp 32939 89
* 256 127
= 1487 32941
imp 32942 89
all 32943
imp 32944 89
+ 32941 1
= 32946 5
imp 32947 89
all 32948
imp 32949 89
= 1487 5
imp 32951 89
all 32952
imp 32953 89
imp 32950 32954
imp 32945 32955
+ 1533 1
= 32957 17
imp 32958 89
all 32959
imp 32960 89
= 32957 5
imp 32962 89
all 32963
imp 32964 89
imp 123 32965
imp 32961 32966
all 32967
s 163
spec 140 32969 3486
spec 32968 3719 32970
spec 32956 70 32971
+ 161 51
+ 32973 1
= 32974 32735
imp 32975 89
all 32976
imp 32977 89
= 1933 32973
imp 32979 89
all 32980
imp 32981 89
+ 1485 51
= 1487 32983
imp 32984 89
all 32985
imp 32986 89
+ 32983 1
= 32988 5
imp 32989 89
all 32990
imp 32991 89
imp 32992 32954
imp 32987 32993
+ 163 51
spec 32968 32995 32970
spec 32994 3719 32996
= 32969 32995
= 1932 1
imp 32999 32954
spec 125 32969 3486
spec 33000 32995 33001
+ 51 8802
= 1 32973
= 32973 1
+ 8802 51
+ 1 2800
= 8956 33007
spec 15 8802 3486
spec 33008 51 33009
= 32973 9282
refl 32995
law 33012
subst 33011 163 8802 9205 33013
subst 33005 33006 33003 33010 33014
subst 33004 32995 33003 33015 33013
s 8802
+ 2800 51
= 1 33018
= 33018 1
+ 8802 0
s 33021
+ 2800 0
s 33023
= 33024 208
add0 8802
law 33026
refl 33022
law 33028
subst 33025 33021 8802 33027 33029
addS 8802 0
law 33031
subst 33020 33022 33017 33030 33032
refl 33006
law 33034
subst 33019 33006 33017 33033 33035
= 1932 208
refl 32969
law 33038
subst 33037 163 8802 9205 33039
subst 32999 33017 33006 33036 33040
subst 32999 33006 33003 33010 33041
subst 32999 33003 32995 33016 33042
mp 32998 33002 33043
mp 32982 32997 33044
+ 161 17
+ 33046 1
= 33047 32735
imp 33048 89
all 33049
imp 33050 89
= 32974 33046
imp 33052 89
all 33053
imp 33054 89
+ 1485 127
= 32988 33056
imp 33057 89
all 33058
imp 33059 89
+ 33056 1
= 33061 5
imp 33062 89
all 33063
imp 33064 89
imp 33065 32992
imp 33060 33066
+ 1532 51
+ 33068 1
= 33069 17
imp 33070 89
all 33071
imp 33072 89
= 33069 5
imp 33074 89
all 33075
imp 33076 89
imp 123 33077
imp 33073 33078
all 33079
+ 163 5
spec 140 32995 3486
spec 33080 33081 33082
spec 33067 3719 33083
= 162 161
imp 33085 89
all 33086
imp 33087 89
+ 1485 1
= 33089 1485
imp 33090 89
all 33091
imp 33092 89
+ 1485 5
= 32988 33094
imp 33095 89
all 33096
imp 33097 89
imp 598 33098
imp 33093 33099
+ 1532 1
= 33101 1532
imp 33102 89
all 33103
imp 33104 89
+ 1532 17
+ 33106 1
+ 1532 5
= 33107 33108
imp 33109 89
all 33110
imp 33111 89
imp 123 33112
imp 33105 33113
all 33114
+ 19782 1
= 33116 127
imp 33117 89
all 33118
imp 33119 89
+ 19782 17
+ 33121 1
= 33122 150
imp 33123 89
all 33124
imp 33125 89
imp 123 33126
imp 33120 33127
all 33128
all 33129
spec 159 163 3486
spec 33130 163 33131
spec 33115 51 33132
spec 33100 5 33133
spec 107 163 3486
mp 33088 33134 33135
mp 594 33136 3486
mp 33055 33084 33137
= 33081 3719
= 33046 1
imp 33140 33065
spec 125 33081 3486
spec 33141 3719 33142
+ 5 8802
= 1 32735
= 32735 1
* 9247 5
* 18519 17
= 33148 1
+ 373 163
+ 7041 161
= 33151 1
+ 5 163
+ 17 161
= 33154 25
refl 33153
law 33156
subst 33155 163 8802 9205 33157
= 33151 9209
refl 33150
law 33160
subst 33159 373 5 8468 33161
subst 33152 33153 33144 33158 33162
* 18519 1
+ 55 2191
= 33164 33165
spec 3891 127 3892
spec 33166 5 33167
subst 33149 33150 33144 33163 33168
= 32735 8480
= 253 1
= 1 9261
= 9261 1
s 29463
s 30406
= 33175 208
refl 33174
law 33177
subst 33176 29463 127 29465 33178
addS 127 0
law 33180
subst 33173 33174 276 33179 33181
refl 9259
law 33183
subst 33172 9259 276 33182 33184
subst 33171 9259 9247 9267 33185
refl 3719
law 33187
subst 33170 276 9247 33186 33188
subst 33146 33147 33144 33169 33189
subst 33145 3719 33144 33190 33188
+ 8802 5
spec 33008 5 33009
= 33046 42
refl 33081
law 33195
subst 33194 163 8802 9205 33196
subst 33140 33192 33144 33193 33197
subst 33140 33144 3719 33191 33198
mp 33139 33143 33199
mp 33051 33138 33200
mp 32978 33045 33201
mp 32940 32972 33202
= 32946 2189
imp 33204 89
all 33205
imp 33206 89
imp 136 33207
imp 20612 33208
= 32294 2271
imp 33210 89
all 33211
imp 33212 89
imp 123 33213
imp 20622 33214
all 33215
* 20632 17
+ 33217 1
= 33218 163
imp 33219 89
all 33220
imp 33221 89
imp 123 33222
imp 20637 33223
all 33224
all 33225
spec 172 276 3486
spec 33226 17 33227
spec 33216 5 33228
spec 33209 1 33229
mp 1931 33230 3486
mp 123 33231 3486
mp 32740 33203 33232
intro 33233
intro 33234
intro 33235
gen 33236
gen 33237
gen 33238
gen 33239
mp 1944 32936 33240
intro 33241
imp 2234 1792
imp 19153 33243
imp 1837 33244
spec 1917 5 3486
spec 33245 1 33246
mp 1571 33247 3486
spec 7981 5 7982
mp 1922 33249 3486
mp 3255 33250 25320
intro 33251
mp 1913 33248 33252
spec 32430 1 32431
mp 201 33254 3486
mp 202 33253 33255
intro 33256
intro 33257
intro 33258
gen 33259
gen 33260
mp 1927 33242 33261
intro 33262
spec 1787 5 27626
mp 1571 33264 3486
mp 1913 33265 3486
mp 119 3486 33266
intro 33267
intro 33268
intro 33269
intro 33270
gen 33271
gen 33272
mp 1918 33263 33273
intro 33274
= 1869 183
imp 33276 89
all 33277
imp 33278 89
+ 396 1
= 33280 1863
imp 33281 89
all 33282
imp 33283 89
imp 33284 89
imp 33279 33285
imp 33286 89
imp 33287 89
all 33288
imp 33289 89
imp 1910 33290
all 33291
= 585 1863
imp 33293 89
all 33294
imp 33295 89
imp 33296 89
imp 27237 33297
imp 33298 89
imp 33299 89
all 33300
imp 33301 89
ind 1910
spec 33300 0 3486
mp 1856 33304 3486
intro 33305
mp 33302 33303 33306
= 1869 253
imp 33308 89
all 33309
imp 33310 89
+ 1040 1
= 33312 1863
imp 33313 89
all 33314
imp 33315 89
imp 33316 89
imp 33311 33317
imp 33318 89
imp 33319 89
all 33320
imp 33321 89
imp 1974 33322
spec 1906 5 3486
spec 33323 1 33324
mp 1888 33325 3486
mp 1904 3486 33326
intro 33327
gen 33328
mp 1909 3486 33329
intro 33330
dne 33331
intro 33332
gen 33333
mp 33292 33307 33334
mp 1911 33275 33335
intro 33336
= 32670 183
imp 33338 89
all 33339
imp 33340 89
s 6
* 33342 33342
= 33280 33343
imp 33344 89
all 33345
imp 33346 89
imp 33347 89
imp 33341 33348
imp 33349 89
spec 1902 208 3486
* 396 396
= 7 33352
imp 33353 89
all 33354
imp 33355 89
imp 33356 89
imp 32683 33357
imp 33358 89
= 8 3229
imp 33360 89
all 33361
imp 33362 89
= 1863 1
imp 33363 33364
imp 32683 33365
spec 229 32686 3486
spec 33366 6 33367
= 1894 5
imp 33369 89
all 33370
imp 33371 89
imp 33372 89
= 8 276
imp 33374 89
all 33375
imp 33376 89
imp 33373 33377
spec 1859 6 3486
spec 33378 32686 33379
mp 33285 33380 3486
mp 33341 33368 33381
mp 1885 3486 3486
intro 33383
intro 33384
mp 1887 3486 33385
intro 33386
dne 33387
mp 1885 33382 33388
spec 1876 208 3486
subst 33359 32686 6 33389 33390
mp 33350 33351 33391
intro 33392
mp 1904 3486 33393
intro 33394
spec 1902 1 3486
imp 136 27241
imp 1963 33397
spec 27266 5 27267
spec 33398 6 33399
mp 1881 33400 32824
mp 30123 33401 30140
mp 33279 3486 33402
mp 33284 33403 3486
intro 33404
mp 33287 33396 33405
intro 33406
mp 1904 3486 33407
intro 33408
mp 33285 33395 33409
intro 33410
dne 33411
intro 33412
gen 33413
gen 33414
mp 1907 33337 33415
intro 33416
spec 107 2606 3486
mp 1873 3486 33418
spec 1867 1 3486
mp 1867 33419 33420
intro 33421
gen 33422
mp 1877 33417 33423
intro 33424
s 2606
+ 33426 2143
= 33427 32686
spec 1865 2143 3486
+ 1861 8459
= 33430 1
+ 1 23234
+ 51 33432
= 1 1863
* 585 585
* 3761 3761
= 33436 1
+ 585 23234
spec 3765 1 3766
spec 3764 23234 33439
* 1 585
+ 3865 33441
* 5 3761
+ 27971 33443
= 33444 1
+ 585 33441
+ 3761 33443
= 33447 3762
= 33443 1
+ 52 2606
+ 8422 677
= 33451 23419
refl 33450
law 33453
subst 33452 52 1 8428 33454
spec 8440 1 8442
subst 33449 33450 23234 33455 33456
refl 33446
law 33458
subst 33448 33441 23234 33457 33459
+ 1 33443
= 33444 33461
= 27971 1
= 27980 1
+ 51 55
= 27983 585
refl 33465
law 33467
subst 33466 55 1 7875 33468
= 27980 7879
refl 3866
law 33471
subst 33470 1849 51 3855 33472
subst 33464 33465 585 33469 33473
spec 3867 1 3873
subst 33463 3866 585 33474 33475
refl 33442
law 33477
subst 33462 3865 585 33476 33478
subst 33445 33446 33438 33460 33479
spec 3891 1 3892
spec 3890 585 33481
subst 33437 33442 33438 33480 33482
subst 33437 33438 33433 33440 33483
* 585 208
* 3761 6
= 33486 3888
refl 33485
law 33488
subst 33487 208 585 32887 33489
* 1 6
= 1863 33491
refl 32686
law 33493
subst 33492 208 585 32887 33494
subst 33364 33485 33435 33490 33495
subst 33364 33435 33433 33484 33496
subst 33434 32686 33433 33497 33494
+ 51 2606
+ 33499 2143
+ 51 677
+ 33501 8459
= 33502 1
+ 2606 2143
+ 51 33504
+ 677 8459
+ 51 33506
= 33507 585
= 33506 1
+ 1 23216
+ 5 23228
= 33511 8
refl 33510
law 33513
subst 33512 23216 23234 23422 33514
spec 23267 1 23272
subst 33509 33510 33432 33515 33516
refl 33505
law 33518
subst 33508 33504 33432 33517 33519
+ 33501 1
+ 51 1869
= 33521 33522
spec 3765 2606 3766
spec 33523 2143 33524
subst 33503 33505 33433 33520 33525
+ 1 8459
= 33430 33527
= 1861 1
+ 2606 51
spec 23420 51 23421
+ 677 51
= 1 33532
= 33532 1
+ 2606 0
s 33535
+ 677 0
s 33537
= 33538 208
add0 2606
law 33540
refl 33536
law 33542
subst 33539 33535 2606 33541 33543
addS 2606 0
law 33545
subst 33534 33536 33426 33544 33546
refl 33530
law 33548
subst 33533 33530 33426 33547 33549
subst 33529 33530 33499 33531 33550
refl 33427
law 33552
subst 33528 33426 33499 33551 33553
subst 33431 33500 33433 33526 33554
subst 33431 33433 32686 33498 33555
mp 33428 33429 33556
intro 33557
gen 33558
mp 1868 33425 33559
intro 33560
mp 201 3486 28164
intro 33562
dne 33563
intro 33564
gen 33565
gen 33566
mp 1860 33561 33567
intro 33568
+ 1843 0
= 33570 0
spec 1846 0 3486
= 33570 1
= 33570 7896
refl 33570
law 33575
subst 33574 1843 0 7332 33576
subst 33573 28909 0 28911 33577
mp 33571 33572 33578
intro 33579
mp 1848 3486 33580
= 3816 1849
spec 1851 0 3486
= 3816 1
subst 33584 51 1849 20445 3820
mp 33582 33583 33585
intro 33586
mp 1853 33581 33587
intro 33588
mp 1856 33569 33589
intro 33590
= 6129 17
spec 31346 59 3486
= 6138 1
* 6341 5
= 33595 1
= 33595 64
refl 19475
law 33598
subst 33597 2189 127 3486 33599
subst 33596 607 17 3486 33600
= 1 33595
spec 23976 1 23977
subst 33602 19475 6129 33603 33599
subst 33594 19475 17 33601 33604
mp 33592 33593 33605
intro 33606
mp 31348 3486 33607
intro 33608
gen 33609
mp 610 3486 33610
intro 33611
dne 33612
mp 20386 3486 33613
intro 33614
gen 33615
mp 610 3486 33616
intro 33617
dne 33618
intro 33619
intro 33620
gen 33621
gen 33622
gen 33623
mp 1842 33591 33624
intro 33625
spec 1804 1 3486
mp 1783 33627 3486
mp 1792 33628 3486
imp 756 89
imp 1783 33630
imp 33631 89
imp 33632 89
imp 749 33633
imp 33634 89
imp 33635 89
all 33636
imp 33637 89
spec 33636 1 3486
spec 1815 5 32411
mp 637 33640 3486
spec 6181 5 6182
spec 19411 5 19416
mp 2121 33643 19418
mp 1922 33644 3486
mp 594 33642 33645
mp 3313 33646 7350
intro 33647
mp 1813 33641 33648
mp 206 33649 19318
intro 33650
mp 6180 19280 33651
mp 598 23700 33652
mp 7980 33653 23707
mp 1783 3486 33654
spec 225 1 3486
spec 224 5 33656
spec 1820 1 3486
spec 1819 5 33658
mp 637 33659 3486
mp 1813 33660 33648
mp 219 33657 33661
mp 1793 33662 3486
mp 249 33655 33663
intro 33664
mp 1824 3519 33665
intro 33666
mp 1827 33639 33667
intro 33668
intro 33669
mp 1793 3486 3486
intro 33671
intro 33672
mp 1795 3486 33673
intro 33674
dne 33675
mp 1793 33670 33676
intro 33677
mp 1784 3486 3486
intro 33679
intro 33680
mp 1795 3486 33681
intro 33682
dne 33683
mp 1784 33678 33684
intro 33685
mp 1796 3486 3486
intro 33687
intro 33688
mp 1798 3486 33689
intro 33690
dne 33691
mp 1796 33686 33692
intro 33693
mp 1798 3486 3521
intro 33695
dne 33696
mp 637 33694 33697
intro 33698
mp 1799 33699 3486
mp 33638 3486 33700
intro 33701
gen 33702
mp 1801 33629 33703
intro 33704
dne 33705
intro 33706
intro 33707
gen 33708
mp 1833 33626 33709
intro 33710
= 30617 17
imp 33712 89
all 33713
imp 33714 89
= 128 163
imp 33716 89
all 33717
imp 33718 89
= 143 161
imp 33720 89
all 33721
imp 33722 89
= 162 5
imp 33724 89
all 33725
imp 33726 89
imp 33727 878
imp 33723 33728
spec 19354 70 19355
spec 33729 5 33730
= 143 2189
imp 33732 89
all 33733
imp 33734 89
imp 598 33735
spec 628 17 3486
spec 33736 1 33737
mp 598 33738 23703
mp 33719 33731 33739
imp 30454 33727
spec 125 70 3486
spec 33741 5 33742
mp 1568 33743 3486
mp 33715 33740 33744
intro 33745
= 163 607
subst 33747 1 0 3486 24850
subst 30454 7456 0 25088 33748
subst 2233 70 0 33749 24851
mp 1812 3486 33750
intro 33751
mp 207 33746 33752
mp 132 3486 33753
intro 33754
gen 33755
mp 1570 3486 33756
intro 33757
dne 33758
intro 33759
intro 33760
gen 33761
gen 33762
mp 1821 33711 33763
intro 33764
spec 1810 1 3486
subst 637 5 0 3486 3486
mp 1809 33766 33767
mp 206 3486 33768
intro 33769
intro 33770
intro 33771
gen 33772
gen 33773
mp 1817 33765 33774
intro 33775
= 1 2380
refl 48
law 33778
subst 33777 48 5 3486 33779
subst 2233 48 0 7494 33780
mp 1812 3486 33781
intro 33782
gen 33783
mp 1808 3486 33784
intro 33785
dne 33786
intro 33787
gen 33788
mp 1811 33776 33789
intro 33790
imp 1998 89
imp 33792 89
imp 1784 33793
imp 33794 89
imp 33795 89
imp 749 33796
imp 33797 89
imp 33798 89
all 33799
imp 33800 89
spec 33799 1 3486
mp 1793 33679 3486
intro 33803
mp 1796 3519 33804
intro 33805
mp 1799 33802 33806
intro 33807
mp 33801 3486 33808
intro 33809
dne 33810
intro 33811
intro 33812
gen 33813
mp 1788 7984 33814
intro 33815
mp 1791 3486 33816
intro 33817
dne 33818
intro 33819
intro 33820
gen 33821
mp 1805 33791 33822
intro 33823
imp 1576 3679
all 33825
all 33826
imp 33827 1650
imp 33828 89
imp 33829 89
imp 387 33830
imp 33831 89
imp 33832 89
all 33833
imp 33834 89
imp 33835 89
all 33836
imp 33837 89
imp 33838 89
all 33839
imp 4579 89
all 33841
imp 33842 89
spec 1356 255 3486
spec 33843 392 33844
= 184 4307
imp 33846 89
all 33847
imp 33848 89
imp 33849 3679
all 33850
all 33851
* 7114 5
s 33853
= 416 33854
imp 33855 89
all 33856
imp 33857 89
* 1 33854
+ 33859 127
= 17 33860
imp 33861 89
all 33862
imp 33863 89
imp 33864 89
imp 33858 33865
imp 33866 89
imp 33867 89
imp 33852 33868
imp 33869 89
imp 33870 89
imp 387 33871
imp 33872 89
imp 33873 89
all 33874
imp 33875 89
imp 33876 89
all 33877
imp 33878 89
imp 33879 89
all 33880
spec 33843 836 33844
= 184 4580
imp 33883 89
all 33884
imp 33885 89
imp 33886 3679
all 33887
all 33888
s 1572
* 33890 5
s 33891
= 416 33892
imp 33893 89
all 33894
imp 33895 89
* 1 33892
+ 33897 127
= 17 33898
imp 33899 89
all 33900
imp 33901 89
imp 33902 89
imp 33896 33903
imp 33904 89
imp 33905 89
imp 33889 33906
imp 33907 89
imp 33908 89
imp 387 33909
imp 33910 89
imp 33911 89
all 33912
imp 33913 89
imp 33914 89
all 33915
imp 33916 89
imp 33917 89
all 33918
spec 33843 540 33844
v n17
= 184 33921
imp 33922 89
all 33923
imp 33924 89
imp 33925 556
all 33926
all 33927
v n15
s 33929
* 33930 5
s 33931
= 416 33932
imp 33933 89
all 33934
imp 33935 89
* 1 33932
+ 33937 127
= 17 33938
imp 33939 89
all 33940
imp 33941 89
imp 33942 89
imp 33936 33943
imp 33944 89
imp 33945 89
imp 33928 33946
imp 33947 89
imp 33948 89
imp 387 33949
imp 33950 89
imp 33951 89
all 33952
imp 33953 89
imp 33954 89
all 33955
imp 33956 89
imp 33957 89
all 33958
imp 1476 89
all 33960
imp 33961 89
spec 1356 17 3486
spec 33962 1674 33963
v n18
= 184 33965
imp 33966 89
all 33967
imp 33968 89
imp 33969 556
all 33970
all 33971
v n16
s 33973
* 33974 5
s 33975
= 416 33976
imp 33977 89
all 33978
imp 33979 89
* 1 33976
+ 33981 127
= 17 33982
imp 33983 89
all 33984
imp 33985 89
imp 33986 89
imp 33980 33987
imp 33988 89
imp 33989 89
imp 33972 33990
imp 33991 89
imp 33992 89
imp 387 33993
imp 33994 89
imp 33995 89
all 33996
imp 33997 89
imp 33998 89
all 33999
imp 34000 89
imp 34001 89
all 34002
spec 33962 1572 33963
v n19
= 184 34005
imp 34006 89
all 34007
imp 34008 89
imp 34009 556
all 34010
all 34011
s 33921
* 34013 5
s 34014
= 416 34015
imp 34016 89
all 34017
imp 34018 89
* 1 34015
+ 34020 127
= 17 34021
imp 34022 89
all 34023
imp 34024 89
imp 34025 89
imp 34019 34026
imp 34027 89
imp 34028 89
imp 34012 34029
imp 34030 89
imp 34031 89
imp 387 34032
imp 34033 89
imp 34034 89
all 34035
imp 34036 89
imp 34037 89
all 34038
imp 34039 89
imp 34040 89
all 34041
spec 33962 4307 33963
imp 34009 512
all 34044
all 34045
= 254 34015
imp 34047 89
all 34048
imp 34049 89
+ 34020 142
= 17 34051
imp 34052 89
all 34053
imp 34054 89
imp 34055 89
imp 34050 34056
imp 34057 89
imp 34058 89
imp 34046 34059
imp 34060 89
imp 34061 89
imp 387 34062
imp 34063 89
imp 34064 89
all 34065
imp 34066 89
imp 34067 89
all 34068
imp 34069 89
imp 34009 467
all 34071
all 34072
= 471 34015
imp 34074 89
all 34075
imp 34076 89
+ 34020 255
= 17 34078
imp 34079 89
all 34080
imp 34081 89
imp 34082 89
imp 34077 34083
imp 34084 89
imp 34085 89
imp 34073 34086
imp 34087 89
imp 34088 89
imp 387 34089
imp 34090 89
imp 34091 89
all 34092
imp 34093 89
imp 34094 89
all 34095
imp 34096 89
v n20
= 184 34098
imp 34099 89
all 34100
imp 34101 89
imp 34102 3679
all 34103
all 34104
s 33965
* 34106 5
s 34107
= 4240 34108
imp 34109 89
all 34110
imp 34111 89
* 1 34108
+ 34113 392
= 17 34114
imp 34115 89
all 34116
imp 34117 89
imp 34118 89
imp 34112 34119
imp 34120 89
imp 34121 89
imp 34105 34122
imp 34123 89
imp 34124 89
imp 387 34125
imp 34126 89
imp 34127 89
all 34128
imp 34129 89
imp 34130 89
all 34131
imp 34132 89
imp 34102 467
all 34134
all 34135
= 471 34108
imp 34137 89
all 34138
imp 34139 89
+ 34113 255
= 17 34141
imp 34142 89
all 34143
imp 34144 89
imp 34145 89
imp 34140 34146
imp 34147 89
imp 34148 89
imp 34136 34149
imp 34150 89
imp 34151 89
imp 387 34152
imp 34153 89
imp 34154 89
all 34155
imp 34156 89
imp 34157 89
all 34158
imp 34159 89
imp 34102 512
all 34161
all 34162
= 416 34108
imp 34164 89
all 34165
imp 34166 89
+ 34113 127
= 17 34168
imp 34169 89
all 34170
imp 34171 89
imp 34172 89
imp 34167 34173
imp 34174 89
imp 34175 89
imp 34163 34176
imp 34177 89
imp 34178 89
imp 387 34179
imp 34180 89
imp 34181 89
all 34182
imp 34183 89
imp 34184 89
all 34185
imp 34186 89
imp 3599 89
imp 34187 34188
imp 34160 34189
imp 34133 34190
imp 448 34191
imp 446 34192
imp 3575 34193
v n21
= 184 34195
imp 34196 89
all 34197
imp 34198 89
imp 34199 4175
all 34200
all 34201
s 34005
* 34203 5
s 34204
= 20633 34205
imp 34206 89
all 34207
imp 34208 89
* 1 34205
+ 34210 836
= 17 34211
imp 34212 89
all 34213
imp 34214 89
imp 34215 89
imp 34209 34216
imp 34217 89
imp 34218 89
imp 34202 34219
imp 34220 89
imp 34221 89
imp 387 34222
imp 34223 89
imp 34224 89
all 34225
imp 34226 89
imp 34227 89
all 34228
imp 34229 89
imp 34199 3679
all 34231
all 34232
= 254 34205
imp 34234 89
all 34235
imp 34236 89
+ 34210 142
= 17 34238
imp 34239 89
all 34240
imp 34241 89
imp 34242 89
imp 34237 34243
imp 34244 89
imp 34245 89
imp 34233 34246
imp 34247 89
imp 34248 89
imp 387 34249
imp 34250 89
imp 34251 89
all 34252
imp 34253 89
imp 34254 89
all 34255
imp 34256 89
imp 34199 467
all 34258
all 34259
= 416 34205
imp 34261 89
all 34262
imp 34263 89
+ 34210 127
= 17 34265
imp 34266 89
all 34267
imp 34268 89
imp 34269 89
imp 34264 34270
imp 34271 89
imp 34272 89
imp 34260 34273
imp 34274 89
imp 34275 89
imp 387 34276
imp 34277 89
imp 34278 89
all 34279
imp 34280 89
imp 34281 89
all 34282
imp 34283 89
= 9218 1
imp 34285 89
imp 34284 34286
imp 34257 34287
imp 34230 34288
imp 446 34289
imp 3575 34290
imp 3584 34291
all 34292
imp 7198 89
v n22
= 184 34295
imp 34296 89
all 34297
imp 34298 89
imp 34299 4323
all 34300
all 34301
s 34098
* 34303 5
s 34304
= 471 34305
imp 34306 89
all 34307
imp 34308 89
* 1 34305
+ 34310 255
= 17 34311
imp 34312 89
all 34313
imp 34314 89
imp 34315 89
imp 34309 34316
imp 34317 89
imp 34318 89
imp 34302 34319
imp 34320 89
imp 34321 89
imp 387 34322
imp 34323 89
imp 34324 89
all 34325
imp 34326 89
imp 34327 89
all 34328
imp 34329 89
imp 34299 4175
all 34331
all 34332
= 254 34305
imp 34334 89
all 34335
imp 34336 89
+ 34310 142
= 17 34338
imp 34339 89
all 34340
imp 34341 89
imp 34342 89
imp 34337 34343
imp 34344 89
imp 34345 89
imp 34333 34346
imp 34347 89
imp 34348 89
imp 387 34349
imp 34350 89
imp 34351 89
all 34352
imp 34353 89
imp 34354 89
all 34355
imp 34356 89
imp 34299 3679
all 34358
all 34359
= 416 34305
imp 34361 89
all 34362
imp 34363 89
+ 34310 127
= 17 34365
imp 34366 89
all 34367
imp 34368 89
imp 34369 89
imp 34364 34370
imp 34371 89
imp 34372 89
imp 34360 34373
imp 34374 89
imp 34375 89
imp 387 34376
imp 34377 89
imp 34378 89
all 34379
imp 34380 89
imp 34381 89
all 34382
imp 34383 89
imp 34384 572
imp 34357 34385
imp 34330 34386
imp 3575 34387
imp 3584 34388
imp 34294 34389
all 34390
all 34391
= 496 0
imp 34393 89
v n23
= 184 34395
imp 34396 89
all 34397
imp 34398 89
imp 34399 4596
all 34400
all 34401
s 34195
* 34403 5
s 34404
= 471 34405
imp 34406 89
all 34407
imp 34408 89
* 1 34405
+ 34410 255
= 17 34411
imp 34412 89
all 34413
imp 34414 89
imp 34415 89
imp 34409 34416
imp 34417 89
imp 34418 89
imp 34402 34419
imp 34420 89
imp 34421 89
imp 387 34422
imp 34423 89
imp 34424 89
all 34425
imp 34426 89
imp 34427 89
all 34428
imp 34429 89
imp 34399 4323
all 34431
all 34432
= 254 34405
imp 34434 89
all 34435
imp 34436 89
+ 34410 142
= 17 34438
imp 34439 89
all 34440
imp 34441 89
imp 34442 89
imp 34437 34443
imp 34444 89
imp 34445 89
imp 34433 34446
imp 34447 89
imp 34448 89
imp 387 34449
imp 34450 89
imp 34451 89
all 34452
imp 34453 89
imp 34454 89
all 34455
imp 34456 89
imp 34399 556
all 34458
all 34459
= 416 34405
imp 34461 89
all 34462
imp 34463 89
+ 34410 127
= 17 34465
imp 34466 89
all 34467
imp 34468 89
imp 34469 89
imp 34464 34470
imp 34471 89
imp 34472 89
imp 34460 34473
imp 34474 89
imp 34475 89
imp 387 34476
imp 34477 89
imp 34478 89
all 34479
imp 34480 89
imp 34481 89
all 34482
imp 34483 89
imp 34484 572
imp 34457 34485
imp 34430 34486
imp 450 34487
imp 34294 34488
imp 34394 34489
all 34490
all 34491
all 34492
= 451 0
imp 34494 89
v n24
= 184 34496
imp 34497 89
all 34498
imp 34499 89
* 5 33929
s 34501
+ 34502 1
= 34503 398
imp 34504 89
all 34505
imp 34506 89
+ 403 34501
= 142 34508
imp 34509 89
all 34510
imp 34511 89
imp 34512 89
imp 34507 34513
imp 34514 89
imp 322 34515
imp 34500 34516
all 34517
all 34518
s 34295
* 34520 5
s 34521
= 471 34522
imp 34523 89
all 34524
imp 34525 89
* 1 34522
+ 34527 255
= 17 34528
imp 34529 89
all 34530
imp 34531 89
imp 34532 89
imp 34526 34533
imp 34534 89
imp 34535 89
imp 34519 34536
imp 34537 89
imp 34538 89
imp 387 34539
imp 34540 89
imp 34541 89
all 34542
imp 34543 89
imp 34544 89
all 34545
imp 34546 89
imp 34500 512
all 34548
all 34549
= 254 34522
imp 34551 89
all 34552
imp 34553 89
+ 34527 142
= 17 34555
imp 34556 89
all 34557
imp 34558 89
imp 34559 89
imp 34554 34560
imp 34561 89
imp 34562 89
imp 34550 34563
imp 34564 89
imp 34565 89
imp 387 34566
imp 34567 89
imp 34568 89
all 34569
imp 34570 89
imp 34571 89
all 34572
imp 34573 89
imp 34500 556
all 34575
all 34576
= 416 34522
imp 34578 89
all 34579
imp 34580 89
+ 34527 127
= 17 34582
imp 34583 89
all 34584
imp 34585 89
imp 34586 89
imp 34581 34587
imp 34588 89
imp 34589 89
imp 34577 34590
imp 34591 89
imp 34592 89
imp 387 34593
imp 34594 89
imp 34595 89
all 34596
imp 34597 89
imp 34598 89
all 34599
imp 34600 89
imp 34601 572
imp 34574 34602
imp 34547 34603
imp 450 34604
imp 448 34605
imp 34495 34606
all 34607
all 34608
all 34609
all 34610
v n25
= 184 34612
imp 34613 89
all 34614
imp 34615 89
imp 34616 467
all 34617
all 34618
s 34395
* 34620 5
s 34621
= 471 34622
imp 34623 89
all 34624
imp 34625 89
* 1 34622
+ 34627 255
= 17 34628
imp 34629 89
all 34630
imp 34631 89
imp 34632 89
imp 34626 34633
imp 34634 89
imp 34635 89
imp 34619 34636
imp 34637 89
imp 34638 89
imp 387 34639
imp 34640 89
imp 34641 89
all 34642
imp 34643 89
imp 34644 89
all 34645
imp 34646 89
imp 34616 512
all 34648
all 34649
= 254 34622
imp 34651 89
all 34652
imp 34653 89
+ 34627 142
= 17 34655
imp 34656 89
all 34657
imp 34658 89
imp 34659 89
imp 34654 34660
imp 34661 89
imp 34662 89
imp 34650 34663
imp 34664 89
imp 34665 89
imp 387 34666
imp 34667 89
imp 34668 89
all 34669
imp 34670 89
imp 34671 89
all 34672
imp 34673 89
imp 34616 556
all 34675
all 34676
= 416 34622
imp 34678 89
all 34679
imp 34680 89
+ 34627 127
= 17 34682
imp 34683 89
all 34684
imp 34685 89
imp 34686 89
imp 34681 34687
imp 34688 89
imp 34689 89
imp 34677 34690
imp 34691 89
imp 34692 89
imp 387 34693
imp 34694 89
imp 34695 89
all 34696
imp 34697 89
imp 34698 89
all 34699
imp 34700 89
imp 34701 572
imp 34674 34702
imp 34647 34703
imp 450 34704
imp 448 34705
imp 446 34706
all 34707
all 34708
all 34709
all 34710
all 34711
spec 34712 255 3486
spec 34611 142 34713
spec 34493 127 34714
spec 34392 17 34715
spec 34293 5 34716
spec 34194 1 34717
spec 6181 255 6182
* 5 33973
s 34720
+ 34721 1
= 34722 398
imp 34723 89
all 34724
imp 34725 89
+ 403 34720
= 142 34727
imp 34728 89
all 34729
imp 34730 89
imp 34731 89
imp 34726 34732
imp 34733 89
imp 322 34734
imp 33925 34735
all 34736
all 34737
+ 6998 1
= 34739 33932
imp 34740 89
all 34741
imp 34742 89
+ 33937 540
= 17 34744
imp 34745 89
all 34746
imp 34747 89
imp 34748 89
imp 34743 34749
imp 34750 89
imp 34751 89
imp 34738 34752
imp 34753 89
imp 34754 89
imp 387 34755
imp 34756 89
imp 34757 89
all 34758
imp 34759 89
imp 34760 89
all 34761
imp 34762 89
* 5 33921
s 34764
+ 34765 1
= 34766 398
imp 34767 89
all 34768
imp 34769 89
+ 403 34764
= 142 34771
imp 34772 89
all 34773
imp 34774 89
imp 34775 89
imp 34770 34776
imp 34777 89
imp 322 34778
imp 33969 34779
all 34780
all 34781
imp 34782 33990
imp 34783 89
imp 34784 89
imp 387 34785
imp 34786 89
imp 34787 89
all 34788
imp 34789 89
imp 34790 89
all 34791
imp 34792 89
imp 34793 598
* 5 33965
s 34795
+ 34796 1
= 34797 398
imp 34798 89
all 34799
imp 34800 89
+ 403 34795
= 142 34802
imp 34803 89
all 34804
imp 34805 89
imp 34806 89
imp 34801 34807
imp 34808 89
imp 322 34809
imp 925 34810
all 34811
all 34812
imp 34813 1017
imp 34814 89
imp 34815 89
imp 387 34816
imp 34817 89
imp 34818 89
all 34819
imp 34820 89
imp 34821 89
all 34822
imp 34823 89
imp 34824 598
all 34825
= 585 1572
imp 34827 89
all 34828
imp 34829 89
spec 1431 1674 3486
= 0 1674
imp 34832 89
= 2 1572
imp 34834 89
all 34835
imp 34836 89
spec 7068 1674 7069
spec 112 1674 3486
mp 34837 34838 34839
= 1674 0
subst 206 0 1674 3486 7074
mp 34841 3486 34842
intro 34843
mp 34833 34840 34844
mp 34830 34831 34845
spec 34826 1572 34846
spec 34794 255 34847
mp 34763 34848 3486
mp 7040 34719 34849
subst 6945 255 0 3486 6947
mp 5418 34850 34851
intro 34852
mp 446 34718 34853
imp 33925 34516
all 34855
all 34856
= 20633 33932
imp 34858 89
all 34859
imp 34860 89
+ 33937 836
= 17 34862
imp 34863 89
all 34864
imp 34865 89
imp 34866 89
imp 34861 34867
imp 34868 89
imp 34869 89
imp 34857 34870
imp 34871 89
imp 34872 89
imp 387 34873
imp 34874 89
imp 34875 89
all 34876
imp 34877 89
imp 34878 89
all 34879
imp 34880 89
imp 33969 34735
all 34882
all 34883
imp 34884 33990
imp 34885 89
imp 34886 89
imp 387 34887
imp 34888 89
imp 34889 89
all 34890
imp 34891 89
imp 34892 89
all 34893
imp 34894 89
imp 34895 598
imp 925 34779
all 34897
all 34898
imp 34899 1017
imp 34900 89
imp 34901 89
imp 387 34902
imp 34903 89
imp 34904 89
all 34905
imp 34906 89
imp 34907 89
all 34908
imp 34909 89
imp 34910 598
all 34911
spec 1431 451 3486
= 0 451
imp 34914 89
= 2 1674
imp 34916 89
all 34917
imp 34918 89
spec 7068 451 7069
spec 112 451 3486
mp 34919 34920 34921
subst 206 0 451 3486 7074
mp 34494 3486 34923
intro 34924
mp 34915 34922 34925
mp 7177 34913 34926
spec 34912 1572 34927
spec 34896 142 34928
mp 34881 34929 3486
mp 2402 19594 34930
mp 5287 34931 19613
intro 34932
mp 448 34854 34933
imp 33925 4596
all 34935
all 34936
= 4240 33932
imp 34938 89
all 34939
imp 34940 89
+ 33937 392
= 17 34942
imp 34943 89
all 34944
imp 34945 89
imp 34946 89
imp 34941 34947
imp 34948 89
imp 34949 89
imp 34937 34950
imp 34951 89
imp 34952 89
imp 387 34953
imp 34954 89
imp 34955 89
all 34956
imp 34957 89
imp 34958 89
all 34959
imp 34960 89
imp 33969 34516
all 34962
all 34963
imp 34964 33990
imp 34965 89
imp 34966 89
imp 387 34967
imp 34968 89
imp 34969 89
all 34970
imp 34971 89
imp 34972 89
all 34973
imp 34974 89
imp 34975 598
imp 925 34735
all 34977
all 34978
imp 34979 1017
imp 34980 89
imp 34981 89
imp 387 34982
imp 34983 89
imp 34984 89
all 34985
imp 34986 89
imp 34987 89
all 34988
imp 34989 89
imp 34990 598
all 34991
spec 1431 496 3486
= 0 496
imp 34994 89
= 2 451
imp 34996 89
all 34997
imp 34998 89
spec 7068 496 7069
spec 112 496 3486
mp 34999 35000 35001
subst 206 0 496 3486 7074
mp 34393 3486 35003
intro 35004
mp 34995 35002 35005
mp 7164 34993 35006
spec 34992 1572 35007
spec 34976 127 35008
mp 34961 35009 3486
mp 697 19501 35010
mp 3153 35011 19509
intro 35012
mp 450 34934 35013
mp 34097 35014 3486
mp 34070 35015 3486
mp 34040 35016 3486
+ 540 836
+ 496 540
= 35019 1
imp 33969 4596
all 35021
all 35022
imp 35023 33990
imp 35024 89
imp 35025 89
imp 387 35026
imp 35027 89
imp 35028 89
all 35029
imp 35030 89
imp 35031 89
all 35032
imp 35033 89
= 6963 33976
imp 35035 89
all 35036
imp 35037 89
+ 33981 496
= 17 35039
imp 35040 89
all 35041
imp 35042 89
imp 35043 89
imp 35038 35044
imp 35045 89
imp 35046 89
imp 35023 35047
imp 35048 89
imp 35049 89
imp 387 35050
imp 35051 89
imp 35052 89
all 35053
imp 35054 89
imp 35055 89
all 35056
imp 35057 89
imp 34009 34516
all 35059
all 35060
= 6976 34015
imp 35062 89
all 35063
imp 35064 89
+ 34020 451
= 17 35066
imp 35067 89
all 35068
imp 35069 89
imp 35070 89
imp 35065 35071
imp 35072 89
imp 35073 89
imp 35061 35074
imp 35075 89
imp 35076 89
imp 387 35077
imp 35078 89
imp 35079 89
all 35080
imp 35081 89
imp 35082 89
all 35083
imp 35084 89
imp 35061 34029
imp 35086 89
imp 35087 89
imp 387 35088
imp 35089 89
imp 35090 89
all 35091
imp 35092 89
imp 35093 89
all 35094
imp 35095 89
imp 35096 7390
imp 35085 35097
imp 34102 34735
all 35099
all 35100
= 254 34108
imp 35102 89
all 35103
imp 35104 89
+ 34113 142
= 17 35106
imp 35107 89
all 35108
imp 35109 89
imp 35110 89
imp 35105 35111
imp 35112 89
imp 35113 89
imp 35101 35114
imp 35115 89
imp 35116 89
imp 387 35117
imp 35118 89
imp 35119 89
all 35120
imp 35121 89
imp 35122 89
all 35123
imp 35124 89
imp 35101 34176
imp 35126 89
imp 35127 89
imp 387 35128
imp 35129 89
imp 35130 89
all 35131
imp 35132 89
imp 35133 89
all 35134
imp 35135 89
imp 35136 119
imp 35125 35137
all 35138
imp 1385 34779
all 35140
all 35141
imp 35142 1445
imp 35143 89
imp 35144 89
imp 387 35145
imp 35146 89
imp 35147 89
all 35148
imp 35149 89
imp 35150 89
all 35151
imp 35152 89
imp 35142 1404
imp 35154 89
imp 35155 89
imp 387 35156
imp 35157 89
imp 35158 89
all 35159
imp 35160 89
imp 35161 89
all 35162
imp 35163 89
imp 35164 119
imp 35153 35165
all 35166
all 35167
spec 1461 496 3486
spec 35168 4307 35169
spec 35139 392 35170
spec 35098 1 35171
mp 35058 35172 3486
imp 829 34516
all 35174
all 35175
= 254 3720
imp 35177 89
all 35178
imp 35179 89
+ 3725 142
= 17 35181
imp 35182 89
all 35183
imp 35184 89
imp 35185 89
imp 35180 35186
imp 35187 89
imp 35188 89
imp 35176 35189
imp 35190 89
imp 35191 89
imp 387 35192
imp 35193 89
imp 35194 89
all 35195
imp 35196 89
imp 35197 89
all 35198
imp 35199 89
* 1572 4580
* 4307 33929
= 35202 1
* 4580 1572
* 33929 4307
= 1 35205
* 33929 1
* 1 33929
= 35207 35208
spec 66 4580 3486
spec 35209 1572 35210
refl 35204
law 35212
subst 35206 35204 35201 35211 35213
subst 35203 35204 4307 3486 35214
* 33965 34098
= 184 35216
imp 35217 89
all 35218
imp 35219 89
imp 35220 34516
all 35221
all 35222
* 33973 33965
s 35224
* 35225 5
s 35226
= 416 35227
imp 35228 89
all 35229
imp 35230 89
* 1 35227
+ 35232 127
= 17 35233
imp 35234 89
all 35235
imp 35236 89
imp 35237 89
imp 35231 35238
imp 35239 89
imp 35240 89
imp 35223 35241
imp 35242 89
imp 35243 89
imp 387 35244
imp 35245 89
imp 35246 89
all 35247
imp 35248 89
imp 35249 89
all 35250
imp 35251 89
imp 34187 35252
* 34005 392
= 184 35254
imp 35255 89
all 35256
imp 35257 89
imp 35258 34735
all 35259
all 35260
* 33921 142
s 35262
* 35263 5
s 35264
= 416 35265
imp 35266 89
all 35267
imp 35268 89
* 1 35265
+ 35270 127
= 17 35271
imp 35272 89
all 35273
imp 35274 89
imp 35275 89
imp 35269 35276
imp 35277 89
imp 35278 89
imp 35261 35279
imp 35280 89
imp 35281 89
imp 387 35282
imp 35283 89
imp 35284 89
all 35285
imp 35286 89
imp 35287 89
all 35288
imp 35289 89
imp 4159 35290
all 35291
* 34098 392
= 184 35293
imp 35294 89
all 35295
imp 35296 89
imp 35297 34779
all 35298
all 35299
* 33965 142
s 35301
* 35302 5
s 35303
= 416 35304
imp 35305 89
all 35306
imp 35307 89
* 1 35304
+ 35309 127
= 17 35310
imp 35311 89
all 35312
imp 35313 89
imp 35314 89
imp 35308 35315
imp 35316 89
imp 35317 89
imp 35300 35318
imp 35319 89
imp 35320 89
imp 387 35321
imp 35322 89
imp 35323 89
all 35324
imp 35325 89
imp 35326 89
all 35327
imp 35328 89
imp 1028 35329
all 35330
all 35331
imp 34975 35332
imp 1528 34810
all 35334
all 35335
imp 35336 1549
imp 35337 89
imp 35338 89
imp 387 35339
imp 35340 89
imp 35341 89
all 35342
imp 35343 89
imp 35344 89
all 35345
imp 35346 89
imp 1028 35347
all 35348
all 35349
imp 34990 35350
all 35351
spec 1566 496 3486
spec 35352 1572 35353
spec 35333 127 35354
mp 34961 35355 3486
spec 35292 4580 35356
spec 35253 1 35357
mp 34040 35358 3486
subst 35200 35201 4307 35215 35359
mp 35034 35173 35360
subst 35020 392 1 35361 3486
= 42 35019
= 471 33976
imp 35364 89
all 35365
imp 35366 89
+ 33981 255
= 17 35368
imp 35369 89
all 35370
imp 35371 89
imp 35372 89
imp 35367 35373
imp 35374 89
imp 35375 89
imp 34884 35376
imp 35377 89
imp 35378 89
imp 387 35379
imp 35380 89
imp 35381 89
all 35382
imp 35383 89
imp 35384 89
all 35385
imp 35386 89
= 7115 33976
imp 35388 89
all 35389
imp 35390 89
+ 33981 1674
= 17 35392
imp 35393 89
all 35394
imp 35395 89
imp 35396 89
imp 35391 35397
imp 35398 89
imp 35399 89
imp 34884 35400
imp 35401 89
imp 35402 89
imp 387 35403
imp 35404 89
imp 35405 89
all 35406
imp 35407 89
imp 35408 89
all 35409
imp 35410 89
imp 34009 34779
all 35412
all 35413
+ 33890 1
= 35415 34015
imp 35416 89
all 35417
imp 35418 89
+ 34020 1572
= 17 35420
imp 35421 89
all 35422
imp 35423 89
imp 35424 89
imp 35419 35425
imp 35426 89
imp 35427 89
imp 35414 35428
imp 35429 89
imp 35430 89
imp 387 35431
imp 35432 89
imp 35433 89
all 35434
imp 35435 89
imp 35436 89
all 35437
imp 35438 89
imp 35414 34029
imp 35440 89
imp 35441 89
imp 387 35442
imp 35443 89
imp 35444 89
all 35445
imp 35446 89
imp 35447 89
all 35448
imp 35449 89
imp 35450 13640
imp 35439 35451
imp 34102 34810
all 35453
all 35454
imp 35455 35114
imp 35456 89
imp 35457 89
imp 387 35458
imp 35459 89
imp 35460 89
all 35461
imp 35462 89
imp 35463 89
all 35464
imp 35465 89
imp 35455 34176
imp 35467 89
imp 35468 89
imp 387 35469
imp 35470 89
imp 35471 89
all 35472
imp 35473 89
imp 35474 89
all 35475
imp 35476 89
imp 35477 119
imp 35466 35478
all 35479
* 5 34005
s 35481
+ 35482 1
= 35483 398
imp 35484 89
all 35485
imp 35486 89
+ 403 35481
= 142 35488
imp 35489 89
all 35490
imp 35491 89
imp 35492 89
imp 35487 35493
imp 35494 89
imp 322 35495
imp 1385 35496
all 35497
all 35498
imp 35499 1445
imp 35500 89
imp 35501 89
imp 387 35502
imp 35503 89
imp 35504 89
all 35505
imp 35506 89
imp 35507 89
all 35508
imp 35509 89
imp 35499 1404
imp 35511 89
imp 35512 89
imp 387 35513
imp 35514 89
imp 35515 89
all 35516
imp 35517 89
imp 35518 89
all 35519
imp 35520 89
imp 35521 119
imp 35510 35522
all 35523
all 35524
spec 1461 1674 3486
spec 35525 4307 35526
spec 35480 540 35527
spec 35452 17 35528
mp 35411 35529 3486
imp 829 34779
all 35531
all 35532
= 4240 3720
imp 35534 89
all 35535
imp 35536 89
+ 3725 392
= 17 35538
imp 35539 89
all 35540
imp 35541 89
imp 35542 89
imp 35537 35543
imp 35544 89
imp 35545 89
imp 35533 35546
imp 35547 89
imp 35548 89
imp 387 35549
imp 35550 89
imp 35551 89
all 35552
imp 35553 89
imp 35554 89
all 35555
imp 35556 89
imp 34105 34176
imp 35558 89
imp 35559 89
imp 387 35560
imp 35561 89
imp 35562 89
all 35563
imp 35564 89
imp 35565 89
all 35566
imp 35567 89
imp 35220 34779
all 35569
all 35570
imp 35571 35241
imp 35572 89
imp 35573 89
imp 387 35574
imp 35575 89
imp 35576 89
all 35577
imp 35578 89
imp 35579 89
all 35580
imp 35581 89
imp 35568 35582
imp 35258 34810
all 35584
all 35585
imp 35586 35279
imp 35587 89
imp 35588 89
imp 387 35589
imp 35590 89
imp 35591 89
all 35592
imp 35593 89
imp 35594 89
all 35595
imp 35596 89
imp 4579 35597
all 35598
imp 35297 35496
all 35600
all 35601
imp 35602 35318
imp 35603 89
imp 35604 89
imp 387 35605
imp 35606 89
imp 35607 89
all 35608
imp 35609 89
imp 35610 89
all 35611
imp 35612 89
imp 1028 35613
all 35614
all 35615
imp 34793 35616
* 5 34098
s 35618
+ 35619 1
= 35620 398
imp 35621 89
all 35622
imp 35623 89
+ 403 35618
= 142 35625
imp 35626 89
all 35627
imp 35628 89
imp 35629 89
imp 35624 35630
imp 35631 89
imp 322 35632
imp 1528 35633
all 35634
all 35635
imp 35636 1549
imp 35637 89
imp 35638 89
imp 387 35639
imp 35640 89
imp 35641 89
all 35642
imp 35643 89
imp 35644 89
all 35645
imp 35646 89
imp 1028 35647
all 35648
all 35649
imp 34824 35650
all 35651
spec 1566 1674 3486
spec 35652 1572 35653
spec 35617 255 35654
mp 34763 35655 3486
spec 35599 4580 35656
spec 35583 17 35657
mp 34097 35658 3486
subst 35557 35201 4307 35215 35659
mp 35387 35530 35660
subst 6564 540 17 35661 6566
subst 2079 17 540 35662 4628
= 7130 35019
= 254 33976
imp 35665 89
all 35666
imp 35667 89
+ 33981 142
= 17 35669
imp 35670 89
all 35671
imp 35672 89
imp 35673 89
imp 35668 35674
imp 35675 89
imp 35676 89
imp 34964 35677
imp 35678 89
imp 35679 89
imp 387 35680
imp 35681 89
imp 35682 89
all 35683
imp 35684 89
imp 35685 89
all 35686
imp 35687 89
= 6976 33976
imp 35689 89
all 35690
imp 35691 89
+ 33981 451
= 17 35693
imp 35694 89
all 35695
imp 35696 89
imp 35697 89
imp 35692 35698
imp 35699 89
imp 35700 89
imp 34964 35701
imp 35702 89
imp 35703 89
imp 387 35704
imp 35705 89
imp 35706 89
all 35707
imp 35708 89
imp 35709 89
all 35710
imp 35711 89
imp 34009 34735
all 35713
all 35714
= 7115 34015
imp 35716 89
all 35717
imp 35718 89
+ 34020 1674
= 17 35720
imp 35721 89
all 35722
imp 35723 89
imp 35724 89
imp 35719 35725
imp 35726 89
imp 35727 89
imp 35715 35728
imp 35729 89
imp 35730 89
imp 387 35731
imp 35732 89
imp 35733 89
all 35734
imp 35735 89
imp 35736 89
all 35737
imp 35738 89
imp 35715 34029
imp 35740 89
imp 35741 89
imp 387 35742
imp 35743 89
imp 35744 89
all 35745
imp 35746 89
imp 35747 89
all 35748
imp 35749 89
= 540 1
imp 35750 35751
imp 35739 35752
imp 34102 34779
all 35754
all 35755
imp 35756 35114
imp 35757 89
imp 35758 89
imp 387 35759
imp 35760 89
imp 35761 89
all 35762
imp 35763 89
imp 35764 89
all 35765
imp 35766 89
imp 35756 34176
imp 35768 89
imp 35769 89
imp 387 35770
imp 35771 89
imp 35772 89
all 35773
imp 35774 89
imp 35775 89
all 35776
imp 35777 89
imp 35778 119
imp 35767 35779
all 35780
imp 1385 34810
all 35782
all 35783
imp 35784 1445
imp 35785 89
imp 35786 89
imp 387 35787
imp 35788 89
imp 35789 89
all 35790
imp 35791 89
imp 35792 89
all 35793
imp 35794 89
imp 35784 1404
imp 35796 89
imp 35797 89
imp 387 35798
imp 35799 89
imp 35800 89
all 35801
imp 35802 89
imp 35803 89
all 35804
imp 35805 89
imp 35806 119
imp 35795 35807
all 35808
all 35809
spec 1461 451 3486
spec 35810 4307 35811
spec 35781 836 35812
spec 35753 5 35813
mp 35712 35814 3486
imp 829 34735
all 35816
all 35817
= 471 3720
imp 35819 89
all 35820
imp 35821 89
+ 3725 255
= 17 35823
imp 35824 89
all 35825
imp 35826 89
imp 35827 89
imp 35822 35828
imp 35829 89
imp 35830 89
imp 35818 35831
imp 35832 89
imp 35833 89
imp 387 35834
imp 35835 89
imp 35836 89
all 35837
imp 35838 89
imp 35839 89
all 35840
imp 35841 89
imp 34136 34176
imp 35843 89
imp 35844 89
imp 387 35845
imp 35846 89
imp 35847 89
all 35848
imp 35849 89
imp 35850 89
all 35851
imp 35852 89
imp 35220 34735
all 35854
all 35855
imp 35856 35241
imp 35857 89
imp 35858 89
imp 387 35859
imp 35860 89
imp 35861 89
all 35862
imp 35863 89
imp 35864 89
all 35865
imp 35866 89
imp 35853 35867
imp 35258 34779
all 35869
all 35870
imp 35871 35279
imp 35872 89
imp 35873 89
imp 387 35874
imp 35875 89
imp 35876 89
all 35877
imp 35878 89
imp 35879 89
all 35880
imp 35881 89
imp 4856 35882
all 35883
imp 35297 34810
all 35885
all 35886
imp 35887 35318
imp 35888 89
imp 35889 89
imp 387 35890
imp 35891 89
imp 35892 89
all 35893
imp 35894 89
imp 35895 89
all 35896
imp 35897 89
imp 1028 35898
all 35899
all 35900
imp 34895 35901
imp 1528 35496
all 35903
all 35904
imp 35905 1549
imp 35906 89
imp 35907 89
imp 387 35908
imp 35909 89
imp 35910 89
all 35911
imp 35912 89
imp 35913 89
all 35914
imp 35915 89
imp 1028 35916
all 35917
all 35918
imp 34910 35919
all 35920
spec 1566 451 3486
spec 35921 1572 35922
spec 35902 142 35923
mp 34881 35924 3486
spec 35884 4580 35925
spec 35868 5 35926
mp 34070 35927 3486
subst 35842 35201 4307 35215 35928
mp 35688 35815 35929
subst 7682 836 5 35930 13483
subst 1998 5 836 35931 4888
refl 35018
law 35933
subst 35664 836 5 35932 35934
subst 35363 540 17 35663 35935
subst 3599 35018 1 35362 35936
mp 571 35017 35937
mp 89 3486 35938
intro 35939
gen 35940
mp 34042 34043 35941
intro 35942
dne 35943
mp 89 3486 35944
intro 35945
gen 35946
mp 34003 34004 35947
intro 35948
dne 35949
mp 89 3486 35950
intro 35951
gen 35952
mp 33959 33964 35953
intro 35954
dne 35955
mp 89 3486 35956
intro 35957
gen 35958
mp 33919 33920 35959
intro 35960
dne 35961
mp 89 3486 35962
intro 35963
gen 35964
mp 33881 33882 35965
intro 35966
dne 35967
mp 89 3486 35968
intro 35969
gen 35970
mp 33840 33845 35971
intro 35972
dne 35973
intro 35974
intro 35975
intro 35976
intro 35977
intro 35978
intro 35979
intro 35980
gen 35981
gen 35982
gen 35983
gen 35984
gen 35985
gen 35986
mp 1673 3486 35987
intro 35988
gen 35989
mp 1570 3486 35990
intro 35991
dne 35992
intro 35993
intro 35994
gen 35995
gen 35996
mp 1779 33824 35997
intro 35998
* 540 1029
= 184 36000
imp 36001 89
all 36002
imp 36003 89
imp 36004 512
all 36005
all 36006
* 392 253
s 36008
* 36009 5
s 36010
= 416 36011
imp 36012 89
all 36013
imp 36014 89
* 1 36011
+ 36016 127
= 17 36017
imp 36018 89
all 36019
imp 36020 89
imp 36021 89
imp 36015 36022
imp 36023 89
imp 36024 89
imp 36007 36025
imp 36026 89
imp 36027 89
imp 387 36028
imp 36029 89
imp 36030 89
all 36031
imp 36032 89
imp 36033 89
all 36034
imp 36035 89
imp 1381 36036
all 36037
imp 1562 36038
all 36039
* 836 0
= 184 36041
imp 36042 89
all 36043
imp 36044 89
imp 36045 556
all 36046
all 36047
* 255 0
s 36049
* 36050 5
s 36051
= 416 36052
imp 36053 89
all 36054
imp 36055 89
* 1 36052
+ 36057 127
= 17 36058
imp 36059 89
all 36060
imp 36061 89
imp 36062 89
imp 36056 36063
imp 36064 89
imp 36065 89
imp 36048 36066
imp 36067 89
imp 36068 89
imp 387 36069
imp 36070 89
imp 36071 89
all 36072
imp 36073 89
imp 36074 89
all 36075
imp 36076 89
imp 440 36077
all 36078
ind 1562
* 540 0
= 184 36081
imp 36082 89
all 36083
imp 36084 89
imp 36085 512
all 36086
all 36087
* 392 0
s 36089
* 36090 5
s 36091
= 416 36092
imp 36093 89
all 36094
imp 36095 89
* 1 36092
+ 36097 127
= 17 36098
imp 36099 89
all 36100
imp 36101 89
imp 36102 89
imp 36096 36103
imp 36104 89
imp 36105 89
imp 36088 36106
imp 36107 89
imp 36108 89
imp 387 36109
imp 36110 89
imp 36111 89
all 36112
imp 36113 89
imp 36114 89
all 36115
imp 36116 89
imp 391 1013
all 36118
all 36119
imp 36120 429
imp 36121 89
imp 36122 89
imp 387 36123
imp 36124 89
imp 36125 89
all 36126
imp 36127 89
imp 36128 89
all 36129
imp 36130 89
imp 36131 441
spec 443 5 3486
spec 36132 1 36133
mp 440 36134 3486
subst 1785 1 51 36135 7335
= 372 3720
imp 36137 89
all 36138
imp 36139 89
+ 3725 51
= 17 36141
imp 36142 89
all 36143
imp 36144 89
imp 36145 89
imp 36140 36146
imp 36147 89
imp 36148 89
imp 3716 36149
imp 36150 89
imp 36151 89
imp 387 36152
imp 36153 89
imp 36154 89
all 36155
imp 36156 89
imp 36157 89
all 36158
imp 36159 89
= 1 19285
subst 36161 7456 0 25088 25091
spec 1102 127 3486
subst 36160 0 7456 36162 36163
subst 36117 51 1 36136 36164
intro 36165
gen 36166
mp 36079 36080 36167
= 184 20632
imp 36169 89
all 36170
imp 36171 89
imp 36172 556
all 36173
all 36174
s 256
* 36176 5
s 36177
= 416 36178
imp 36179 89
all 36180
imp 36181 89
* 1 36178
+ 36183 127
= 17 36184
imp 36185 89
all 36186
imp 36187 89
imp 36188 89
imp 36182 36189
imp 36190 89
imp 36191 89
imp 36175 36192
imp 36193 89
imp 36194 89
imp 387 36195
imp 36196 89
imp 36197 89
all 36198
imp 36199 89
imp 36200 89
all 36201
imp 36202 89
= 184 540
imp 36204 89
all 36205
imp 36206 89
imp 36207 512
all 36208
all 36209
* 1029 5
s 36211
= 416 36212
imp 36213 89
all 36214
imp 36215 89
* 1 36212
+ 36217 127
= 17 36218
imp 36219 89
all 36220
imp 36221 89
imp 36222 89
imp 36216 36223
imp 36224 89
imp 36225 89
imp 36210 36226
imp 36227 89
imp 36228 89
imp 387 36229
imp 36230 89
imp 36231 89
all 36232
imp 36233 89
imp 36234 89
all 36235
imp 36236 89
= 5 9202
imp 36238 89
imp 36237 36239
imp 36240 89
imp 36241 89
all 36242
imp 36243 89
imp 36203 36244
imp 1033 512
all 36246
all 36247
imp 36248 1370
imp 36249 89
imp 36250 89
imp 387 36251
imp 36252 89
imp 36253 89
all 36254
imp 36255 89
imp 36256 89
all 36257
imp 36258 89
imp 1385 467
all 36260
all 36261
imp 36262 1404
imp 36263 89
imp 36264 89
imp 387 36265
imp 36266 89
imp 36267 89
all 36268
imp 36269 89
imp 36270 89
all 36271
imp 36272 89
= 5 13458
imp 36274 89
imp 36273 36275
imp 36276 89
imp 36277 89
all 36278
imp 36279 89
imp 36259 36280
all 36281
spec 1426 17 3486
spec 36282 5 36283
spec 36245 1 36284
mp 1381 36285 3486
* 496 20632
= 184 36287
imp 36288 89
all 36289
imp 36290 89
imp 36291 467
all 36292
all 36293
* 836 256
s 36295
* 36296 5
s 36297
= 254 36298
imp 36299 89
all 36300
imp 36301 89
* 1 36298
+ 36303 142
= 17 36304
imp 36305 89
all 36306
imp 36307 89
imp 36308 89
imp 36302 36309
imp 36310 89
imp 36311 89
imp 36294 36312
imp 36313 89
imp 36314 89
imp 387 36315
imp 36316 89
imp 36317 89
all 36318
imp 36319 89
imp 36320 89
all 36321
imp 36322 89
* 451 6998
= 184 36324
imp 36325 89
all 36326
imp 36327 89
imp 36328 3679
all 36329
all 36330
s 36000
* 36332 5
s 36333
= 416 36334
imp 36335 89
all 36336
imp 36337 89
* 1 36334
+ 36339 127
= 17 36340
imp 36341 89
all 36342
imp 36343 89
imp 36344 89
imp 36338 36345
imp 36346 89
imp 36347 89
imp 36331 36348
imp 36349 89
imp 36350 89
imp 387 36351
imp 36352 89
imp 36353 89
all 36354
imp 36355 89
imp 36356 89
all 36357
imp 36358 89
subst 1998 5 1416 3486 4888
s 6294
+ 36361 1
= 36362 3720
imp 36363 89
all 36364
imp 36365 89
+ 3725 6294
= 17 36367
imp 36368 89
all 36369
imp 36370 89
imp 36371 89
imp 36366 36372
imp 36373 89
imp 36374 89
imp 4360 36375
imp 36376 89
imp 36377 89
imp 387 36378
imp 36379 89
imp 36380 89
all 36381
imp 36382 89
imp 36383 89
all 36384
imp 36385 89
+ 161 142
* 142 183
+ 1485 255
= 36389 1
+ 2800 142
* 255 276
= 1 36392
= 36392 1
* 142 21979
* 255 9247
= 36396 1
+ 142 2800
spec 18524 2800 18525
+ 12417 161
+ 17344 1485
= 36401 1
+ 142 161
+ 255 1485
= 36404 7006
refl 36403
law 36406
subst 36405 161 2800 19559 36407
= 36401 21827
spec 53 142 3486
refl 36400
law 36411
subst 36409 12417 142 36410 36412
subst 36402 36403 36398 36408 36413
* 255 585
+ 17344 2274
= 36415 36416
spec 13405 51 13406
spec 36417 17 36418
subst 36397 36400 36398 36414 36419
subst 36397 36398 36391 36399 36420
= 36392 2274
= 276 1
spec 29641 51 29642
= 1 9259
= 9259 1
= 33174 208
refl 28021
law 36428
subst 36427 28020 17 29455 36429
addS 17 0
law 36431
subst 36426 28021 183 36430 36432
refl 28015
law 36434
subst 36425 28015 183 36433 36435
subst 36423 28015 21979 36424 36436
refl 36388
law 36438
subst 36422 183 21979 36437 36439
subst 36394 36395 36391 36421 36440
subst 36393 36388 36391 36441 36439
= 36389 18523
refl 36387
law 36444
subst 36443 161 2800 19559 36445
subst 36390 36391 36388 36442 36446
= 184 496
imp 36448 89
all 36449
imp 36450 89
imp 36451 467
all 36452
all 36453
* 20632 5
s 36455
= 4240 36456
imp 36457 89
all 36458
imp 36459 89
* 1 36456
+ 36461 392
= 17 36462
imp 36463 89
all 36464
imp 36465 89
imp 36466 89
imp 36460 36467
imp 36468 89
imp 36469 89
imp 36454 36470
imp 36471 89
imp 36472 89
imp 387 36473
imp 36474 89
imp 36475 89
all 36476
imp 36477 89
imp 36478 89
all 36479
imp 36480 89
= 184 451
imp 36482 89
all 36483
imp 36484 89
imp 36485 3679
all 36486
all 36487
* 6998 5
s 36489
= 416 36490
imp 36491 89
all 36492
imp 36493 89
* 1 36490
+ 36495 127
= 17 36496
imp 36497 89
all 36498
imp 36499 89
imp 36500 89
imp 36494 36501
imp 36502 89
imp 36503 89
imp 36488 36504
imp 36505 89
imp 36506 89
imp 387 36507
imp 36508 89
imp 36509 89
all 36510
imp 36511 89
imp 36512 89
all 36513
imp 36514 89
* 451 540
+ 36516 451
= 184 36517
imp 36518 89
all 36519
imp 36520 89
imp 36521 3679
all 36522
all 36523
s 2217
+ 36525 1
+ 1524 540
s 36527
* 36528 5
s 36529
= 36526 36530
imp 36531 89
all 36532
imp 36533 89
* 1 36530
+ 36535 2217
= 17 36536
imp 36537 89
all 36538
imp 36539 89
imp 36540 89
imp 36534 36541
imp 36542 89
imp 36543 89
imp 36524 36544
imp 36545 89
imp 36546 89
imp 387 36547
imp 36548 89
imp 36549 89
all 36550
imp 36551 89
imp 36552 89
all 36553
imp 36554 89
imp 36515 36555
* 1674 496
+ 36557 392
= 184 36558
imp 36559 89
all 36560
imp 36561 89
imp 36562 4175
all 36563
all 36564
* 496 836
+ 36566 142
s 36567
* 36568 5
s 36569
= 1487 36570
imp 36571 89
all 36572
imp 36573 89
* 1 36570
+ 36575 1485
= 17 36576
imp 36577 89
all 36578
imp 36579 89
imp 36580 89
imp 36574 36581
imp 36582 89
imp 36583 89
imp 36565 36584
imp 36585 89
imp 36586 89
imp 387 36587
imp 36588 89
imp 36589 89
all 36590
imp 36591 89
imp 36592 89
all 36593
imp 36594 89
imp 4579 36595
all 36596
= 184 36566
imp 36598 89
all 36599
imp 36600 89
imp 36601 467
all 36602
all 36603
s 19782
* 36605 5
s 36606
= 416 36607
imp 36608 89
all 36609
imp 36610 89
* 1 36607
+ 36612 127
= 17 36613
imp 36614 89
all 36615
imp 36616 89
imp 36617 89
imp 36611 36618
imp 36619 89
imp 36620 89
imp 36604 36621
imp 36622 89
imp 36623 89
imp 387 36624
imp 36625 89
imp 36626 89
all 36627
imp 36628 89
imp 36629 89
all 36630
imp 36631 89
= 184 36516
imp 36633 89
all 36634
imp 36635 89
imp 36636 3679
all 36637
all 36638
s 1524
* 36640 5
s 36641
= 416 36642
imp 36643 89
all 36644
imp 36645 89
* 1 36642
+ 36647 127
= 17 36648
imp 36649 89
all 36650
imp 36651 89
imp 36652 89
imp 36646 36653
imp 36654 89
imp 36655 89
imp 36639 36656
imp 36657 89
imp 36658 89
imp 387 36659
imp 36660 89
imp 36661 89
all 36662
imp 36663 89
imp 36664 89
all 36665
imp 36666 89
imp 925 4323
all 36668
all 36669
imp 36670 1017
imp 36671 89
imp 36672 89
imp 387 36673
imp 36674 89
imp 36675 89
all 36676
imp 36677 89
imp 36678 89
all 36679
imp 36680 89
* 1572 451
+ 36682 392
= 184 36683
imp 36684 89
all 36685
imp 36686 89
imp 36687 4323
all 36688
all 36689
+ 36516 142
s 36691
* 36692 5
s 36693
= 1487 36694
imp 36695 89
all 36696
imp 36697 89
* 1 36694
+ 36699 1485
= 17 36700
imp 36701 89
all 36702
imp 36703 89
imp 36704 89
imp 36698 36705
imp 36706 89
imp 36707 89
imp 36690 36708
imp 36709 89
imp 36710 89
imp 387 36711
imp 36712 89
imp 36713 89
all 36714
imp 36715 89
imp 36716 89
all 36717
imp 36718 89
imp 36681 36719
all 36720
all 36721
imp 36667 36722
imp 925 4596
all 36724
all 36725
imp 36726 1017
imp 36727 89
imp 36728 89
imp 387 36729
imp 36730 89
imp 36731 89
all 36732
imp 36733 89
imp 36734 89
all 36735
imp 36736 89
imp 1481 4596
all 36738
all 36739
imp 36740 1505
imp 36741 89
imp 36742 89
imp 387 36743
imp 36744 89
imp 36745 89
all 36746
imp 36747 89
imp 36748 89
all 36749
imp 36750 89
imp 36737 36751
all 36752
all 36753
imp 4579 36754
all 36755
spec 1522 255 3486
spec 36756 161 36757
spec 36723 1 36758
imp 36237 36667
spec 36760 1 3486
mp 1415 36761 3486
mp 36632 36759 36762
spec 36597 142 36763
spec 36556 127 36764
mp 36481 36765 3486
subst 36386 36387 36388 36447 36766
subst 36359 1416 5 36360 36767
intro 36768
mp 1417 3486 3486
intro 36770
intro 36771
mp 1419 3486 36772
intro 36773
dne 36774
mp 1417 36769 36775
intro 36776
mp 1415 3486 3486
intro 36778
intro 36779
mp 1419 3486 36780
intro 36781
dne 36782
mp 1415 36777 36783
intro 36784
mp 1420 36785 3486
mp 36323 3486 36786
intro 36787
gen 36788
mp 1422 36286 36789
intro 36790
dne 36791
intro 36792
gen 36793
intro 36794
gen 36795
mp 36040 36168 36796
intro 36797
gen 36798
gen 36799
gen 36800
mp 1567 35999 36801
intro 36802
+ 540 1029
= 184 36804
imp 36805 89
all 36806
imp 36807 89
imp 36808 512
all 36809
all 36810
+ 392 253
s 36812
* 36813 5
s 36814
= 1487 36815
imp 36816 89
all 36817
imp 36818 89
* 1 36815
+ 36820 1485
= 17 36821
imp 36822 89
all 36823
imp 36824 89
imp 36825 89
imp 36819 36826
imp 36827 89
imp 36828 89
imp 36811 36829
imp 36830 89
imp 36831 89
imp 387 36832
imp 36833 89
imp 36834 89
all 36835
imp 36836 89
imp 36837 89
all 36838
imp 36839 89
imp 36259 36840
all 36841
imp 1518 36842
all 36843
+ 836 0
= 184 36845
imp 36846 89
all 36847
imp 36848 89
imp 36849 556
all 36850
all 36851
+ 255 0
s 36853
* 36854 5
s 36855
= 36526 36856
imp 36857 89
all 36858
imp 36859 89
* 1 36856
+ 36861 2217
= 17 36862
imp 36863 89
all 36864
imp 36865 89
imp 36866 89
imp 36860 36867
imp 36868 89
imp 36869 89
imp 36852 36870
imp 36871 89
imp 36872 89
imp 387 36873
imp 36874 89
imp 36875 89
all 36876
imp 36877 89
imp 36878 89
all 36879
imp 36880 89
imp 570 36881
all 36882
ind 1518
+ 540 0
= 184 36885
imp 36886 89
all 36887
imp 36888 89
imp 36889 512
all 36890
all 36891
+ 392 0
s 36893
* 36894 5
s 36895
= 416 36896
imp 36897 89
all 36898
imp 36899 89
* 1 36896
+ 36901 127
= 17 36902
imp 36903 89
all 36904
imp 36905 89
imp 36906 89
imp 36900 36907
imp 36908 89
imp 36909 89
imp 36892 36910
imp 36911 89
imp 36912 89
imp 387 36913
imp 36914 89
imp 36915 89
all 36916
imp 36917 89
imp 36918 89
all 36919
imp 36920 89
imp 515 429
imp 36922 89
imp 36923 89
imp 387 36924
imp 36925 89
imp 36926 89
all 36927
imp 36928 89
imp 36929 89
all 36930
imp 36931 89
imp 36932 441
spec 443 127 3486
spec 36933 1 36934
mp 570 36935 3486
subst 1785 1 51 36936 7335
subst 20485 51 1 36937 8494
subst 13644 59 5 36938 18472
imp 3716 35831
imp 36940 89
imp 36941 89
imp 387 36942
imp 36943 89
imp 36944 89
all 36945
imp 36946 89
imp 36947 89
all 36948
imp 36949 89
subst 36950 17 28020 30301 3486
subst 36921 5 59 36939 36951
intro 36952
gen 36953
mp 36883 36884 36954
imp 36172 467
all 36956
all 36957
imp 36958 36192
imp 36959 89
imp 36960 89
imp 387 36961
imp 36962 89
imp 36963 89
all 36964
imp 36965 89
imp 36966 89
all 36967
imp 36968 89
imp 36207 3679
all 36970
all 36971
imp 36972 36226
imp 36973 89
imp 36974 89
imp 387 36975
imp 36976 89
imp 36977 89
all 36978
imp 36979 89
imp 36980 89
all 36981
imp 36982 89
= 5 6346
imp 36984 89
imp 36983 36985
imp 36986 89
imp 36987 89
all 36988
imp 36989 89
imp 36969 36990
imp 1033 3679
all 36992
all 36993
imp 36994 1370
imp 36995 89
imp 36996 89
imp 387 36997
imp 36998 89
imp 36999 89
all 37000
imp 37001 89
imp 37002 89
all 37003
imp 37004 89
= 5 6668
imp 37006 89
imp 4699 37007
imp 37008 89
imp 37009 89
all 37010
imp 37011 89
imp 37005 37012
all 37013
spec 1426 142 3486
spec 37014 5 37015
spec 36991 1 37016
mp 36259 37017 3486
+ 496 20632
= 184 37019
imp 37020 89
all 37021
imp 37022 89
imp 37023 467
all 37024
all 37025
+ 836 256
s 37027
* 37028 5
s 37029
= 32957 37030
imp 37031 89
all 37032
imp 37033 89
* 1 37030
+ 37035 1532
= 17 37036
imp 37037 89
all 37038
imp 37039 89
imp 37040 89
imp 37034 37041
imp 37042 89
imp 37043 89
imp 37026 37044
imp 37045 89
imp 37046 89
imp 387 37047
imp 37048 89
imp 37049 89
all 37050
imp 37051 89
imp 37052 89
all 37053
imp 37054 89
+ 451 6998
= 184 37056
imp 37057 89
all 37058
imp 37059 89
imp 37060 3679
all 37061
all 37062
s 36804
* 37064 5
s 37065
= 416 37066
imp 37067 89
all 37068
imp 37069 89
* 1 37066
+ 37071 127
= 17 37072
imp 37073 89
all 37074
imp 37075 89
imp 37076 89
imp 37070 37077
imp 37078 89
imp 37079 89
imp 37063 37080
imp 37081 89
imp 37082 89
imp 387 37083
imp 37084 89
imp 37085 89
all 37086
imp 37087 89
imp 37088 89
all 37089
imp 37090 89
* 607 255
= 19537 1
* 127 13458
* 142 393
= 37095 2191
subst 1998 5 13458 3486 4888
refl 37094
law 37098
subst 37096 13458 5 37097 37099
* 1 1037
= 1 37095
= 37095 1
* 1416 255
spec 19464 255 19465
= 19537 6346
refl 37092
law 37107
subst 37106 607 1416 19470 37108
= 1 19537
spec 19476 255 19482
subst 37110 37092 37094 37111 37108
subst 37103 37092 37104 37109 37112
subst 37103 37104 37101 37105 37113
subst 37102 37094 37101 37114 37099
subst 37093 37104 37101 37105 37109
subst 37093 37101 37094 37115 37116
subst 37093 37094 163 37100 37117
* 28988 496
s 37119
+ 37120 1
= 37121 3720
imp 37122 89
all 37123
imp 37124 89
+ 3725 37119
= 17 37126
imp 37127 89
all 37128
imp 37129 89
imp 37130 89
imp 37125 37131
imp 37132 89
imp 37133 89
imp 4360 37134
imp 37135 89
imp 37136 89
imp 387 37137
imp 37138 89
imp 37139 89
all 37140
imp 37141 89
imp 37142 89
all 37143
imp 37144 89
+ 142 183
= 20559 1
+ 51 2270
+ 255 276
= 1 37149
= 37149 1
+ 142 21979
+ 255 9247
= 37153 1
+ 51 148
+ 51 3001
= 37156 585
refl 37155
law 37158
subst 37157 148 2270 18555 37159
spec 14220 17 14226
subst 37154 37155 37148 37160 37161
= 37149 7006
refl 37146
law 37164
subst 37163 183 21979 36437 37165
subst 37151 37152 37148 37162 37166
subst 37150 37146 37148 37167 37165
+ 2270 51
+ 17230 51
= 37170 1
+ 17 18519
spec 9251 142 9257
+ 17 9261
+ 127 14228
= 37175 128
refl 37174
law 37177
subst 37176 9261 18519 18526 37178
spec 18634 51 18635
subst 37171 37174 37172 37179 37180
subst 37171 37172 37148 37173 37181
s 2270
= 1 37170
+ 2270 0
s 37185
+ 17230 0
s 37187
= 37188 208
add0 2270
law 37190
refl 37186
law 37192
subst 37189 37185 2270 37191 37193
addS 2270 0
law 37195
subst 37171 37186 37183 37194 37196
refl 37169
law 37198
subst 37184 37169 37183 37197 37199
= 20559 208
refl 3193
law 37202
subst 37201 148 2270 18555 37203
subst 37147 37183 37169 37200 37204
subst 37147 37169 37148 37182 37205
subst 37147 37148 37146 37168 37206
+ 496 836
= 184 37208
imp 37209 89
all 37210
imp 37211 89
imp 37212 467
all 37213
all 37214
s 6343
+ 37216 1
s 22350
* 37218 5
s 37219
= 37217 37220
imp 37221 89
all 37222
imp 37223 89
* 1 37220
+ 37225 6343
= 17 37226
imp 37227 89
all 37228
imp 37229 89
imp 37230 89
imp 37224 37231
imp 37232 89
imp 37233 89
imp 37215 37234
imp 37235 89
imp 37236 89
imp 387 37237
imp 37238 89
imp 37239 89
all 37240
imp 37241 89
imp 37242 89
all 37243
imp 37244 89
+ 451 540
= 184 37246
imp 37247 89
all 37248
imp 37249 89
imp 37250 3679
all 37251
all 37252
s 1477
* 37254 5
s 37255
= 416 37256
imp 37257 89
all 37258
imp 37259 89
* 1 37256
+ 37261 127
= 17 37262
imp 37263 89
all 37264
imp 37265 89
imp 37266 89
imp 37260 37267
imp 37268 89
imp 37269 89
imp 37253 37270
imp 37271 89
imp 37272 89
imp 387 37273
imp 37274 89
imp 37275 89
all 37276
imp 37277 89
imp 37278 89
all 37279
imp 37280 89
s 37246
= 184 37282
imp 37283 89
all 37284
imp 37285 89
imp 37286 3679
all 37287
all 37288
s 29718
+ 37290 1
s 37254
* 37292 5
s 37293
= 37291 37294
imp 37295 89
all 37296
imp 37297 89
* 1 37294
+ 37299 29718
= 17 37300
imp 37301 89
all 37302
imp 37303 89
imp 37304 89
imp 37298 37305
imp 37306 89
imp 37307 89
imp 37289 37308
imp 37309 89
imp 37310 89
imp 387 37311
imp 37312 89
imp 37313 89
all 37314
imp 37315 89
imp 37316 89
all 37317
imp 37318 89
imp 37281 37319
imp 1033 4175
all 37321
all 37322
* 127 451
s 37324
+ 37325 1
= 37326 1042
imp 37327 89
all 37328
imp 37329 89
+ 1047 37324
= 17 37331
imp 37332 89
all 37333
imp 37334 89
imp 37335 89
imp 37330 37336
imp 37337 89
imp 37338 89
imp 37323 37339
imp 37340 89
imp 37341 89
imp 387 37342
imp 37343 89
imp 37344 89
all 37345
imp 37346 89
imp 37347 89
all 37348
imp 37349 89
imp 4579 37350
all 37351
spec 1070 255 3486
spec 37352 148 37353
spec 37320 607 37354
s 26727
+ 37356 1
= 37357 37256
imp 37358 89
all 37359
imp 37360 89
+ 37261 26727
= 17 37362
imp 37363 89
all 37364
imp 37365 89
imp 37366 89
imp 37361 37367
imp 37368 89
imp 37369 89
imp 37253 37370
imp 37371 89
imp 37372 89
imp 387 37373
imp 37374 89
imp 37375 89
all 37376
imp 37377 89
imp 37378 89
all 37379
imp 37380 89
imp 36983 37381
spec 37382 1 3486
mp 36273 37383 3486
mp 37245 37355 37384
subst 37145 3193 37146 37207 37385
subst 37091 37092 163 37118 37386
intro 37387
mp 36274 3486 3486
intro 37389
intro 37390
mp 36276 3486 37391
intro 37392
dne 37393
mp 36274 37388 37394
intro 37395
mp 36273 3486 3486
intro 37397
intro 37398
mp 36276 3486 37399
intro 37400
dne 37401
mp 36273 37396 37402
intro 37403
mp 36277 37404 3486
mp 37055 3486 37405
intro 37406
gen 37407
mp 36279 37018 37408
intro 37409
dne 37410
intro 37411
gen 37412
intro 37413
gen 37414
mp 36844 36955 37415
intro 37416
gen 37417
gen 37418
gen 37419
mp 1523 36803 37420
intro 37421
= 254 36178
imp 37423 89
all 37424
imp 37425 89
+ 36183 142
= 17 37427
imp 37428 89
all 37429
imp 37430 89
imp 37431 89
imp 37426 37432
imp 37433 89
imp 37434 89
imp 36175 37435
imp 37436 89
imp 37437 89
imp 387 37438
imp 37439 89
imp 37440 89
all 37441
imp 37442 89
imp 37443 89
all 37444
imp 37445 89
imp 36203 119
imp 37446 37447
all 37448
all 37449
imp 1460 37450
all 37451
imp 36120 528
imp 37453 89
imp 37454 89
imp 387 37455
imp 37456 89
imp 37457 89
all 37458
imp 37459 89
imp 37460 89
all 37461
imp 37462 89
imp 36131 119
imp 37463 37464
all 37465
all 37466
ind 1460
imp 570 441
spec 443 17 3486
spec 37469 1 37470
mp 36131 37471 3486
subst 1785 1 51 37472 7335
spec 37469 5 37470
mp 37463 37474 3486
subst 2233 51 1 37473 37475
intro 37476
intro 37477
gen 37478
gen 37479
mp 37467 37468 37480
= 17 9202
imp 37482 89
imp 36237 37483
imp 37484 89
imp 37485 89
all 37486
= 184 6998
imp 37488 89
all 37489
imp 37490 89
imp 37491 512
all 37492
all 37493
s 1029
* 37495 5
s 37496
= 416 37497
imp 37498 89
all 37499
imp 37500 89
* 1 37497
+ 37502 127
= 17 37503
imp 37504 89
all 37505
imp 37506 89
imp 37507 89
imp 37501 37508
imp 37509 89
imp 37510 89
imp 37494 37511
imp 37512 89
imp 37513 89
imp 387 37514
imp 37515 89
imp 37516 89
all 37517
imp 37518 89
imp 37519 89
all 37520
imp 37521 89
= 416 36456
imp 37523 89
all 37524
imp 37525 89
+ 36461 127
= 17 37527
imp 37528 89
all 37529
imp 37530 89
imp 37531 89
imp 37526 37532
imp 37533 89
imp 37534 89
imp 36454 37535
imp 37536 89
imp 37537 89
imp 387 37538
imp 37539 89
imp 37540 89
all 37541
imp 37542 89
imp 37543 89
all 37544
imp 37545 89
imp 37546 36275
imp 37547 89
imp 37548 89
all 37549
imp 37550 89
imp 37522 37551
imp 1033 467
all 37553
all 37554
imp 37555 1370
imp 37556 89
imp 37557 89
imp 387 37558
imp 37559 89
imp 37560 89
all 37561
imp 37562 89
imp 37563 89
all 37564
imp 37565 89
imp 3704 36985
imp 37567 89
imp 37568 89
all 37569
imp 37570 89
imp 37566 37571
all 37572
spec 1426 127 3486
spec 37573 17 37574
spec 37552 5 37575
mp 37446 37576 3486
= 17 13458
imp 37578 89
imp 37546 37579
imp 37580 89
imp 37581 89
all 37582
= 254 37497
imp 37584 89
all 37585
imp 37586 89
+ 37502 142
= 17 37588
imp 37589 89
all 37590
imp 37591 89
imp 37592 89
imp 37587 37593
imp 37594 89
imp 37595 89
imp 37494 37596
imp 37597 89
imp 37598 89
imp 387 37599
imp 37600 89
imp 37601 89
all 37602
imp 37603 89
imp 37604 89
all 37605
imp 37606 89
= 184 1682
imp 37608 89
all 37609
imp 37610 89
imp 37611 467
all 37612
all 37613
s 20632
* 37615 5
s 37616
= 416 37617
imp 37618 89
all 37619
imp 37620 89
* 1 37617
+ 37622 127
= 17 37623
imp 37624 89
all 37625
imp 37626 89
imp 37627 89
imp 37621 37628
imp 37629 89
imp 37630 89
imp 37614 37631
imp 37632 89
imp 37633 89
imp 387 37634
imp 37635 89
imp 37636 89
all 37637
imp 37638 89
imp 37639 89
all 37640
imp 37641 89
imp 36515 36985
imp 37643 89
imp 37644 89
all 37645
imp 37646 89
imp 37642 37647
spec 37014 127 37015
spec 37648 5 37649
mp 37607 37650 3486
= 6354 1
mp 37578 3486 3486
intro 37653
intro 37654
mp 37580 3486 37655
intro 37656
dne 37657
subst 2079 17 13458 37658 4628
= 6354 6346
= 254 36456
imp 37661 89
all 37662
imp 37663 89
+ 36461 142
= 17 37665
imp 37666 89
all 37667
imp 37668 89
imp 37669 89
imp 37664 37670
imp 37671 89
imp 37672 89
imp 36454 37673
imp 37674 89
imp 37675 89
imp 387 37676
imp 37677 89
imp 37678 89
all 37679
imp 37680 89
imp 37681 89
all 37682
imp 37683 89
= 471 36490
imp 37685 89
all 37686
imp 37687 89
+ 36495 255
= 17 37689
imp 37690 89
all 37691
imp 37692 89
imp 37693 89
imp 37688 37694
imp 37695 89
imp 37696 89
imp 36488 37697
imp 37698 89
imp 37699 89
imp 387 37700
imp 37701 89
imp 37702 89
all 37703
imp 37704 89
imp 37705 89
all 37706
imp 37707 89
imp 36515 2233
imp 37708 37709
imp 1678 4175
all 37711
all 37712
imp 37713 1725
imp 37714 89
imp 37715 89
imp 387 37716
imp 37717 89
imp 37718 89
all 37719
imp 37720 89
imp 37721 89
all 37722
imp 37723 89
imp 37713 1752
imp 37725 89
imp 37726 89
imp 387 37727
imp 37728 89
imp 37729 89
all 37730
imp 37731 89
imp 37732 89
all 37733
imp 37734 89
imp 37735 119
imp 37724 37736
all 37737
spec 37738 5 3486
spec 37710 1 37739
= 127 1072
imp 37741 89
imp 37684 37742
mp 37684 3486 3486
intro 37744
intro 37745
mp 37743 3486 37746
intro 37747
dne 37748
mp 37684 37740 37749
mp 37546 3486 3486
intro 37751
intro 37752
mp 37580 3486 37753
intro 37754
dne 37755
mp 37546 37750 37756
refl 1072
law 37758
subst 37660 5 1 37757 37759
subst 37652 13458 17 37659 37760
mp 37741 3486 3486
intro 37762
intro 37763
mp 37743 3486 37764
intro 37765
dne 37766
subst 7452 1072 17 37761 37767
mp 28939 3486 37768
intro 37769
gen 37770
mp 37583 37651 37771
intro 37772
dne 37773
mp 37 3486 37774
intro 37775
gen 37776
mp 37487 37577 37777
intro 37778
dne 37779
intro 37780
intro 37781
gen 37782
gen 37783
intro 37784
gen 37785
mp 37452 37481 37786
gen 37787
mp 1462 37422 37788
intro 37789
imp 1381 598
all 37791
imp 1429 37792
all 37793
imp 440 598
all 37795
ind 1429
subst 598 51 1 36136 8557
intro 37798
gen 37799
mp 37796 37797 37800
subst 1998 5 1416 36775 4888
spec 604 127 27314
imp 36237 598
spec 37804 1 3486
mp 1415 37805 36783
mp 598 37803 37806
mp 697 37807 3486
subst 598 1416 5 37802 37808
mp 594 3486 37809
intro 37810
gen 37811
mp 1422 36286 37812
intro 37813
dne 37814
intro 37815
gen 37816
intro 37817
gen 37818
mp 37794 37801 37819
intro 37820
gen 37821
mp 1432 37790 37822
intro 37823
imp 37487 89
= 127 13458
imp 37826 89
imp 37546 37827
imp 37828 89
imp 37829 89
all 37830
imp 37831 89
s 32280
= 7 37833
imp 37834 89
all 37835
imp 37836 89
* 1 37833
+ 37838 5
= 127 37839
imp 37840 89
all 37841
imp 37842 89
imp 37843 89
imp 37837 37844
imp 37845 89
imp 37846 89
all 37847
= 255 315
imp 37849 89
all 37850
imp 37851 89
imp 37852 89
imp 313 37853
imp 37854 89
imp 37855 89
all 37856
imp 37857 89
all 37858
spec 673 5 3486
spec 37859 1 37860
spec 671 127 37861
= 142 6346
imp 37863 89
imp 36515 37864
imp 37865 89
imp 37866 89
all 37867
imp 37868 89
spec 37867 1 3486
= 142 380
imp 37871 89
all 37872
imp 37873 89
imp 37874 89
imp 378 37875
imp 37876 89
= 392 315
imp 37878 89
all 37879
imp 37880 89
imp 37881 89
imp 313 37882
imp 37883 89
= 392 504
imp 37885 89
all 37886
imp 37887 89
imp 37888 89
imp 503 37889
imp 37890 89
imp 37884 37891
imp 36207 37892
all 37893
all 37894
= 184 36212
imp 37896 89
all 37897
imp 37898 89
+ 36217 17
= 142 37900
imp 37901 89
all 37902
imp 37903 89
imp 37904 89
imp 37899 37905
imp 37906 89
imp 37907 89
imp 37895 37908
imp 37909 89
imp 37910 89
imp 37877 37911
imp 37912 89
imp 37913 89
all 37914
imp 37915 89
spec 37544 17 3486
= 372 19229
imp 37918 89
all 37919
imp 37920 89
* 1 19229
+ 37922 51
= 127 37923
imp 37924 89
all 37925
imp 37926 89
imp 37927 89
imp 37921 37928
imp 37929 89
* 396 142
s 37931
= 543 37932
imp 37933 89
all 37934
imp 37935 89
* 1 37932
+ 37937 541
= 255 37938
imp 37939 89
all 37940
imp 37941 89
imp 37942 89
imp 37936 37943
imp 37944 89
imp 987 37945
imp 1385 37946
all 37947
all 37948
imp 37949 37847
imp 37950 89
imp 37951 89
imp 37930 37952
imp 37953 89
spec 37914 5 3486
mp 37930 3486 3486
= 416 6998
imp 37957 89
all 37958
imp 37959 89
= 7 717
imp 37961 89
all 37962
imp 37963 89
* 1 717
+ 37965 5
= 392 37966
imp 37967 89
all 37968
imp 37969 89
imp 37970 89
imp 37964 37971
imp 37972 89
* 1893 255
s 37974
= 499 37975
imp 37976 89
all 37977
imp 37978 89
* 1 37975
+ 37980 497
= 392 37981
imp 37982 89
all 37983
imp 37984 89
imp 37985 89
imp 37979 37986
imp 37987 89
imp 37973 37988
imp 37960 37989
* 396 392
s 37991
= 454 37992
imp 37993 89
all 37994
imp 37995 89
* 1 37992
+ 37997 452
= 836 37998
imp 37999 89
all 38000
imp 38001 89
imp 38002 89
imp 37996 38003
imp 38004 89
imp 845 38005
imp 37611 38006
all 38007
spec 38008 5 3486
spec 37990 1 38009
= 6606 20632
imp 38011 89
all 38012
imp 38013 89
= 18580 5
imp 38015 89
all 38016
imp 38017 89
imp 38018 4996
imp 28987 38019
spec 30003 392 30004
spec 38020 1029 38021
mp 1385 38022 3486
spec 117 392 3486
mp 38014 38023 38024
mp 36172 38010 38025
mp 987 38026 3486
intro 38027
intro 38028
gen 38029
gen 38030
mp 37949 3486 38031
mp 37846 38032 3486
intro 38033
mp 37951 37956 38034
intro 38035
mp 37954 37955 38036
intro 38037
mp 37916 37917 38038
intro 38039
mp 37546 3486 38040
* 36176 17
s 38042
= 395 38043
imp 38044 89
all 38045
imp 38046 89
* 1 38043
+ 38048 393
= 127 38049
imp 38050 89
all 38051
imp 38052 89
imp 38053 89
imp 38047 38054
imp 38055 89
= 254 38043
imp 38057 89
all 38058
imp 38059 89
+ 38048 142
= 127 38061
imp 38062 89
all 38063
imp 38064 89
imp 38065 89
imp 38060 38066
imp 38067 89
* 37495 127
s 38069
= 471 38070
imp 38071 89
all 38072
imp 38073 89
* 1 38070
+ 38075 255
= 142 38076
imp 38077 89
all 38078
imp 38079 89
imp 38080 89
imp 38074 38081
imp 38082 89
= 7 38070
imp 38084 89
all 38085
imp 38086 89
+ 38075 5
= 142 38088
imp 38089 89
all 38090
imp 38091 89
imp 38092 89
imp 38087 38093
imp 38094 89
imp 38095 7452
imp 38083 38096
* 37615 142
s 38098
= 184 38099
imp 38100 89
all 38101
imp 38102 89
* 1 38099
+ 38104 17
= 255 38105
imp 38106 89
all 38107
imp 38108 89
imp 38109 89
imp 38103 38110
imp 38111 89
= 7 38099
imp 38113 89
all 38114
imp 38115 89
+ 38104 5
= 255 38117
imp 38118 89
all 38119
imp 38120 89
imp 38121 89
imp 38116 38122
imp 38123 89
imp 38124 119
imp 38112 38125
all 38126
= 184 717
imp 38128 89
all 38129
imp 38130 89
+ 37965 17
= 392 38132
imp 38133 89
all 38134
imp 38135 89
imp 38136 89
imp 38131 38137
imp 38138 89
imp 37973 119
imp 38139 38140
all 38141
all 38142
= 836 344
imp 38144 89
all 38145
imp 38146 89
imp 38147 89
imp 342 38148
imp 38149 89
= 836 356
imp 38151 89
all 38152
imp 38153 89
imp 38154 89
imp 355 38155
imp 38156 89
imp 38157 119
imp 38150 38158
all 38159
all 38160
all 38161
spec 369 17 3486
spec 38162 5 38163
spec 38143 253 38164
spec 38127 127 38165
spec 38097 13458 38166
mp 38068 38167 3486
= 471 256
imp 38169 89
all 38170
imp 38171 89
= 4240 1029
imp 38173 89
all 38174
imp 38175 89
* 1029 127
s 38177
= 7 38178
imp 38179 89
all 38180
imp 38181 89
* 1 38178
+ 38183 5
= 142 38184
imp 38185 89
all 38186
imp 38187 89
imp 38188 89
imp 38182 38189
imp 38190 89
= 1000 38070
imp 38192 89
all 38193
imp 38194 89
+ 38075 998
= 142 38196
imp 38197 89
all 38198
imp 38199 89
imp 38200 89
imp 38195 38201
imp 38202 89
imp 38191 38203
imp 38176 38204
imp 36172 37946
all 38206
spec 38207 142 3486
spec 38205 1 38208
spec 107 253 3486
mp 38172 38209 38210
mp 37846 38211 3486
mp 38056 38168 38212
mp 37826 38041 38213
intro 38214
mp 37829 37870 38215
intro 38216
mp 37869 3486 38217
intro 38218
gen 38219
mp 37848 37862 38220
intro 38221
dne 38222
intro 38223
mp 1369 3486 3486
intro 38225
intro 38226
mp 1371 3486 38227
intro 38228
dne 38229
mp 1369 38224 38230
intro 38231
mp 1036 3486 3486
intro 38233
intro 38234
mp 1371 3486 38235
intro 38236
dne 38237
mp 1036 38232 38238
intro 38239
mp 1372 3486 3486
intro 38241
intro 38242
mp 1374 3486 38243
intro 38244
dne 38245
mp 1372 38240 38246
intro 38247
mp 387 3486 3486
intro 38249
intro 38250
mp 1374 3486 38251
intro 38252
dne 38253
mp 387 38248 38254
intro 38255
mp 1375 38256 3486
mp 37832 3486 38257
intro 38258
gen 38259
mp 1377 3486 38260
intro 38261
dne 38262
mp 37825 3486 38263
intro 38264
gen 38265
mp 1380 3486 38266
intro 38267
dne 38268
intro 38269
gen 38270
gen 38271
gen 38272
mp 1427 37824 38273
intro 38274
imp 1381 89
all 38276
imp 38277 89
imp 1355 38278
all 38279
imp 440 89
all 38281
imp 38282 89
ind 1355
spec 38281 51 3486
spec 1102 1 3486
mp 1102 38285 38286
intro 38287
mp 38283 38284 38288
imp 36203 89
all 38290
imp 38291 89
spec 38290 8480 3486
s 6249
+ 38294 1
= 38295 36178
imp 38296 89
all 38297
imp 38298 89
+ 36183 6249
= 17 38300
imp 38301 89
all 38302
imp 38303 89
imp 38304 89
imp 38299 38305
imp 38306 89
imp 38307 89
imp 36175 38308
imp 38309 89
imp 38310 89
imp 387 38311
imp 38312 89
imp 38313 89
all 38314
imp 38315 89
imp 38316 89
all 38317
imp 38318 89
imp 1415 38319
s 21838
+ 38321 1
= 38322 1042
imp 38323 89
all 38324
imp 38325 89
+ 1047 21838
= 17 38327
imp 38328 89
all 38329
imp 38330 89
imp 38331 89
imp 38326 38332
imp 38333 89
imp 38334 89
imp 36248 38335
imp 38336 89
imp 38337 89
imp 387 38338
imp 38339 89
imp 38340 89
all 38341
imp 38342 89
imp 38343 89
all 38344
imp 38345 89
imp 1476 38346
all 38347
spec 1070 17 3486
spec 38348 5 38349
spec 38320 1 38350
mp 1028 38351 3486
mp 1067 38293 38352
intro 38353
mp 38292 3486 38354
intro 38355
gen 38356
mp 1354 3486 38357
intro 38358
dne 38359
intro 38360
gen 38361
mp 38280 38289 38362
gen 38363
mp 1357 38275 38364
intro 38365
s 3377
s 38367
s 38368
s 38369
s 38370
s 38371
s 38372
s 38373
s 38374
s 38375
s 38376
+ 38370 38377
s 38377
s 38379
s 38380
s 38381
s 38382
s 38383
s 38384
s 38385
s 38386
= 38378 38387
* 5 3377
s 38389
+ 38390 1
= 38391 398
imp 38392 89
all 38393
imp 38394 89
+ 403 38389
= 142 38396
imp 38397 89
all 38398
imp 38399 89
imp 38400 89
imp 38395 38401
imp 38402 89
imp 322 38403
imp 1223 38404
all 38405
all 38406
s 38387
+ 38408 1
= 38409 1232
imp 38410 89
all 38411
imp 38412 89
+ 1237 38387
= 17 38414
imp 38415 89
all 38416
imp 38417 89
imp 38418 89
imp 38413 38419
imp 38420 89
imp 38421 89
imp 38407 38422
imp 38423 89
imp 38424 89
imp 387 38425
imp 38426 89
imp 38427 89
all 38428
imp 38429 89
imp 38430 89
all 38431
imp 38432 89
* 5 2587
s 38434
+ 38435 1
= 38436 398
imp 38437 89
all 38438
imp 38439 89
+ 403 38434
= 142 38441
imp 38442 89
all 38443
imp 38444 89
imp 38445 89
imp 38440 38446
imp 38447 89
imp 322 38448
imp 1223 38449
all 38450
all 38451
+ 38379 1
= 38453 1232
imp 38454 89
all 38455
imp 38456 89
+ 1237 38377
= 17 38458
imp 38459 89
all 38460
imp 38461 89
imp 38462 89
imp 38457 38463
imp 38464 89
imp 38465 89
imp 38452 38466
imp 38467 89
imp 38468 89
imp 387 38469
imp 38470 89
imp 38471 89
all 38472
imp 38473 89
imp 38474 89
all 38475
imp 38476 89
* 5 1230
s 38478
+ 38479 1
= 38480 398
imp 38481 89
all 38482
imp 38483 89
+ 403 38478
= 142 38485
imp 38486 89
all 38487
imp 38488 89
imp 38489 89
imp 38484 38490
imp 38491 89
imp 322 38492
imp 1223 38493
all 38494
all 38495
+ 38371 1
= 38497 1232
imp 38498 89
all 38499
imp 38500 89
+ 1237 38370
= 17 38502
imp 38503 89
all 38504
imp 38505 89
imp 38506 89
imp 38501 38507
imp 38508 89
imp 38509 89
imp 38496 38510
imp 38511 89
imp 38512 89
imp 387 38513
imp 38514 89
imp 38515 89
all 38516
imp 38517 89
imp 38518 89
all 38519
imp 38520 89
= 3377 0
imp 38522 89
= 1230 0
imp 38524 89
imp 38407 1328
imp 38526 89
imp 38527 89
imp 387 38528
imp 38529 89
imp 38530 89
all 38531
imp 38532 89
imp 38533 89
all 38534
imp 38535 89
= 38378 1
imp 38537 89
imp 38536 38538
imp 38477 38539
imp 38521 38540
imp 38523 38541
imp 6173 38542
imp 38525 38543
imp 38452 1301
imp 38545 89
imp 38546 89
imp 387 38547
imp 38548 89
imp 38549 89
all 38550
imp 38551 89
imp 38552 89
all 38553
imp 38554 89
+ 38370 5
= 38556 1
imp 38557 89
imp 38536 38558
imp 38555 38559
imp 38521 38560
imp 38523 38561
imp 6173 38562
imp 38525 38563
all 38564
imp 38496 1274
imp 38566 89
imp 38567 89
imp 387 38568
imp 38569 89
imp 38570 89
all 38571
imp 38572 89
imp 38573 89
all 38574
imp 38575 89
imp 38536 572
imp 38555 38577
imp 38576 38578
imp 38523 38579
imp 6173 38580
imp 38525 38581
all 38582
all 38583
imp 38555 1340
imp 38576 38585
imp 450 38586
imp 6173 38587
imp 38525 38588
all 38589
all 38590
all 38591
imp 38576 1341
imp 450 38593
imp 448 38594
imp 38525 38595
all 38596
all 38597
all 38598
all 38599
spec 1350 1230 3486
spec 38600 2587 38601
spec 38592 3377 38602
spec 38584 38370 38603
spec 38565 38377 38604
spec 38544 38387 38605
= 0 1230
= 585 1230
imp 38608 89
all 38609
imp 38610 89
spec 6181 1230 6182
+ 51 371
= 38613 1230
spec 38609 371 3486
= 38613 1
= 1 1230
subst 38617 1230 3749 3834 3831
= 38613 585
refl 38613
law 38620
subst 38619 371 3748 3829 38621
subst 38616 3749 1230 38618 38622
mp 38614 38615 38623
intro 38624
mp 38611 38612 38625
subst 38617 1230 0 3486 3831
mp 38607 38626 38627
intro 38628
mp 38525 38606 38629
mp 6173 38630 6198
= 0 3377
= 585 3377
imp 38633 89
all 38634
imp 38635 89
spec 6181 3377 6182
+ 51 2587
= 38638 3377
spec 38634 2587 3486
= 38638 1
+ 51 3750
= 1 3377
= 3377 1
+ 3750 51
= 38645 1
+ 51 3753
= 38647 585
refl 38647
law 38649
subst 38648 3753 3750 3777 38650
+ 3750 1
+ 51 3772
= 38652 38653
spec 3765 3749 3766
spec 38654 51 38655
subst 38646 38647 38642 38651 38656
s 3750
= 1 38645
+ 3750 0
s 38660
= 38661 208
add0 3750
law 38663
refl 38661
law 38665
subst 38662 38660 3750 38664 38666
addS 3750 0
law 38668
subst 38646 38661 38658 38667 38669
refl 38645
law 38671
subst 38659 38645 38658 38670 38672
= 3377 208
refl 3377
law 38675
subst 38674 2587 3750 3839 38676
subst 38644 38658 38645 38673 38677
subst 38644 38645 38642 38657 38678
subst 38643 3377 38642 38679 38676
= 38638 585
refl 38638
law 38682
subst 38681 2587 3750 3839 38683
subst 38641 38642 3377 38680 38684
mp 38639 38640 38685
intro 38686
mp 38636 38637 38687
subst 38643 3377 0 3486 38676
mp 38632 38688 38689
intro 38690
mp 38523 38631 38691
imp 38496 1328
imp 38693 89
imp 38694 89
imp 387 38695
imp 38696 89
imp 38697 89
all 38698
imp 38699 89
imp 38700 89
all 38701
imp 38702 89
* 1230 1230
= 38704 1
+ 51 38642
+ 51 38706
+ 51 38707
+ 51 38708
= 1 38370
= 38370 1
+ 38708 51
= 38712 1
+ 38707 51
+ 51 38714
= 38715 585
= 38714 1
+ 38706 51
+ 51 38718
= 38719 585
= 38718 1
+ 38642 51
+ 51 38722
= 38723 585
= 38722 1
+ 51 38645
= 38726 585
refl 38726
law 38728
subst 38727 38645 38642 38657 38729
+ 38642 1
+ 51 38652
= 38731 38732
spec 3765 3750 3766
spec 38733 51 38734
subst 38725 38726 38706 38730 38735
refl 38723
law 38737
subst 38724 38722 38706 38736 38738
+ 38706 1
+ 51 38731
= 38740 38741
spec 3765 38642 3766
spec 38742 51 38743
subst 38721 38723 38707 38739 38744
refl 38719
law 38746
subst 38720 38718 38707 38745 38747
+ 38707 1
+ 51 38740
= 38749 38750
spec 3765 38706 3766
spec 38751 51 38752
subst 38717 38719 38708 38748 38753
refl 38715
law 38755
subst 38716 38714 38708 38754 38756
+ 38708 1
+ 51 38749
= 38758 38759
spec 3765 38707 3766
spec 38760 51 38761
subst 38713 38715 38709 38757 38762
s 38708
= 1 38712
+ 38708 0
s 38766
= 38767 208
add0 38708
law 38769
refl 38767
law 38771
subst 38768 38766 38708 38770 38772
addS 38708 0
law 38774
subst 38713 38767 38764 38773 38775
refl 38712
law 38777
subst 38765 38712 38764 38776 38778
= 38370 208
= 38369 1
s 38707
= 1 38714
+ 38707 0
s 38784
= 38785 208
add0 38707
law 38787
refl 38785
law 38789
subst 38786 38784 38707 38788 38790
addS 38707 0
law 38792
subst 38717 38785 38782 38791 38793
refl 38714
law 38795
subst 38783 38714 38782 38794 38796
= 38369 208
= 38368 1
s 38706
= 1 38718
+ 38706 0
s 38802
= 38803 208
add0 38706
law 38805
refl 38803
law 38807
subst 38804 38802 38706 38806 38808
addS 38706 0
law 38810
subst 38721 38803 38800 38809 38811
refl 38718
law 38813
subst 38801 38718 38800 38812 38814
= 38368 208
= 38367 1
s 38642
= 1 38722
+ 38642 0
s 38820
= 38821 208
add0 38642
law 38823
refl 38821
law 38825
subst 38822 38820 38642 38824 38826
addS 38642 0
law 38828
subst 38725 38821 38818 38827 38829
refl 38722
law 38831
subst 38819 38722 38818 38830 38832
= 38367 208
refl 38367
law 38835
subst 38834 3377 38642 38679 38836
subst 38817 38818 38722 38833 38837
subst 38817 38722 38706 38736 38838
refl 38368
law 38840
subst 38816 38367 38706 38839 38841
subst 38799 38800 38718 38815 38842
subst 38799 38718 38707 38745 38843
refl 38369
law 38845
subst 38798 38368 38707 38844 38846
subst 38781 38782 38714 38797 38847
subst 38781 38714 38708 38754 38848
refl 38370
law 38850
subst 38780 38369 38708 38849 38851
subst 38711 38764 38712 38779 38852
subst 38711 38712 38709 38763 38853
subst 38710 38370 38709 38854 38851
* 3749 3749
= 38856 1
+ 3749 38706
= 38858 1
+ 3748 38706
+ 51 38860
= 38861 585
spec 3760 38706 3767
refl 38861
law 38864
subst 38862 38860 38708 38863 38865
spec 3774 38706 3775
subst 38859 38861 38709 38866 38867
* 51 3749
* 3748 3749
+ 38869 38870
= 38871 1
+ 3749 38870
= 38873 3772
= 38870 1
+ 3749 3749
= 38876 1
+ 3748 3749
+ 51 38878
= 38879 585
spec 3760 3749 3767
refl 38879
law 38882
subst 38880 38878 38642 38881 38883
spec 3774 3749 3775
subst 38877 38879 38706 38884 38885
+ 38869 38869
= 38887 1
+ 3749 38869
= 38889 3772
= 38869 1
+ 1849 3845
= 38892 1
+ 51 3845
= 38894 585
refl 38894
law 38896
subst 38895 3845 3748 3875 38897
= 38892 3879
refl 38892
law 38900
subst 38899 1849 51 3855 38901
subst 38893 38894 3749 38898 38902
spec 3867 3748 3873
subst 38891 38892 3749 38903 38904
refl 38889
law 38906
subst 38890 38869 3749 38905 38907
+ 1 38869
= 38887 38909
refl 38887
law 38911
subst 38910 38869 3749 38905 38912
subst 38888 38889 38876 38908 38913
spec 3887 3749 3893
subst 38875 38887 38876 38914 38915
subst 38875 38876 38706 38886 38916
refl 38873
law 38918
subst 38874 38870 38706 38917 38919
+ 1 38870
= 38871 38921
refl 38871
law 38923
subst 38922 38869 3749 38905 38924
subst 38872 38873 38858 38920 38925
spec 9679 3749 9680
subst 38857 38871 38858 38926 38927
subst 38857 38858 38709 38868 38928
* 3749 1230
= 38930 9677
refl 38930
law 38932
subst 38931 1230 3749 3834 38933
* 1 1230
= 38704 38935
refl 38704
law 38937
subst 38936 1230 3749 3834 38938
subst 38705 38930 38856 38934 38939
subst 38705 38856 38709 38929 38940
subst 38705 38709 38370 38855 38941
spec 1257 1230 3486
subst 38703 38704 38370 38942 38943
mp 38521 38692 38944
imp 38452 1328
imp 38946 89
imp 38947 89
imp 387 38948
imp 38949 89
imp 38950 89
all 38951
imp 38952 89
imp 38953 89
all 38954
imp 38955 89
* 2587 2587
= 38957 1
+ 51 38709
+ 51 38959
+ 51 38960
+ 51 38961
+ 51 38962
+ 51 38963
+ 51 38964
= 1 38377
= 38377 1
+ 38964 51
= 38968 1
+ 38963 51
+ 51 38970
= 38971 585
= 38970 1
+ 38962 51
+ 51 38974
= 38975 585
= 38974 1
+ 38961 51
+ 51 38978
= 38979 585
= 38978 1
+ 38960 51
+ 51 38982
= 38983 585
= 38982 1
+ 38959 51
+ 51 38986
= 38987 585
= 38986 1
+ 38709 51
+ 51 38990
= 38991 585
= 38990 1
+ 51 38712
= 38994 585
refl 38994
law 38996
subst 38995 38712 38709 38763 38997
+ 38709 1
+ 51 38758
= 38999 39000
spec 3765 38708 3766
spec 39001 51 39002
subst 38993 38994 38959 38998 39003
refl 38991
law 39005
subst 38992 38990 38959 39004 39006
+ 38959 1
+ 51 38999
= 39008 39009
spec 3765 38709 3766
spec 39010 51 39011
subst 38989 38991 38960 39007 39012
refl 38987
law 39014
subst 38988 38986 38960 39013 39015
+ 38960 1
+ 51 39008
= 39017 39018
spec 3765 38959 3766
spec 39019 51 39020
subst 38985 38987 38961 39016 39021
refl 38983
law 39023
subst 38984 38982 38961 39022 39024
+ 38961 1
+ 51 39017
= 39026 39027
spec 3765 38960 3766
spec 39028 51 39029
subst 38981 38983 38962 39025 39030
refl 38979
law 39032
subst 38980 38978 38962 39031 39033
+ 38962 1
+ 51 39026
= 39035 39036
spec 3765 38961 3766
spec 39037 51 39038
subst 38977 38979 38963 39034 39039
refl 38975
law 39041
subst 38976 38974 38963 39040 39042
+ 38963 1
+ 51 39035
= 39044 39045
spec 3765 38962 3766
spec 39046 51 39047
subst 38973 38975 38964 39043 39048
refl 38971
law 39050
subst 38972 38970 38964 39049 39051
+ 38964 1
+ 51 39044
= 39053 39054
spec 3765 38963 3766
spec 39055 51 39056
subst 38969 38971 38965 39052 39057
s 38964
= 1 38968
+ 38964 0
s 39061
= 39062 208
add0 38964
law 39064
refl 39062
law 39066
subst 39063 39061 38964 39065 39067
addS 38964 0
law 39069
subst 38969 39062 39059 39068 39070
refl 38968
law 39072
subst 39060 38968 39059 39071 39073
= 38377 208
= 38376 1
s 38963
= 1 38970
+ 38963 0
s 39079
= 39080 208
add0 38963
law 39082
refl 39080
law 39084
subst 39081 39079 38963 39083 39085
addS 38963 0
law 39087
subst 38973 39080 39077 39086 39088
refl 38970
law 39090
subst 39078 38970 39077 39089 39091
= 38376 208
= 38375 1
s 38962
= 1 38974
+ 38962 0
s 39097
= 39098 208
add0 38962
law 39100
refl 39098
law 39102
subst 39099 39097 38962 39101 39103
addS 38962 0
law 39105
subst 38977 39098 39095 39104 39106
refl 38974
law 39108
subst 39096 38974 39095 39107 39109
= 38375 208
= 38374 1
s 38961
= 1 38978
+ 38961 0
s 39115
= 39116 208
add0 38961
law 39118
refl 39116
law 39120
subst 39117 39115 38961 39119 39121
addS 38961 0
law 39123
subst 38981 39116 39113 39122 39124
refl 38978
law 39126
subst 39114 38978 39113 39125 39127
= 38374 208
= 38373 1
s 38960
= 1 38982
+ 38960 0
s 39133
= 39134 208
add0 38960
law 39136
refl 39134
law 39138
subst 39135 39133 38960 39137 39139
addS 38960 0
law 39141
subst 38985 39134 39131 39140 39142
refl 38982
law 39144
subst 39132 38982 39131 39143 39145
= 38373 208
= 38372 1
s 38959
= 1 38986
+ 38959 0
s 39151
= 39152 208
add0 38959
law 39154
refl 39152
law 39156
subst 39153 39151 38959 39155 39157
addS 38959 0
law 39159
subst 38989 39152 39149 39158 39160
refl 38986
law 39162
subst 39150 38986 39149 39161 39163
= 38372 208
= 38371 1
s 38709
= 1 38990
+ 38709 0
s 39169
= 39170 208
add0 38709
law 39172
refl 39170
law 39174
subst 39171 39169 38709 39173 39175
addS 38709 0
law 39177
subst 38993 39170 39167 39176 39178
refl 38990
law 39180
subst 39168 38990 39167 39179 39181
= 38371 208
refl 38371
law 39184
subst 39183 38370 38709 38854 39185
subst 39166 39167 38990 39182 39186
subst 39166 38990 38959 39004 39187
refl 38372
law 39189
subst 39165 38371 38959 39188 39190
subst 39148 39149 38986 39164 39191
subst 39148 38986 38960 39013 39192
refl 38373
law 39194
subst 39147 38372 38960 39193 39195
subst 39130 39131 38982 39146 39196
subst 39130 38982 38961 39022 39197
refl 38374
law 39199
subst 39129 38373 38961 39198 39200
subst 39112 39113 38978 39128 39201
subst 39112 38978 38962 39031 39202
refl 38375
law 39204
subst 39111 38374 38962 39203 39205
subst 39094 39095 38974 39110 39206
subst 39094 38974 38963 39040 39207
refl 38376
law 39209
subst 39093 38375 38963 39208 39210
subst 39076 39077 38970 39092 39211
subst 39076 38970 38964 39049 39212
refl 38377
law 39214
subst 39075 38376 38964 39213 39215
subst 38967 39059 38968 39074 39216
subst 38967 38968 38965 39058 39217
subst 38966 38377 38965 39218 39215
* 3750 3750
= 39220 1
+ 3750 38961
= 39222 1
+ 3749 38961
+ 51 39224
= 39225 585
= 39224 1
+ 3748 38961
+ 51 39228
= 39229 585
spec 3760 38961 3767
refl 39229
law 39232
subst 39230 39228 38963 39231 39233
spec 3774 38961 3775
subst 39227 39229 38964 39234 39235
refl 39225
law 39237
subst 39226 39224 38964 39236 39238
spec 38654 38961 38655
subst 39223 39225 38965 39239 39240
* 51 3750
* 3749 3750
+ 39242 39243
= 39244 1
+ 3750 39243
= 39246 38652
= 39243 1
+ 3750 38708
= 39249 1
+ 3749 38708
+ 51 39251
= 39252 585
= 39251 1
+ 3748 38708
+ 51 39255
= 39256 585
spec 3760 38708 3767
refl 39256
law 39259
subst 39257 39255 38959 39258 39260
spec 3774 38708 3775
subst 39254 39256 38960 39261 39262
refl 39252
law 39264
subst 39253 39251 38960 39263 39265
spec 38654 38708 38655
subst 39250 39252 38961 39266 39267
* 3748 3750
+ 39242 39269
= 39270 1
+ 3750 39269
= 39272 38652
= 39269 1
+ 3750 3750
= 39275 1
+ 3749 3750
+ 51 39277
= 39278 585
= 39277 1
+ 3748 3750
+ 51 39281
= 39282 585
spec 3760 3750 3767
refl 39282
law 39285
subst 39283 39281 38706 39284 39286
spec 3774 3750 3775
subst 39280 39282 38707 39287 39288
refl 39278
law 39290
subst 39279 39277 38707 39289 39291
spec 38654 3750 38655
subst 39276 39278 38708 39292 39293
+ 39242 39242
= 39295 1
+ 3750 39242
= 39297 38652
= 39242 1
+ 1849 38869
= 39300 1
+ 51 38869
= 39302 585
refl 39302
law 39304
subst 39303 38869 3749 38905 39305
= 39300 38909
refl 39300
law 39308
subst 39307 1849 51 3855 39309
subst 39301 39302 3750 39306 39310
spec 3867 3749 3873
subst 39299 39300 3750 39311 39312
refl 39297
law 39314
subst 39298 39242 3750 39313 39315
+ 1 39242
= 39295 39317
refl 39295
law 39319
subst 39318 39242 3750 39313 39320
subst 39296 39297 39275 39316 39321
spec 3887 3750 3893
subst 39274 39295 39275 39322 39323
subst 39274 39275 38708 39294 39324
refl 39272
law 39326
subst 39273 39269 38708 39325 39327
+ 1 39269
= 39270 39329
refl 39270
law 39331
subst 39330 39242 3750 39313 39332
subst 39271 39272 39249 39328 39333
spec 9679 3750 9680
subst 39248 39270 39249 39334 39335
subst 39248 39249 38961 39268 39336
refl 39246
law 39338
subst 39247 39243 38961 39337 39339
+ 1 39243
= 39244 39341
refl 39244
law 39343
subst 39342 39242 3750 39313 39344
subst 39245 39246 39222 39340 39345
spec 9695 3750 9696
subst 39221 39244 39222 39346 39347
subst 39221 39222 38965 39241 39348
* 3750 2587
= 39350 9693
refl 39350
law 39352
subst 39351 2587 3750 3839 39353
= 38957 6334
refl 38957
law 39356
subst 39355 2587 3750 3839 39357
subst 38958 39350 39220 39354 39358
subst 38958 39220 38965 39349 39359
subst 38958 38965 38377 39219 39360
spec 1257 2587 3486
subst 38956 38957 38377 39361 39362
mp 38477 38945 39363
* 3377 3377
= 39365 1
+ 51 38965
+ 51 39367
+ 51 39368
+ 51 39369
+ 51 39370
+ 51 39371
+ 51 39372
+ 51 39373
+ 51 39374
= 1 38387
= 38387 1
+ 39374 51
= 39378 1
+ 39373 51
+ 51 39380
= 39381 585
= 39380 1
+ 39372 51
+ 51 39384
= 39385 585
= 39384 1
+ 39371 51
+ 51 39388
= 39389 585
= 39388 1
+ 39370 51
+ 51 39392
= 39393 585
= 39392 1
+ 39369 51
+ 51 39396
= 39397 585
= 39396 1
+ 39368 51
+ 51 39400
= 39401 585
= 39400 1
+ 39367 51
+ 51 39404
= 39405 585
= 39404 1
+ 38965 51
+ 51 39408
= 39409 585
= 39408 1
+ 51 38968
= 39412 585
refl 39412
law 39414
subst 39413 38968 38965 39058 39415
+ 38965 1
+ 51 39053
= 39417 39418
spec 3765 38964 3766
spec 39419 51 39420
subst 39411 39412 39367 39416 39421
refl 39409
law 39423
subst 39410 39408 39367 39422 39424
+ 39367 1
+ 51 39417
= 39426 39427
spec 3765 38965 3766
spec 39428 51 39429
subst 39407 39409 39368 39425 39430
refl 39405
law 39432
subst 39406 39404 39368 39431 39433
+ 39368 1
+ 51 39426
= 39435 39436
spec 3765 39367 3766
spec 39437 51 39438
subst 39403 39405 39369 39434 39439
refl 39401
law 39441
subst 39402 39400 39369 39440 39442
+ 39369 1
+ 51 39435
= 39444 39445
spec 3765 39368 3766
spec 39446 51 39447
subst 39399 39401 39370 39443 39448
refl 39397
law 39450
subst 39398 39396 39370 39449 39451
+ 39370 1
+ 51 39444
= 39453 39454
spec 3765 39369 3766
spec 39455 51 39456
subst 39395 39397 39371 39452 39457
refl 39393
law 39459
subst 39394 39392 39371 39458 39460
+ 39371 1
+ 51 39453
= 39462 39463
spec 3765 39370 3766
spec 39464 51 39465
subst 39391 39393 39372 39461 39466
refl 39389
law 39468
subst 39390 39388 39372 39467 39469
+ 39372 1
+ 51 39462
= 39471 39472
spec 3765 39371 3766
spec 39473 51 39474
subst 39387 39389 39373 39470 39475
refl 39385
law 39477
subst 39386 39384 39373 39476 39478
+ 39373 1
+ 51 39471
= 39480 39481
spec 3765 39372 3766
spec 39482 51 39483
subst 39383 39385 39374 39479 39484
refl 39381
law 39486
subst 39382 39380 39374 39485 39487
+ 39374 1
+ 51 39480
= 39489 39490
spec 3765 39373 3766
spec 39491 51 39492
subst 39379 39381 39375 39488 39493
s 39374
= 1 39378
+ 39374 0
s 39497
= 39498 208
add0 39374
law 39500
refl 39498
law 39502
subst 39499 39497 39374 39501 39503
addS 39374 0
law 39505
subst 39379 39498 39495 39504 39506
refl 39378
law 39508
subst 39496 39378 39495 39507 39509
= 38387 208
= 38386 1
s 39373
= 1 39380
+ 39373 0
s 39515
= 39516 208
add0 39373
law 39518
refl 39516
law 39520
subst 39517 39515 39373 39519 39521
addS 39373 0
law 39523
subst 39383 39516 39513 39522 39524
refl 39380
law 39526
subst 39514 39380 39513 39525 39527
= 38386 208
= 38385 1
s 39372
= 1 39384
+ 39372 0
s 39533
= 39534 208
add0 39372
law 39536
refl 39534
law 39538
subst 39535 39533 39372 39537 39539
addS 39372 0
law 39541
subst 39387 39534 39531 39540 39542
refl 39384
law 39544
subst 39532 39384 39531 39543 39545
= 38385 208
= 38384 1
s 39371
= 1 39388
+ 39371 0
s 39551
= 39552 208
add0 39371
law 39554
refl 39552
law 39556
subst 39553 39551 39371 39555 39557
addS 39371 0
law 39559
subst 39391 39552 39549 39558 39560
refl 39388
law 39562
subst 39550 39388 39549 39561 39563
= 38384 208
= 38383 1
s 39370
= 1 39392
+ 39370 0
s 39569
= 39570 208
add0 39370
law 39572
refl 39570
law 39574
subst 39571 39569 39370 39573 39575
addS 39370 0
law 39577
subst 39395 39570 39567 39576 39578
refl 39392
law 39580
subst 39568 39392 39567 39579 39581
= 38383 208
= 38382 1
s 39369
= 1 39396
+ 39369 0
s 39587
= 39588 208
add0 39369
law 39590
refl 39588
law 39592
subst 39589 39587 39369 39591 39593
addS 39369 0
law 39595
subst 39399 39588 39585 39594 39596
refl 39396
law 39598
subst 39586 39396 39585 39597 39599
= 38382 208
= 38381 1
s 39368
= 1 39400
+ 39368 0
s 39605
= 39606 208
add0 39368
law 39608
refl 39606
law 39610
subst 39607 39605 39368 39609 39611
addS 39368 0
law 39613
subst 39403 39606 39603 39612 39614
refl 39400
law 39616
subst 39604 39400 39603 39615 39617
= 38381 208
= 38380 1
s 39367
= 1 39404
+ 39367 0
s 39623
= 39624 208
add0 39367
law 39626
refl 39624
law 39628
subst 39625 39623 39367 39627 39629
addS 39367 0
law 39631
subst 39407 39624 39621 39630 39632
refl 39404
law 39634
subst 39622 39404 39621 39633 39635
= 38380 208
= 38379 1
s 38965
= 1 39408
+ 38965 0
s 39641
= 39642 208
add0 38965
law 39644
refl 39642
law 39646
subst 39643 39641 38965 39645 39647
addS 38965 0
law 39649
subst 39411 39642 39639 39648 39650
refl 39408
law 39652
subst 39640 39408 39639 39651 39653
= 38379 208
refl 38379
law 39656
subst 39655 38377 38965 39218 39657
subst 39638 39639 39408 39654 39658
subst 39638 39408 39367 39422 39659
refl 38380
law 39661
subst 39637 38379 39367 39660 39662
subst 39620 39621 39404 39636 39663
subst 39620 39404 39368 39431 39664
refl 38381
law 39666
subst 39619 38380 39368 39665 39667
subst 39602 39603 39400 39618 39668
subst 39602 39400 39369 39440 39669
refl 38382
law 39671
subst 39601 38381 39369 39670 39672
subst 39584 39585 39396 39600 39673
subst 39584 39396 39370 39449 39674
refl 38383
law 39676
subst 39583 38382 39370 39675 39677
subst 39566 39567 39392 39582 39678
subst 39566 39392 39371 39458 39679
refl 38384
law 39681
subst 39565 38383 39371 39680 39682
subst 39548 39549 39388 39564 39683
subst 39548 39388 39372 39467 39684
refl 38385
law 39686
subst 39547 38384 39372 39685 39687
subst 39530 39531 39384 39546 39688
subst 39530 39384 39373 39476 39689
refl 38386
law 39691
subst 39529 38385 39373 39690 39692
subst 39512 39513 39380 39528 39693
subst 39512 39380 39374 39485 39694
refl 38387
law 39696
subst 39511 38386 39374 39695 39697
subst 39377 39495 39378 39510 39698
subst 39377 39378 39375 39494 39699
subst 39376 38387 39375 39700 39697
* 38642 38642
= 39702 1
+ 38642 39370
= 39704 1
+ 3750 39370
+ 51 39706
= 39707 585
= 39706 1
+ 3749 39370
+ 51 39710
= 39711 585
= 39710 1
+ 3748 39370
+ 51 39714
= 39715 585
spec 3760 39370 3767
refl 39715
law 39718
subst 39716 39714 39372 39717 39719
spec 3774 39370 3775
subst 39713 39715 39373 39720 39721
refl 39711
law 39723
subst 39712 39710 39373 39722 39724
spec 38654 39370 38655
subst 39709 39711 39374 39725 39726
refl 39707
law 39728
subst 39708 39706 39374 39727 39729
spec 38733 39370 38734
subst 39705 39707 39375 39730 39731
* 51 38642
* 3750 38642
+ 39733 39734
= 39735 1
+ 38642 39734
= 39737 38731
= 39734 1
+ 38642 38964
= 39740 1
+ 3750 38964
+ 51 39742
= 39743 585
= 39742 1
+ 3749 38964
+ 51 39746
= 39747 585
= 39746 1
+ 3748 38964
+ 51 39750
= 39751 585
spec 3760 38964 3767
refl 39751
law 39754
subst 39752 39750 39367 39753 39755
spec 3774 38964 3775
subst 39749 39751 39368 39756 39757
refl 39747
law 39759
subst 39748 39746 39368 39758 39760
spec 38654 38964 38655
subst 39745 39747 39369 39761 39762
refl 39743
law 39764
subst 39744 39742 39369 39763 39765
spec 38733 38964 38734
subst 39741 39743 39370 39766 39767
* 3749 38642
+ 39733 39769
= 39770 1
+ 38642 39769
= 39772 38731
= 39769 1
+ 38642 38959
= 39775 1
+ 3750 38959
+ 51 39777
= 39778 585
= 39777 1
+ 3749 38959
+ 51 39781
= 39782 585
= 39781 1
+ 3748 38959
+ 51 39785
= 39786 585
spec 3760 38959 3767
refl 39786
law 39789
subst 39787 39785 38961 39788 39790
spec 3774 38959 3775
subst 39784 39786 38962 39791 39792
refl 39782
law 39794
subst 39783 39781 38962 39793 39795
spec 38654 38959 38655
subst 39780 39782 38963 39796 39797
refl 39778
law 39799
subst 39779 39777 38963 39798 39800
spec 38733 38959 38734
subst 39776 39778 38964 39801 39802
* 3748 38642
+ 39733 39804
= 39805 1
+ 38642 39804
= 39807 38731
= 39804 1
+ 38642 38642
= 39810 1
+ 3750 38642
+ 51 39812
= 39813 585
= 39812 1
+ 3749 38642
+ 51 39816
= 39817 585
= 39816 1
+ 3748 38642
+ 51 39820
= 39821 585
spec 3760 38642 3767
refl 39821
law 39824
subst 39822 39820 38707 39823 39825
spec 3774 38642 3775
subst 39819 39821 38708 39826 39827
refl 39817
law 39829
subst 39818 39816 38708 39828 39830
spec 38654 38642 38655
subst 39815 39817 38709 39831 39832
refl 39813
law 39834
subst 39814 39812 38709 39833 39835
spec 38733 38642 38734
subst 39811 39813 38959 39836 39837
+ 39733 39733
= 39839 1
+ 38642 39733
= 39841 38731
= 39733 1
+ 1849 39242
= 39844 1
+ 51 39242
= 39846 585
refl 39846
law 39848
subst 39847 39242 3750 39313 39849
= 39844 39317
refl 39844
law 39852
subst 39851 1849 51 3855 39853
subst 39845 39846 38642 39850 39854
spec 3867 3750 3873
subst 39843 39844 38642 39855 39856
refl 39841
law 39858
subst 39842 39733 38642 39857 39859
+ 1 39733
= 39839 39861
refl 39839
law 39863
subst 39862 39733 38642 39857 39864
subst 39840 39841 39810 39860 39865
spec 3887 38642 3893
subst 39809 39839 39810 39866 39867
subst 39809 39810 38959 39838 39868
refl 39807
law 39870
subst 39808 39804 38959 39869 39871
+ 1 39804
= 39805 39873
refl 39805
law 39875
subst 39874 39733 38642 39857 39876
subst 39806 39807 39775 39872 39877
spec 9679 38642 9680
subst 39774 39805 39775 39878 39879
subst 39774 39775 38964 39803 39880
refl 39772
law 39882
subst 39773 39769 38964 39881 39883
+ 1 39769
= 39770 39885
refl 39770
law 39887
subst 39886 39733 38642 39857 39888
subst 39771 39772 39740 39884 39889
spec 9695 38642 9696
subst 39739 39770 39740 39890 39891
subst 39739 39740 39370 39768 39892
refl 39737
law 39894
subst 39738 39734 39370 39893 39895
+ 1 39734
= 39735 39897
refl 39735
law 39899
subst 39898 39733 38642 39857 39900
subst 39736 39737 39704 39896 39901
* 38642 1
+ 55 9693
= 39903 39904
spec 3891 3750 3892
spec 39905 38642 39906
subst 39703 39735 39704 39902 39907
subst 39703 39704 39375 39732 39908
* 38642 3377
= 39910 39903
refl 39910
law 39912
subst 39911 3377 38642 38679 39913
* 1 3377
= 39365 39915
refl 39365
law 39917
subst 39916 3377 38642 38679 39918
subst 39366 39910 39702 39914 39919
subst 39366 39702 39375 39909 39920
subst 39366 39375 38387 39701 39921
spec 1257 3377 3486
subst 38536 39365 38387 39922 39923
mp 38433 39364 39924
+ 38709 38965
= 39926 1
+ 38708 38965
+ 51 39928
= 39929 585
= 39928 1
+ 38707 38965
+ 51 39932
= 39933 585
= 39932 1
+ 38706 38965
+ 51 39936
= 39937 585
= 39936 1
+ 38642 38965
+ 51 39940
= 39941 585
= 39940 1
+ 3750 38965
+ 51 39944
= 39945 585
= 39944 1
+ 3749 38965
+ 51 39948
= 39949 585
= 39948 1
+ 3748 38965
+ 51 39952
= 39953 585
spec 3760 38965 3767
refl 39953
law 39956
subst 39954 39952 39368 39955 39957
spec 3774 38965 3775
subst 39951 39953 39369 39958 39959
refl 39949
law 39961
subst 39950 39948 39369 39960 39962
spec 38654 38965 38655
subst 39947 39949 39370 39963 39964
refl 39945
law 39966
subst 39946 39944 39370 39965 39967
spec 38733 38965 38734
subst 39943 39945 39371 39968 39969
refl 39941
law 39971
subst 39942 39940 39371 39970 39972
spec 38742 38965 38743
subst 39939 39941 39372 39973 39974
refl 39937
law 39976
subst 39938 39936 39372 39975 39977
spec 38751 38965 38752
subst 39935 39937 39373 39978 39979
refl 39933
law 39981
subst 39934 39932 39373 39980 39982
spec 38760 38965 38761
subst 39931 39933 39374 39983 39984
refl 39929
law 39986
subst 39930 39928 39374 39985 39987
spec 39001 38965 39002
subst 39927 39929 39375 39988 39989
+ 38709 38377
= 39991 38999
refl 39991
law 39993
subst 39992 38377 38965 39218 39994
+ 1 38377
= 38378 39996
refl 38378
law 39998
subst 39997 38370 38709 38854 39999
subst 38537 39991 39926 39995 40000
subst 38537 39926 39375 39990 40001
subst 38537 39375 38387 39701 40002
mp 38388 39925 40003
intro 40004
mp 1352 38366 40005
intro 40006
imp 1107 412
all 40008
all 40009
imp 40010 1126
imp 40011 89
imp 40012 89
imp 387 40013
imp 40014 89
imp 40015 89
all 40016
imp 40017 89
imp 40018 89
all 40019
imp 40020 89
imp 1223 412
all 40022
all 40023
s 8909
+ 40025 1
= 40026 1232
imp 40027 89
all 40028
imp 40029 89
+ 1237 8909
= 17 40031
imp 40032 89
all 40033
imp 40034 89
imp 40035 89
imp 40030 40036
imp 40037 89
imp 40038 89
imp 40024 40039
imp 40040 89
imp 40041 89
imp 387 40042
imp 40043 89
imp 40044 89
all 40045
imp 40046 89
imp 40047 89
all 40048
imp 40049 89
imp 40021 40050
spec 1070 1 3486
spec 1069 51 40052
spec 40051 1 40053
spec 1137 1 3486
mp 1137 40054 40055
gen 40056
mp 1258 40007 40057
intro 40058
s 8416
+ 40060 1
= 40061 398
imp 40062 89
all 40063
imp 40064 89
+ 403 8416
= 142 40066
imp 40067 89
all 40068
imp 40069 89
imp 40070 89
imp 40065 40071
imp 40072 89
imp 322 40073
imp 1107 40074
all 40075
all 40076
= 2582 1112
imp 40078 89
all 40079
imp 40080 89
+ 1117 371
= 17 40082
imp 40083 89
all 40084
imp 40085 89
imp 40086 89
imp 40081 40087
imp 40088 89
imp 40089 89
imp 40077 40090
imp 40091 89
imp 40092 89
imp 387 40093
imp 40094 89
imp 40095 89
all 40096
imp 40097 89
imp 40098 89
all 40099
imp 40100 89
s 8422
+ 40102 1
= 40103 398
imp 40104 89
all 40105
imp 40106 89
+ 403 8422
= 142 40108
imp 40109 89
all 40110
imp 40111 89
imp 40112 89
imp 40107 40113
imp 40114 89
imp 322 40115
imp 1107 40116
all 40117
all 40118
= 372 1112
imp 40120 89
all 40121
imp 40122 89
+ 1117 51
= 17 40124
imp 40125 89
all 40126
imp 40127 89
imp 40128 89
imp 40123 40129
imp 40130 89
imp 40131 89
imp 40119 40132
imp 40133 89
imp 40134 89
imp 387 40135
imp 40136 89
imp 40137 89
all 40138
imp 40139 89
imp 40140 89
all 40141
imp 40142 89
imp 2116 89
imp 40077 1126
imp 40145 89
imp 40146 89
imp 387 40147
imp 40148 89
imp 40149 89
all 40150
imp 40151 89
imp 40152 89
all 40153
imp 40154 89
imp 3815 89
imp 40155 40156
imp 40143 40157
imp 40143 40158
imp 40144 40159
imp 5961 40160
imp 5961 40161
imp 40119 1181
imp 40163 89
imp 40164 89
imp 387 40165
imp 40166 89
imp 40167 89
all 40168
imp 40169 89
imp 40170 89
all 40171
imp 40172 89
= 3761 1
imp 40174 89
imp 40155 40175
imp 40173 40176
imp 40143 40177
imp 40144 40178
imp 5961 40179
imp 5961 40180
all 40181
imp 40119 1154
imp 40183 89
imp 40184 89
imp 387 40185
imp 40186 89
imp 40187 89
all 40188
imp 40189 89
imp 40190 89
all 40191
imp 40192 89
imp 40155 572
imp 40173 40194
imp 40193 40195
imp 40144 40196
imp 5961 40197
imp 5961 40198
all 40199
all 40200
imp 40173 1207
imp 40193 40202
imp 450 40203
imp 5961 40204
imp 5961 40205
all 40206
all 40207
all 40208
imp 40193 1208
imp 450 40210
imp 448 40211
imp 5961 40212
all 40213
all 40214
all 40215
all 40216
spec 1217 51 3486
spec 40217 51 40218
spec 40209 371 40219
spec 40201 51 40220
spec 40182 51 40221
spec 40162 371 40222
mp 5961 40223 7608
mp 5961 40224 7608
subst 2018 371 0 3486 7943
mp 22844 22846 40226
intro 40227
mp 40144 40225 40228
spec 1137 51 3486
mp 40143 40229 40230
mp 40143 40231 40230
spec 1137 371 3486
mp 40101 40232 40233
mp 7940 40234 7944
intro 40235
mp 1219 40059 40236
intro 40237
= 40026 1112
imp 40239 89
all 40240
imp 40241 89
+ 1117 8909
= 17 40243
imp 40244 89
all 40245
imp 40246 89
imp 40247 89
imp 40242 40248
imp 40249 89
imp 40250 89
imp 40010 40251
imp 40252 89
imp 40253 89
imp 387 40254
imp 40255 89
imp 40256 89
all 40257
imp 40258 89
imp 40259 89
all 40260
imp 40261 89
imp 440 40262
spec 1069 0 40052
spec 40263 51 40264
mp 1102 40265 38286
subst 40021 55 1 7875 40266
gen 40267
mp 1138 40238 40268
intro 40269
= 51 380
imp 40271 89
all 40272
imp 40273 89
imp 40274 89
imp 378 40275
imp 40276 89
= 51 315
imp 40278 89
all 40279
imp 40280 89
imp 40281 89
imp 313 40282
imp 40283 89
s 19458
+ 40285 1
= 40286 398
imp 40287 89
all 40288
imp 40289 89
+ 403 19458
= 51 40291
imp 40292 89
all 40293
imp 40294 89
imp 40295 89
imp 40290 40296
imp 40297 89
imp 40284 40298
imp 391 40299
all 40300
all 40301
imp 40277 89
imp 40302 40303
imp 40304 89
imp 40305 89
imp 40277 40306
imp 40307 89
imp 40308 89
all 40309
imp 40310 89
spec 1100 51 3486
s 1849
= 372 40313
imp 40314 89
all 40315
imp 40316 89
* 1 40313
+ 40318 51
= 51 40319
imp 40320 89
all 40321
imp 40322 89
imp 40323 89
imp 40317 40324
imp 40325 89
* 183 51
s 40327
= 7 40328
imp 40329 89
all 40330
imp 40331 89
* 1 40328
+ 40333 5
= 51 40334
imp 40335 89
all 40336
imp 40337 89
imp 40338 89
imp 40332 40339
imp 40340 89
+ 33017 1
* 396 51
s 40343
= 40342 40344
imp 40345 89
all 40346
imp 40347 89
* 1 40344
+ 40349 8802
= 51 40350
imp 40351 89
all 40352
imp 40353 89
imp 40354 89
imp 40348 40355
imp 40356 89
imp 40341 40357
imp 391 40358
all 40359
all 40360
imp 40326 89
imp 40361 40362
imp 40363 89
imp 40364 89
imp 40326 40365
imp 40366 89
spec 40309 51 3486
= 20998 40313
spec 40315 0 3486
= 1 40313
= 40313 1
= 40313 208
refl 40313
law 40374
subst 40373 1849 51 3855 40375
subst 40372 371 3748 3829 40376
subst 40371 40313 3748 40377 40375
subst 21001 3748 40313 40378 21006
mp 40369 40370 40379
intro 40380
mp 40317 3486 40381
* 0 40313
+ 40383 51
= 51 40384
spec 40321 0 3486
= 1 40384
= 40384 1
= 40384 9282
= 40383 1
* 0 3748
spec 49 3748 3486
= 40383 48
refl 40383
law 40394
subst 40393 40313 3748 40377 40395
subst 40390 40391 0 40392 40396
refl 40384
law 40398
subst 40389 40383 0 40397 40399
subst 40388 20851 51 20852 40400
subst 40387 40384 51 40401 40399
mp 40385 40386 40402
intro 40403
mp 40323 40382 40404
intro 40405
mp 40326 3486 40406
= 416 0
imp 40408 89
all 40409
imp 40410 89
imp 112 4996
imp 40411 40412
spec 30003 0 30004
spec 40413 5 40414
mp 391 40415 3486
mp 25082 40416 25084
mp 30074 30075 40417
intro 40418
dne 40419
intro 40420
intro 40421
gen 40422
gen 40423
mp 40361 3486 40424
mp 40326 40425 40406
intro 40426
mp 40364 40407 40427
intro 40428
mp 40367 40368 40429
intro 40430
mp 40311 40312 40431
intro 40432
gen 40433
mp 1103 40270 40434
intro 40435
s 13783
+ 40437 1
= 40438 36178
imp 40439 89
all 40440
imp 40441 89
+ 36183 13783
= 17 40443
imp 40444 89
all 40445
imp 40446 89
imp 40447 89
imp 40442 40448
imp 40449 89
imp 40450 89
imp 36175 40451
imp 40452 89
imp 40453 89
imp 387 40454
imp 40455 89
imp 40456 89
all 40457
imp 40458 89
imp 40459 89
all 40460
imp 40461 89
s 13946
+ 40463 1
= 40464 37497
imp 40465 89
all 40466
imp 40467 89
+ 37502 13946
= 17 40469
imp 40470 89
all 40471
imp 40472 89
imp 40473 89
imp 40468 40474
imp 40475 89
imp 40476 89
imp 37494 40477
imp 40478 89
imp 40479 89
imp 387 40480
imp 40481 89
imp 40482 89
all 40483
imp 40484 89
imp 40485 89
all 40486
imp 40487 89
= 7 714
imp 40489 89
all 40490
imp 40491 89
* 1 714
+ 40493 5
= 392 40494
imp 40495 89
all 40496
imp 40497 89
imp 40498 89
imp 40492 40499
imp 40500 89
imp 40501 322
imp 37491 40502
all 40503
all 40504
imp 40505 89
imp 40476 40506
imp 40507 89
imp 40508 89
all 40509
imp 40510 89
imp 40511 89
all 40512
imp 845 322
imp 37611 40514
all 40515
all 40516
imp 40517 89
imp 37630 40518
imp 40519 89
imp 40520 89
all 40521
imp 40522 89
imp 40523 89
all 40524
imp 40525 89
= 496 933
imp 40527 89
all 40528
imp 40529 89
imp 40530 89
imp 931 40531
imp 40532 89
imp 40533 322
imp 925 40534
all 40535
all 40536
imp 40537 89
imp 921 40538
imp 40539 89
imp 40540 89
all 40541
imp 40542 89
imp 40543 89
all 40544
imp 40545 89
all 40546
all 40547
spec 956 5 3486
spec 40548 1 40549
spec 954 276 40550
spec 40526 2800 40551
* 392 540
s 40553
+ 40554 1
= 40555 37617
imp 40556 89
all 40557
imp 40558 89
+ 37622 40553
= 17 40560
imp 40561 89
all 40562
imp 40563 89
imp 40564 89
imp 40559 40565
imp 40566 89
imp 40567 89
imp 37614 40568
imp 40569 89
imp 40570 89
imp 387 40571
imp 40572 89
imp 40573 89
all 40574
imp 40575 89
imp 40576 89
all 40577
imp 40578 89
= 184 1580
imp 40580 89
all 40581
imp 40582 89
imp 40583 3679
all 40584
all 40585
* 836 496
s 40587
+ 40588 1
s 6998
* 40590 5
s 40591
= 40589 40592
imp 40593 89
all 40594
imp 40595 89
* 1 40592
+ 40597 40587
= 17 40598
imp 40599 89
all 40600
imp 40601 89
imp 40602 89
imp 40596 40603
imp 40604 89
imp 40605 89
imp 40586 40606
imp 40607 89
imp 40608 89
imp 387 40609
imp 40610 89
imp 40611 89
all 40612
imp 40613 89
imp 40614 89
all 40615
imp 40616 89
= 127 380
imp 40618 89
all 40619
imp 40620 89
imp 40621 89
imp 378 40622
imp 40623 89
= 255 459
imp 40625 89
all 40626
imp 40627 89
imp 40628 89
imp 458 40629
imp 40630 89
imp 37855 40631
imp 37611 40632
all 40633
all 40634
= 127 40560
imp 40636 89
all 40637
imp 40638 89
imp 40639 89
imp 40559 40640
imp 40641 89
imp 40642 89
imp 40635 40643
imp 40644 89
imp 40645 89
imp 40624 40646
imp 40647 89
imp 40648 89
all 40649
imp 40650 89
spec 40615 5 3486
spec 40649 1 3486
= 372 25064
imp 40654 89
all 40655
imp 40656 89
* 1 25064
+ 40658 51
= 142 40659
imp 40660 89
all 40661
imp 40662 89
imp 40663 89
imp 40657 40664
imp 40665 89
= 585 1029
imp 40667 89
all 40668
imp 40669 89
= 585 20632
imp 40671 89
all 40672
imp 40673 89
s 12478
= 7 40675
imp 40676 89
all 40677
imp 40678 89
* 1 40675
+ 40680 5
= 255 40681
imp 40682 89
all 40683
imp 40684 89
imp 40685 89
imp 40679 40686
imp 40687 89
= 7 19229
imp 40689 89
all 40690
imp 40691 89
+ 37922 5
= 127 40693
imp 40694 89
all 40695
imp 40696 89
imp 40697 89
imp 40692 40698
imp 40699 89
imp 40688 40700
imp 40674 40701
spec 40504 0 3486
spec 40702 51 40703
spec 589 255 3486
mp 40670 40704 40705
mp 40666 40706 3486
mp 387 3486 40707
= 5 836
imp 40709 89
* 396 255
s 40711
= 499 40712
imp 40713 89
all 40714
imp 40715 89
* 1 40712
+ 40717 497
= 392 40718
imp 40719 89
all 40720
imp 40721 89
imp 40722 89
imp 40716 40723
imp 40724 89
= 33280 6998
imp 40726 89
all 40727
imp 40728 89
= 1894 1682
imp 40730 89
all 40731
imp 40732 89
* 1893 392
s 40734
= 7 40735
imp 40736 89
all 40737
imp 40738 89
* 1 40735
+ 40740 5
= 836 40741
imp 40742 89
all 40743
imp 40744 89
imp 40745 89
imp 40739 40746
imp 40747 89
* 1893 142
s 40749
= 7 40750
imp 40751 89
all 40752
imp 40753 89
* 1 40750
+ 40755 5
= 255 40756
imp 40757 89
all 40758
imp 40759 89
imp 40760 89
imp 40754 40761
imp 40762 89
imp 40748 40763
imp 40733 40764
imp 940 40501
imp 40583 40766
all 40767
spec 40768 6 3486
spec 40765 19758 40769
= 1894 6
imp 40771 89
all 40772
imp 40773 89
imp 4996 40774
spec 190 6 3486
spec 40775 836 40776
mp 36207 40777 3486
mp 40729 40770 40778
* 276 392
s 40780
= 7 40781
imp 40782 89
all 40783
imp 40784 89
* 1 40781
+ 40786 5
= 836 40787
imp 40788 89
all 40789
imp 40790 89
imp 40791 89
imp 40785 40792
imp 40793 89
= 454 40735
imp 40795 89
all 40796
imp 40797 89
+ 40740 452
= 836 40799
imp 40800 89
all 40801
imp 40802 89
imp 40803 89
imp 40798 40804
imp 40805 89
imp 40794 40806
imp 29009 40807
* 396 836
s 40809
= 3666 40810
imp 40811 89
all 40812
imp 40813 89
* 1 40810
+ 40815 3664
= 540 40816
imp 40817 89
all 40818
imp 40819 89
imp 40820 89
imp 40814 40821
imp 40822 89
imp 940 40823
imp 36485 40824
all 40825
spec 40826 5 3486
spec 40808 1 40827
mp 36207 40828 3486
all 40768
= 184 7114
imp 40831 89
all 40832
imp 40833 89
imp 40834 973
all 40835
all 40836
= 416 1682
imp 40838 89
all 40839
imp 40840 89
imp 363 40794
imp 40841 40842
imp 40837 40843
= 184 33890
imp 40845 89
all 40846
imp 40847 89
* 183 496
s 40849
= 7 40850
imp 40851 89
all 40852
imp 40853 89
* 1 40850
+ 40855 5
= 451 40856
imp 40857 89
all 40858
imp 40859 89
imp 40860 89
imp 40854 40861
imp 40862 89
imp 40863 940
imp 40848 40864
all 40865
all 40866
imp 40501 940
imp 40583 40868
imp 40867 40869
all 40870
* 183 451
s 40872
= 7 40873
imp 40874 89
all 40875
imp 40876 89
* 1 40873
+ 40878 5
= 1674 40879
imp 40880 89
all 40881
imp 40882 89
imp 40883 89
imp 40877 40884
imp 40885 89
imp 40886 972
imp 829 40887
all 40888
all 40889
imp 845 972
imp 980 40891
imp 40890 40892
all 40893
all 40894
* 183 1674
s 40896
= 7 40897
imp 40898 89
all 40899
imp 40900 89
* 1 40897
+ 40902 5
= 1572 40903
imp 40904 89
all 40905
imp 40906 89
imp 40907 89
imp 40901 40908
imp 40909 89
= 451 838
imp 40911 89
all 40912
imp 40913 89
imp 40914 89
imp 835 40915
imp 40916 89
imp 40910 40917
imp 829 40918
all 40919
all 40920
= 540 886
imp 40922 89
all 40923
imp 40924 89
imp 40925 89
imp 884 40926
imp 40927 89
imp 40928 40863
imp 980 40929
imp 40921 40930
all 40931
all 40932
all 40933
* 183 1572
s 40935
= 7 40936
imp 40937 89
all 40938
imp 40939 89
* 1 40936
+ 40941 5
= 4307 40942
imp 40943 89
all 40944
imp 40945 89
imp 40946 89
imp 40940 40947
imp 40948 89
imp 40949 845
imp 829 40950
all 40951
all 40952
imp 987 40886
imp 980 40954
imp 40953 40955
all 40956
all 40957
all 40958
all 40959
= 4580 965
imp 40961 89
all 40962
imp 40963 89
imp 40964 89
imp 963 40965
imp 40966 89
imp 40967 845
imp 829 40968
all 40969
all 40970
= 1572 838
imp 40972 89
all 40973
imp 40974 89
imp 40975 89
imp 835 40976
imp 40977 89
imp 987 40978
imp 980 40979
imp 40971 40980
all 40981
all 40982
all 40983
all 40984
all 40985
spec 996 255 3486
spec 40986 142 40987
spec 40960 127 40988
spec 40934 17 40989
spec 40895 20632 40990
spec 40871 5 40991
spec 40844 1 40992
mp 40830 40993 3486
mp 37491 40994 3486
mp 322 40995 3486
mp 40501 40829 40996
mp 40725 40779 40997
intro 40998
= 25 540
imp 41000 89
all 41001
imp 41002 89
imp 2234 4996
imp 136 41004
spec 225 5 3486
spec 41005 836 41006
spec 5142 836 5143
mp 37491 41008 3486
mp 41003 41007 41009
mp 40710 41010 3486
mp 36207 40999 41011
mp 511 3486 41012
intro 41013
* 17 451
s 41015
+ 41016 1
* 33342 142
s 41018
= 41017 41019
imp 41020 89
all 41021
imp 41022 89
* 1 41019
+ 41024 41015
= 255 41025
imp 41026 89
all 41027
imp 41028 89
imp 41029 89
imp 41023 41030
imp 41031 89
subst 1998 5 836 3486 4888
s 1682
* 41034 142
s 41035
= 454 41036
imp 41037 89
all 41038
imp 41039 89
* 1 41036
+ 41041 452
= 255 41042
imp 41043 89
all 41044
imp 41045 89
imp 41046 89
imp 41040 41047
imp 41048 89
* 6998 127
s 41050
= 7 41051
imp 41052 89
all 41053
imp 41054 89
* 1 41051
+ 41056 5
= 142 41057
imp 41058 89
all 41059
imp 41060 89
imp 41061 89
imp 41055 41062
imp 41063 89
= 20633 41051
imp 41065 89
all 41066
imp 41067 89
+ 41056 836
= 142 41069
imp 41070 89
all 41071
imp 41072 89
imp 41073 89
imp 41068 41074
imp 41075 89
* 1682 142
s 41077
= 34739 41078
imp 41079 89
all 41080
imp 41081 89
* 1 41078
+ 41083 540
= 255 41084
imp 41085 89
all 41086
imp 41087 89
imp 41088 89
imp 41082 41089
imp 41090 89
= 7 41078
imp 41092 89
all 41093
imp 41094 89
+ 41083 5
= 255 41096
imp 41097 89
all 41098
imp 41099 89
imp 41100 89
imp 41095 41101
imp 41102 89
imp 41103 7390
imp 41091 41104
* 1580 255
s 41106
= 184 41107
imp 41108 89
all 41109
imp 41110 89
* 1 41107
+ 41112 17
= 392 41113
imp 41114 89
all 41115
imp 41116 89
imp 41117 89
imp 41111 41118
imp 41119 89
= 7 41107
imp 41121 89
all 41122
imp 41123 89
+ 41112 5
= 392 41125
imp 41126 89
all 41127
imp 41128 89
imp 41129 89
imp 41124 41130
imp 41131 89
imp 41132 119
imp 41120 41133
all 41134
= 184 40781
imp 41136 89
all 41137
imp 41138 89
+ 40786 17
= 836 41140
imp 41141 89
all 41142
imp 41143 89
imp 41144 89
imp 41139 41145
imp 41146 89
imp 40794 119
imp 41147 41148
all 41149
all 41150
= 540 344
imp 41152 89
all 41153
imp 41154 89
imp 41155 89
imp 342 41156
imp 41157 89
= 540 356
imp 41159 89
all 41160
imp 41161 89
imp 41162 89
imp 355 41163
imp 41164 89
imp 41165 119
imp 41158 41166
all 41167
all 41168
all 41169
spec 369 127 3486
spec 41170 17 41171
spec 41151 836 41172
spec 41135 392 41173
spec 41105 1 41174
* 6998 255
s 41176
= 20633 41177
imp 41178 89
all 41179
imp 41180 89
* 1 41177
+ 41182 836
= 392 41183
imp 41184 89
all 41185
imp 41186 89
imp 41187 89
imp 41181 41188
imp 41189 89
= 34739 6998
imp 41191 89
all 41192
imp 41193 89
= 6963 1682
imp 41195 89
all 41196
imp 41197 89
* 1682 392
s 41199
= 7 41200
imp 41201 89
all 41202
imp 41203 89
* 1 41200
+ 41205 5
= 836 41206
imp 41207 89
all 41208
imp 41209 89
imp 41210 89
imp 41204 41211
imp 41212 89
imp 41213 41103
imp 41198 41214
spec 40768 836 3486
spec 41215 392 41216
spec 107 20632 3486
mp 41194 41217 41218
mp 41190 41219 3486
mp 41076 41175 41220
= 184 758
imp 41222 89
all 41223
imp 41224 89
* 1 758
+ 41226 17
= 255 41227
imp 41228 89
all 41229
imp 41230 89
imp 41231 89
imp 41225 41232
imp 41233 89
subst 41234 5 836 3486 3486
mp 41064 41221 41235
subst 41049 392 1 41236 3486
subst 41032 836 5 41033 41237
mp 511 3486 41238
intro 41239
mp 40710 41014 41240
intro 41241
dne 41242
intro 41243
intro 41244
gen 41245
gen 41246
mp 37494 3486 41247
mp 40476 41248 3486
intro 41249
mp 40479 40708 41250
intro 41251
mp 40482 40653 41252
intro 41253
mp 40651 40652 41254
intro 41255
intro 41256
mp 40505 3486 3486
intro 41258
intro 41259
mp 40507 3486 41260
intro 41261
dne 41262
mp 40505 41257 41263
intro 41264
mp 40476 3486 3486
intro 41266
intro 41267
mp 40507 3486 41268
intro 41269
dne 41270
mp 40476 41265 41271
intro 41272
mp 40508 41273 3486
mp 40617 3486 41274
intro 41275
gen 41276
mp 40510 3486 41277
intro 41278
dne 41279
mp 40579 3486 41280
intro 41281
gen 41282
mp 40513 40552 41283
intro 41284
dne 41285
intro 41286
mp 921 3486 3486
intro 41288
intro 41289
mp 1018 3486 41290
intro 41291
dne 41292
mp 921 41287 41293
intro 41294
mp 1016 3486 3486
intro 41296
intro 41297
mp 1018 3486 41298
intro 41299
dne 41300
mp 1016 41295 41301
intro 41302
mp 1019 3486 3486
intro 41304
intro 41305
mp 1021 3486 41306
intro 41307
dne 41308
mp 1019 41303 41309
intro 41310
mp 1021 3486 38251
intro 41312
dne 41313
mp 387 41311 41314
intro 41315
mp 1022 41316 3486
mp 40488 3486 41317
intro 41318
gen 41319
mp 1024 3486 41320
intro 41321
dne 41322
mp 40462 3486 41323
intro 41324
gen 41325
mp 1027 3486 41326
intro 41327
dne 41328
intro 41329
gen 41330
gen 41331
gen 41332
mp 1071 40436 41333
intro 41334
* 276 836
s 41336
= 7 41337
imp 41338 89
all 41339
imp 41340 89
* 1 41337
+ 41342 5
= 540 41343
imp 41344 89
all 41345
imp 41346 89
imp 41347 89
imp 41341 41348
imp 41349 89
imp 41350 89
all 41351
imp 972 89
all 41353
imp 41354 89
= 451 315
imp 41356 89
all 41357
imp 41358 89
imp 41359 89
imp 313 41360
imp 41361 89
imp 41362 89
all 41363
imp 41364 89
all 41365
spec 673 392 3486
spec 41366 255 41367
spec 41355 5 41368
= 184 41337
imp 41370 89
all 41371
imp 41372 89
+ 41342 17
= 540 41374
imp 41375 89
all 41376
imp 41377 89
imp 41378 89
imp 41373 41379
imp 41380 89
* 253 540
s 41382
= 7 41383
imp 41384 89
all 41385
imp 41386 89
* 1 41383
+ 41388 5
= 496 41389
imp 41390 89
all 41391
imp 41392 89
imp 41393 89
imp 41387 41394
imp 41395 89
* 253 392
s 41397
= 184 41398
imp 41399 89
all 41400
imp 41401 89
* 1 41398
+ 41403 17
= 836 41404
imp 41405 89
all 41406
imp 41407 89
imp 41408 89
imp 41402 41409
imp 41410 89
= 7 41398
imp 41412 89
all 41413
imp 41414 89
+ 41403 5
= 836 41416
imp 41417 89
all 41418
imp 41419 89
imp 41420 89
imp 41415 41421
imp 41422 89
imp 41423 119
imp 41411 41424
* 256 836
s 41426
= 184 41427
imp 41428 89
all 41429
imp 41430 89
* 1 41427
+ 41432 17
= 540 41433
imp 41434 89
all 41435
imp 41436 89
imp 41437 89
imp 41431 41438
imp 41439 89
= 7 41427
imp 41441 89
all 41442
imp 41443 89
+ 41432 5
= 540 41445
imp 41446 89
all 41447
imp 41448 89
imp 41449 89
imp 41444 41450
imp 41451 89
imp 41452 119
imp 41440 41453
all 41454
* 276 540
s 41456
= 184 41457
imp 41458 89
all 41459
imp 41460 89
* 1 41457
+ 41462 17
= 496 41463
imp 41464 89
all 41465
imp 41466 89
imp 41467 89
imp 41461 41468
imp 41469 89
= 7 41457
imp 41471 89
all 41472
imp 41473 89
+ 41462 5
= 496 41475
imp 41476 89
all 41477
imp 41478 89
imp 41479 89
imp 41474 41480
imp 41481 89
imp 41482 119
imp 41470 41483
all 41484
all 41485
= 451 344
imp 41487 89
all 41488
imp 41489 89
imp 41490 89
imp 342 41491
imp 41492 89
= 451 356
imp 41494 89
all 41495
imp 41496 89
imp 41497 89
imp 355 41498
imp 41499 89
imp 41500 119
imp 41493 41501
all 41502
all 41503
all 41504
spec 369 255 3486
spec 41505 142 41506
spec 41486 17 41507
spec 41455 1 41508
spec 41425 5 41509
imp 41396 41423
imp 8334 41511
imp 925 40864
all 41513
spec 41514 17 3486
spec 41512 1 41515
mp 8531 41516 3486
mp 41350 41517 3486
mp 37973 41510 41518
mp 38139 41519 3486
subst 41396 1 5 41520 3486
mp 41381 3486 41521
intro 41522
gen 41523
mp 41352 41369 41524
intro 41525
dne 41526
intro 41527
intro 41528
intro 41529
gen 41530
gen 41531
gen 41532
gen 41533
gen 41534
gen 41535
gen 41536
mp 997 41335 41537
intro 41538
imp 701 637
imp 598 41540
all 41541
= 30194 5
imp 41543 89
all 41544
imp 41545 89
imp 41546 89
imp 41542 41547
imp 41548 89
imp 41549 89
imp 598 41550
imp 41551 89
imp 41552 89
all 41553
+ 392 127
+ 41555 1
= 41556 5
imp 41557 89
all 41558
imp 41559 89
imp 41560 89
imp 640 41561
imp 41562 89
imp 41563 89
imp 598 41564
imp 41565 89
imp 41566 89
all 41567
imp 41568 89
spec 650 128 3486
spec 41569 5 41570
imp 972 322
imp 1385 41572
all 41573
all 41574
imp 41575 89
imp 1444 41576
imp 41577 89
imp 41578 89
all 41579
imp 41580 89
imp 41581 89
all 41582
imp 41583 89
imp 940 893
imp 925 41585
all 41586
all 41587
imp 41588 89
all 41589
= 8 255
imp 41591 89
all 41592
imp 41593 89
imp 41594 637
imp 598 41595
all 41596
imp 972 893
imp 1385 41598
all 41599
all 41600
imp 41601 89
all 41602
imp 41603 89
imp 8343 41604
imp 41597 41605
imp 598 41606
= 6606 5
imp 41608 89
all 41609
imp 41610 89
imp 40863 893
imp 829 41612
all 41613
all 41614
imp 41615 89
all 41616
imp 41617 89
imp 41611 41618
imp 640 41619
imp 598 41620
all 41621
= 1674 838
imp 41623 89
all 41624
imp 41625 89
imp 41626 89
imp 835 41627
imp 41628 89
imp 41629 893
imp 829 41630
all 41631
all 41632
imp 41633 89
all 41634
imp 41635 89
imp 38018 41636
imp 640 41637
imp 598 41638
all 41639
all 41640
spec 906 142 3486
spec 41641 127 41642
spec 41622 17 41643
spec 41607 1 41644
mp 598 41645 3486
mp 41542 41646 3486
= 7006 22374
imp 41648 89
all 41649
imp 41650 89
= 8339 41555
imp 41652 89
all 41653
imp 41654 89
imp 41560 8343
imp 41655 41656
= 6606 17
imp 41658 89
all 41659
imp 41660 89
imp 123 41611
imp 41661 41662
all 41663
spec 140 142 3486
spec 41664 9218 41665
spec 41657 1 41666
= 9218 9218
spec 41649 5 3486
refl 9218
law 41670
mp 41668 41669 41671
intro 41672
mp 41651 41667 41673
mp 41546 41674 3486
mp 7010 41647 41675
= 471 36212
imp 41677 89
all 41678
imp 41679 89
+ 36217 255
= 17 41681
imp 41682 89
all 41683
imp 41684 89
imp 41685 89
imp 41680 41686
imp 41687 89
imp 40863 322
imp 36207 41689
all 41690
all 41691
imp 41692 89
imp 41688 41693
imp 41694 89
imp 41695 89
all 41696
imp 41697 89
imp 41698 89
all 41699
imp 41700 89
s 32941
= 254 41702
imp 41703 89
all 41704
imp 41705 89
* 1 41702
+ 41707 142
= 5 41708
imp 41709 89
all 41710
imp 41711 89
imp 41712 89
imp 41706 41713
imp 41714 89
= 142 40494
imp 41716 89
all 41717
imp 41718 89
imp 41719 89
imp 40492 41720
imp 41721 89
= 127 40494
imp 41723 89
all 41724
imp 41725 89
imp 41726 89
imp 40492 41727
imp 41728 89
imp 41722 41729
imp 1385 41730
all 41731
all 41732
imp 41733 89
imp 41715 41734
imp 41735 89
imp 41736 89
all 41737
imp 41594 749
imp 598 41739
all 41740
imp 31010 815
imp 598 41742
all 41743
* 1029 142
s 41745
= 184 41746
imp 41747 89
all 41748
imp 41749 89
* 1 41746
+ 41751 17
= 5 41752
imp 41753 89
all 41754
imp 41755 89
imp 41756 89
imp 41750 41757
imp 41758 89
= 255 838
imp 41760 89
all 41761
imp 41762 89
imp 41763 89
imp 835 41764
imp 41765 89
imp 41766 852
imp 36207 41767
all 41768
all 41769
imp 41770 89
imp 41759 41771
imp 41772 89
imp 41773 89
all 41774
imp 41775 89
imp 633 41776
imp 41744 41777
imp 811 41778
imp 633 705
imp 598 41780
all 41781
= 5 38132
imp 41783 89
all 41784
imp 41785 89
imp 41786 89
imp 38131 41787
imp 41788 89
= 392 933
imp 41790 89
all 41791
imp 41792 89
imp 41793 89
imp 931 41794
imp 41795 89
= 127 933
imp 41797 89
all 41798
imp 41799 89
imp 41800 89
imp 931 41801
imp 41802 89
imp 41796 41803
imp 829 41804
all 41805
all 41806
imp 41807 89
imp 41789 41808
imp 41809 89
imp 41810 89
all 41811
imp 41812 89
imp 701 41813
imp 41782 41814
imp 697 41815
all 41816
spec 868 1 3486
spec 867 5 41818
spec 41817 127 41819
spec 41779 17 41820
mp 594 41821 3486
mp 41741 41822 3486
= 41556 17
imp 41824 89
all 41825
imp 41826 89
= 128 41555
imp 41828 89
all 41829
imp 41830 89
+ 836 142
= 143 41832
imp 41833 89
all 41834
imp 41835 89
+ 41832 1
= 41837 5
imp 41838 89
all 41839
imp 41840 89
imp 41841 878
imp 41836 41842
spec 19354 22374 19355
spec 41843 5 41844
= 22423 22374
spec 41829 255 3486
spec 29641 255 29642
mp 41846 41847 41848
intro 41849
mp 41831 41845 41850
mp 41827 41851 3486
mp 132 41823 41852
imp 40886 322
imp 36451 41854
all 41855
all 41856
imp 41857 89
imp 36469 41858
imp 41859 89
imp 41860 89
all 41861
imp 41862 89
imp 41863 89
all 41864
imp 41865 89
spec 41864 1 3486
imp 972 41729
imp 1385 41868
all 41869
all 41870
imp 41871 89
imp 41715 41872
imp 41873 89
spec 41696 17 3486
mp 41715 3486 3486
= 255 40787
imp 41877 89
all 41878
imp 41879 89
imp 41880 89
imp 40785 41881
imp 41882 89
= 142 40787
imp 41884 89
all 41885
imp 41886 89
imp 41887 89
imp 40785 41888
imp 41889 89
imp 41883 41890
imp 28987 41891
= 255 933
imp 41893 89
all 41894
imp 41895 89
imp 41896 89
imp 931 41897
imp 41898 89
imp 41796 41899
imp 36451 41900
all 41901
spec 41902 5 3486
spec 41892 1 41903
mp 1385 41904 3486
* 276 496
s 41906
= 7 41907
imp 41908 89
all 41909
imp 41910 89
* 1 41907
+ 41912 5
= 451 41913
imp 41914 89
all 41915
imp 41916 89
imp 41917 89
imp 41911 41918
imp 41919 89
imp 41920 41883
imp 28987 41921
imp 40886 41796
imp 36451 41923
all 41924
spec 41925 5 3486
spec 41922 1 41926
mp 1385 41927 3486
mp 972 41928 3486
mp 41722 41905 41929
intro 41930
intro 41931
gen 41932
gen 41933
mp 41871 41876 41934
intro 41935
mp 41874 41875 41936
intro 41937
mp 41698 41867 41938
intro 41939
intro 41940
mp 41733 3486 3486
intro 41942
intro 41943
mp 41735 3486 41944
intro 41945
dne 41946
mp 41733 41941 41947
intro 41948
intro 41876
intro 41950
mp 41735 3486 41951
intro 41952
dne 41953
mp 41715 41949 41954
intro 41955
mp 41736 41956 3486
mp 41866 3486 41957
intro 41958
gen 41959
mp 41738 41853 41960
intro 41961
dne 41962
mp 41701 3486 41963
intro 41964
gen 41965
mp 41590 41676 41966
intro 41967
dne 41968
intro 41969
mp 41546 3486 3486
intro 41971
intro 41972
mp 41548 3486 41973
intro 41974
dne 41975
mp 41546 41970 41976
intro 41977
mp 41542 3486 3486
intro 41979
intro 41980
mp 41548 3486 41981
intro 41982
dne 41983
mp 41542 41978 41984
intro 41985
mp 41549 3486 3486
intro 41987
intro 41988
mp 41551 3486 41989
intro 41990
dne 41991
mp 41549 41986 41992
intro 41993
mp 598 3486 3486
intro 41995
intro 41996
mp 41551 3486 41997
intro 41998
dne 41999
mp 598 41994 42000
intro 42001
mp 41552 42002 3486
mp 41584 3486 42003
intro 42004
gen 42005
mp 41554 41571 42006
intro 42007
dne 42008
gen 42009
gen 42010
gen 42011
gen 42012
mp 957 41539 42013
intro 42014
imp 940 41729
imp 2724 42016
all 42017
all 42018
imp 42019 89
all 42020
imp 42021 89
imp 633 42022
all 42023
spec 42023 5 3486
mp 25063 42025 25106
intro 42026
= 184 253
imp 42028 89
all 42029
imp 42030 89
imp 42031 42016
all 42032
all 42033
imp 42034 89
all 42035
imp 42036 89
imp 756 42037
imp 42023 42038
all 42039
imp 391 894
all 42041
all 42042
imp 42043 89
all 42044
imp 42045 89
imp 25082 42046
ind 42023
= 0 315
imp 42049 89
all 42050
imp 42051 89
imp 42052 89
imp 313 42053
imp 42054 89
imp 40501 42055
imp 391 42056
all 42057
all 42058
spec 42044 0 3486
mp 42059 42060 40424
intro 42061
intro 42062
mp 42047 42048 42063
mp 633 3486 3486
= 184 256
imp 42066 89
all 42067
imp 42068 89
imp 972 852
imp 42069 42070
all 42071
all 42072
imp 42073 89
all 42074
imp 42075 89
imp 40794 89
all 42077
imp 940 89
all 42079
imp 42080 89
= 496 315
imp 42082 89
all 42083
imp 42084 89
imp 42085 89
imp 313 42086
imp 42087 89
imp 42088 89
all 42089
imp 42090 89
all 42091
spec 673 255 3486
spec 42092 142 42093
spec 42081 5 42094
imp 40863 41803
imp 1033 42096
all 42097
all 42098
imp 42099 89
all 42100
imp 42101 89
* 253 255
s 42103
= 184 42104
imp 42105 89
all 42106
imp 42107 89
* 1 42104
+ 42109 17
= 5 42110
imp 42111 89
all 42112
imp 42113 89
imp 42114 89
imp 42108 42115
imp 42116 89
imp 41899 41803
imp 925 42118
all 42119
all 42120
imp 42121 89
imp 42117 42122
imp 42123 89
imp 42124 89
all 42125
imp 41594 2785
imp 598 42127
all 42128
* 256 392
s 42130
= 184 42131
imp 42132 89
all 42133
imp 42134 89
* 1 42131
+ 42136 17
= 5 42137
imp 42138 89
all 42139
imp 42140 89
imp 42141 89
imp 42135 42142
imp 42143 89
= 392 965
imp 42145 89
all 42146
imp 42147 89
imp 42148 89
imp 963 42149
imp 42150 89
= 127 965
imp 42152 89
all 42153
imp 42154 89
imp 42155 89
imp 963 42156
imp 42157 89
imp 42151 42158
imp 1385 42159
all 42160
all 42161
imp 42162 89
imp 42144 42163
imp 42164 89
imp 42165 89
all 42166
imp 42167 89
imp 41594 42168
imp 42129 42169
imp 2402 42170
imp 633 5270
imp 598 42172
all 42173
= 5 41374
imp 42175 89
all 42176
imp 42177 89
imp 42178 89
imp 41373 42179
imp 42180 89
= 836 40856
imp 42182 89
all 42183
imp 42184 89
imp 42185 89
imp 40854 42186
imp 42187 89
= 127 40856
imp 42189 89
all 42190
imp 42191 89
imp 42192 89
imp 40854 42193
imp 42194 89
imp 42188 42195
imp 829 42196
all 42197
all 42198
imp 42199 89
imp 42181 42200
imp 42201 89
imp 42202 89
all 42203
imp 42204 89
imp 31010 42205
imp 42174 42206
imp 7040 42207
all 42208
= 540 838
imp 42210 89
all 42211
imp 42212 89
imp 42213 89
imp 835 42214
imp 42215 89
imp 42216 852
imp 829 42217
all 42218
all 42219
imp 42220 89
imp 825 42221
imp 42222 89
imp 42223 89
all 42224
imp 42225 89
imp 633 42226
imp 818 42227
imp 811 42228
all 42229
all 42230
spec 868 5 3486
spec 42231 127 42232
spec 42209 17 42233
spec 42171 1 42234
mp 697 42235 3486
= 8 836
imp 42237 89
all 42238
imp 42239 89
imp 42240 2785
imp 598 42241
spec 42242 1 3486
mp 598 42243 3486
= 143 392
imp 42245 89
all 42246
imp 42247 89
imp 7010 123
imp 26068 42249
spec 140 1 3486
spec 139 127 42251
spec 42250 255 42252
mp 701 42253 3486
mp 42248 42254 3486
mp 31010 42244 42255
intro 42256
intro 42257
gen 42258
mp 708 42236 42259
= 6606 142
imp 42261 89
all 42262
imp 42263 89
imp 38018 123
imp 41003 42265
spec 139 392 42251
spec 42266 127 42267
* 253 836
s 42269
= 7 42270
imp 42271 89
all 42272
imp 42273 89
* 1 42270
+ 42275 5
= 540 42276
imp 42277 89
all 42278
imp 42279 89
imp 42280 89
imp 42274 42281
imp 42282 89
= 8 540
imp 42284 89
all 42285
imp 42286 89
imp 42283 42287
= 8 496
imp 42289 89
all 42290
imp 42291 89
imp 972 42292
all 42293
= 8 451
imp 42295 89
all 42296
imp 42297 89
imp 41362 42298
all 42299
all 42300
spec 873 392 3486
spec 42301 255 42302
spec 42294 17 42303
spec 42288 1 42304
mp 40794 42305 3486
mp 42240 42268 42306
mp 42264 42307 3486
mp 701 42260 42308
imp 40886 42158
imp 36172 42310
all 42311
all 42312
imp 42313 89
all 42314
imp 42315 89
spec 42314 1 3486
imp 7731 89
= 416 836
imp 42319 89
all 42320
imp 42321 89
= 392 41475
imp 42323 89
all 42324
imp 42325 89
imp 42326 89
imp 41474 42327
imp 42328 89
= 142 41475
imp 42330 89
all 42331
imp 42332 89
imp 42333 89
imp 41474 42334
imp 42335 89
imp 42329 42336
imp 42322 42337
= 255 40856
imp 42339 89
all 42340
imp 42341 89
imp 42342 89
imp 40854 42343
imp 42344 89
imp 42188 42345
imp 36207 42346
all 42347
spec 42348 5 3486
spec 42338 1 42349
mp 925 42350 3486
* 276 451
s 42352
= 7 42353
imp 42354 89
all 42355
imp 42356 89
* 1 42353
+ 42358 5
= 1674 42359
imp 42360 89
all 42361
imp 42362 89
imp 42363 89
imp 42357 42364
imp 42365 89
imp 42366 42329
imp 42322 42367
imp 40910 42188
imp 36207 42369
all 42370
spec 42371 5 3486
spec 42368 1 42372
mp 925 42373 3486
mp 40863 42374 3486
mp 41899 42351 42375
intro 42376
spec 41005 255 41006
spec 5142 255 5143
mp 1033 42379 3486
mp 26073 42378 42380
mp 42318 42381 3486
mp 925 42377 42382
mp 41803 3486 42383
intro 42384
* 6 540
s 42386
= 184 42387
imp 42388 89
all 42389
imp 42390 89
* 1 42387
+ 42392 17
= 142 42393
imp 42394 89
all 42395
imp 42396 89
imp 42397 89
imp 42391 42398
imp 42399 89
subst 1998 5 255 3486 4888
* 1029 496
s 42402
= 7 42403
imp 42404 89
all 42405
imp 42406 89
* 1 42403
+ 42408 5
= 451 42409
imp 42410 89
all 42411
imp 42412 89
imp 42413 89
imp 42407 42414
imp 42415 89
* 20632 540
s 42417
= 7 42418
imp 42419 89
all 42420
imp 42421 89
* 1 42418
+ 42423 5
= 142 42424
imp 42425 89
all 42426
imp 42427 89
imp 42428 89
imp 42422 42429
imp 42430 89
= 254 42403
imp 42432 89
all 42433
imp 42434 89
+ 42408 142
= 451 42436
imp 42437 89
all 42438
imp 42439 89
imp 42440 89
imp 42435 42441
imp 42442 89
* 20632 451
s 42444
= 471 42445
imp 42446 89
all 42447
imp 42448 89
* 1 42445
+ 42450 255
= 1674 42451
imp 42452 89
all 42453
imp 42454 89
imp 42455 89
imp 42449 42456
imp 42457 89
= 7 42445
imp 42459 89
all 42460
imp 42461 89
+ 42450 5
= 1674 42463
imp 42464 89
all 42465
imp 42466 89
imp 42467 89
imp 42462 42468
imp 42469 89
imp 42470 7452
imp 42458 42471
* 6998 1674
s 42473
= 184 42474
imp 42475 89
all 42476
imp 42477 89
* 1 42474
+ 42479 17
= 1572 42480
imp 42481 89
all 42482
imp 42483 89
imp 42484 89
imp 42478 42485
imp 42486 89
= 7 42474
imp 42488 89
all 42489
imp 42490 89
+ 42479 5
= 1572 42492
imp 42493 89
all 42494
imp 42495 89
imp 42496 89
imp 42491 42497
imp 42498 89
imp 42499 119
imp 42487 42500
all 42501
* 276 1572
s 42503
= 184 42504
imp 42505 89
all 42506
imp 42507 89
* 1 42504
+ 42509 17
= 4307 42510
imp 42511 89
all 42512
imp 42513 89
imp 42514 89
imp 42508 42515
imp 42516 89
= 7 42504
imp 42518 89
all 42519
imp 42520 89
+ 42509 5
= 4307 42522
imp 42523 89
all 42524
imp 42525 89
imp 42526 89
imp 42521 42527
imp 42528 89
imp 42529 119
imp 42517 42530
all 42531
all 42532
= 4580 344
imp 42534 89
all 42535
imp 42536 89
imp 42537 89
imp 342 42538
imp 42539 89
= 4580 356
imp 42541 89
all 42542
imp 42543 89
imp 42544 89
imp 355 42545
imp 42546 89
imp 42547 119
imp 42540 42548
all 42549
all 42550
all 42551
spec 369 496 3486
spec 42552 540 42553
spec 42533 255 42554
spec 42502 127 42555
spec 42472 1 42556
mp 42443 42557 3486
mp 42416 42558 3486
subst 42431 127 1 42559 3486
intro 42560
* 6 451
s 42562
= 184 42563
imp 42564 89
all 42565
imp 42566 89
* 1 42563
+ 42568 17
= 1674 42569
imp 42570 89
all 42571
imp 42572 89
imp 42573 89
imp 42567 42574
imp 42575 89
subst 6945 255 5 42401 6947
subst 42576 5 255 42577 3486
mp 42416 42561 42578
subst 42400 255 5 42401 42579
mp 41803 3486 42580
intro 42581
mp 42318 42385 42582
intro 42583
dne 42584
intro 42585
intro 42586
gen 42587
gen 42588
mp 42099 42317 42589
intro 42590
intro 42591
mp 42121 3486 3486
intro 42593
intro 42594
mp 42123 3486 42595
intro 42596
dne 42597
mp 42121 42592 42598
intro 42599
mp 42117 3486 3486
intro 42601
intro 42602
mp 42123 3486 42603
intro 42604
dne 42605
mp 42117 42600 42606
intro 42607
mp 42124 42608 3486
mp 42316 3486 42609
intro 42610
gen 42611
mp 42126 42309 42612
intro 42613
dne 42614
mp 42102 3486 42615
intro 42616
gen 42617
mp 42078 42095 42618
intro 42619
dne 42620
mp 42076 3486 42621
intro 42622
gen 42623
mp 42021 42065 42624
intro 42625
dne 42626
intro 42627
imp 201 123
imp 30123 42629
spec 139 208 42251
spec 42630 17 42631
spec 117 1 3486
mp 117 42632 42633
mp 756 42634 3486
mp 633 42628 42635
intro 42636
intro 42637
gen 42638
mp 42040 42064 42639
mp 42024 42027 42640
intro 42641
intro 42642
intro 42643
gen 42644
gen 42645
gen 42646
gen 42647
mp 907 42015 42648
intro 42649
mp 319 3486 3486
intro 42651
intro 42652
mp 321 3486 42653
intro 42654
dne 42655
+ 5 314
= 42657 142
spec 26066 314 3486
* 5 338
+ 17 42660
= 42661 1
subst 5358 142 315 3486 6557
spec 28012 314 28013
subst 42662 315 142 42663 42664
mp 42658 42659 42665
intro 42666
mp 26068 3486 42667
intro 42668
gen 42669
mp 318 42656 42670
intro 42671
dne 42672
intro 42673
gen 42674
gen 42675
gen 42676
gen 42677
mp 874 42650 42678
intro 42679
s 31084
* 42681 1
* 42104 17
s 42683
= 42682 42684
imp 42685 89
all 42686
imp 42687 89
imp 2051 42688
all 42689
imp 42690 89
all 42691
imp 219 705
imp 598 42693
all 42694
* 6 392
s 42696
* 42697 1
* 40781 17
s 42699
= 42698 42700
imp 42701 89
all 42702
imp 42703 89
imp 756 42704
all 42705
imp 42706 89
all 42707
imp 42708 89
imp 42695 42709
imp 697 42710
spec 773 17 3486
spec 42711 5 42712
mp 811 42713 3486
mp 818 42714 3486
= 416 42104
imp 42716 89
all 42717
imp 42718 89
+ 42109 127
= 5 42720
imp 42721 89
all 42722
imp 42723 89
imp 42724 89
imp 42719 42725
imp 42726 89
imp 940 41803
imp 925 42728
all 42729
all 42730
imp 42731 89
imp 42727 42732
imp 42733 89
imp 42734 89
all 42735
imp 42736 89
* 338 5
s 42738
* 337 255
+ 42740 17
* 42739 42741
+ 255 42742
= 42743 344
imp 42744 89
all 42745
imp 42746 89
imp 42747 89
imp 342 42748
imp 42749 89
* 42131 127
s 42751
* 42130 836
+ 42753 142
* 42752 42754
+ 836 42755
= 42756 838
imp 42757 89
all 42758
imp 42759 89
imp 42760 89
imp 835 42761
imp 42762 89
imp 845 42763
imp 829 42764
all 42765
all 42766
imp 42767 89
imp 42750 42768
imp 42769 89
s 323
* 308 142
+ 42772 5
* 42771 42773
+ 142 42774
spec 42735 42775 3486
= 25 337
imp 42777 89
all 42778
imp 42779 89
spec 32376 308 32377
= 143 337
imp 42782 89
all 42783
imp 42784 89
imp 7010 136
imp 31002 42786
spec 30136 127 30137
spec 42787 308 42788
mp 25988 42789 3486
= 19341 337
imp 42791 89
all 42792
imp 42793 89
= 7006 7029
imp 42795 89
all 42796
imp 42797 89
imp 19391 7010
imp 42798 42799
= 8339 17
imp 42801 89
all 42802
imp 42803 89
imp 123 8343
imp 42804 42805
all 42806
spec 140 127 3486
spec 42807 7023 42808
spec 42800 308 42809
= 127 7023
spec 31446 7023 31447
= 1 12478
refl 7023
law 42814
subst 42813 7023 127 7024 42815
mp 42811 42812 42816
mp 19340 42810 42817
= 7030 261
imp 42819 89
all 42820
imp 42821 89
imp 7010 42822
imp 28526 42823
= 585 256
imp 42825 89
all 42826
imp 42827 89
= 7042 1389
imp 42829 89
all 42830
imp 42831 89
imp 123 42832
imp 42828 42833
all 42834
spec 7057 183 7058
spec 42835 127 42836
spec 42824 127 42837
spec 589 17 3486
mp 28522 42838 42839
mp 7028 42840 7080
mp 42794 42818 42841
mp 42785 42790 42842
mp 42780 42781 42843
mp 342 3486 42844
* 1 42773
+ 42846 142
* 42847 309
+ 42848 5
= 42775 42849
spec 42745 42847 3486
s 788
* 42852 42741
+ 255 42853
* 1 42741
+ 42855 255
* 42856 338
+ 42857 17
= 42854 42858
* 42104 1
s 42860
* 42103 392
+ 42862 5
* 42861 42863
+ 392 42864
* 1 42863
+ 42866 392
* 42867 42104
+ 42868 5
= 42865 42869
all 42870
* 42131 1
s 42872
* 42130 17
+ 42874 5
* 42873 42875
+ 17 42876
* 1 42875
+ 42878 17
* 42879 42131
+ 42880 5
= 42877 42881
all 42882
all 42883
spec 786 308 3486
spec 42884 142 42885
spec 42871 5 42886
spec 42859 1 42887
mp 42850 42851 42888
intro 42889
mp 42747 42845 42890
intro 42891
mp 42750 3486 42892
* 831 1
= 42894 42755
imp 42895 89
all 42896
imp 42897 89
* 41337 1
= 42899 5
imp 42900 89
all 42901
imp 42902 89
= 6631 41374
imp 42904 89
all 42905
imp 42906 89
imp 42907 89
imp 41373 42908
imp 42909 89
imp 42903 42910
imp 41381 42911
+ 42862 127
* 42684 42913
= 184 41383
imp 42915 89
all 42916
imp 42917 89
+ 41388 17
= 496 42919
imp 42920 89
all 42921
imp 42922 89
imp 42923 89
imp 42918 42924
imp 42925 89
* 41383 1
= 42927 5
imp 42928 89
all 42929
imp 42930 89
+ 496 5
= 42932 42919
imp 42933 89
all 42934
imp 42935 89
imp 42936 89
imp 42918 42937
imp 42938 89
imp 42931 42939
imp 42926 42940
all 42941
= 184 41907
imp 42943 89
all 42944
imp 42945 89
+ 41912 17
= 451 42947
imp 42948 89
all 42949
imp 42950 89
imp 42951 89
imp 42946 42952
imp 42953 89
* 41907 1
= 42955 5
imp 42956 89
all 42957
imp 42958 89
+ 451 5
= 42960 42947
imp 42961 89
all 42962
imp 42963 89
imp 42964 89
imp 42946 42965
imp 42966 89
imp 42959 42967
imp 42954 42968
all 42969
all 42970
= 1674 344
imp 42972 89
all 42973
imp 42974 89
imp 42975 89
imp 342 42976
imp 42977 89
+ 1674 5
= 42979 344
imp 42980 89
all 42981
imp 42982 89
imp 42983 89
imp 342 42984
imp 42985 89
imp 792 42986
imp 42978 42987
all 42988
all 42989
all 42990
spec 806 392 3486
spec 42991 255 42992
spec 42971 5 42993
spec 42942 1 42994
spec 42912 42914 42995
mp 845 42996 3486
= 42894 42752
imp 42998 89
all 42999
imp 43000 89
* 1029 836
s 43002
* 43003 142
s 43004
= 42899 43005
imp 43006 89
all 43007
imp 43008 89
* 43005 5
= 42899 43010
imp 43011 89
all 43012
imp 43013 89
imp 43009 43014
= 42927 17
imp 43016 89
all 43017
imp 43018 89
= 42927 69
imp 43020 89
all 43021
imp 43022 89
imp 43019 43023
all 43024
spec 618 42681 3486
spec 43025 42684 43026
spec 43015 42913 43027
* 6 836
s 43029
* 43030 1
= 43031 43005
imp 43032 89
all 43033
imp 43034 89
imp 5015 43035
spec 43036 5 3486
mp 829 43037 3486
mp 43001 43028 43038
mp 42898 42997 43039
intro 43040
intro 43041
gen 43042
gen 43043
mp 42767 42893 43044
intro 43045
mp 42770 42776 43046
intro 43047
mp 42737 3486 43048
intro 43049
gen 43050
mp 42692 42715 43051
intro 43052
dne 43053
intro 43054
intro 43055
intro 43056
gen 43057
gen 43058
gen 43059
gen 43060
mp 869 42680 43061
intro 43062
mp 342 3486 3486
intro 43064
intro 43065
mp 350 3486 43066
intro 43067
dne 43068
mp 342 3486 43069
mp 348 3486 3486
intro 43071
intro 43072
mp 350 3486 43073
intro 43074
dne 43075
= 22372 42720
imp 43077 89
all 43078
imp 43079 89
= 42860 17
imp 43081 89
all 43082
+ 836 127
+ 42136 142
= 43084 43085
imp 43086 89
all 43087
imp 43088 89
* 8 42104
+ 43090 127
= 22372 43091
spec 43087 8 3486
* 18 42131
+ 43094 142
= 18593 43095
* 5 42104
+ 43097 127
subst 7644 392 43098 3486 18829
* 17 42131
+ 43100 142
+ 43101 1
= 43102 43095
* 42131 5
= 1 43104
refl 42860
law 43106
subst 43105 42860 17 3486 43107
subst 2079 17 42860 43108 4628
+ 43101 43104
= 43110 1
* 1 13782
* 5 13782
+ 1072 127
+ 43113 43114
+ 5 43115
+ 13458 43116
+ 43112 43117
+ 1 43118
= 1 43095
= 43095 1
+ 43113 1072
+ 5 43122
+ 13458 43123
+ 43112 43124
+ 1 43125
+ 43126 127
* 5 13867
* 17 13867
+ 43129 6354
+ 17 43130
+ 393 43131
+ 43128 43132
+ 5 43133
+ 43134 142
= 43135 1
+ 43125 127
+ 1 43137
+ 43133 142
+ 5 43139
= 43140 8
= 43139 1
+ 43124 127
+ 43112 43143
+ 43132 142
+ 43128 43145
+ 43128 1
= 43146 43147
= 43145 1
+ 43123 127
+ 13458 43150
+ 43131 142
+ 393 43152
= 43153 21620
= 43152 1
+ 43122 127
+ 5 43156
+ 43130 142
+ 17 43158
= 43159 25
+ 43130 1
+ 43129 21687
= 43161 43162
* 392 836
* 127 43164
+ 43165 5
+ 43166 1
+ 43165 8
= 43167 43168
all 43169
spec 23 43113 3486
spec 43170 1072 43171
spec 43163 127 43172
refl 43157
law 43174
subst 43160 43156 43115 43173 43175
+ 43131 1
+ 17 43161
= 43177 43178
spec 8855 43122 8856
spec 43179 127 43180
subst 43155 43157 43116 43176 43181
refl 43151
law 43183
subst 43154 43150 43116 43182 43184
+ 43132 1
+ 393 43177
= 43186 43187
spec 22526 43123 22527
spec 43188 127 43189
subst 43149 43151 43117 43185 43190
refl 43144
law 43192
subst 43148 43143 43117 43191 43193
+ 43133 1
+ 43128 43186
= 43195 43196
* 17 43164
+ 43198 5
+ 43199 1
+ 43198 8
= 43200 43201
all 43202
spec 23 43112 3486
spec 43203 43124 43204
spec 43197 127 43205
subst 43142 43144 43118 43194 43206
refl 43138
law 43208
subst 43141 43137 43118 43207 43209
+ 43134 1
+ 5 43195
= 43211 43212
spec 22 43125 23289
spec 43213 127 43214
subst 43136 43138 43119 43210 43215
= 43095 9264
= 43094 1
+ 13782 255
+ 51 43219
* 13 43220
+ 13867 392
+ 51 43222
* 30052 43223
= 43224 1
+ 43112 13458
+ 1 43226
+ 43227 43123
+ 43128 393
+ 5 43229
+ 43230 43131
= 43231 1
+ 43226 43123
+ 1 43233
+ 43229 43131
+ 5 43235
= 43236 8
+ 43229 1
+ 43128 21620
= 43238 43239
spec 43203 13458 43204
spec 43240 43123 43241
refl 43234
law 43243
subst 43237 43233 43125 43242 43244
+ 43230 1
+ 5 43238
= 43246 43247
spec 22 43226 23289
spec 43248 43123 43249
subst 43232 43234 43126 43245 43250
* 1 43220
* 5 43220
+ 43252 43253
* 5 43223
* 17 43223
+ 43255 43256
= 43257 1
+ 43227 43253
+ 43230 43256
= 43260 43246
= 43256 1
* 5 43219
+ 8422 43263
* 17 43222
+ 8489 43265
= 43266 1
+ 5 43263
+ 17 43265
= 43269 25
* 17 14314
+ 43129 70
= 43271 43272
spec 8510 13782 8511
spec 43273 255 43274
refl 43268
law 43276
subst 43270 43263 43122 43275 43277
+ 1 43265
= 43266 43279
refl 43264
law 43281
subst 43280 8422 5 8494 43282
subst 43267 43268 43123 43278 43283
spec 8506 43219 8512
subst 43262 43264 43123 43284 43285
refl 43259
law 43287
subst 43261 43253 43123 43286 43288
+ 1 43256
= 43257 43290
= 43255 1
* 1 43219
+ 52 43293
* 5 43222
+ 8422 43295
= 43296 1
+ 1 43293
+ 5 43295
= 43299 8
* 5 14314
+ 43128 59
= 43301 43302
spec 73 13782 8441
spec 43303 255 43304
refl 43298
law 43306
subst 43300 43293 43226 43305 43307
+ 1 43295
= 43296 43309
refl 43294
law 43311
subst 43310 52 1 8428 43312
subst 43297 43298 43227 43308 43313
spec 8440 43219 8442
subst 43292 43294 43227 43314 43315
refl 43254
law 43317
subst 43291 43252 43227 43316 43318
subst 43258 43259 43228 43289 43319
* 30052 1
+ 59 70
= 43321 43322
spec 79 5 23102
spec 43323 43220 43324
subst 43225 43254 43228 43320 43325
subst 43225 43228 43126 43251 43326
* 13 42104
* 30052 42131
= 43329 43321
= 42131 1
+ 43219 51
+ 43222 51
= 43333 1
+ 13782 14216
+ 13867 585
+ 51 14314
= 43336 43337
+ 43164 8
+ 43164 1
+ 5 43340
= 43339 43341
all 43342
spec 34 13782 3486
spec 43343 51 43344
spec 43338 255 43345
+ 13782 14228
+ 13867 14230
= 43348 14314
refl 43347
law 43350
subst 43349 14228 14216 14236 43351
+ 43222 1
+ 13867 8339
= 43353 43354
+ 43164 5
+ 43356 1
= 43357 43339
all 43358
spec 23 13782 3486
spec 43359 255 43360
spec 43355 51 43361
subst 43334 43347 43335 43352 43362
subst 43334 43335 43220 43346 43363
s 43219
= 1 43333
+ 43219 0
s 43367
+ 43222 0
s 43369
= 43370 208
add0 43219
law 43372
refl 43368
law 43374
subst 43371 43367 43219 43373 43375
addS 43219 0
law 43377
subst 43334 43368 43365 43376 43378
refl 43332
law 43380
subst 43366 43332 43365 43379 43381
= 42131 208
= 42130 1
* 18519 255
* 14216 392
= 43386 1
+ 255 13782
spec 14234 13782 14235
+ 7029 13782
+ 6648 13867
+ 1 13867
= 43391 43392
refl 43390
law 43394
subst 43393 7029 255 17402 43395
* 14216 1
+ 55 2274
= 43397 43398
spec 3891 142 3892
spec 43399 255 43400
subst 43387 43390 43388 43396 43401
subst 43387 43388 43219 43389 43402
= 42130 6346
= 256 1
= 1 14228
= 14228 1
= 36854 208
add0 142
law 43409
refl 33175
law 43411
subst 43408 30406 142 43410 43412
addS 142 0
law 43414
subst 43407 33175 253 43413 43415
refl 9261
law 43417
subst 43406 9261 253 43416 43418
subst 43405 9261 18519 18526 43419
refl 42103
law 43421
subst 43404 253 18519 43420 43422
subst 43384 43385 43219 43403 43423
refl 42104
law 43425
subst 43383 42103 43219 43424 43426
subst 43331 43365 43332 43382 43427
subst 43331 43332 43220 43364 43428
refl 43328
law 43430
subst 43330 42104 43220 43429 43431
= 43094 42136
refl 43090
law 43434
subst 43433 8 13 31335 43435
subst 43218 43328 43221 43432 43436
subst 43218 43221 43126 43327 43437
refl 43091
law 43439
subst 43217 43090 43126 43438 43440
subst 43121 43127 43119 43216 43441
subst 43120 43091 43119 43442 43440
+ 43116 43227
+ 6354 142
+ 43129 43445
+ 17 43446
+ 43447 43230
= 43448 1
+ 13458 43115
+ 43112 43450
+ 1 43451
+ 5 43452
+ 393 43446
+ 43128 43454
+ 5 43455
+ 17 43456
= 43457 1
+ 5 43451
+ 1 43459
+ 17 43455
+ 5 43461
= 43462 8
= 43461 1
+ 5 43450
+ 43112 43465
+ 17 43454
+ 43128 43467
= 43468 43147
+ 17 21620
+ 393 25
= 43470 43471
spec 12260 13458 12261
spec 43472 43115 43473
refl 43466
law 43475
subst 43469 43465 43117 43474 43476
+ 17 43147
+ 43128 25
= 43478 43479
spec 12260 43112 12261
spec 43480 43450 43481
subst 43464 43466 43118 43477 43482
refl 43460
law 43484
subst 43463 43459 43118 43483 43485
spec 12260 1 12261
spec 32 43451 43487
subst 43458 43460 43119 43486 43488
+ 43115 43227
+ 5 43490
+ 43446 43230
+ 17 43492
= 43493 25
= 43492 1
+ 13458 43114
+ 43112 43496
+ 1 43497
+ 43113 43498
+ 393 43445
+ 43128 43500
+ 5 43501
+ 43129 43502
= 43503 1
+ 43113 43497
+ 1 43505
+ 43129 43501
+ 5 43507
= 43508 8
= 43507 1
+ 43113 43496
+ 43112 43511
+ 43129 43500
+ 43128 43513
= 43514 43147
+ 43129 21620
+ 43129 1
+ 393 43517
= 43516 43518
+ 43165 1
+ 5 43520
= 43168 43521
all 43522
spec 34 43113 3486
spec 43523 13458 43524
spec 43519 43114 43525
refl 43512
law 43527
subst 43515 43511 43450 43526 43528
+ 43129 43147
+ 43128 43517
= 43530 43531
spec 43523 43112 43524
spec 43532 43496 43533
subst 43510 43512 43451 43529 43534
refl 43506
law 43536
subst 43509 43505 43451 43535 43537
+ 43129 8
+ 5 43517
= 43539 43540
spec 43523 1 43524
spec 43541 43497 43542
subst 43504 43506 43452 43538 43543
+ 43114 43227
+ 43113 43545
+ 43445 43230
+ 43129 43547
= 43548 43517
= 43547 1
+ 43112 21588
+ 1 43551
+ 1072 43552
+ 43128 21590
+ 5 43554
+ 6354 43555
= 43556 1
+ 1072 43551
+ 1 43558
+ 6354 43554
+ 5 43560
= 43561 8
= 43560 1
+ 1072 21588
+ 43112 43564
+ 6354 21590
+ 43128 43566
= 43567 43147
+ 6354 21620
+ 393 21687
= 43569 43570
+ 21838 1
+ 5 43572
= 22557 43573
all 43574
spec 34 1072 3486
spec 43575 13458 43576
spec 43571 127 43577
refl 43565
law 43579
subst 43568 43564 43496 43578 43580
+ 6354 43147
+ 43128 21687
= 43582 43583
spec 43575 43112 43576
spec 43584 21588 43585
subst 43563 43565 43497 43581 43586
refl 43559
law 43588
subst 43562 43558 43497 43587 43589
+ 6354 8
+ 5 21687
= 43591 43592
spec 43575 1 43576
spec 43593 43551 43594
subst 43557 43559 43498 43590 43595
+ 127 43227
+ 1072 43597
+ 142 43230
+ 6354 43599
= 43600 21687
= 43599 1
+ 127 43226
+ 1 43603
+ 142 43229
+ 5 43605
= 43606 8
= 43605 1
+ 43112 21634
+ 43128 22489
= 43610 43147
refl 43609
law 43612
subst 43611 21634 21588 21635 43613
+ 142 43147
+ 43128 143
= 43615 43616
spec 9978 43112 9979
spec 43617 13458 43618
subst 43608 43609 43551 43614 43619
refl 43604
law 43621
subst 43607 43603 43551 43620 43622
spec 9978 1 9979
spec 9254 43226 43624
subst 43602 43604 43552 43623 43625
refl 43598
law 43627
subst 43601 43597 43552 43626 43628
+ 43445 1
+ 6354 143
= 43630 43631
spec 22559 127 22560
spec 43632 43227 43633
subst 43550 43598 43553 43629 43634
subst 43550 43553 43498 43596 43635
refl 43546
law 43637
subst 43549 43545 43498 43636 43638
+ 43446 1
+ 43129 43630
= 43640 43641
spec 43170 43114 43171
spec 43642 43227 43643
subst 43495 43546 43499 43639 43644
subst 43495 43499 43452 43544 43645
refl 43491
law 43647
subst 43494 43490 43452 43646 43648
+ 43447 1
+ 17 43640
= 43650 43651
spec 8855 43115 8856
spec 43652 43227 43653
subst 43449 43491 43453 43649 43654
subst 43449 43453 43119 43489 43655
+ 43116 42860
+ 43447 43104
= 43658 43650
= 43104 1
* 43220 1
* 43223 5
= 43662 1
* 43219 1
+ 55 43664
* 43222 5
+ 373 43666
= 43667 1
+ 1 43664
+ 5 43666
= 43670 8
= 43666 1
+ 14022 2274
+ 14026 2428
= 43674 1
+ 43112 2274
+ 43128 2428
= 43677 43147
refl 43676
law 43679
subst 43678 2274 13458 21566 43680
= 43674 22503
= 14026 1
* 142 13458
* 255 393
= 43685 1
* 9202 255
* 1072 1
* 5 2274
= 43688 43689
spec 85 142 18374
spec 43690 255 43691
* 2191 255
* 2271 392
= 43694 6346
spec 14183 1 14184
refl 43693
law 43697
subst 43695 2191 9202 43696 43698
= 1 43694
spec 19581 1 19582
spec 19479 255 43701
subst 43700 43693 43684 43702 43698
subst 43686 43693 43687 43699 43703
subst 43686 43687 43112 43692 43704
* 255 2428
= 43706 2274
refl 24313
law 43708
subst 43707 2274 13458 21566 43709
spec 19772 1 19773
subst 43683 24313 43684 43710 43711
subst 43683 43684 43112 43705 43712
refl 43673
law 43714
subst 43682 14022 43112 43713 43715
subst 43675 43676 43226 43681 43716
* 43222 1
+ 14027 2430
= 43718 43719
* 43356 1
* 43164 1
+ 43722 59
= 43721 43723
all 43724
spec 80 13782 3486
spec 43725 255 43726
spec 43720 1 43727
subst 43672 43673 43226 43717 43728
refl 43669
law 43730
subst 43671 43664 43226 43729 43731
+ 1 43666
= 43667 43733
refl 43665
law 43735
subst 43734 55 1 7875 43736
subst 43668 43669 43227 43732 43737
* 43223 1
+ 55 43718
= 43739 43740
spec 3891 43219 3892
spec 43741 1 43742
subst 43663 43665 43227 43738 43743
= 43104 64
subst 43745 42104 43220 43429 43107
subst 43660 43661 43227 43744 43746
refl 43657
law 43748
subst 43659 42860 43227 43747 43749
+ 1 43104
= 43110 43751
= 43101 1
= 43101 9264
= 43100 1
= 43100 70
refl 43097
law 43757
subst 43756 42104 43220 43429 43758
subst 43755 43253 43123 43286 43759
refl 43098
law 43761
subst 43754 43097 43123 43760 43762
subst 43753 43150 43116 43182 43763
+ 43098 42860
refl 43765
law 43766
subst 43752 43098 43116 43764 43767
subst 43111 43657 43444 43750 43768
subst 43111 43444 43119 43656 43769
subst 43111 43119 43091 43443 43770
subst 43103 42860 17 43109 43771
subst 43096 43098 392 43099 43772
mp 43092 43093 43773
intro 43774
mp 43089 3486 43775
intro 43776
gen 43777
mp 43083 3486 43778
intro 43779
dne 43780
mp 43080 3486 43781
intro 43782
gen 43783
mp 347 43076 43784
intro 43785
dne 43786
mp 797 43070 43787
intro 43788
intro 43789
intro 43790
gen 43791
gen 43792
gen 43793
gen 43794
gen 43795
mp 807 43063 43796
intro 43797
* 908 2218
+ 127 43799
= 43800 1
* 17 1227
* 1 43802
+ 17 2805
+ 5 43804
+ 43803 43805
+ 25187 43806
+ 24899 43807
+ 64 43808
* 5 2218
+ 43810 127
* 43811 253
+ 43812 17
= 1 43813
= 43813 1
+ 43803 43804
+ 25187 43816
+ 24899 43817
+ 64 43818
+ 43819 5
* 5 2800
* 5 24280
+ 127 8909
+ 43822 43823
+ 25832 43824
+ 43821 43825
+ 6337 43826
+ 43827 17
= 43828 1
+ 43818 5
+ 64 43830
+ 43826 17
+ 6337 43832
+ 6337 1
= 43833 43834
= 43832 1
+ 43817 5
+ 24899 43837
+ 43825 17
+ 43821 43839
+ 43821 1
= 43840 43841
= 43839 1
+ 43816 5
+ 25187 43844
+ 43824 17
+ 25832 43846
+ 25832 1
= 43847 43848
= 43846 1
+ 43804 5
+ 43803 43851
+ 43823 17
+ 43822 43853
+ 43822 1
= 43854 43855
= 43853 1
+ 5 2805
+ 17 43858
+ 127 25
+ 17 128
= 43860 43861
spec 9255 5 9256
spec 43862 2805 43863
+ 2805 5
+ 17 43865
+ 8909 17
+ 127 43867
= 43868 128
spec 21543 5 21544
refl 43866
law 43871
subst 43869 43865 43858 43870 43872
+ 43823 1
+ 127 9346
= 43874 43875
spec 9276 2805 9277
spec 43876 5 43877
subst 43857 43866 43859 43873 43878
subst 43857 43859 43805 43864 43879
refl 43852
law 43881
subst 43856 43851 43805 43880 43882
+ 43824 1
+ 43822 43874
= 43884 43885
* 17 24283
+ 43887 5
+ 43888 1
+ 43887 8
= 43889 43890
all 43891
spec 23 43803 3486
spec 43892 43804 43893
spec 43886 5 43894
subst 43850 43852 43806 43883 43895
refl 43845
law 43897
subst 43849 43844 43806 43896 43898
+ 43825 1
+ 25832 43884
= 43900 43901
* 17 13782
+ 43903 5
+ 43904 1
+ 43903 8
= 43905 43906
all 43907
spec 23 25187 3486
spec 43908 43816 43909
spec 43902 5 43910
subst 43843 43845 43807 43899 43911
refl 43838
law 43913
subst 43842 43837 43807 43912 43914
+ 43826 1
+ 43821 43900
= 43916 43917
+ 20290 5
+ 43919 1
+ 20290 8
= 43920 43921
all 43922
spec 23 24899 3486
spec 43923 43817 43924
spec 43918 5 43925
subst 43836 43838 43808 43915 43926
refl 43831
law 43928
subst 43835 43830 43808 43927 43929
+ 43827 1
+ 6337 43916
= 43931 43932
+ 43865 1
+ 2805 8
= 43934 43935
all 43936
spec 23 64 3486
spec 43937 43818 43938
spec 43933 5 43939
subst 43829 43831 43809 43930 43940
= 43813 42
= 43812 1
+ 25187 17
+ 64 43944
* 43945 9247
+ 25832 127
+ 6337 43947
* 43948 18519
= 43949 1
+ 64 24899
+ 43951 43817
+ 6337 43821
+ 43953 1
+ 6337 43841
= 43954 43955
spec 43937 24899 43938
spec 43956 43817 43957
* 64 9247
* 43944 9247
+ 43959 43960
* 6337 18519
* 43947 18519
+ 43962 43963
= 43964 1
+ 43951 43960
+ 43953 43963
= 43967 43954
= 43963 1
+ 25187 43803
+ 43970 43804
+ 25832 43822
+ 43972 1
+ 25832 43855
= 43973 43974
spec 43908 43803 43909
spec 43975 43804 43976
* 25187 9247
* 17 9247
+ 43978 43979
* 25832 18519
* 127 18519
+ 43981 43982
= 43983 1
+ 43970 43979
+ 43972 43982
= 43986 43973
= 43982 1
+ 8489 2805
+ 12414 8909
= 43990 21542
refl 43989
law 43992
subst 43991 8489 17 25420 43993
* 127 585
+ 12414 607
= 43995 43996
spec 21627 51 21628
spec 43997 127 43998
subst 43988 43989 43804 43994 43999
refl 43985
law 44001
subst 43987 43979 43804 44000 44002
+ 1 43982
= 43983 44004
= 43981 1
* 25187 51
* 25187 127
+ 44007 44008
* 25832 51
* 25832 142
+ 44010 44011
= 44012 1
+ 25187 44008
+ 25832 44011
= 44015 43848
= 44011 1
* 2805 127
* 1 44018
* 5 24430
= 44020 59
spec 20294 127 20295
refl 44019
law 44023
subst 44021 44018 43802 44022 44024
* 25832 1
* 5 9068
= 44026 44027
spec 85 2805 18374
spec 44028 127 44029
subst 44017 44019 43803 44025 44030
refl 44014
law 44032
subst 44016 44008 43803 44031 44033
+ 1 44011
= 44012 44035
spec 53 25187 3486
refl 44009
law 44038
subst 44036 44007 25187 44037 44039
subst 44013 44014 43970 44034 44040
* 25832 585
+ 44010 44026
= 44042 44043
* 43903 8
* 43903 5
* 43903 1
+ 44046 44047
= 44045 44048
all 44049
spec 74 25187 3486
spec 44050 51 44051
spec 44044 127 44052
subst 44006 44009 43970 44041 44053
refl 43980
law 44055
subst 44005 43978 43970 44054 44056
subst 43984 43985 43971 44003 44057
* 43947 1
+ 44026 607
= 44059 44060
* 43904 1
+ 44047 59
= 44062 44063
all 44064
spec 80 25187 3486
spec 44065 17 44066
spec 44061 9247 44067
subst 43969 43980 43971 44058 44068
subst 43969 43971 43817 43977 44069
refl 43966
law 44071
subst 43968 43960 43817 44070 44072
+ 1 43963
= 43964 44074
= 43962 1
* 64 51
* 64 127
+ 44077 44078
* 6337 142
+ 9026 44080
= 44081 1
+ 64 44078
+ 6337 44080
= 44084 43834
spec 18373 127 18375
refl 44083
law 44087
subst 44085 44078 24899 44086 44088
+ 1 44080
= 44081 44090
spec 53 64 3486
refl 44079
law 44093
subst 44091 44077 64 44092 44094
subst 44082 44083 43951 44089 44095
* 6337 585
+ 9026 18371
= 44097 44098
* 2805 8
* 2805 5
+ 44101 9063
= 44100 44102
all 44103
spec 74 64 3486
spec 44104 51 44105
spec 44099 127 44106
subst 44076 44079 43951 44096 44107
refl 43961
law 44109
subst 44075 43959 43951 44108 44110
subst 43965 43966 43952 44073 44111
* 43948 1
+ 18371 44059
= 44113 44114
* 43865 1
+ 9063 59
= 44116 44117
all 44118
spec 80 64 3486
spec 44119 43944 44120
spec 44115 9247 44121
subst 43950 43961 43952 44112 44122
subst 43950 43952 43819 43958 44123
* 43945 276
* 43948 253
= 44126 44113
refl 44125
law 44128
subst 44127 276 9247 33186 44129
* 1 253
= 43812 44131
= 43811 1
+ 64 25187
+ 44134 17
+ 6337 25832
+ 44136 1
+ 6337 43848
= 44137 44138
spec 43937 25187 43938
spec 44139 17 44140
= 43811 18593
= 43810 1
* 1 43858
* 5 25
+ 6337 59
= 44145 44146
spec 73 5 8441
spec 44147 2805 44148
= 43810 59
= 2218 1
= 2218 42
refl 776
law 44153
subst 44152 686 2805 20298 44154
subst 44151 43865 43858 43870 44155
refl 779
law 44157
subst 44150 776 43858 44156 44158
subst 44143 44144 44134 44149 44159
refl 780
law 44161
subst 44142 779 44134 44160 44162
subst 44133 44135 43945 44141 44163
refl 781
law 44165
subst 44132 780 43945 44164 44166
subst 43943 44125 43946 44130 44167
subst 43943 43946 43819 44124 44168
refl 782
law 44170
subst 43942 781 43819 44169 44171
subst 43815 43820 43809 43941 44172
subst 43814 782 43809 44173 44171
+ 43803 43858
+ 25187 44175
+ 24899 44176
+ 64 44177
+ 17 44178
+ 17 8909
+ 43822 44180
+ 25832 44181
+ 43821 44182
+ 6337 44183
+ 127 44184
= 44185 1
+ 17 44177
+ 64 44187
+ 127 44183
+ 6337 44189
= 44190 43834
= 44189 1
+ 17 44176
+ 24899 44193
+ 127 44182
+ 43821 44195
= 44196 43841
= 44195 1
+ 17 44175
+ 25187 44199
+ 127 44181
+ 25832 44201
= 44202 43848
= 44201 1
+ 43803 43859
+ 127 44180
+ 43822 44206
= 44207 43855
refl 44205
law 44209
subst 44208 43859 43805 43864 44210
+ 127 43855
+ 43822 128
= 44212 44213
spec 9255 43803 9256
spec 44214 43858 44215
subst 44204 44205 43806 44211 44216
refl 44200
law 44218
subst 44203 44199 43806 44217 44219
+ 127 43848
+ 25832 128
= 44221 44222
spec 9255 25187 9256
spec 44223 44175 44224
subst 44198 44200 43807 44220 44225
refl 44194
law 44227
subst 44197 44193 43807 44226 44228
+ 127 43841
+ 43821 128
= 44230 44231
spec 9255 24899 9256
spec 44232 44176 44233
subst 44192 44194 43808 44229 44234
refl 44188
law 44236
subst 44191 44187 43808 44235 44237
+ 127 43834
+ 6337 128
= 44239 44240
spec 9255 64 9256
spec 44241 44177 44242
subst 44186 44188 43809 44238 44243
= 43800 128
= 43799 1
+ 1 1416
+ 51 44247
* 44248 43858
+ 5 19458
+ 51 44250
* 44251 44180
= 44252 1
+ 24899 43970
+ 64 44254
+ 43858 44255
+ 43821 43972
+ 6337 44257
+ 44180 44258
= 44259 1
+ 43803 2805
+ 25187 44261
+ 24899 44262
+ 64 44263
+ 5 44264
+ 43822 8909
+ 25832 44266
+ 43821 44267
+ 6337 44268
+ 17 44269
= 44270 1
+ 5 44263
+ 64 44272
+ 17 44268
+ 6337 44274
= 44275 43834
= 44274 1
+ 5 44262
+ 24899 44278
+ 17 44267
+ 43821 44280
= 44281 43841
= 44280 1
+ 5 44261
+ 25187 44284
+ 17 44266
+ 25832 44286
= 44287 43848
+ 17 43855
+ 43822 25
= 44289 44290
spec 12260 43803 12261
spec 44291 2805 44292
refl 44285
law 44294
subst 44288 44284 44175 44293 44295
+ 17 43848
+ 25832 25
= 44297 44298
spec 12260 25187 12261
spec 44299 44261 44300
subst 44283 44285 44176 44296 44301
refl 44279
law 44303
subst 44282 44278 44176 44302 44304
+ 17 43841
+ 43821 25
= 44306 44307
spec 12260 24899 12261
spec 44308 44262 44309
subst 44277 44279 44177 44305 44310
refl 44273
law 44312
subst 44276 44272 44177 44311 44313
+ 17 43834
+ 6337 25
= 44315 44316
spec 12260 64 12261
spec 44317 44263 44318
subst 44271 44273 44178 44314 44319
+ 2805 44255
+ 5 44321
+ 8909 44258
+ 17 44323
= 44324 25
= 44323 1
+ 2805 44254
+ 64 44327
+ 8909 44257
+ 6337 44329
= 44330 43834
= 44329 1
+ 2805 43970
+ 24899 44333
+ 8909 43972
+ 43821 44335
= 44336 43841
= 44335 1
+ 2805 43803
+ 25187 44339
+ 8909 43822
+ 25832 44341
= 44342 43848
spec 21543 43803 21544
refl 44340
law 44345
subst 44343 44339 44261 44344 44346
+ 8909 43848
+ 25832 9346
= 44348 44349
+ 13782 8
+ 5 13856
= 44351 44352
all 44353
spec 34 2805 3486
spec 44354 25187 44355
spec 44350 43803 44356
subst 44338 44340 44262 44347 44357
refl 44334
law 44359
subst 44337 44333 44262 44358 44360
+ 8909 43841
+ 43821 9346
= 44362 44363
spec 44354 24899 44355
spec 44364 43970 44365
subst 44332 44334 44263 44361 44366
refl 44328
law 44368
subst 44331 44327 44263 44367 44369
+ 8909 43834
+ 6337 9346
= 44371 44372
spec 44354 64 44355
spec 44373 44254 44374
subst 44326 44328 44264 44370 44375
refl 44322
law 44377
subst 44325 44321 44264 44376 44378
+ 44180 1
+ 17 9346
= 44380 44381
spec 8855 2805 8856
spec 44382 44255 44383
subst 44260 44322 44265 44379 44384
subst 44260 44265 44178 44320 44385
* 51 43858
* 44247 43858
+ 44387 44388
* 51 44180
* 44250 44180
+ 44390 44391
= 44392 1
+ 43858 44388
+ 44180 44391
= 44395 44380
= 44391 1
+ 24899 43803
+ 44134 44398
+ 43821 43822
+ 44136 44400
= 44401 1
+ 25187 44398
+ 64 44403
+ 25832 44400
+ 6337 44405
= 44406 43834
+ 25832 43841
+ 43821 43848
= 44408 44409
+ 43903 1
+ 5 44411
= 43906 44412
all 44413
spec 34 25187 3486
spec 44414 24899 44415
spec 44410 43803 44416
refl 44404
law 44418
subst 44407 44403 44254 44417 44419
spec 44139 44398 44140
subst 44402 44404 44255 44420 44421
* 1416 43858
+ 44144 44423
* 5 44180
* 19458 44180
+ 44425 44426
= 44427 1
+ 44134 44423
+ 44136 44426
= 44430 44137
= 44426 1
* 1416 5
* 1416 2805
+ 44433 44434
* 19458 17
* 19458 8909
+ 44436 44437
= 44438 1
+ 24899 44434
+ 43821 44437
= 44441 43841
= 44437 1
* 1 25166
* 5 24424
= 44445 59
= 24424 1
= 24432 9202
refl 25172
law 44449
subst 44448 686 2805 20298 44450
= 1 24432
* 142 607
= 25034 44453
spec 19480 17 19481
spec 44454 127 44455
subst 44452 25172 25166 44456 44450
subst 44447 25172 44018 44451 44457
subst 44447 44018 43802 44022 44458
refl 44444
law 44460
subst 44446 25166 43802 44459 44461
spec 19464 2805 19465
subst 44443 44444 43803 44462 44463
refl 44440
law 44465
subst 44442 44434 43803 44464 44466
+ 1 44437
= 44438 44468
= 44436 1
* 5 161
= 44471 59
refl 24885
law 44473
subst 44472 163 8802 9205 44474
spec 19464 5 19465
subst 44470 24885 24899 44475 44476
refl 44435
law 44478
subst 44469 44433 24899 44477 44479
subst 44439 44440 44398 44467 44480
* 19458 25
+ 44436 19462
= 44482 44483
* 2795 8
* 2795 5
+ 44486 19820
= 44485 44487
all 44488
spec 74 1416 3486
spec 44489 5 44490
spec 44484 2805 44491
subst 44432 44435 44398 44481 44492
refl 44429
law 44494
subst 44431 44423 44398 44493 44495
+ 1 44426
= 44427 44497
refl 44424
law 44499
subst 44498 44144 44134 44149 44500
subst 44428 44429 44399 44496 44501
* 44250 1
+ 59 19462
= 44503 44504
spec 79 1416 23102
spec 44505 43858 44506
subst 44397 44424 44399 44502 44507
subst 44397 44399 44255 44422 44508
refl 44394
law 44510
subst 44396 44388 44255 44509 44511
+ 1 44391
= 44392 44513
= 44390 1
+ 373 6508
+ 7041 14585
= 44517 1
+ 5 6508
+ 17 14585
= 44520 25
spec 56 2805 3486
refl 44519
law 44523
subst 44521 6508 2805 44522 44524
+ 1 14585
= 44517 44526
refl 44516
law 44528
subst 44527 373 5 8468 44529
subst 44518 44519 43858 44525 44530
spec 9652 2805 9653
subst 44515 44516 43858 44531 44532
refl 44389
law 44534
subst 44514 44387 43858 44533 44535
subst 44393 44394 44256 44512 44536
* 44251 1
+ 55 44503
= 44538 44539
spec 3891 44247 3892
spec 44540 43858 44541
subst 44253 44389 44256 44537 44542
subst 44253 44256 44178 44386 44543
* 44248 776
* 44251 2218
= 44546 44538
refl 44545
law 44548
subst 44547 776 43858 44156 44549
* 1 2218
= 43799 44551
= 908 1
+ 44247 51
+ 44250 51
= 44555 1
+ 51 1416
+ 1 44557
spec 23589 1416 23591
+ 1416 51
+ 1 44560
+ 19458 51
+ 5 44562
= 44563 8
+ 19458 1
+ 1 19458
= 44565 44566
spec 15 1416 3486
spec 44567 51 44568
refl 44561
law 44570
subst 44564 44560 44557 44569 44571
+ 44250 1
+ 5 44565
= 44573 44574
spec 22 1416 23289
spec 44575 51 44576
subst 44556 44561 44558 44572 44577
subst 44556 44558 44248 44559 44578
s 44247
= 1 44555
+ 44247 0
s 44582
+ 44250 0
s 44584
= 44585 208
add0 44247
law 44587
refl 44583
law 44589
subst 44586 44582 44247 44588 44590
addS 44247 0
law 44592
subst 44556 44583 44580 44591 44593
refl 44554
law 44595
subst 44581 44554 44580 44594 44596
= 908 208
= 261 1
* 9247 1
* 18519 5
= 44601 1
+ 55 607
+ 373 2189
= 44604 1
+ 1 607
+ 5 2189
= 44607 8
refl 44606
law 44609
subst 44608 607 1416 19470 44610
+ 1 2189
= 44604 44612
refl 44603
law 44614
subst 44613 55 1 7875 44615
subst 44605 44606 44247 44611 44616
spec 33166 1 33167
subst 44602 44603 44247 44617 44618
= 261 64
refl 281
law 44621
subst 44620 276 9247 33186 44622
subst 44599 44600 44247 44619 44623
refl 775
law 44625
subst 44598 281 44247 44624 44626
subst 44553 44580 44554 44597 44627
subst 44553 44554 44248 44579 44628
refl 777
law 44630
subst 44552 775 44248 44629 44631
subst 44246 44545 44249 44550 44632
subst 44246 44249 44178 44544 44633
refl 778
law 44635
subst 44245 777 44178 44634 44636
subst 43801 44179 43809 44244 44637
subst 43801 43809 782 44174 44638
gen 44639
gen 44640
gen 44641
gen 44642
mp 787 43798 44643
intro 44644
imp 756 42688
all 44646
imp 44647 89
all 44648
imp 44649 89
imp 219 44650
all 44651
spec 44651 1 3486
mp 107 44653 19323
intro 44654
imp 293 42688
all 44656
imp 44657 89
all 44658
imp 44659 89
imp 249 44660
imp 44651 44661
all 44662
imp 4982 765
all 44664
imp 44665 89
all 44666
imp 44667 89
imp 112 44668
ind 44651
s 31019
* 44671 1
* 309 0
s 44673
= 44672 44674
imp 44675 89
all 44676
imp 44677 89
imp 4982 44678
all 44679
spec 44666 0 3486
mp 44680 44681 5010
intro 44682
intro 44683
mp 44669 44670 44684
spec 42630 5 42631
mp 117 44686 42633
mp 249 44687 3486
mp 219 3486 44688
* 42131 17
s 44690
= 42698 44691
imp 44692 89
all 44693
imp 44694 89
imp 26081 44695
all 44696
imp 44697 89
all 44698
imp 44699 89
* 717 5
= 44701 42861
imp 44702 89
all 44703
imp 44704 89
imp 44705 89
all 44706
* 831 5
= 44708 42873
imp 44709 89
all 44710
imp 44711 89
imp 44712 89
all 44713
imp 44714 89
imp 2051 44715
imp 7028 44716
imp 42129 44717
imp 2402 44718
imp 31010 5270
imp 598 44720
all 44721
* 927 5
s 42899
= 44723 44724
imp 44725 89
all 44726
imp 44727 89
imp 44728 89
all 44729
imp 44730 89
imp 249 44731
imp 26068 44732
imp 44722 44733
imp 7040 44734
all 44735
imp 701 5311
imp 598 44737
all 44738
* 959 5
* 41457 1
s 44741
= 44740 44742
imp 44743 89
all 44744
imp 44745 89
imp 44746 89
all 44747
imp 44748 89
imp 249 44749
imp 712 44750
imp 44739 44751
imp 26192 44752
all 44753
all 44754
spec 733 127 3486
spec 44755 17 44756
spec 44736 17 44757
spec 44719 5 44758
mp 697 44759 3486
mp 708 44760 3486
mp 19401 44761 19422
mp 980 44762 3486
* 43003 17
s 44764
= 43031 44765
imp 44766 89
all 44767
imp 44768 89
imp 31955 44769
all 44770
imp 44771 89
all 44772
imp 44773 89
= 7 1029
imp 44775 89
all 44776
imp 44777 89
* 42387 1
* 42418 17
s 44780
= 44779 44781
imp 44782 89
all 44783
imp 44784 89
imp 44778 44785
all 44786
imp 44787 89
all 44788
imp 44789 89
* 142 44765
+ 44791 17
* 43003 44792
s 44793
= 43031 44794
imp 44795 89
all 44796
imp 44797 89
imp 31955 44798
all 44799
* 17 42861
+ 44801 1
spec 44788 44802 3486
* 959 1
= 44804 5
imp 44805 89
all 44806
imp 44807 89
s 43104
* 42752 44809
* 127 44809
+ 44811 5
* 42131 44812
s 44813
= 1 44794
* 43003 1
s 44816
* 142 44817
+ 44818 1
* 43003 44819
s 44820
* 43005 44817
= 44821 44822
* 42418 1
s 44824
* 5 44825
+ 44826 1
* 42418 44827
s 44828
* 42418 5
s 44830
* 44831 44825
= 44829 44832
all 44833
spec 744 42131 3486
spec 44834 127 44835
spec 44823 5 44836
refl 44814
law 44838
subst 44815 44814 44810 44837 44839
imp 5214 89
* 43005 44765
= 43031 44842
imp 44843 89
all 44844
imp 44845 89
* 42418 255
s 44847
= 44804 44848
imp 44849 89
all 44850
imp 44851 89
* 44848 5
= 44804 44853
imp 44854 89
all 44855
imp 44856 89
imp 44852 44857
= 42955 17
imp 44859 89
all 44860
imp 44861 89
= 42955 69
imp 44863 89
all 44864
imp 44865 89
imp 44862 44866
all 44867
* 208 392
s 44869
spec 618 44870 3486
spec 44868 42752 44871
spec 44858 44809 44872
= 44779 44848
imp 44874 89
all 44875
imp 44876 89
imp 5015 44877
spec 44878 1 3486
spec 224 142 33656
spec 620 142 26082
mp 31955 44881 3486
mp 41594 44880 44882
mp 44841 44883 3486
mp 2226 44879 44884
mp 43035 44873 44885
mp 44846 3486 44886
intro 44887
* 42418 127
s 44889
* 44848 44890
= 44779 44891
imp 44892 89
all 44893
imp 44894 89
subst 1785 1 142 3486 7335
* 1029 540
s 44897
* 44898 1
= 44899 5
imp 44900 89
all 44901
imp 44902 89
* 44809 42752
= 1 44842
* 43005 1
* 1 43005
= 44906 44907
spec 66 42752 3486
spec 44908 44809 44909
refl 44810
law 44911
subst 44905 44810 44904 44910 44912
* 41427 1
= 44914 44765
imp 44915 89
all 44916
imp 44917 89
= 44899 44890
imp 44919 89
all 44920
imp 44921 89
* 44890 5
= 44899 44923
imp 44924 89
all 44925
imp 44926 89
imp 44922 44927
* 20632 496
s 44929
* 44930 1
= 44931 17
imp 44932 89
all 44933
imp 44934 89
= 44931 69
imp 44936 89
all 44937
imp 44938 89
imp 44935 44939
all 44940
spec 618 41398 3486
spec 44941 44809 44942
spec 44928 42752 44943
* 41398 17
= 44945 44809
spec 44916 17 3486
mp 44946 44947 3486
intro 44948
mp 44918 44944 44949
subst 44903 44904 44810 44913 44950
subst 44895 142 1 44896 44951
mp 44846 3486 44952
intro 44953
mp 44841 44888 44954
intro 44955
dne 44956
subst 44808 44810 44814 44840 44957
intro 44958
gen 44959
mp 44800 44803 44960
intro 44961
mp 44790 3486 44962
intro 44963
gen 44964
mp 44704 3486 44965
intro 44966
dne 44967
mp 44774 3486 44968
intro 44969
gen 44970
mp 44707 44763 44971
intro 44972
dne 44973
mp 44700 3486 44974
intro 44975
gen 44976
mp 44649 44689 44977
intro 44978
dne 44979
intro 44980
intro 44981
gen 44982
mp 44663 44685 44983
mp 44652 44655 44984
intro 44985
intro 44986
gen 44987
gen 44988
mp 774 44645 44989
intro 44990
* 17 32969
+ 44992 5
* 127 44993
s 44994
= 44995 1
* 1 25159
+ 8480 6337
+ 44997 44998
+ 51 44999
* 8532 32969
= 1 45001
= 45001 1
+ 51 6337
+ 51 8480
* 45004 45005
+ 51 2805
* 45007 33003
= 45008 1
+ 44997 6337
+ 45005 45010
* 5 43802
+ 45012 2805
+ 33003 45013
= 45014 1
+ 8480 45010
+ 51 45016
+ 8802 45013
+ 51 45018
= 45019 585
+ 45012 1
+ 8802 45021
+ 8802 1
+ 45012 45023
= 45022 45024
+ 2800 8
+ 5 8956
= 45026 45027
all 45028
spec 34 8480 3486
spec 45029 44997 45030
spec 45025 6337 45031
refl 45017
law 45033
subst 45020 45016 44999 45032 45034
+ 33003 1
+ 51 45023
= 45036 45037
spec 3765 8480 3766
spec 45038 45010 45039
subst 45015 45017 45000 45035 45040
* 51 45005
* 6337 45005
+ 45042 45043
* 51 33003
* 2805 33003
+ 45045 45046
= 45047 1
+ 45005 45043
+ 33003 45046
= 45050 45036
= 45046 1
+ 6337 44997
+ 1 2805
= 6488 45054
spec 15 6337 3486
spec 45055 44997 45056
* 6337 8480
+ 9026 45058
* 2805 8802
+ 9029 45060
= 45061 1
+ 6337 45058
+ 2805 45060
= 45064 6488
= 45060 1
* 5 24853
* 17 20181
= 45068 1
* 64 1958
spec 18373 1958 18375
* 59 1958
* 69 1227
= 45073 19448
refl 45072
law 45075
subst 45074 59 64 18382 45076
= 1 45073
spec 84 1958 18387
subst 45078 45072 45067 45079 45076
subst 45069 45072 45070 45077 45080
subst 45069 45070 44997 45071 45081
* 5 24859
* 17 20240
= 45084 70
refl 45083
law 45086
subst 45085 24859 24853 24874 45087
spec 21667 8480 21668
subst 45066 45083 45067 45088 45089
subst 45066 45067 44997 45082 45090
refl 45063
law 45092
subst 45065 45058 44997 45091 45093
+ 1 45060
= 45061 45095
refl 45059
law 45097
subst 45096 9026 6337 9052 45098
subst 45062 45063 45053 45094 45099
spec 9065 8480 9073
subst 45052 45059 45053 45100 45101
subst 45052 45053 45010 45057 45102
refl 45049
law 45104
subst 45051 45043 45010 45103 45105
+ 1 45046
= 45047 45107
= 45045 1
* 51 8480
+ 1849 45110
+ 1849 9617
= 45112 1
+ 51 45110
+ 51 9617
= 45115 585
spec 56 8480 3486
refl 45114
law 45118
subst 45116 45110 8480 45117 45119
+ 1 9617
= 45112 45121
refl 45111
law 45123
subst 45122 1849 51 3855 45124
subst 45113 45114 45005 45120 45125
spec 3867 8480 3873
subst 45109 45111 45005 45126 45127
refl 45044
law 45129
subst 45108 45042 45005 45128 45130
subst 45048 45049 45011 45106 45131
* 45007 1
+ 55 9063
= 45133 45134
spec 3891 6337 3892
spec 45135 45005 45136
subst 45009 45044 45011 45132 45137
subst 45009 45011 45000 45041 45138
* 45004 735
* 45007 32969
= 45141 45133
= 32969 1
+ 8480 51
+ 1 8802
= 45023 45145
spec 15 8480 3486
spec 45146 51 45147
s 8480
= 1 33006
= 33006 1
+ 8480 0
s 45152
= 33022 208
add0 8480
law 45155
refl 45153
law 45157
subst 45154 45152 8480 45156 45158
addS 8480 0
law 45160
subst 45151 45153 45149 45159 45161
refl 45144
law 45163
subst 45150 45144 45149 45162 45164
= 32969 208
refl 735
law 45167
subst 45166 70 8480 21578 45168
subst 45143 45149 45144 45165 45169
subst 45143 45144 45005 45148 45170
refl 45140
law 45172
subst 45142 735 45005 45171 45173
* 1 32969
= 45001 45175
= 8532 1
+ 6337 51
spec 45055 51 45056
s 6337
+ 2805 51
= 1 45181
= 45181 1
+ 6337 0
s 45184
+ 2805 0
s 45186
= 45187 208
add0 6337
law 45189
refl 45185
law 45191
subst 45188 45184 6337 45190 45192
addS 6337 0
law 45194
subst 45183 45185 45180 45193 45195
refl 45178
law 45197
subst 45182 45178 45180 45196 45198
= 8532 208
refl 740
law 45201
subst 45200 69 6337 6392 45202
subst 45177 45180 45178 45199 45203
subst 45177 45178 45004 45179 45204
refl 741
law 45206
subst 45176 740 45004 45205 45207
subst 45003 45140 45006 45174 45208
subst 45003 45006 45000 45139 45209
subst 45002 741 45000 45210 45207
+ 44999 51
+ 8802 2805
+ 45012 45213
+ 45214 51
= 45215 1
+ 51 44998
+ 44997 45217
+ 45012 585
+ 51 45021
= 45219 45220
* 17 24280
+ 45222 8
+ 45222 1
+ 5 45224
= 45223 45225
all 45226
spec 34 44997 3486
spec 45227 51 45228
spec 45221 44998 45229
+ 44998 51
+ 44997 45231
+ 45213 51
+ 45012 45233
= 45234 45021
= 45233 1
+ 8480 45004
+ 8802 585
= 45238 45037
spec 45029 51 45030
spec 45239 6337 45240
+ 8480 45178
+ 8802 45181
= 45243 45023
refl 45242
law 45245
subst 45244 45178 45004 45179 45246
+ 45213 1
+ 8802 6488
= 45248 45249
+ 2800 5
+ 45251 1
= 45252 45026
all 45253
spec 23 8480 3486
spec 45254 6337 45255
spec 45250 51 45256
subst 45236 45242 45237 45247 45257
subst 45236 45237 45217 45241 45258
refl 45232
law 45260
subst 45235 45231 45217 45259 45261
+ 45214 1
+ 45012 45248
= 45263 45264
+ 45222 5
+ 45266 1
= 45267 45223
all 45268
spec 23 44997 3486
spec 45269 44998 45270
spec 45265 51 45271
subst 45216 45232 45218 45262 45272
subst 45216 45218 45000 45230 45273
s 44999
= 1 45215
+ 44999 0
s 45277
+ 45214 0
s 45279
= 45280 208
add0 44999
law 45282
refl 45278
law 45284
subst 45281 45277 44999 45283 45285
addS 44999 0
law 45287
subst 45216 45278 45275 45286 45288
refl 45212
law 45290
subst 45276 45212 45275 45289 45291
= 44995 208
= 44994 1
+ 18399 5
+ 1 45295
* 17 45296
* 5 2805
+ 45298 17
+ 5 45299
* 127 45300
= 45301 1
* 17 45295
+ 70 45303
* 127 45299
+ 163 45305
= 45306 1
+ 8480 45303
+ 8802 45305
= 45309 45023
= 45305 1
* 17 18399
+ 45312 69
* 127 45298
+ 45314 686
= 45315 1
+ 44997 69
+ 45012 686
= 45318 45021
refl 45317
law 45320
subst 45319 69 6337 6392 45321
+ 1 686
= 45315 45323
= 45314 1
* 1 18366
* 5 25166
= 45327 59
refl 45326
law 45329
subst 45328 18366 25159 25181 45330
* 8480 6337
spec 21602 6337 21603
* 70 6337
* 163 2805
= 45335 25187
refl 45334
law 45337
subst 45336 70 8480 21578 45338
= 1 45335
spec 6360 6337 21612
subst 45340 45334 45312 45341 45338
subst 45325 45334 45332 45339 45342
subst 45325 45332 45326 45333 45343
subst 45325 45326 44997 45331 45344
refl 45313
law 45346
subst 45324 45312 44997 45345 45347
subst 45316 45317 45010 45322 45348
+ 45298 1
* 127 45350
+ 45314 607
= 45351 45352
spec 21627 18399 21628
spec 45353 5 45354
subst 45311 45313 45010 45349 45355
refl 45308
law 45357
subst 45310 45303 45010 45356 45358
+ 1 45305
= 45306 45360
refl 45304
law 45362
subst 45361 70 8480 21578 45363
subst 45307 45308 45016 45359 45364
spec 21627 1 21628
spec 8509 45295 45366
subst 45302 45304 45016 45365 45367
subst 45302 45016 44999 45032 45368
= 44994 607
= 44993 1
+ 45295 1
+ 45299 5
= 45373 1
+ 18399 13
+ 45298 8
+ 5 45350
= 45376 45377
* 17 8909
+ 45379 8
+ 45379 1
+ 5 45381
= 45380 45382
all 45383
spec 34 18399 3486
spec 45384 1 45385
spec 45378 5 45386
+ 18399 8
+ 45298 18
= 45389 45350
refl 45388
law 45391
subst 45390 8 13 31335 45392
+ 45299 1
+ 45298 25
= 45394 45395
+ 45379 5
+ 45397 1
= 45398 45380
all 45399
spec 23 18399 3486
spec 45400 5 45401
spec 45396 1 45402
subst 45374 45388 45375 45393 45403
subst 45374 45375 45296 45387 45404
= 44993 13
= 44992 1
* 5 45005
* 17 33003
= 45409 1
+ 5 18399
spec 28012 18399 28013
* 5 8480
+ 8422 45413
* 17 8802
+ 8489 45415
= 45416 1
+ 5 45413
+ 17 45415
= 45419 25
= 45415 1
* 64 17
spec 18373 17 18375
* 59 17
* 69 127
= 45425 1416
refl 45424
law 45427
subst 45426 59 64 18382 45428
= 1 45425
spec 84 17 18387
subst 45430 45424 45413 45431 45428
subst 45421 45424 45422 45429 45432
subst 45421 45422 18399 45423 45433
refl 45418
law 45435
subst 45420 45413 18399 45434 45436
+ 1 45415
= 45416 45438
refl 45414
law 45440
subst 45439 8422 5 8494 45441
subst 45417 45418 45411 45437 45442
spec 8506 8480 8512
subst 45410 45414 45411 45443 45444
subst 45410 45411 45295 45412 45445
= 44992 70
refl 736
law 45448
subst 45447 735 45005 45171 45449
subst 45407 45408 45295 45446 45450
refl 737
law 45452
subst 45406 736 45295 45451 45453
subst 45371 45372 45296 45405 45454
refl 738
law 45456
subst 45370 737 45296 45455 45457
subst 45294 45297 44999 45369 45458
refl 739
law 45460
subst 45293 738 44999 45459 45461
subst 44996 45275 45212 45292 45462
subst 44996 45212 45000 45274 45463
subst 44996 45000 741 45211 45464
gen 45465
gen 45466
gen 45467
mp 745 44991 45468
intro 45469
* 40781 5
* 41398 1
s 45472
= 45471 45473
imp 45474 89
all 45475
imp 45476 89
imp 45477 89
all 45478
imp 45479 89
= 58 255
imp 45481 89
all 45482
spec 42128 208 3486
spec 589 1 3486
mp 589 45484 45485
spec 19214 127 19215
+ 208 5
= 45488 17
spec 754 5 3486
+ 6 17
= 45491 1
+ 51 13
+ 183 5
= 1 45494
= 45494 1
+ 21979 5
= 45497 1
+ 51 18
= 45499 585
refl 3763
law 45501
subst 45500 8 13 31335 45502
spec 27967 1 27968
subst 45498 3763 45493 45503 45504
= 45494 13
refl 7
law 45507
subst 45506 6 3761 28034 45508
subst 45496 3762 45493 45505 45509
subst 45495 7 45493 45510 45508
+ 585 5
spec 3764 5 33439
= 45491 42
refl 45488
law 45515
subst 45514 208 585 32887 45516
subst 45492 45512 45493 45513 45517
subst 45492 45493 7 45511 45518
subst 45492 7 17 3486 45519
mp 45489 45490 45520
intro 45521
mp 756 45487 45522
mp 32490 45523 3486
mp 2051 45486 45524
* 42270 5
s 44914
= 45526 45527
imp 45528 89
all 45529
imp 45530 89
imp 45531 89
all 45532
imp 45533 89
* 40781 1
* 40780 40780
* 40780 45536
s 45537
= 45535 45538
imp 45539 89
all 45540
= 585 40780
imp 45542 89
all 45543
imp 45544 89
spec 684 713 3486
= 585 261
imp 45547 89
all 45548
imp 45549 89
imp 598 45550
imp 28526 45551
spec 605 183 3486
spec 45552 255 45553
mp 28522 45554 42839
mp 7040 45555 3486
mp 45545 45546 45556
* 256 540
s 45558
* 45559 5
s 44899
= 45560 45561
imp 45562 89
all 45563
imp 45564 89
imp 45565 89
all 45566
imp 45567 89
* 253 42269
* 32735 45569
+ 45570 5
* 42270 45571
= 45572 45527
imp 45573 89
all 45574
imp 45575 89
* 276 40780
* 3719 45577
+ 45578 1
spec 45566 45579 3486
* 40781 45579
* 41398 45578
s 45582
= 45581 45583
spec 45574 45578 3486
= 45572 1
* 40781 45578
+ 45587 45535
* 42270 45570
+ 45589 45526
= 45590 1
+ 45587 45538
* 42269 42269
* 42269 45593
s 45594
+ 45589 45595
= 45596 1
* 830 45578
s 45598
+ 45587 45599
* 41336 45570
s 45601
+ 45589 45602
= 45603 1
+ 40781 830
* 45605 45578
s 45606
+ 42270 41336
* 45608 45570
s 45609
* 1 45570
s 45611
= 45610 45612
= 1 41427
= 41427 1
+ 276 183
* 45616 392
s 45617
+ 253 276
* 45619 836
s 45620
= 45621 1
+ 40780 830
s 45623
= 1 45608
+ 42270 1
+ 42269 1
s 45627
= 45626 45628
spec 11 40780 3486
spec 45629 830 45630
refl 45605
law 45632
subst 45625 45605 45624 45631 45633
= 45621 208
* 45619 1
+ 264 281
= 45636 45637
+ 256 5
* 45639 1
* 256 1
+ 45641 59
= 45640 45642
all 45643
spec 80 276 3486
spec 45644 183 45645
spec 45638 392 45646
refl 45618
law 45648
subst 45635 45617 45623 45647 45649
subst 45622 45624 45605 45634 45650
s 6668
= 41427 45652
+ 276 17
s 45654
= 1 45619
addS 276 17
law 45657
refl 45616
law 45659
subst 45656 45616 45655 45658 45660
= 256 208
+ 253 127
= 1 45663
refl 45654
law 45665
subst 45664 45654 142 3486 45666
refl 253
law 45668
subst 45662 142 45654 45667 45669
subst 43405 45655 45616 45661 45670
refl 41398
law 45672
subst 45653 253 45616 45671 45673
subst 45615 45618 45605 45651 45674
subst 45614 41398 45605 45675 45673
refl 45607
law 45677
subst 45613 45605 41398 45676 45678
+ 45587 45598
s 45680
+ 45589 45601
s 45682
= 45683 208
= 1 45609
* 45608 1
* 42270 1
* 41336 1
+ 45687 45688
= 45686 45689
+ 45559 5
* 45691 1
* 45559 1
+ 45693 59
= 45692 45694
all 45695
spec 80 40781 3486
spec 45696 830 45697
spec 45690 45578 45698
refl 45606
law 45700
subst 45685 45606 45680 45699 45701
refl 45681
law 45703
subst 45684 45680 45606 45702 45704
addS 45587 45598
law 45706
subst 45604 45681 45607 45705 45707
subst 45604 45607 45583 45679 45708
+ 45589 208
= 45596 45710
= 1 45601
= 45601 1
* 183 3719
* 392 45577
* 45714 45715
* 836 45569
* 1 45717
= 45718 45594
* 276 32735
= 1 45720
= 45720 1
* 276 31031
* 253 32726
= 45724 264
refl 45723
law 45726
subst 45725 31031 392 3486 45727
+ 45298 8802
+ 6337 45729
+ 5 45730
= 1 45724
= 45724 1
+ 5 6337
* 9247 45734
* 18519 43804
= 45736 1
+ 45734 45729
+ 43804 1
= 45739 9344
spec 8855 6337 8856
spec 45740 45729 45741
* 51 45734
* 127 45734
+ 45743 45744
* 51 43804
* 142 43804
+ 45746 45747
= 45748 1
+ 45734 45744
+ 43804 45747
= 45751 45739
= 45747 1
+ 8802 45298
spec 33008 45298 33009
* 127 6337
+ 163 45756
* 142 2805
+ 161 45758
= 45759 1
+ 8802 45756
+ 2800 45758
= 45762 8956
= 45758 1
* 5 686
* 17 2217
= 45766 70
refl 45765
law 45768
subst 45767 686 2805 20298 45769
* 8802 17
spec 20196 17 20197
* 163 17
* 161 127
= 45774 1416
refl 45773
law 45776
subst 45775 163 8802 9205 45777
= 1 45774
spec 20225 17 20226
subst 45779 45773 45756 45780 45777
subst 45764 45773 45771 45778 45781
subst 45764 45771 45765 45772 45782
subst 45764 45765 45298 45770 45783
refl 45761
law 45785
subst 45763 45756 45298 45784 45786
+ 1 45758
= 45759 45788
refl 45757
law 45790
subst 45789 163 8802 9205 45791
subst 45760 45761 45754 45787 45792
spec 12974 6337 12975
subst 45753 45757 45754 45793 45794
subst 45753 45754 45729 45755 45795
refl 45750
law 45797
subst 45752 45744 45729 45796 45798
+ 1 45747
= 45748 45800
= 45746 1
+ 373 6506
+ 7041 6508
= 45804 1
+ 5 6506
+ 17 6508
= 45807 25
refl 45806
law 45809
subst 45808 6506 6337 6514 45810
= 45804 6518
refl 45803
law 45813
subst 45812 373 5 8468 45814
subst 45805 45806 45734 45811 45815
spec 9652 6337 9653
subst 45802 45803 45734 45816 45817
refl 45745
law 45819
subst 45801 45743 45734 45818 45820
subst 45749 45750 45738 45799 45821
spec 33166 45734 33167
subst 45737 45745 45738 45822 45823
subst 45737 45738 45731 45742 45824
* 9247 31031
* 18519 32726
= 45827 33164
= 32726 1
* 21979 5
* 9247 17
= 45831 1
+ 373 69
+ 7041 686
= 45834 1
+ 5 69
+ 17 686
= 45837 25
refl 45836
law 45839
subst 45838 69 6337 6392 45840
= 45834 45323
refl 45833
law 45843
subst 45842 373 5 8468 45844
subst 45835 45836 45734 45841 45845
= 44600 44603
spec 3891 17 3892
spec 45847 5 45848
subst 45832 45833 45734 45846 45849
= 32726 8480
refl 31031
law 45852
subst 45851 183 21979 36437 45853
subst 45829 45830 45734 45850 45854
refl 45826
law 45856
subst 45828 31031 45734 45855 45857
* 1 32726
= 45724 45859
subst 45860 276 9247 33186 45727
subst 45733 45826 45735 45858 45861
subst 45733 45735 45731 45825 45862
subst 45732 45723 45731 45863 45727
* 21979 33144
+ 17 2800
* 9247 45866
= 45867 1
+ 6337 45298
+ 33144 45869
+ 2805 45379
+ 45866 45871
= 45872 1
+ 8802 45869
+ 5 45874
+ 2800 45871
+ 17 45876
= 45877 25
= 45876 1
+ 6337 45754
+ 2800 45379
+ 2805 45881
= 45882 6488
refl 45880
law 45884
subst 45883 45754 45729 45755 45885
spec 9400 45298 9407
subst 45879 45880 45730 45886 45887
refl 45875
law 45889
subst 45878 45874 45730 45888 45890
+ 45866 1
= 45892 9423
spec 8855 8802 8856
spec 45893 45869 45894
subst 45873 45875 45731 45891 45895
* 51 33144
* 17 33144
+ 45897 45898
* 51 45866
* 127 45866
+ 45900 45901
= 45902 1
+ 33144 45898
+ 45866 45901
= 45905 45892
= 45901 1
+ 69 45415
* 127 2800
+ 686 45909
= 45910 1
+ 6337 45415
+ 2805 45909
= 45913 6488
= 45909 1
* 6337 127
spec 21667 127 21668
* 686 142
= 45918 9202
refl 45425
law 45920
subst 45919 69 6337 6392 45921
= 1 45918
spec 21678 127 21679
subst 45923 45425 45415 45924 45921
subst 45915 45425 45916 45922 45925
subst 45915 45916 45298 45917 45926
refl 45912
law 45928
subst 45914 45415 45298 45927 45929
+ 1 45909
= 45910 45931
refl 45908
law 45933
subst 45932 69 6337 6392 45934
subst 45911 45912 45869 45930 45935
* 127 25
+ 686 607
= 45937 45938
spec 21627 5 21628
spec 45939 8802 45940
subst 45907 45908 45869 45936 45941
refl 45904
law 45943
subst 45906 45898 45869 45942 45944
+ 1 45901
= 45902 45946
= 45900 1
+ 373 9617
+ 7041 9619
= 45950 1
+ 5 9617
+ 17 9619
= 45953 25
refl 45952
law 45955
subst 45954 9617 8802 9625 45956
= 45950 9629
refl 45949
law 45959
subst 45958 373 5 8468 45960
subst 45951 45952 33144 45957 45961
spec 9652 8802 9653
subst 45948 45949 33144 45962 45963
refl 45899
law 45965
subst 45947 45897 33144 45964 45966
subst 45903 45904 45870 45945 45967
spec 45847 33144 45848
subst 45868 45899 45870 45968 45969
subst 45868 45870 45731 45896 45970
* 21979 3719
* 9247 32735
= 45973 44600
refl 45972
law 45975
subst 45974 3719 33144 33190 45976
* 1 32735
= 45720 45978
refl 45714
law 45980
subst 45979 183 21979 36437 45981
subst 45722 45972 45865 45977 45982
subst 45722 45865 45731 45971 45983
subst 45722 45731 45723 45864 45984
subst 45722 45723 40780 45728 45985
subst 45721 45714 40780 45986 45981
* 42269 1
= 45988 45594
= 1 45717
= 45717 1
* 392 276
* 45992 40780
* 836 253
* 45994 42269
* 1 42269
= 45995 45996
spec 19835 276 19836
refl 45993
law 45999
subst 45997 45992 40780 45998 46000
= 1 45995
* 45994 1
* 836 264
= 46003 46004
spec 26770 276 26771
spec 46005 40780 46006
subst 46002 45993 45715 46007 46000
subst 45991 45993 45536 46001 46008
refl 45715
law 46010
subst 45990 45715 45536 46009 46011
refl 45537
law 46013
subst 45989 45536 45715 46012 46014
subst 45719 40780 45714 45987 46015
* 32735 1
* 41336 46017
* 45720 6493
= 46018 46019
* 41382 59
* 261 6612
= 46021 46022
all 46023
* 32280 59
* 1389 70
= 46025 46026
all 46027
all 46028
spec 692 183 3486
spec 46029 392 46030
spec 46024 3719 46031
spec 46020 45577 46032
subst 45713 45716 45537 46016 46033
refl 45598
law 46035
subst 45712 45598 45537 46034 46036
refl 45592
law 46038
subst 45711 45537 45598 46037 46039
subst 45597 45600 45583 45709 46040
+ 45589 1
= 45590 46042
refl 45588
law 46044
subst 46043 45535 45538 3486 46045
subst 45591 45592 45583 46041 46046
+ 45570 1
* 42270 46048
+ 45589 45687
= 46049 46050
* 45559 8
+ 45560 45693
= 46052 46053
all 46054
spec 74 40781 3486
spec 46055 45578 46056
spec 46051 1 46057
subst 45586 45588 45583 46047 46058
mp 45584 45585 46059
intro 46060
mp 45576 45580 46061
intro 46062
mp 45568 3486 46063
intro 46064
gen 46065
mp 45541 45557 46066
intro 46067
dne 46068
mp 45534 3486 46069
intro 46070
gen 46071
mp 45483 45525 46072
intro 46073
dne 46074
mp 45480 3486 46075
intro 46076
gen 46077
mp 248 3486 46078
intro 46079
dne 46080
intro 46081
intro 46082
intro 46083
intro 46084
gen 46085
gen 46086
gen 46087
gen 46088
mp 734 45470 46089
intro 46090
* 2217 69
= 46092 1
* 127 83
* 127 69
* 142 46095
= 46096 1
* 127 18372
* 161 163
= 1 46099
spec 20225 70 20226
refl 688
law 46102
subst 46100 688 46098 46101 46103
= 46096 2191
= 46095 1
* 17 163
= 1 46107
= 46107 1
= 46107 70
refl 18372
law 46111
subst 46110 70 8480 21578 46112
subst 46109 45413 18399 45434 46113
subst 46108 18372 18399 46114 46112
* 17 64
= 45756 1
= 45765 59
refl 18457
law 46119
subst 46118 69 6337 6392 46120
* 8480 5
spec 21602 5 21603
* 70 5
= 45773 8480
refl 46124
law 46126
subst 46125 70 8480 21578 46127
= 1 45773
spec 6360 5 21612
subst 46129 46124 46116 46130 46127
subst 46117 46124 46122 46128 46131
subst 46117 46122 18457 46123 46132
subst 46117 18457 18399 46121 46133
= 46095 607
refl 83
law 46136
subst 46135 59 64 18382 46137
subst 46106 46116 18399 46134 46138
subst 46106 18399 18372 46115 46139
refl 46094
law 46141
subst 46105 83 18372 46140 46142
subst 46097 46098 688 46104 46143
spec 44454 59 44455
subst 46093 46094 688 46144 46145
gen 46146
gen 46147
gen 46148
gen 46149
mp 693 46091 46150
intro 46151
s 24477
= 31034 46153
imp 46154 89
all 46155
imp 46156 89
s 59
* 6 46158
= 46159 679
spec 46155 46158 3486
s 64
* 208 46162
* 1 2606
s 46164
= 46163 46165
* 6 5
s 46167
* 33342 46168
= 46169 1
+ 2606 46164
+ 2606 46171
+ 2606 46172
+ 1 46173
+ 1 46174
+ 1 46175
+ 51 46176
+ 51 46177
* 208 32686
s 46179
* 6 1863
s 46181
= 1 46182
= 46182 1
+ 46177 51
+ 677 678
+ 677 46186
+ 677 46187
+ 5 46188
+ 5 46189
+ 5 46190
+ 51 46191
+ 46192 51
= 46193 1
+ 46176 51
+ 51 46195
+ 46191 51
+ 51 46197
= 46198 585
= 46197 1
+ 51 46175
+ 1 46201
spec 23589 46175 23591
+ 46175 51
+ 1 46204
+ 46190 51
+ 5 46206
= 46207 8
= 46206 1
+ 51 46174
+ 1 46210
spec 23589 46174 23591
+ 46174 51
+ 1 46213
+ 46189 51
+ 5 46215
= 46216 8
= 46215 1
+ 51 46173
+ 1 46219
spec 23589 46173 23591
+ 46173 51
+ 1 46222
+ 46188 51
+ 5 46224
= 46225 8
= 46224 1
+ 51 46172
+ 2606 46228
+ 677 585
= 46230 33522
spec 23270 51 23271
spec 46231 46172 46232
+ 46172 51
+ 2606 46234
+ 46187 51
+ 677 46236
= 46237 1869
= 46236 1
+ 51 46171
+ 2606 46240
spec 46231 46171 46232
+ 46171 51
+ 2606 46243
+ 46186 51
+ 677 46245
= 46246 1869
= 46245 1
+ 51 46164
+ 2606 46249
spec 46231 46164 46232
+ 46164 51
+ 2606 46252
+ 678 51
+ 677 46254
= 46255 1869
+ 678 1
+ 1 678
= 46257 46258
spec 15 46164 3486
spec 46259 51 46260
refl 46253
law 46262
subst 46256 46252 46249 46261 46263
+ 46186 1
+ 677 46257
= 46265 46266
spec 23073 46164 23074
spec 46267 51 46268
subst 46248 46253 46250 46264 46269
subst 46248 46250 46240 46251 46270
refl 46244
law 46272
subst 46247 46243 46240 46271 46273
+ 46187 1
+ 677 46265
= 46275 46276
spec 23073 46171 23074
spec 46277 51 46278
subst 46239 46244 46241 46274 46279
subst 46239 46241 46228 46242 46280
refl 46235
law 46282
subst 46238 46234 46228 46281 46283
+ 46188 1
+ 677 46275
= 46285 46286
spec 23073 46172 23074
spec 46287 51 46288
subst 46227 46235 46229 46284 46289
subst 46227 46229 46219 46233 46290
refl 46223
law 46292
subst 46226 46222 46219 46291 46293
+ 46189 1
+ 5 46285
= 46295 46296
spec 22 46173 23289
spec 46297 51 46298
subst 46218 46223 46220 46294 46299
subst 46218 46220 46210 46221 46300
refl 46214
law 46302
subst 46217 46213 46210 46301 46303
+ 46190 1
+ 5 46295
= 46305 46306
spec 22 46174 23289
spec 46307 51 46308
subst 46209 46214 46211 46304 46309
subst 46209 46211 46201 46212 46310
refl 46205
law 46312
subst 46208 46204 46201 46311 46313
+ 46191 1
+ 5 46305
= 46315 46316
spec 22 46175 23289
spec 46317 51 46318
subst 46200 46205 46202 46314 46319
subst 46200 46202 46177 46203 46320
refl 46196
law 46322
subst 46199 46195 46177 46321 46323
+ 46192 1
+ 51 46315
= 46325 46326
spec 3765 46176 3766
spec 46327 51 46328
subst 46194 46196 46178 46324 46329
s 46177
= 1 46193
+ 46177 0
s 46333
+ 46192 0
s 46335
= 46336 208
add0 46177
law 46338
refl 46334
law 46340
subst 46337 46333 46177 46339 46341
addS 46177 0
law 46343
subst 46194 46334 46331 46342 46344
refl 46185
law 46346
subst 46332 46185 46331 46345 46347
= 46182 208
= 46181 1
* 585 33433
+ 5 23236
+ 51 46352
* 3761 46353
= 46354 1
+ 1 46172
+ 33433 46356
+ 5 46187
+ 46353 46358
= 46359 1
+ 33432 46356
+ 51 46361
+ 46352 46358
+ 51 46363
= 46364 585
= 46363 1
+ 23234 46356
+ 1 46367
+ 23236 46358
+ 5 46369
= 46370 8
= 46369 1
+ 2606 46356
+ 1 46373
+ 677 46358
+ 5 46375
= 46376 8
spec 23267 46172 23272
refl 46374
law 46379
subst 46377 46373 46174 46378 46380
spec 23288 46356 23290
subst 46372 46374 46175 46381 46382
refl 46368
law 46384
subst 46371 46367 46175 46383 46385
+ 46352 1
+ 5 23287
= 46387 46388
spec 22 23234 23289
spec 46389 46356 46390
subst 46366 46368 46176 46386 46391
refl 46362
law 46393
subst 46365 46361 46176 46392 46394
+ 46353 1
+ 51 46387
= 46396 46397
spec 3765 33432 3766
spec 46398 46356 46399
subst 46360 46362 46177 46395 46400
* 51 33433
* 1 33433
+ 46402 46403
* 51 46353
* 5 46353
+ 46405 46406
= 46407 1
+ 33433 46403
+ 46353 46406
= 46410 46396
= 46406 1
* 1 33432
+ 52 46413
* 5 46352
+ 8422 46415
= 46416 1
+ 1 46413
+ 5 46415
= 46419 8
= 46415 1
* 1 23234
+ 2606 46422
* 5 23236
+ 677 46424
= 46425 1869
spec 23087 2606 23088
refl 46423
law 46428
subst 46426 46422 46171 46427 46429
spec 23087 23234 23088
subst 46421 46423 46172 46430 46431
refl 46418
law 46433
subst 46420 46413 46172 46432 46434
+ 1 46415
= 46416 46436
refl 46414
law 46438
subst 46437 52 1 8428 46439
subst 46417 46418 46356 46435 46440
spec 8440 33432 8442
subst 46412 46414 46356 46441 46442
refl 46409
law 46444
subst 46411 46403 46356 46443 46445
+ 1 46406
= 46407 46447
= 46405 1
* 51 33432
+ 1849 46450
* 51 46352
+ 1849 46452
= 46453 1
+ 51 46450
+ 51 46452
= 46456 585
= 46452 1
+ 55 23293
+ 373 23296
= 46460 1
+ 1 23293
+ 5 23296
= 46463 8
refl 46462
law 46465
subst 46464 23293 23234 23379 46466
= 46460 23383
refl 46459
law 46469
subst 46468 55 1 7875 46470
subst 46461 46462 33432 46467 46471
spec 3870 23234 23377
subst 46458 46459 33432 46472 46473
refl 46455
law 46475
subst 46457 46450 33432 46474 46476
+ 1 46452
= 46453 46478
refl 46451
law 46480
subst 46479 1849 51 3855 46481
subst 46454 46455 33433 46477 46482
spec 3867 33432 3873
subst 46449 46451 33433 46483 46484
refl 46404
law 46486
subst 46448 46402 33433 46485 46487
subst 46408 46409 46357 46446 46488
spec 3890 33433 33481
subst 46355 46404 46357 46489 46490
subst 46355 46357 46177 46401 46491
* 585 32686
* 3761 1863
= 46494 3888
refl 46493
law 46496
subst 46495 32686 33433 33497 46497
* 1 1863
= 46181 46499
refl 46179
law 46501
subst 46500 208 585 32887 46502
subst 46350 46493 46351 46498 46503
subst 46350 46351 46177 46492 46504
refl 46180
law 46506
subst 46349 46179 46177 46505 46507
subst 46184 46331 46185 46348 46508
subst 46184 46185 46178 46330 46509
subst 46183 46180 46178 46510 46507
+ 51 23234
* 3759 46512
+ 51 3761
+ 51 23236
* 46514 46515
= 46516 1
+ 1 46356
+ 51 46518
+ 46512 46519
+ 5 46358
+ 51 46521
+ 46515 46522
= 46523 1
+ 23234 46519
+ 51 46525
+ 23236 46522
+ 51 46527
= 46528 585
= 46527 1
+ 2606 46519
+ 1 46531
+ 677 46522
+ 5 46533
= 46534 8
= 46533 1
+ 2606 46518
+ 51 46537
+ 677 46521
+ 51 46539
= 46540 585
= 46539 1
spec 23267 46356 23272
subst 46542 46374 46175 46381 46543
refl 46538
law 46545
subst 46541 46537 46175 46544 46546
spec 46231 46518 46232
subst 46536 46538 46201 46547 46548
refl 46532
law 46550
subst 46535 46531 46201 46549 46551
spec 23288 46519 23290
subst 46530 46532 46202 46552 46553
subst 46530 46202 46177 46203 46554
refl 46526
law 46556
subst 46529 46525 46177 46555 46557
+ 46515 1
+ 51 23287
= 46559 46560
spec 3765 23234 3766
spec 46561 46519 46562
subst 46524 46526 46178 46558 46563
* 51 46512
* 585 46512
+ 46565 46566
* 51 46515
* 3761 46515
+ 46568 46569
= 46570 1
+ 46512 46566
+ 46515 46569
= 46573 46559
= 46569 1
+ 1 46171
+ 46512 46576
+ 5 46186
+ 46515 46578
= 46579 1
+ 23234 46576
+ 51 46581
+ 23236 46578
+ 51 46583
= 46584 585
= 46583 1
+ 2606 46576
+ 1 46587
+ 677 46578
+ 5 46589
= 46590 8
spec 23267 46171 23272
refl 46588
law 46593
subst 46591 46587 46356 46592 46594
spec 23288 46576 23290
subst 46586 46588 46518 46595 46596
refl 46582
law 46598
subst 46585 46581 46518 46597 46599
spec 46561 46576 46562
subst 46580 46582 46519 46600 46601
* 1 46512
+ 46565 46603
* 5 46515
+ 46568 46605
= 46606 1
+ 46512 46603
+ 46515 46605
= 46609 46559
= 46605 1
+ 52 46422
+ 8422 46424
= 46613 1
+ 1 46422
+ 5 46424
= 46616 8
refl 46615
law 46618
subst 46617 46422 46171 46427 46619
+ 1 46424
= 46613 46621
refl 46612
law 46623
subst 46622 52 1 8428 46624
subst 46614 46615 46576 46620 46625
spec 8440 23234 8442
subst 46611 46612 46576 46626 46627
refl 46608
law 46629
subst 46610 46603 46576 46628 46630
+ 1 46605
= 46606 46632
= 46568 1
+ 1849 23293
+ 1849 23296
= 46636 1
+ 51 23293
+ 51 23296
= 46639 585
refl 46638
law 46641
subst 46640 23293 23234 23379 46642
= 46636 23383
refl 46635
law 46645
subst 46644 1849 51 3855 46646
subst 46637 46638 46512 46643 46647
spec 3867 23234 3873
subst 46634 46635 46512 46648 46649
refl 46604
law 46651
subst 46633 46565 46512 46650 46652
subst 46607 46608 46577 46631 46653
spec 3890 46512 33481
subst 46575 46604 46577 46654 46655
subst 46575 46577 46519 46602 46656
refl 46572
law 46658
subst 46574 46566 46519 46657 46659
+ 1 46569
= 46570 46661
refl 46567
law 46663
subst 46662 46565 46512 46650 46664
subst 46571 46572 46520 46660 46665
* 46514 1
+ 55 3888
= 46667 46668
spec 3891 585 3892
spec 46669 46512 46670
subst 46517 46567 46520 46666 46671
subst 46517 46520 46178 46564 46672
* 208 1
s 46674
* 3759 46675
* 46514 46168
= 46677 46667
= 46168 1
+ 23234 51
+ 23236 51
= 46681 1
+ 1 33499
spec 23589 2606 23591
+ 1 33530
+ 5 33532
= 46686 8
refl 46685
law 46688
subst 46687 33530 33499 33531 46689
spec 23288 51 23290
subst 46682 46685 46683 46690 46691
subst 46682 46683 46512 46684 46692
s 23234
= 1 46681
+ 23234 0
s 46696
+ 23236 0
s 46698
= 46699 208
add0 23234
law 46701
refl 46697
law 46703
subst 46700 46696 23234 46702 46704
addS 23234 0
law 46706
subst 46682 46697 46694 46705 46707
refl 46680
law 46709
subst 46695 46680 46694 46708 46710
= 46168 208
= 46167 1
* 585 1
* 3761 5
= 46715 1
+ 55 2606
+ 373 677
= 46718 23419
refl 46717
law 46720
subst 46719 55 1 7875 46721
spec 3890 1 33481
subst 46716 46717 23234 46722 46723
= 46167 64
refl 46674
law 46726
subst 46725 208 585 32887 46727
subst 46713 46714 23234 46724 46728
refl 46675
law 46730
subst 46712 46674 23234 46729 46731
subst 46679 46694 46680 46711 46732
subst 46679 46680 46512 46693 46733
refl 46676
law 46735
subst 46678 46675 46512 46734 46736
* 1 46168
= 46169 46738
s 208
= 33342 1
+ 585 51
+ 3761 51
= 46743 1
+ 51 9282
+ 51 23594
= 46746 585
refl 46745
law 46748
subst 46747 9282 585 23598 46749
spec 3764 51 33439
subst 46744 46745 3759 46750 46751
s 585
= 1 46743
+ 585 0
s 46755
+ 3761 0
s 46757
= 46758 208
add0 585
law 46760
refl 46756
law 46762
subst 46759 46755 585 46761 46763
addS 585 0
law 46765
subst 46744 46756 46753 46764 46766
refl 46742
law 46768
subst 46754 46742 46753 46767 46769
= 33342 208
refl 46740
law 46772
subst 46771 208 585 32887 46773
subst 46741 46753 46742 46770 46774
subst 46741 46742 3759 46752 46775
* 46740 46675
refl 46777
law 46778
subst 46739 46740 3759 46776 46779
subst 46170 46676 46513 46737 46780
subst 46170 46513 46178 46673 46781
subst 46170 46178 46180 46511 46782
subst 46166 208 5 31928 46783
mp 46160 46161 46784
intro 46785
mp 46157 3486 46786
intro 46787
gen 46788
mp 211 31921 46789
intro 46790
dne 46791
intro 46792
gen 46793
mp 685 46152 46794
intro 46795
spec 213 1 3486
mp 207 46797 31783
intro 46798
gen 46799
mp 676 46796 46800
intro 46801
imp 331 89
all 46803
+ 788 5
= 46805 17
imp 46806 89
all 46807
imp 46808 89
imp 46809 89
imp 355 46810
imp 46811 89
imp 46812 89
all 46813
imp 46814 89
* 208 5
spec 662 46816 3486
spec 46815 17 46817
imp 363 89
all 46819
imp 46820 89
spec 46819 1 3486
= 46805 255
imp 46823 89
all 46824
imp 46825 89
imp 46826 89
imp 355 46827
imp 46828 89
imp 46829 363
* 714 1
+ 46831 5
= 46832 392
imp 46833 89
all 46834
imp 46835 89
imp 46836 89
imp 40492 46837
imp 46838 89
imp 46839 40501
all 46840
= 324 836
imp 46842 89
all 46843
imp 46844 89
imp 46845 89
imp 313 46846
imp 46847 89
= 836 315
imp 46849 89
all 46850
imp 46851 89
imp 46852 89
imp 313 46853
imp 46854 89
imp 46848 46855
all 46856
all 46857
spec 667 127 3486
spec 46858 17 46859
spec 46841 5 46860
spec 46830 1 46861
mp 331 46862 3486
mp 322 46822 46863
intro 46864
mp 46821 3486 46865
intro 46866
gen 46867
mp 46804 46818 46868
intro 46869
dne 46870
gen 46871
gen 46872
gen 46873
mp 674 46802 46874
intro 46875
mp 313 3486 3486
intro 46877
intro 46878
mp 330 3486 46879
intro 46880
dne 46881
mp 313 3486 46882
mp 328 3486 3486
intro 46884
intro 46885
mp 330 3486 46886
intro 46887
dne 46888
spec 346 1 3486
+ 42738 17
= 46891 42
= 788 343
spec 66 309 3486
spec 46893 1 46894
refl 324
law 46896
subst 46892 323 314 46895 46897
= 1 46891
subst 46899 324 142 3486 46897
subst 7329 324 315 46898 46900
mp 316 46890 46901
intro 46902
mp 348 3486 46903
intro 46904
gen 46905
mp 327 46889 46906
intro 46907
dne 46908
mp 319 46883 46909
intro 46910
intro 46911
gen 46912
gen 46913
gen 46914
gen 46915
mp 668 46876 46916
intro 46917
= 294 183
imp 46919 89
all 46920
imp 46921 89
imp 46922 89
imp 293 46923
imp 46924 89
imp 46925 89
all 46926
imp 46927 89
imp 661 46928
all 46929
= 31929 0
imp 46931 89
all 46932
imp 46933 89
imp 46934 89
imp 4968 46935
imp 46936 89
imp 46937 89
all 46938
imp 46939 89
ind 661
+ 58 0
= 46942 0
imp 46943 89
all 46944
imp 46945 89
imp 46946 89
imp 589 46947
imp 46948 89
spec 46938 0 3486
mp 589 3486 45485
* 208 0
+ 46952 0
= 46953 0
spec 46944 0 3486
* 6 0
+ 46956 0
= 46957 1
mul0 208
law 46959
add0 46952
law 46961
subst 46958 46952 0 46960 46962
mp 46954 46955 46963
intro 46964
mp 46946 46951 46965
intro 46966
mp 46949 46950 46967
intro 46968
mp 46940 46941 46969
+ 264 5
= 46971 276
imp 46972 89
all 46973
imp 46974 89
imp 46975 89
imp 26081 46976
imp 46977 89
imp 46978 89
all 46979
imp 46980 89
mp 655 3486 3486
intro 46982
intro 46983
mp 657 3486 46984
intro 46985
dne 46986
+ 45641 5
= 46988 253
imp 46989 89
all 46990
imp 46991 89
imp 46992 89
imp 31955 46993
imp 46994 89
imp 46995 89
all 46996
imp 46997 89
= 6 276
imp 46999 89
= 33280 253
imp 47001 89
all 47002
imp 47003 89
+ 264 183
= 47005 276
imp 47006 89
all 47007
imp 47008 89
imp 47009 89
imp 47004 47010
imp 47011 89
spec 46996 6 3486
imp 28011 89
imp 47014 33372
imp 4996 47015
spec 225 6 3486
spec 47016 276 47017
mp 42031 47018 3486
mp 47000 47019 3486
mp 47004 3486 47020
+ 281 6
= 47022 183
spec 47007 1 3486
+ 261 183
= 47025 1
s 294
+ 261 17
s 47028
= 47029 208
refl 47027
law 47031
subst 47030 294 17 3486 47032
addS 281 5
law 47034
subst 47026 47027 183 47033 47035
mp 47023 47024 47036
intro 47037
mp 47009 47021 47038
intro 47039
mp 47012 47013 47040
intro 47041
mp 46998 3486 47042
intro 47043
+ 264 0
= 47045 276
imp 47046 89
all 47047
imp 47048 89
imp 47049 89
imp 28526 47050
imp 47051 89
spec 46996 0 3486
spec 589 127 3486
mp 28526 3486 47054
* 276 208
+ 47056 0
= 47057 183
spec 47047 208 3486
* 253 6
+ 47060 0
= 47061 1
+ 281 276
+ 261 253
= 47064 1
+ 64 1
+ 64 183
= 47066 47067
= 1 253
= 1 183
refl 6
law 47071
subst 47070 6 276 3486 47072
refl 276
law 47074
subst 47069 276 6 47073 47075
+ 58 6
refl 47077
law 47078
subst 47068 6 276 47076 47079
subst 47065 47022 183 47036 47080
mulS 276 1
law 47082
add0 47056
law 47084
subst 47062 47056 47063 47083 47085
subst 47062 47063 183 47081 47086
mp 47058 47059 47087
intro 47088
mp 47049 47055 47089
intro 47090
mp 47052 47053 47091
intro 47092
mp 46998 3486 47093
intro 47094
mp 47000 47044 47095
intro 47096
dne 47097
mp 46998 3486 47098
intro 47099
gen 47100
mp 654 46987 47101
intro 47102
dne 47103
intro 47104
mp 293 3486 3486
intro 47106
intro 47107
mp 657 3486 47108
intro 47109
dne 47110
mp 293 47105 47111
mp 46981 3486 47112
intro 47113
gen 47114
mp 660 3486 47115
intro 47116
dne 47117
intro 47118
gen 47119
mp 46930 46970 47120
gen 47121
mp 663 46918 47122
intro 47123
imp 33377 637
imp 598 47125
all 47126
imp 47127 641
imp 47128 89
imp 47129 89
imp 598 47130
imp 47131 89
imp 47132 89
all 47133
imp 47134 89
imp 649 47135
all 47136
imp 2160 637
imp 598 47138
all 47139
imp 47140 215
imp 47141 89
imp 47142 89
imp 598 47143
imp 47144 89
imp 47145 89
all 47146
imp 47147 89
ind 649
= 59 183
imp 47150 89
all 47151
imp 47152 89
imp 2160 47153
imp 598 47154
all 47155
imp 117 89
imp 47156 47157
imp 47158 89
imp 47159 89
imp 589 47160
imp 47161 89
spec 47146 208 3486
= 585 0
imp 47164 89
all 47165
imp 47166 89
spec 196 0 3486
spec 19414 1 19415
spec 19413 0 47169
mp 598 47170 3486
mp 2160 47171 3486
mp 47167 47168 47172
intro 47173
dne 47174
intro 47175
intro 47176
gen 47177
mp 47156 3486 47178
mp 117 47179 42633
intro 47180
mp 47159 46951 47181
intro 47182
mp 47162 47163 47183
intro 47184
mp 47148 47149 47185
= 8 253
imp 47187 89
all 47188
imp 47189 89
imp 47190 637
imp 598 47191
all 47192
imp 47193 32521
imp 47194 89
imp 47195 89
imp 598 47196
imp 47197 89
imp 47198 89
all 47199
imp 47200 89
* 5 183
= 585 47202
imp 47203 89
all 47204
imp 47205 89
* 17 276
= 59 47207
imp 47208 89
all 47209
imp 47210 89
imp 33377 47211
imp 598 47212
all 47213
= 128 47202
imp 47215 89
all 47216
imp 47217 89
imp 47218 89
imp 47214 47219
imp 47220 89
imp 47221 89
imp 47206 47222
imp 47223 89
spec 47199 33491 3486
spec 604 6 27314
mp 598 47226 3486
spec 589 5 3486
mp 31802 47227 47228
mp 47206 3486 47229
imp 47070 89
spec 8077 183 8079
imp 701 749
imp 598 47233
spec 47234 1 3486
mp 598 47235 3486
spec 620 17 26082
spec 224 183 33656
mp 33377 47238 3486
mp 47231 47239 3486
mp 293 47237 47240
mp 633 47236 47241
mp 637 47232 47242
mp 47211 3486 47243
intro 47244
= 64 47202
spec 47209 5 3486
= 8480 47207
subst 1785 1 183 3486 7335
* 1 276
= 281 47250
spec 66 183 3486
spec 47251 5 47252
subst 47248 183 1 47249 47253
mp 47246 47247 47254
intro 47255
mp 47211 3486 47256
intro 47257
mp 47231 47245 47258
intro 47259
dne 47260
intro 47261
intro 47262
gen 47263
mp 47214 3486 47264
= 8 47202
imp 47266 89
all 47267
imp 47268 89
spec 19354 1 19355
spec 30135 33491 47270
mp 136 47271 3486
spec 628 1 3486
spec 627 6 47273
mp 31802 47274 47228
mp 47269 47272 47275
mp 47218 47265 47276
intro 47277
mp 47221 47230 47278
intro 47279
mp 47224 47225 47280
intro 47281
intro 47282
mp 136 3486 3486
intro 47284
intro 47285
mp 642 3486 47286
intro 47287
dne 47288
mp 136 47283 47289
intro 47290
mp 640 3486 3486
intro 47292
intro 47293
mp 642 3486 47294
intro 47295
dne 47296
mp 640 47291 47297
intro 47298
mp 643 3486 3486
intro 47300
intro 47301
mp 645 3486 47302
intro 47303
dne 47304
mp 643 47299 47305
intro 47306
mp 645 3486 41997
intro 47308
dne 47309
mp 598 47307 47310
intro 47311
mp 646 47312 3486
mp 47201 3486 47313
intro 47314
gen 47315
mp 648 3486 47316
intro 47317
dne 47318
intro 47319
gen 47320
mp 47137 47186 47321
gen 47322
mp 651 47124 47323
intro 47324
+ 8489 1
= 47326 69
imp 47327 89
all 47328
imp 47329 89
= 25 8489
imp 47331 89
all 47332
imp 47333 89
= 128 12414
imp 47335 89
all 47336
imp 47337 89
+ 12414 1
= 47339 5
imp 47340 89
all 47341
imp 47342 89
imp 47343 136
imp 47338 47344
spec 30136 8422 30137
spec 47345 59 47346
= 5 8422
imp 2233 136
spec 125 5 3486
spec 47349 8422 47350
= 1 8489
refl 8422
law 47353
subst 47352 8422 5 8494 47354
mp 47348 47351 47355
mp 47334 47347 47356
= 47339 163
imp 47358 89
all 47359
imp 47360 89
imp 598 47361
imp 19401 47362
= 162 2189
imp 47364 89
all 47365
imp 47366 89
imp 123 47367
imp 7028 47368
all 47369
spec 32515 5 32516
spec 47370 51 47371
spec 47363 1 47372
mp 25063 47373 25106
mp 598 47374 3486
mp 47330 47357 47375
intro 47376
gen 47377
gen 47378
mp 629 47325 47379
intro 47380
+ 28015 1
= 47382 23594
imp 47383 89
all 47384
imp 47385 89
= 9274 18
imp 47387 89
all 47388
imp 47389 89
imp 47390 30133
all 47391
spec 181 5 3486
spec 47392 1 47393
spec 179 51 47394
= 184 23594
imp 47396 89
all 47397
imp 47398 89
= 47382 183
imp 47400 89
all 47401
imp 47402 89
+ 9259 1
= 47404 276
imp 47405 89
all 47406
imp 47407 89
= 47404 5
imp 47409 89
all 47410
imp 47411 89
imp 4996 47412
imp 47408 47413
+ 9261 1
= 47415 17
imp 47416 89
all 47417
imp 47418 89
= 47415 5
imp 47420 89
all 47421
imp 47422 89
imp 123 47423
imp 47419 47424
all 47425
spec 140 23594 3486
spec 47426 6 47427
spec 47414 9282 47428
= 23594 6
imp 28017 47412
spec 125 23594 3486
spec 47431 6 47432
subst 47070 6 3761 28034 47072
subst 28017 3761 6 47434 28014
mp 47430 47433 47435
mp 47403 47429 47436
= 7 23594
imp 47438 89
all 47439
imp 47440 89
spec 32373 9282 32374
mp 188 47442 3486
= 208 9282
spec 32860 9282 32861
subst 32865 9282 585 23598 32878
subst 32859 585 9282 47446 32887
mp 47444 47445 47447
mp 47441 47443 47448
mp 47399 47437 47449
mp 47386 47395 47450
intro 47451
gen 47452
gen 47453
mp 622 47381 47454
intro 47455
= 2191 686
imp 47457 89
all 47458
imp 47459 89
* 127 64
= 47461 69
spec 47458 64 3486
* 142 6337
= 47464 1
* 607 5
* 2189 17
= 47467 8480
refl 47466
law 47469
subst 47468 607 17 3486 47470
= 1 47467
spec 19476 5 19482
subst 47472 47466 47461 47473 47470
subst 47465 47466 69 47471 47474
mp 47462 47463 47475
intro 47476
mp 47460 3486 47477
intro 47478
gen 47479
mp 610 3486 47480
intro 47481
dne 47482
intro 47483
gen 47484
gen 47485
gen 47486
mp 619 47456 47487
intro 47488
+ 1849 1
= 47490 69
imp 47491 89
all 47492
imp 47493 89
= 47490 5
imp 47495 89
all 47496
imp 47497 89
imp 47498 598
imp 1853 47499
spec 19414 1849 19415
spec 47500 59 47501
= 51 1849
imp 2919 598
spec 125 51 3486
spec 47504 1849 47505
mp 47503 47506 20445
mp 1853 47502 47507
= 47490 163
imp 47509 89
all 47510
imp 47511 89
imp 598 47512
imp 811 47513
= 7042 2189
imp 47515 89
all 47516
imp 47517 89
imp 123 47518
imp 697 47519
all 47520
spec 7057 5 7058
spec 47521 51 47522
spec 47514 1 47523
mp 594 47524 3486
mp 598 47525 3486
mp 47494 47508 47526
intro 47527
intro 47528
gen 47529
gen 47530
mp 606 47489 47531
intro 47532
gen 31808
mp 590 47533 47534
intro 47535
= 42 3748
imp 391 3679
all 47538
all 47539
imp 47540 429
imp 47541 89
imp 47542 89
imp 387 47543
imp 47544 89
imp 47545 89
all 47546
imp 47547 89
imp 47548 89
all 47549
imp 47550 89
imp 47551 441
spec 443 255 3486
spec 47552 17 47553
mp 495 47554 3486
subst 2079 17 51 47555 4628
= 585 3748
imp 470 429
imp 47558 89
imp 47559 89
imp 387 47560
imp 47561 89
imp 47562 89
all 47563
imp 47564 89
imp 47565 89
all 47566
imp 47567 89
imp 47568 441
spec 443 142 3486
spec 47569 5 47570
mp 539 47571 3486
subst 1998 5 51 47572 4888
subst 47557 51 5 47573 3828
subst 47537 51 17 47556 47574
subst 3599 3748 371 7944 47575
= 1 2305
subst 47577 18 1 3486 4894
subst 119 18 371 47576 47578
subst 2919 1 371 47579 36937
mp 22105 22107 47580
intro 47581
intro 47582
intro 47583
intro 47584
intro 47585
intro 47586
intro 47587
gen 47588
gen 47589
gen 47590
gen 47591
gen 47592
gen 47593
mp 584 47536 47594
intro 47595
= 254 19229
imp 47597 89
all 47598
imp 47599 89
+ 37922 142
= 127 47601
imp 47602 89
all 47603
imp 47604 89
imp 47605 89
imp 47600 47606
imp 47607 89
imp 40700 4276
imp 47608 47609
= 184 25064
imp 47611 89
all 47612
imp 47613 89
+ 40658 17
= 142 47615
imp 47616 89
all 47617
imp 47618 89
imp 47619 89
imp 47614 47620
imp 47621 89
= 7 25064
imp 47623 89
all 47624
imp 47625 89
+ 40658 5
= 142 47627
imp 47628 89
all 47629
imp 47630 89
imp 47631 89
imp 47626 47632
imp 47633 89
imp 47634 119
imp 47622 47635
all 47636
= 392 344
imp 47638 89
all 47639
imp 47640 89
imp 47641 89
imp 342 47642
imp 47643 89
= 392 356
imp 47645 89
all 47646
imp 47647 89
imp 47648 89
imp 355 47649
imp 47650 89
imp 47651 119
imp 47644 47652
all 47653
all 47654
all 47655
spec 369 5 3486
spec 47656 1 47657
spec 367 0 47658
spec 47637 17 47659
spec 47610 51 47660
mp 428 47661 3486
mp 387 47662 3486
intro 47663
mp 428 3486 3486
intro 47665
intro 47666
mp 430 3486 47667
intro 47668
dne 47669
mp 428 47664 47670
intro 47671
mp 415 3486 3486
intro 47673
intro 47674
mp 430 3486 47675
intro 47676
dne 47677
mp 415 47672 47678
intro 47679
mp 431 3486 3486
intro 47681
intro 47682
mp 433 3486 47683
intro 47684
dne 47685
mp 431 47680 47686
intro 47687
mp 433 3486 38251
intro 47689
dne 47690
mp 387 47688 47691
intro 47692
mp 434 47693 3486
mp 5582 3486 47694
intro 47695
gen 47696
mp 436 3486 47697
intro 47698
dne 47699
mp 1912 3486 47700
intro 47701
gen 47702
mp 439 3486 47703
intro 47704
dne 47705
intro 47706
gen 47707
gen 47708
mp 444 47596 47709
intro 47710
+ 788 17
= 47712 255
imp 47713 89
all 47714
imp 47715 89
imp 47716 89
imp 342 47717
imp 47718 89
+ 42860 127
= 47720 392
imp 47721 89
all 47722
imp 47723 89
imp 47724 89
imp 42719 47725
imp 47726 89
= 7 42104
imp 47728 89
all 47729
imp 47730 89
+ 42860 5
= 47732 392
imp 47733 89
all 47734
imp 47735 89
imp 47736 89
imp 47731 47737
imp 47738 89
imp 47739 2233
imp 47727 47740
+ 42872 17
= 47742 836
imp 47743 89
all 47744
imp 47745 89
imp 47746 89
imp 42135 47747
imp 47748 89
= 7 42131
imp 47750 89
all 47751
imp 47752 89
+ 42872 5
= 47754 836
imp 47755 89
all 47756
imp 47757 89
imp 47758 89
imp 47753 47759
imp 47760 89
imp 47761 119
imp 47749 47762
all 47763
= 282 540
imp 47765 89
all 47766
imp 47767 89
imp 47768 89
imp 280 47769
imp 47770 89
= 294 540
imp 47772 89
all 47773
imp 47774 89
imp 47775 89
imp 293 47776
imp 47777 89
imp 47778 119
imp 47771 47779
all 47780
all 47781
spec 306 142 3486
spec 47782 308 47783
spec 47764 5 47784
spec 47741 1 47785
+ 42109 5
= 392 47787
imp 47788 89
all 47789
imp 47790 89
imp 47791 89
imp 47731 47792
imp 47793 89
imp 47794 47739
+ 42894 5
= 47796 836
imp 47797 89
all 47798
imp 47799 89
imp 47800 89
imp 835 47801
imp 47802 89
imp 845 47803
all 47804
= 540 315
imp 47806 89
all 47807
imp 47808 89
imp 47809 89
imp 313 47810
imp 47811 89
= 324 540
imp 47813 89
all 47814
imp 47815 89
imp 47816 89
imp 313 47817
imp 47818 89
imp 47812 47819
all 47820
all 47821
spec 335 142 3486
spec 47822 127 47823
spec 47805 17 47824
spec 47795 5 47825
mp 351 47826 3486
mp 47719 47786 47827
spec 47795 1 47825
mp 363 47829 3486
mp 46829 47828 47830
intro 47831
intro 47832
gen 47833
gen 47834
gen 47835
gen 47836
gen 47837
mp 370 47711 47838
intro 47839
mp 321 3486 46879
intro 47841
dne 47842
mp 313 3486 47843
spec 47714 1 3486
= 46891 1
subst 47846 315 142 42663 46898
mp 325 47845 47847
intro 47848
mp 47716 3486 47849
intro 47850
gen 47851
mp 318 42656 47852
intro 47853
dne 47854
mp 328 47844 47855
intro 47856
intro 47857
gen 47858
gen 47859
gen 47860
gen 47861
mp 336 47840 47862
intro 47863
imp 266 89
all 47865
= 262 47028
= 9264 18593
= 142 127
imp 47868 47869
spec 31129 17 31130
spec 47870 261 47871
+ 32280 142
= 47873 1
+ 45641 127
+ 32280 127
= 47875 47876
= 416 256
imp 47878 89
all 47879
imp 47880 89
= 254 1029
imp 47882 89
all 47883
imp 47884 89
+ 1389 127
= 47886 392
+ 45641 142
= 47888 392
imp 47889 219
imp 47887 47890
imp 47885 47891
= 471 20632
imp 47893 89
all 47894
imp 47895 89
+ 36211 142
= 47897 836
* 1029 1
+ 47899 255
= 47900 836
imp 47901 219
imp 47898 47902
imp 47896 47903
all 47904
= 4240 6998
imp 47906 89
all 47907
imp 47908 89
+ 36455 255
= 47910 540
* 20632 1
+ 47912 17
= 47913 540
imp 47914 219
imp 47911 47915
imp 47909 47916
all 47917
all 47918
+ 36489 127
= 47920 496
* 6998 1
+ 47922 17
= 47923 496
imp 47924 219
imp 47921 47925
imp 6971 47926
all 47927
all 47928
all 47929
all 31060
spec 274 255 3486
spec 47931 142 47932
spec 47930 17 47933
spec 47919 127 47934
spec 47905 1 47935
spec 47892 5 47936
mp 47881 47937 3486
mp 266 47938 3486
mp 263 47939 3486
mp 123 19065 47940
= 471 1029
imp 47942 89
all 47943
imp 47944 89
= 47873 392
= 47875 392
imp 47947 633
imp 47946 47948
imp 47945 47949
= 4240 20632
imp 47951 89
all 47952
imp 47953 89
+ 36211 255
= 47955 836
+ 47899 142
= 47957 836
imp 47958 219
imp 47956 47959
imp 47954 47960
all 47961
= 20633 6998
imp 47963 89
all 47964
imp 47965 89
+ 36455 392
= 47967 540
imp 47968 47915
imp 47966 47969
all 47970
all 47971
spec 47930 127 47933
spec 47972 17 47973
spec 47962 5 47974
spec 47950 1 47975
mp 260 47976 3486
mp 263 47977 3486
mp 266 47978 3486
mp 219 47941 47979
subst 1998 5 1 47980 4888
subst 1785 1 5 47981 7335
refl 47028
law 47983
subst 47877 5 1 47982 47984
= 1 47886
refl 265
law 47987
subst 47986 265 255 3486 47988
subst 7348 265 47028 47985 47989
subst 47874 255 47028 47990 3486
mp 47867 47872 47991
mp 28939 3486 47992
intro 47993
gen 47994
mp 47866 3486 47995
intro 47996
dne 47997
mp 37 3486 47998
intro 47999
gen 48000
mp 285 3486 48001
intro 48002
dne 48003
intro 48004
mp 298 3486 3486
intro 48006
intro 48007
mp 300 3486 48008
intro 48009
dne 48010
mp 298 48005 48011
intro 48012
mp 300 3486 47108
intro 48014
dne 48015
mp 293 48013 48016
intro 48017
mp 301 48018 3486
intro 48019
mp 286 3486 3486
intro 48021
intro 48022
mp 288 3486 48023
intro 48024
dne 48025
mp 286 48020 48026
intro 48027
intro 31971
intro 48029
mp 288 3486 48030
intro 48031
dne 48032
mp 280 48028 48033
intro 48034
mp 289 48035 3486
intro 48036
intro 48037
gen 48038
gen 48039
gen 48040
gen 48041
mp 307 47864 48042
intro 48043
s 47873
+ 48045 1
= 48046 47873
imp 48047 89
all 48048
imp 48049 89
spec 196 262 3486
+ 47886 1
= 48052 47873
imp 48053 89
all 48054
imp 48055 89
= 48046 47886
imp 48057 89
all 48058
imp 48059 89
+ 38177 255
s 48061
+ 48062 1
+ 32293 142
= 48063 48064
imp 48065 89
all 48066
imp 48067 89
+ 48064 1
= 48069 5
imp 48070 89
all 48071
imp 48072 89
= 48063 5
imp 48074 89
all 48075
imp 48076 89
imp 48073 48077
imp 48068 48078
* 20632 142
+ 48080 392
s 48081
+ 48082 1
= 48083 17
imp 48084 89
all 48085
imp 48086 89
= 48083 5
imp 48088 89
all 48089
imp 48090 89
imp 123 48091
imp 48087 48092
all 48093
s 262
spec 140 48095 3486
spec 48094 265 48096
spec 48079 262 48097
+ 32280 256
+ 48099 1
= 48100 47886
imp 48101 89
all 48102
imp 48103 89
= 48046 48099
imp 48105 89
all 48106
imp 48107 89
+ 38177 1029
= 48063 48109
imp 48110 89
all 48111
imp 48112 89
+ 48109 1
= 48114 5
imp 48115 89
all 48116
imp 48117 89
imp 48118 48077
imp 48113 48119
spec 48094 47064 48096
spec 48120 265 48121
+ 32280 253
+ 48123 1
= 48124 48099
imp 48125 89
all 48126
imp 48127 89
= 48046 48123
imp 48129 89
all 48130
imp 48131 89
+ 38177 256
= 48063 48133
imp 48134 89
all 48135
imp 48136 89
+ 48133 1
= 48138 5
imp 48139 89
all 48140
imp 48141 89
imp 48142 48077
imp 48137 48143
+ 261 276
spec 48094 48145 48096
spec 48144 47064 48146
= 48095 48145
= 48045 1
imp 48149 48077
spec 125 48095 3486
spec 48150 48145 48151
= 1 48123
addS 261 127
law 48154
refl 48145
law 48156
subst 48153 48145 48095 48155 48157
mp 48148 48152 48158
mp 48132 48147 48159
= 32281 32280
imp 48161 89
all 48162
imp 48163 89
+ 38177 1
= 48165 38177
imp 48166 89
all 48167
imp 48168 89
+ 38177 5
= 48138 48170
imp 48171 89
all 48172
imp 48173 89
imp 6984 48174
imp 48169 48175
+ 48080 1
= 48177 48080
imp 48178 89
all 48179
imp 48180 89
+ 48080 17
+ 48182 1
+ 48080 5
= 48183 48184
imp 48185 89
all 48186
imp 48187 89
imp 123 48188
imp 48181 48189
all 48190
+ 41176 1
= 48192 127
imp 48193 89
all 48194
imp 48195 89
+ 41176 17
+ 48197 1
= 48198 150
imp 48199 89
all 48200
imp 48201 89
imp 123 48202
imp 48196 48203
all 48204
all 48205
spec 159 261 3486
spec 48206 261 48207
spec 48191 276 48208
spec 48176 253 48209
spec 107 261 3486
mp 48164 48210 48211
mp 260 48212 3486
mp 48128 48160 48213
mp 48108 48122 48214
+ 1389 1
= 48216 47886
imp 48217 89
all 48218
imp 48219 89
= 48100 1389
imp 48221 89
all 48222
imp 48223 89
= 48114 32293
imp 48225 89
all 48226
imp 48227 89
= 32294 5
imp 48229 89
all 48230
imp 48231 89
imp 48232 48118
imp 48228 48233
+ 48080 20632
+ 48235 1
= 48236 17
imp 48237 89
all 48238
imp 48239 89
= 48236 5
imp 48241 89
all 48242
imp 48243 89
imp 123 48244
imp 48240 48245
all 48246
spec 140 47064 3486
spec 48247 264 48248
spec 48234 265 48249
* 256 183
+ 48251 1
= 48252 1389
imp 48253 89
all 48254
imp 48255 89
= 48100 48251
imp 48257 89
all 48258
imp 48259 89
* 1029 276
= 48114 48261
imp 48262 89
all 48263
imp 48264 89
+ 48261 1
= 48266 5
imp 48267 89
all 48268
imp 48269 89
imp 48270 48118
imp 48265 48271
spec 48247 47060 48248
spec 48272 264 48273
= 47064 47060
= 48099 1
imp 48276 48118
spec 125 47064 3486
spec 48277 47060 48278
= 1 48251
mulS 253 5
law 48281
refl 47060
law 48283
subst 48280 47060 47064 48282 48284
mp 48275 48279 48285
mp 48260 48274 48286
= 48266 36211
imp 48288 89
all 48289
imp 48290 89
imp 4996 48291
imp 38176 48292
= 20633 20632
imp 48294 89
all 48295
imp 48296 89
= 33218 36455
imp 48298 89
all 48299
imp 48300 89
imp 123 48301
imp 48297 48302
all 48303
= 34739 127
imp 48305 89
all 48306
imp 48307 89
* 6998 17
+ 48309 1
= 48310 163
imp 48311 89
all 48312
imp 48313 89
imp 123 48314
imp 48308 48315
all 48316
all 48317
spec 172 253 3486
spec 48318 253 48319
spec 48304 6 48320
spec 48293 1 48321
mp 38172 48322 38210
mp 201 48323 3486
mp 48256 48287 48324
mp 48224 48250 48325
= 265 265
spec 48218 17 3486
mp 48327 48328 47988
intro 48329
mp 48220 48326 48330
mp 48104 48215 48331
mp 48060 48098 48332
= 265 262
= 47886 1
imp 48335 48073
spec 125 265 3486
spec 48336 262 48337
= 1 47873
refl 262
law 48340
subst 48339 262 255 3486 48341
subst 48335 255 262 48342 3486
mp 48334 48338 48343
mp 48056 48333 48344
mp 48050 48051 48345
intro 48346
mp 201 48347 28164
intro 48348
dne 48349
intro 48350
intro 48351
intro 48352
gen 48353
gen 48354
gen 48355
gen 48356
gen 48357
gen 48358
mp 275 48044 48359
intro 48360
mp 219 33657 31571
spec 47349 1 47350
subst 1785 1 5 3486 7335
mp 119 48363 48364
mp 123 3486 48365
intro 48366
mp 1793 48362 48367
intro 48368
gen 48369
gen 48370
mp 252 48361 48371
intro 48372
= 236 235
= 235 25813
imp 48375 26130
imp 32490 48376
= 25813 236
imp 48378 2232
imp 30133 48379
all 48380
spec 241 5 3486
spec 48381 17 48382
spec 48377 1 48383
mp 712 48384 32525
* 127 6
= 1 48386
refl 235
law 48388
subst 48387 235 236 3486 48389
mp 48374 48385 48390
subst 1998 5 17 48391 4888
mp 37 3486 48392
intro 48393
= 25813 235
imp 48395 28939
imp 147 48396
* 142 208
= 48398 236
imp 48399 28999
imp 19351 48400
all 48401
spec 241 17 3486
spec 48402 5 48403
spec 48397 1 48404
mp 132 48405 3486
mp 237 48406 3486
mp 37 3486 48407
intro 48408
mp 32520 48394 48409
intro 48410
dne 48411
intro 48412
gen 48413
gen 48414
gen 48415
mp 245 48373 48416
intro 48417
= 33491 0
= 142 143
= 1 30406
refl 29463
law 48422
subst 48421 29463 127 29465 48423
subst 48420 0 1 7336 48424
subst 7452 128 17 3486 48425
intro 48426
= 47066 0
= 43834 0
imp 48429 206
spec 233 64 3486
spec 48430 1 48431
+ 6337 5
= 48433 1
= 1 47202
mulS 1 5
law 48436
refl 33491
law 48438
subst 48435 33491 47066 48437 48439
subst 48434 33491 0 3486 48440
mp 48428 48432 48441
mp 206 48427 48442
intro 48443
+ 48386 33491
+ 48386 0
= 48445 48446
+ 1 47202
= 48448 7896
= 47202 0
imp 48449 48450
+ 1 47207
= 48452 13
= 47207 5
imp 48453 48454
all 48455
spec 46 33491 3486
spec 48456 0 48457
spec 48451 48386 48458
+ 36388 47202
= 48460 1
* 128 6
* 9218 183
= 48463 1
* 17 6
* 127 183
= 48466 1
+ 36388 0
= 1 48468
add0 48386
law 48470
refl 48446
law 48472
subst 48469 48446 48386 48471 48473
= 1 36388
refl 48386
law 48476
subst 48475 48386 48465 3486 48477
subst 48467 48386 48446 48474 48478
= 48463 28038
refl 48462
law 48481
subst 48480 128 17 3486 48482
subst 48464 48465 48446 48479 48483
+ 8802 127
+ 64 48485
+ 1 48486
= 1 48463
* 18593 3761
* 29972 21979
= 48490 1
+ 1 64
+ 48492 48485
+ 45734 1
+ 5 43834
= 48494 48495
spec 22 64 23289
spec 48496 48485 48497
* 1 3761
* 127 3761
+ 48499 48500
* 5 21979
+ 48502 36395
= 48503 1
+ 48492 48500
+ 45734 36395
= 48506 48494
= 36395 1
+ 127 8802
spec 9265 8802 9266
+ 12414 163
= 36400 1
+ 127 163
= 36403 143
refl 48513
law 48515
subst 48514 163 8802 9205 48516
= 36400 9209
refl 48511
law 48519
subst 48518 12414 127 12439 48520
subst 48512 48513 48509 48517 48521
spec 12446 5 12447
subst 48508 48511 48509 48522 48523
subst 48508 48509 48485 48510 48524
refl 48505
law 48526
subst 48507 48500 48485 48525 48527
+ 1 36395
= 48503 48529
= 48502 1
+ 52 64
+ 8422 6337
+ 1 6337
= 48533 48534
refl 48532
law 48536
subst 48535 52 1 8428 48537
spec 8440 5 8442
subst 48531 48532 48492 48538 48539
refl 48501
law 48541
subst 48530 48499 48492 48540 48542
subst 48504 48505 48493 48528 48543
* 29972 1
+ 59 2191
= 48545 48546
spec 79 127 23102
spec 48547 3761 48548
subst 48491 48501 48493 48544 48549
subst 48491 48493 48487 48498 48550
* 18593 6
* 29972 183
= 48553 48545
refl 48552
law 48555
subst 48554 6 3761 28034 48556
spec 9265 1 9266
subst 48480 128 18593 48558 48482
subst 48464 48552 48489 48557 48559
subst 48464 48489 48487 48551 48560
subst 48488 48462 48487 48561 48482
+ 48485 48492
+ 36391 45734
= 48564 1
+ 64 127
+ 1 48566
+ 8802 48567
+ 6337 142
+ 5 48569
+ 2800 48570
= 48571 1
+ 8802 48566
+ 1 48573
+ 2800 48569
+ 5 48575
= 48576 8
+ 2800 43834
+ 6337 8956
= 48578 48579
spec 9405 64 9406
spec 48580 127 48581
refl 48574
law 48583
subst 48577 48573 48486 48582 48584
spec 9405 1 9406
spec 45028 48566 48586
subst 48572 48574 48487 48585 48587
+ 127 48492
+ 8802 48589
+ 142 45734
+ 2800 48591
= 48592 8956
= 48591 1
+ 127 64
+ 1 48595
+ 142 6337
+ 5 48597
= 48598 8
spec 9265 64 9266
refl 48596
law 48601
subst 48599 48595 48566 48600 48602
spec 9254 64 43624
subst 48594 48596 48567 48603 48604
refl 48590
law 48606
subst 48593 48589 48567 48605 48607
+ 36391 1
= 48609 9973
spec 11801 127 11802
spec 48610 48492 48611
subst 48565 48590 48568 48608 48612
subst 48565 48568 48487 48588 48613
+ 48485 33491
+ 36391 47202
= 48616 48609
= 47202 1
= 47202 59
subst 48619 6 3761 28034 48439
subst 48618 48499 48492 48540 48620
refl 48615
law 48622
subst 48617 33491 48492 48621 48623
= 48460 48448
= 36388 1
= 36388 2191
subst 48627 6 3761 28034 48477
subst 48626 48500 48485 48525 48628
refl 48445
law 48630
subst 48625 48386 48485 48629 48631
subst 48461 48615 48563 48624 48632
subst 48461 48563 48487 48614 48633
subst 48461 48487 48462 48562 48634
subst 48461 48462 48446 48484 48635
mp 48447 48459 48636
mp 48419 48444 48637
mp 28939 3486 48638
intro 48639
gen 48640
mp 131 3486 48641
intro 48642
dne 48643
intro 48644
intro 48645
gen 48646
gen 48647
gen 48648
mp 242 48418 48649
intro 48650
+ 5 208
= 48652 0
= 208 0
imp 48653 48654
imp 232 48655
all 48656
= 7896 0
imp 48658 28852
ind 232
mp 48659 48660 28901
= 9 0
nz 8
law 48663
s 18
= 48665 1
+ 17 6
= 1 48667
addS 5 1
law 48669
refl 48652
law 48671
subst 48668 48652 9 48670 48672
subst 48666 48652 0 3486 48673
mp 48662 48664 48674
intro 48675
dne 48676
intro 48677
intro 48678
gen 48679
mp 48657 48661 48680
gen 48681
mp 234 48651 48682
intro 48683
spec 30003 1 30004
spec 4998 5 48685
spec 41005 1 41006
mp 123 48687 3486
mp 202 48688 3486
mp 201 48686 48689
mp 219 48690 3486
mp 30074 30075 48691
intro 48692
dne 48693
intro 48694
intro 48695
gen 48696
gen 48697
mp 230 48684 48698
intro 48699
mp 207 46797 3486
spec 1929 1 3486
+ 253 5
= 48703 1
= 48703 143
+ 51 18593
+ 127 208
+ 142 6
= 1 48708
= 48708 1
+ 142 3761
= 48711 1
+ 51 9218
= 48713 585
refl 9250
law 48715
subst 48714 128 18593 48558 48716
spec 12273 1 12274
subst 48712 9250 48706 48717 48718
= 48708 143
refl 48707
law 48721
subst 48720 208 585 32887 48722
subst 48710 9249 48706 48719 48723
subst 48709 48707 48706 48724 48722
+ 9247 1
+ 18519 5
= 48727 1
+ 18519 1
= 48729 12272
spec 3765 127 3766
spec 48730 1 48731
subst 48728 9250 48706 48717 48732
= 48703 13
refl 416
law 48735
subst 48734 276 9247 33186 48736
subst 48704 48726 48706 48733 48737
subst 48704 48706 48707 48725 48738
subst 48705 208 5 31928 48739
subst 48704 150 17 13271 48740
mp 4989 48702 48741
intro 48742
mp 1931 3486 48743
intro 48744
gen 48745
mp 211 48701 48746
intro 48747
dne 48748
mp 4992 3486 48749
intro 48750
= 127 128
subst 48752 0 1 7336 30301
subst 4276 25 5 3486 48753
mp 37 3486 48754
intro 48755
dne 48756
mp 4992 3486 48757
intro 48758
mp 207 48751 48759
intro 48760
dne 48761
mp 4992 3486 48762
intro 48763
gen 48764
mp 122 3486 48765
intro 48766
dne 48767
intro 48768
intro 48769
gen 48770
gen 48771
mp 226 48700 48772
intro 48773
= 8 183
imp 48775 89
all 48776
imp 48777 89
imp 1857 48778
all 48779
imp 221 48780
all 48781
imp 112 89
imp 48783 2160
all 48784
ind 221
mp 112 3486 5004
intro 48787
dne 48788
intro 48789
gen 48790
mp 48785 48786 48791
spec 190 1 3486
spec 189 17 48793
spec 32522 1 3486
imp 878 30986
spec 190 17 3486
spec 48796 1 48797
mp 136 48798 3486
subst 28530 208 5 31928 48799
mp 4992 3486 48800
intro 48801
mp 641 48795 48802
mp 633 48794 48803
subst 47190 208 5 31928 48804
mp 26002 3486 48805
intro 48806
gen 48807
mp 211 48701 48808
intro 48809
dne 48810
mp 48778 3486 48811
intro 48812
spec 112 6 3486
subst 33377 0 1 7336 48814
mp 48778 3486 48815
intro 48816
mp 207 48813 48817
intro 48818
dne 48819
intro 48820
gen 48821
intro 48822
gen 48823
mp 48782 48792 48824
mp 222 48774 48825
intro 48826
imp 48654 89
= 6 208
imp 48829 89
all 48830
imp 48831 89
imp 48828 48832
imp 213 48833
all 48834
imp 28852 89
= 0 208
imp 48837 89
all 48838
imp 48839 89
imp 48836 48840
ind 213
mp 28852 3486 7074
intro 48843
dne 48844
intro 48845
mp 48841 48842 48846
= 208 208
spec 48830 1 3486
refl 208
law 48850
mp 48848 48849 48851
intro 48852
intro 48853
intro 48854
gen 48855
mp 48835 48847 48856
mp 214 48827 48857
intro 48858
mp 201 48686 3486
spec 125 1 3486
spec 124 5 48861
mp 1785 48862 29435
mp 219 48860 48863
mp 30074 30075 48864
intro 48865
intro 48866
gen 48867
gen 48868
mp 205 48859 48869
intro 48870
nz 1
law 48872
= 48652 28018
+ 1 6
= 48875 7896
= 6 0
imp 48876 48877
+ 1 183
= 48879 13
= 183 5
imp 48880 48881
all 48882
spec 46 208 3486
spec 48883 0 48884
spec 48878 5 48885
= 48667 1
subst 45496 5 28018 30377 3486
+ 17 3761
= 48889 1
spec 12257 1 12262
subst 48890 3763 45493 45503 48891
= 48667 25
subst 48893 208 585 32887 48672
subst 48887 23588 45493 48892 48894
subst 48887 45493 7 45511 48895
subst 48887 7 28018 48888 48896
mp 48874 48886 48897
mp 48654 48873 48898
mp 89 3486 48899
intro 48900
gen 48901
mp 194 3486 48902
intro 48903
dne 48904
intro 48905
gen 48906
mp 197 48871 48907
intro 48908
spec 31016 1 3486
= 20589 208
subst 1998 5 25 30275 4888
= 20589 1
+ 51 42
s 25
= 1 20590
= 20590 1
+ 42 51
+ 2332 51
= 48919 1
+ 1 21979
spec 23589 17 23591
+ 1 28015
+ 5 9259
= 48924 8
refl 48923
law 48926
subst 48925 28015 21979 36424 48927
= 30076 12258
spec 22 17 23289
spec 48929 51 48930
subst 48920 48923 48921 48928 48931
subst 48920 48921 48914 48922 48932
s 42
= 1 48919
+ 42 0
s 48936
+ 2332 0
s 48938
= 48939 208
add0 42
law 48941
refl 48937
law 48943
subst 48940 48936 42 48942 48944
addS 42 0
law 48946
subst 48920 48937 48934 48945 48947
refl 48918
law 48949
subst 48935 48918 48934 48948 48950
= 20590 208
refl 48915
law 48953
subst 48952 25 42 29643 48954
subst 48917 48934 48918 48951 48955
subst 48917 48918 48914 48933 48956
subst 48916 48915 48914 48957 48954
+ 9247 5
= 48959 1
+ 51 150
= 48961 585
refl 12256
law 48963
subst 48962 25 42 29643 48964
= 48726 9250
spec 3765 17 3766
spec 48966 1 48967
subst 48960 12256 48914 48965 48968
= 20589 13
refl 184
law 48971
subst 48970 183 21979 36437 48972
subst 48913 27966 48914 48969 48973
subst 48913 48914 48915 48958 48974
subst 48911 25 5 48912 48975
mp 185 48910 48976
intro 48977
mp 31018 3486 48978
intro 48979
gen 48980
mp 122 3486 48981
intro 48982
dne 48983
intro 48984
gen 48985
gen 48986
mp 191 48909 48987
intro 48988
spec 145 1 3486
+ 128 5
= 48991 18
= 9274 128
= 9218 127
imp 48993 48994
= 30194 8
= 22374 5
imp 48996 48997
all 48998
spec 40 128 3486
spec 48999 17 49000
spec 48995 5 49001
+ 9218 17
= 49003 1
+ 1 2332
+ 148 5
= 1 49006
= 49006 1
+ 2270 5
= 49009 1
+ 5 18593
spec 32 127 43487
+ 17 9218
= 49013 25
refl 12258
law 49015
subst 49014 128 18593 48558 49016
spec 13199 1 13200
subst 49010 12258 49011 49017 49018
subst 49010 49011 49005 49012 49019
= 49006 13
refl 174
law 49022
subst 49021 150 2332 12304 49023
subst 49008 30076 49005 49020 49024
subst 49007 174 49005 49025 49023
+ 18593 5
+ 29972 17
= 49028 1
+ 1 150
+ 5 148
= 49031 8
refl 49030
law 49033
subst 49032 150 2332 12304 49034
+ 29972 1
= 49036 9253
spec 22 127 23289
spec 49037 5 49038
subst 49029 49030 49005 49035 49039
= 49003 42
refl 48991
law 49042
subst 49041 128 18593 48558 49043
subst 49004 49027 49005 49040 49044
subst 49004 49005 174 49026 49045
subst 49004 174 18 3486 49046
mp 48992 49002 49047
mp 129 48990 49048
intro 49049
mp 147 3486 49050
intro 49051
gen 49052
mp 177 3486 49053
intro 49054
dne 49055
intro 49056
gen 49057
gen 49058
gen 49059
mp 182 48989 49060
intro 49061
= 33089 161
imp 49063 89
all 49064
imp 49065 89
= 33101 1485
imp 49067 89
all 49068
imp 49069 89
+ 8802 2191
+ 1485 49071
= 49072 161
spec 49068 49071 3486
+ 2800 64
+ 1532 49075
= 49076 1416
= 1 22372
refl 793
law 49079
subst 49078 793 142 3486 49080
subst 5358 142 793 49081 6557
* 22372 5
+ 2800 49083
+ 1532 49084
* 22372 1
= 49085 49086
= 1 9218
refl 128
law 49089
subst 49088 128 17 3486 49090
subst 2079 17 128 49091 4628
= 49085 1
+ 8802 1037
+ 13458 49094
+ 64 49095
* 793 128
* 22372 9218
= 1 49098
= 49098 1
* 29979 18593
+ 17 392
* 49102 29972
= 49103 1
+ 64 8802
+ 13458 1037
+ 49105 49106
+ 6337 2800
+ 393 13783
+ 49108 49109
= 49110 1
+ 8802 49106
+ 64 49112
+ 2800 49109
+ 6337 49114
= 49115 43834
+ 2800 21620
+ 393 8956
= 49117 49118
spec 9405 13458 9406
spec 49119 1037 49120
refl 49113
law 49122
subst 49116 49112 49095 49121 49123
+ 49108 1
= 49125 48579
spec 43937 8802 43938
spec 49126 49106 49127
subst 49111 49113 49096 49124 49128
* 5 18593
* 255 18593
+ 49130 49131
* 17 29972
* 392 29972
+ 49133 49134
= 49135 1
+ 49105 49131
+ 49108 49134
= 49138 49125
= 49134 1
+ 2274 1485
+ 2428 1532
= 49142 1
+ 13458 1485
+ 393 1532
= 49145 21620
refl 49144
law 49147
subst 49146 1485 1037 14177 49148
= 49142 14181
refl 49141
law 49151
subst 49150 2274 13458 21566 49152
subst 49143 49144 49106 49149 49153
spec 6496 1 6497
spec 13404 127 49155
subst 49140 49141 49106 49154 49156
refl 49137
law 49158
subst 49139 49131 49106 49157 49159
+ 1 49134
= 49135 49161
= 49133 1
+ 59 8802
+ 69 2800
= 49165 33007
refl 49164
law 49167
subst 49166 59 64 18382 49168
spec 8510 1 8511
spec 72 127 49170
subst 49163 49164 49105 49169 49171
refl 49132
law 49173
subst 49162 49130 49105 49172 49174
subst 49136 49137 49107 49160 49175
* 49102 1
+ 70 2430
= 49177 49178
spec 9167 255 9168
spec 49179 18593 49180
subst 49104 49132 49107 49176 49181
subst 49104 49107 49096 49129 49182
* 29979 128
* 49102 9218
= 49185 49177
refl 49184
law 49187
subst 49186 128 18593 48558 49188
* 1 9218
= 49098 49190
spec 14234 5 14235
refl 49097
law 49193
subst 49191 793 29979 49192 49194
subst 49100 49184 49101 49189 49195
subst 49100 49101 49096 49183 49196
subst 49099 49097 49096 49197 49194
+ 13458 8802
+ 64 49199
+ 1037 49200
+ 393 2800
+ 6337 49202
+ 13783 49203
= 49204 1
+ 1037 49199
+ 64 49206
+ 13783 49202
+ 6337 49208
= 49209 43834
= 49208 1
+ 1037 8802
+ 13458 49212
+ 13783 2800
+ 393 49214
= 49215 21620
+ 1 13783
= 13914 49217
spec 15 1037 3486
spec 49218 8802 49219
refl 49213
law 49221
subst 49216 49212 49094 49220 49222
+ 13783 21620
+ 393 13914
= 49224 49225
spec 14373 13458 14374
spec 49226 8802 49227
subst 49211 49213 49095 49223 49228
refl 49207
law 49230
subst 49210 49206 49095 49229 49231
+ 13783 43834
+ 6337 13914
= 49233 49234
spec 14373 64 14374
spec 49235 49199 49236
subst 49205 49207 49096 49232 49237
+ 8802 12216
+ 1037 49239
+ 13783 49084
= 49241 13914
= 49084 1
+ 64 13458
+ 8802 49244
+ 6337 393
+ 2800 49246
= 49247 1
+ 8802 13458
+ 64 49249
+ 2800 393
+ 6337 49251
= 49252 43834
spec 33008 13458 33009
refl 49250
law 49255
subst 49253 49249 49199 49254 49256
spec 48580 13458 48581
subst 49248 49250 49200 49257 49258
= 49084 8956
= 49083 1
* 29979 1
* 49102 5
= 49263 1
+ 59 2274
+ 69 2428
= 49266 1
+ 64 2274
+ 6337 2428
= 49269 43834
refl 49268
law 49271
subst 49270 2274 13458 21566 49272
= 49266 22503
refl 49265
law 49275
subst 49274 59 64 18382 49276
subst 49267 49268 49244 49273 49277
spec 49179 1 49180
subst 49264 49265 49244 49278 49279
= 49083 64
refl 12216
law 49282
subst 49281 793 29979 49192 49283
subst 49261 49262 49244 49280 49284
refl 49239
law 49286
subst 49260 12216 49244 49285 49287
subst 49243 49245 49200 49259 49288
refl 49240
law 49290
subst 49242 49239 49200 49289 49291
+ 1 49084
= 49085 49293
+ 1485 49239
refl 49295
law 49296
subst 49294 1485 1037 14177 49297
subst 49093 49240 49201 49292 49298
subst 49093 49201 49096 49238 49299
subst 49093 49096 49097 49198 49300
subst 49087 128 17 49092 49301
subst 49077 793 142 49082 49302
mp 49073 49074 49303
intro 49304
mp 49070 3486 49305
intro 49306
gen 49307
mp 131 3486 49308
intro 49309
dne 49310
mp 49066 3486 49311
intro 49312
gen 49313
mp 146 3486 49314
intro 49315
dne 49316
intro 49317
intro 49318
gen 49319
gen 49320
gen 49321
gen 49322
mp 173 49062 49323
intro 49324
+ 3001 1
= 49326 148
imp 49327 89
all 49328
imp 49329 89
+ 1488 1
= 49331 3001
imp 49332 89
all 49333
imp 49334 89
+ 3001 8
= 49336 148
spec 49333 8 3486
+ 1488 18
= 49339 18593
= 49339 30206
= 49339 1
+ 5 17230
+ 1 49343
+ 793 128
+ 22372 9218
= 1 49346
= 49346 1
+ 29979 18593
+ 49102 29972
= 49350 1
+ 1 17230
+ 5 49352
spec 32 17230 43487
+ 255 18593
+ 5 49355
+ 392 29972
+ 17 49357
= 49358 25
= 49357 1
+ 1 3001
+ 5 1488
= 49362 8
refl 49361
law 49364
subst 49363 3001 17230 17234 49365
spec 14932 1 14933
spec 14223 127 49367
subst 49360 49361 49352 49366 49368
refl 49356
law 49370
subst 49359 49355 49352 49369 49371
+ 49102 1
+ 17 8339
= 49373 49374
spec 8855 255 8856
spec 49375 18593 49376
subst 49351 49356 49353 49372 49377
subst 49351 49353 49344 49354 49378
+ 29979 128
+ 49102 9218
= 49381 49373
refl 49380
law 49383
subst 49382 128 18593 48558 49384
+ 1 9218
= 49346 49386
refl 49345
law 49388
subst 49387 793 29979 49192 49389
subst 49348 49380 49349 49385 49390
subst 49348 49349 49344 49379 49391
subst 49347 49345 49344 49392 49389
+ 17230 13
+ 18099 30052
= 49395 1
+ 1 29979
+ 127 49397
+ 5 49102
+ 142 49399
= 49400 1
+ 127 29979
+ 1 49402
+ 142 49102
+ 5 49404
= 49405 8
spec 10046 255 10047
refl 49403
law 49408
subst 49406 49402 49343 49407 49409
spec 9254 29979 43624
subst 49401 49403 49344 49410 49411
+ 255 13
+ 127 49413
+ 392 30052
+ 142 49415
= 49416 143
= 49415 1
+ 1 793
+ 5 22372
= 49420 8
refl 49419
law 49422
subst 49421 793 29979 49192 49423
spec 14223 5 49367
subst 49418 49419 49397 49424 49425
refl 49414
law 49427
subst 49417 49413 49397 49426 49428
spec 18113 13 18114
subst 49396 49414 49398 49429 49430
subst 49396 49398 49344 49412 49431
+ 17230 8
+ 18099 18
= 49434 18112
refl 49433
law 49436
subst 49435 8 13 31335 49437
+ 1 18
= 49339 49439
refl 49336
law 49441
subst 49440 3001 17230 17234 49442
subst 49342 49433 49394 49438 49443
subst 49342 49394 49344 49432 49444
subst 49342 49344 49345 49393 49445
subst 49341 128 17 49092 49446
subst 49340 793 142 49082 49447
mp 49337 49338 49448
intro 49449
mp 49335 3486 49450
intro 49451
gen 49452
mp 131 3486 49453
intro 49454
dne 49455
mp 49330 3486 49456
intro 49457
gen 49458
mp 146 3486 49459
intro 49460
dne 49461
intro 49462
intro 49463
gen 49464
gen 49465
gen 49466
gen 49467
mp 160 49325 49468
intro 49469
= 9252 17
spec 31004 8 3486
+ 255 18
= 49473 1
= 49473 13
= 1 22374
subst 49476 9218 127 3486 41671
subst 5214 127 9218 49477 18728
+ 1 29972
+ 22374 5
= 1 49480
= 49480 1
+ 22423 5
= 49483 1
+ 5 9264
spec 32 142 43487
+ 17 793
= 49487 25
spec 18524 1 18525
refl 9253
law 49490
subst 49488 143 9264 49489 49491
+ 17 7006
= 30096 49493
spec 8855 142 8856
spec 49494 1 49495
subst 49484 9253 49485 49492 49496
subst 49484 49485 49479 49486 49497
= 49480 13
spec 18524 5 18525
refl 9274
law 49501
subst 49499 9218 29972 49500 49502
subst 49482 49036 49479 49498 49503
subst 49481 9274 49479 49504 49502
+ 142 13
+ 255 30052
= 49507 1
+ 5 22374
= 49509 8
refl 49386
law 49511
subst 49510 9218 29972 49500 49512
spec 14224 1 14225
spec 9977 5 49514
subst 49508 49386 49479 49513 49515
= 49473 7006
refl 9252
law 49518
subst 49517 8 13 31335 49519
subst 49474 49506 49479 49516 49520
subst 49474 49479 9274 49505 49521
subst 49475 9218 127 49478 49522
subst 49474 128 17 49092 49523
mp 49471 49472 49524
intro 49525
mp 31006 3486 49526
intro 49527
gen 49528
mp 131 3486 49529
intro 49530
dne 49531
mp 30133 3486 49532
intro 49533
gen 49534
mp 131 3486 49535
intro 49536
dne 49537
intro 49538
intro 49539
gen 49540
gen 49541
gen 49542
mp 141 49470 49543
intro 49544
= 28018 1
spec 121 0 3486
= 28020 1
subst 49548 5 1 3486 28024
mp 49546 49547 49549
intro 49550
intro 49551
gen 49552
gen 49553
mp 126 49545 49554
intro 49555
= 9282 208
spec 115 51 3486
= 1 6
subst 49559 208 585 32887 48851
subst 32866 585 208 49560 23598
mp 49557 49558 49561
intro 49562
gen 49563
mp 118 49556 49564
intro 49565
spec 110 1 3486
mp 3 49567 30829
intro 49568
gen 49569
mp 113 49566 49570
intro 49571
= 7896 1
spec 105 0 3486
mp 49573 49574 32870
intro 49575
gen 49576
mp 108 49572 49577
intro 49578
= 23142 0
spec 100 0 3486
mul0 1
law 49582
mp 49580 49581 49583
intro 49584
gen 49585
mp 103 49579 49586
intro 49587
spec 95 1 3486
mp 56 49589 7875
intro 49590
gen 49591
mp 98 49588 49592
intro 49593
spec 90 51 3486
mp 53 49595 8428
intro 49596
gen 49597
mp 93 49594 49598
intro 49599
* 69 208
* 17 236
= 49601 49602
imp 84 49603
all 49604
* 59 0
* 5 23142
= 49606 49607
ind 84
* 69 0
= 49610 1
= 7456 70
= 1 7454
refl 23142
law 49614
subst 49613 23142 0 49583 49615
refl 7454
law 49617
subst 49612 0 23142 49616 49618
= 1 7456
subst 49620 7454 0 7466 49618
subst 2944 7454 49607 49619 49621
mul0 59
law 49623
subst 49611 0 49607 49622 49624
mp 49608 49609 49625
* 686 6
= 49627 1
+ 82 69
* 686 5
+ 49630 686
= 49631 1
+ 83 69
+ 46095 686
= 49634 1
+ 59 5
* 17 49636
+ 69 17
* 127 49638
= 49639 607
= 1 48465
mulS 5 1
law 49642
refl 236
law 49644
subst 49641 236 49636 49643 49645
refl 49637
law 49647
subst 49640 49636 236 49646 49648
= 1 49639
* 127 2032
+ 46095 607
= 49651 49652
spec 21627 59 21628
spec 49653 5 49654
subst 49650 49637 49633 49655 49648
subst 49635 49637 49602 49649 49656
= 49631 45323
refl 49629
law 49659
subst 49658 82 83 3486 49660
subst 49632 49633 49602 49657 49661
mulS 69 1
law 49663
subst 49628 49629 49602 49662 49664
intro 49665
gen 49666
mp 49605 49626 49667
gen 49668
gen 49669
mp 87 49600 49670
intro 49671
* 2305 5
= 49673 1
* 1 18
* 5 2305
= 49676 1
+ 8480 64
+ 8802 6337
= 49679 1
+ 70 64
+ 163 6337
= 49682 30617
spec 66 1 3486
spec 65 5 49684
refl 49681
law 49686
subst 49683 64 59 49685 49687
= 49679 48534
spec 65 17 49684
refl 49678
law 49691
subst 49689 8480 70 49690 49692
subst 49680 49681 77 49688 49693
* 5 128
+ 8802 59
= 49695 49696
spec 73 17 8441
spec 49697 5 49698
subst 49677 49678 77 49694 49699
* 2305 1
* 1 2305
= 49701 49702
spec 66 18 3486
spec 49703 1 49704
subst 49674 49675 77 49700 49705
gen 49706
gen 49707
gen 49708
mp 81 49672 49709
intro 49710
* 17 48652
+ 69 235
= 49712 49713
imp 72 49714
all 49715
* 5 7896
+ 59 7454
= 49717 49718
ind 72
* 17 28018
= 49721 1
+ 59 0
+ 69 0
= 49724 2032
refl 49723
law 49726
subst 49725 0 7454 49621 49727
= 1 49724
add0 59
law 49730
subst 49729 49723 59 49731 49727
subst 13696 49723 49718 49728 49732
= 49721 70
refl 49717
law 49735
subst 49734 7896 1 32870 49736
subst 49722 59 49718 49733 49737
mp 49719 49720 49738
* 127 48667
= 49740 1
* 17 9
* 127 48665
= 49743 1
+ 68 17
* 127 18
+ 49746 127
= 49747 1
+ 71 17
+ 686 163
+ 49750 127
= 49751 1
+ 70 17
+ 69 49753
+ 163 127
+ 686 49755
= 49756 2052
mulS 17 1
law 49758
subst 48387 235 49753 49759 48389
refl 49754
law 49761
subst 49757 49753 235 49760 49762
+ 49750 1
+ 686 30617
= 49764 49765
+ 30869 1
+ 2217 8
= 49767 49768
all 49769
spec 23 69 3486
spec 49770 70 49771
spec 49766 17 49772
subst 49752 49754 49713 49763 49773
= 49747 18593
refl 49745
law 49776
subst 49775 68 71 3486 49777
subst 49748 49749 49713 49774 49778
mulS 17 8
law 49780
subst 49744 49745 49713 49779 49781
= 49740 607
refl 49712
law 49784
subst 49783 48652 9 48670 49785
subst 49741 49742 49713 49782 49786
intro 49787
gen 49788
mp 49716 49739 49789
gen 49790
gen 49791
mp 75 49711 49792
intro 49793
= 236 46816
imp 65 49795
all 49796
= 23142 48
ind 65
subst 33777 48 0 7494 33779
subst 25334 0 48 49800 49583
mp 49798 49799 49801
= 48465 1
= 49638 1
+ 64 5
* 6 17
= 1 49806
spec 62 1 3486
spec 61 5 49808
refl 46816
law 49810
subst 49807 46816 49805 49809 49811
= 49638 42
refl 49636
law 49814
subst 49813 59 64 3486 49815
subst 49804 49805 46816 49812 49816
subst 49803 49636 46816 49817 49643
intro 49818
gen 49819
mp 49797 49802 49820
gen 49821
mp 67 49794 49822
intro 49823
* 6 208
+ 236 208
= 49825 49826
imp 61 49827
all 49828
+ 23142 0
= 46952 49830
ind 61
= 46956 1
= 1 28904
add0 23142
law 49835
refl 49830
law 49837
subst 49834 49830 23142 49836 49838
subst 2944 23142 49830 49839 49616
subst 49833 0 49830 49840 46960
mp 49831 49832 49841
* 183 6
= 49843 1
+ 31031 183
= 49845 1
+ 60 6
+ 69 5
+ 49848 183
= 49849 1
+ 60 5
s 49851
+ 49848 17
s 49853
= 49854 1
+ 49636 1
s 49856
+ 49638 5
s 49858
= 49859 1
+ 49636 208
+ 49638 6
= 49862 48875
refl 49861
law 49864
subst 49863 49636 236 49646 49865
= 1 49862
addS 49636 1
law 49868
subst 49867 49861 49857 49869 49865
subst 49860 49861 49826 49866 49870
= 49854 208
+ 49848 1
+ 2032 5
= 49873 49874
+ 776 1
+ 2052 5
= 49876 49877
all 49878
spec 29 59 3486
spec 49879 1 49880
spec 49875 5 49881
refl 49852
law 49883
subst 49872 49851 49856 49882 49884
subst 49855 49857 49826 49871 49885
addS 60 5
law 49887
subst 49850 49852 49826 49886 49888
= 49845 48879
subst 49890 58 60 3486 47079
subst 49846 49847 49826 49889 49891
mulS 6 1
law 49893
subst 49844 47077 49826 49892 49894
intro 49895
gen 49896
mp 49829 49842 49897
gen 49898
mp 63 49824 49899
intro 49900
* 51 208
= 49902 208
imp 56 49903
all 49904
* 51 0
= 49906 0
ind 56
mul0 51
law 49909
mp 49907 49908 49910
* 51 6
= 49912 1
+ 55 51
+ 373 51
= 49915 1
+ 55 0
s 49917
+ 373 0
s 49919
= 49920 1
subst 32880 55 1 3486 32882
= 49920 208
add0 55
law 49924
refl 49918
law 49926
subst 49923 49917 55 49925 49927
subst 49921 32855 208 49922 49928
addS 55 0
law 49930
subst 49916 49918 208 49929 49931
mulS 51 1
law 49933
subst 49913 49914 208 49932 49934
intro 49935
gen 49936
mp 49905 49911 49937
mp 57 49901 49938
intro 49939
= 8422 1
+ 23142 1
+ 7454 5
= 49943 1
= 49943 13
refl 49942
law 49946
subst 49945 23142 0 49583 49947
subst 49944 2 1 30829 49948
mulS 1 0
law 49950
subst 49941 49942 1 49949 49951
gen 49952
mp 54 49940 49953
intro 49954
* 0 208
= 49956 0
imp 49 49957
all 49958
= 1843 0
ind 49
mp 49960 49961 7332
* 0 6
= 49963 1
+ 48 0
+ 2380 0
= 49966 1
add0 48
law 49968
subst 49967 48 0 3486 49969
mulS 0 1
law 49971
subst 49964 49965 0 49970 49972
intro 49973
gen 49974
mp 49959 49962 49975
mp 50 49955 49976
intro 49977
= 128 25
imp 49979 28939
= 143 8
imp 49981 28999
all 49982
spec 40 17 3486
spec 49983 5 49984
spec 49980 1 49985
= 2332 1
spec 14 5 23597
subst 49987 13 8 49988 3486
subst 30282 42 8 49989 29643
mp 36 49986 49990
intro 49991
gen 49992
gen 49993
gen 49994
mp 47 49978 49995
intro 49996
+ 17 208
= 49998 48652
imp 49999 37
imp 38 50000
all 50001
= 28018 7896
imp 50003 119
ind 38
subst 49548 7896 1 32870 3486
subst 2233 28018 1 50006 30377
intro 50007
mp 50004 50005 50008
= 48915 9
inj 25 8
law 50011
+ 127 6
= 50013 1
subst 50014 48652 9 48670 3486
= 1 50013
addS 17 1
law 50017
refl 49998
law 50019
subst 50016 49998 48915 50018 50020
subst 48917 49998 9 50015 50021
mp 50010 50012 50022
mp 36 3486 50023
intro 50024
intro 50025
gen 50026
mp 50002 50009 50027
gen 50028
gen 50029
mp 41 49997 50030
intro 50031
+ 127 18
= 50033 1
+ 2305 5
= 50035 1
+ 30052 1
= 2322 43861
spec 8855 17 8856
spec 50038 1 50039
= 50035 13
refl 19
law 50042
subst 50041 18 30052 30057 50043
subst 50036 50037 31 50040 50044
= 1 50035
+ 2305 1
= 50047 43860
spec 9276 5 9277
spec 50048 1 50049
subst 50046 19 20 50050 50043
subst 50034 19 31 50045 50051
gen 50052
gen 50053
gen 50054
mp 35 50032 50055
intro 50056
+ 17 13
+ 150 17
= 1 50059
spec 9276 1 9277
spec 8854 5 50061
refl 26
law 50063
subst 50060 26 50058 50062 50064
= 50033 128
refl 20
law 50067
subst 50066 8 13 31335 50068
subst 50034 50058 26 50065 50069
subst 50036 20 26 50070 50050
gen 50071
gen 50072
gen 50073
mp 30 50057 50074
intro 50075
+ 18 208
+ 17 48652
= 50077 50078
imp 21 50079
all 50080
+ 8 0
+ 5 7896
= 50082 50083
ind 21
+ 18 0
= 50086 1
= 18 25
= 1 28018
refl 7896
law 50090
subst 50089 7896 1 32870 50091
subst 50088 1 7896 50092 30379
add0 8
law 50094
subst 50087 8 50083 50093 50095
mp 50084 50085 50096
+ 2305 6
= 50098 1
s 19
s 50035
= 50101 1
s 20
s 50033
= 50104 1
+ 17 9
+ 127 48665
= 50107 128
refl 50106
law 50109
subst 50108 9 48652 48673 50110
= 1 50107
addS 17 8
law 50113
subst 50112 50106 50103 50114 50110
subst 50105 50106 50078 50111 50115
= 50101 208
refl 50100
law 50118
subst 50117 19 20 3486 50119
subst 50102 50103 50078 50116 50120
addS 18 1
law 50122
subst 50099 50100 50078 50121 50123
intro 50124
gen 50125
mp 50081 50097 50126
gen 50127
gen 50128
mp 24 50076 50129
intro 50130
= 48652 45488
imp 14 50132
all 50133
= 7896 2
ind 14
= 1 31367
refl 2
law 50138
subst 50137 2 1 30829 50139
subst 49546 1 2 50140 32870
mp 50135 50136 50141
s 13
= 1 45491
spec 11 1 3486
spec 10 5 50145
subst 50144 45488 50143 50146 45516
= 48665 208
refl 9
law 50149
subst 50148 8 13 3486 50150
subst 48666 50143 45488 50147 50151
subst 48887 9 45488 50152 48670
intro 50153
gen 50154
mp 50134 50142 50155
gen 50156
mp 16 50131 50157
intro 50158
+ 6 208
s 48652
= 50160 50161
imp 10 50162
all 50163
+ 208 0
= 50165 32867
ind 10
+ 6 0
= 50168 1
subst 48829 1 7896 50092 48851
add0 208
law 50171
subst 50169 208 32867 50170 50172
mp 50166 50167 50173
+ 183 6
= 50175 1
s 7
s 45494
= 50178 1
s 9
s 48665
= 50181 208
refl 50180
law 50183
subst 50182 9 48652 48673 50184
= 50178 208
refl 50177
law 50187
subst 50186 7 9 3486 50188
subst 50179 50180 50161 50185 50189
addS 6 1
law 50191
subst 50176 50177 50161 50190 50192
intro 50193
gen 50194
mp 50164 50174 50195
gen 50196
mp 12 50159 50197
intro 50198
+ 0 208
= 50200 208
imp 3 50201
all 50202
= 28909 0
ind 3
mp 50204 50205 28911
+ 0 6
= 50207 1
s 2
s 31367
= 50210 208
refl 50209
law 50212
subst 50211 2 1 3486 50213
addS 0 1
law 50215
subst 50208 50209 208 50214 50216
intro 50217
gen 50218
mp 50203 50206 50219
mp 4 50199 50220"
run_cmd FermatBasicsPA.PeanisMeta.Checked.install ``target ``certificate `FermatBasicsReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ FermatBasicsPA.Peanis.Derives .pa [] target :=
  (FermatBasicsPA.Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : FermatBasicsPA.Peanis.Env) : FermatBasicsPA.Peanis.Holds ρ target :=
  FermatBasicsPA.Peanis.accept_sound verified ρ
theorem paConsistent : ¬ FermatBasicsPA.Peanis.Derives .pa [] .bot := FermatBasicsPA.Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 = 0) → False) → (((n1 = 0) → False) → (((n2 = 0) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = 0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = 0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = 0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n2)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n3 + n4) = n5) → False))))))))))))) → (((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 = 0) → False) → (((n1 = 0) → False) → (((n2 = 0) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ 0)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ 0)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ 0)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n2)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n3 + n4) = n5) → False))))))))))))) → False) → (((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 = 0) → False) → (((n1 = 0) → False) → (((n2 = 0) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n2)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n3 + n4) = n5) → False))))))))))))) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → ((∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((n2 = 0) → False) → (((n3 = 0) → False) → (((n4 = 0) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n2)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n3)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n4)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n4))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 + n6) = n7) → False))))))))))))) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((n2 = 0) → False) → (((n3 = 0) → False) → (((n4 = 0) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n2)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n3)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n4)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n4))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 + n6) = n7) → False))))))))))))))))) → (((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (((∀ n1 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 + n5) = n6) → False)))))))))))))))) → (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n1) = n0) → False)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 + n5) = n6) → False)))))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  FermatBasicsPA.Peanis.export_negative verified FermatBasicsPA.Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 = 0) → False) → (((n1 = 0) → False) → (((n2 = 0) → False) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = 0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + n3)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = 0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + n4)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = 0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n2)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n2))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + n5)))))))) → (((n3 + n4) = n5) → False))))))))))))) ∧ (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 = 0) → False) → (((n1 = 0) → False) → (((n2 = 0) → False) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ 0))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + n3)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ 0))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + n4)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ 0))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n2)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n2))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + n5)))))))) → (((n3 + n4) = n5) → False))))))))))))) → False) ∧ (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 = 0) → False) → (((n1 = 0) → False) → (((n2 = 0) → False) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ (Nat.succ 0)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n7))) + n3)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ (Nat.succ 0)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n7))) + n4)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ (Nat.succ 0)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n2)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n2))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n7))) + n5)))))))) → (((n3 + n4) = n5) → False))))))))))))) → False) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 * n2) = n1)) → ((∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((n2 = 0) → False) → (((n3 = 0) → False) → (((n4 = 0) → False) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n2)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n2))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n3)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n3))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n6)))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n4)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n4))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n7)))))))) → (((n5 + n6) = n7) → False))))))))))))) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((n2 = 0) → False) → (((n3 = 0) → False) → (((n4 = 0) → False) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n2)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n2))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n5)))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n3)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n3))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n4)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n4))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n7)))))))) → (((n5 + n6) = n7) → False))))))))))))))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → ((∃ n1 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n6)))))))) → (((n4 + n5) = n6) → False)))))))))))))))) → (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n1) = n0)) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n6)))))))) → (((n4 + n5) = n6) → False)))))))))))))))))))) :=
  FermatBasicsPA.Peanis.export_correct verified FermatBasicsPA.Peanis.emptyEnv em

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
end FermatBasicsReplay
