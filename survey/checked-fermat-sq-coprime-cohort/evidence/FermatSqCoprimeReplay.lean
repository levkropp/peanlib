-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact FermatSqCoprimeReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace FermatSqCoprimePA.Peanis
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

end FermatSqCoprimePA.Peanis



namespace FermatSqCoprimePA.Peanis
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

end FermatSqCoprimePA.Peanis



namespace FermatSqCoprimePA.Peanis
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

end FermatSqCoprimePA.Peanis



namespace FermatSqCoprimePA.Peanis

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

end FermatSqCoprimePA.Peanis



namespace FermatSqCoprimePA.Peanis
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

end FermatSqCoprimePA.Peanis



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace FermatSqCoprimePA.Peanis.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``FermatSqCoprimePA.Peanis.Term.var
  | "z" => some ``FermatSqCoprimePA.Peanis.Term.zero
  | "s" => some ``FermatSqCoprimePA.Peanis.Term.succ
  | "+" => some ``FermatSqCoprimePA.Peanis.Term.add
  | "*" => some ``FermatSqCoprimePA.Peanis.Term.mul
  | "bot" => some ``FermatSqCoprimePA.Peanis.Form.bot
  | "=" => some ``FermatSqCoprimePA.Peanis.Form.eq
  | "in" => some ``FermatSqCoprimePA.Peanis.Form.mem
  | "imp" => some ``FermatSqCoprimePA.Peanis.Form.imp
  | "all" => some ``FermatSqCoprimePA.Peanis.Form.allN
  | "allS" => some ``FermatSqCoprimePA.Peanis.Form.allS
  | "refl" => some ``FermatSqCoprimePA.Peanis.Law.refl
  | "inj" => some ``FermatSqCoprimePA.Peanis.Law.injective
  | "nz" => some ``FermatSqCoprimePA.Peanis.Law.nonzero
  | "add0" => some ``FermatSqCoprimePA.Peanis.Law.addZero
  | "addS" => some ``FermatSqCoprimePA.Peanis.Law.addSucc
  | "mul0" => some ``FermatSqCoprimePA.Peanis.Law.mulZero
  | "mulS" => some ``FermatSqCoprimePA.Peanis.Law.mulSucc
  | "?" => some ``FermatSqCoprimePA.Peanis.Proof.hole
  | "hyp" => some ``FermatSqCoprimePA.Peanis.Proof.hyp
  | "law" => some ``FermatSqCoprimePA.Peanis.Proof.law
  | "intro" => some ``FermatSqCoprimePA.Peanis.Proof.intro
  | "mp" => some ``FermatSqCoprimePA.Peanis.Proof.app
  | "dne" => some ``FermatSqCoprimePA.Peanis.Proof.dne
  | "gen" => some ``FermatSqCoprimePA.Peanis.Proof.genN
  | "genS" => some ``FermatSqCoprimePA.Peanis.Proof.genS
  | "spec" => some ``FermatSqCoprimePA.Peanis.Proof.specN
  | "specS" => some ``FermatSqCoprimePA.Peanis.Proof.specS
  | "subst" => some ``FermatSqCoprimePA.Peanis.Proof.subst
  | "ind" => some ``FermatSqCoprimePA.Peanis.Proof.ind
  | "comp" => some ``FermatSqCoprimePA.Peanis.Proof.comp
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

elab "fermat_sq_coprime_pa_table% " table:str : term => readTable constructorName table.getString

end FermatSqCoprimePA.Peanis.Export



namespace FermatSqCoprimePA.PeanisMeta.Direct
open FermatSqCoprimePA.Peanis Lean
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
  | term (t : FermatSqCoprimePA.Peanis.Term)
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

def termM : FermatSqCoprimePA.Peanis.Term → M Expr
  | .var n => do aM ``FermatSqCoprimePA.Peanis.Term.var #[← natM n]
  | .zero => cM ``FermatSqCoprimePA.Peanis.Term.zero
  | .succ x => do aM ``FermatSqCoprimePA.Peanis.Term.succ #[← termM x]
  | .add x y => do aM ``FermatSqCoprimePA.Peanis.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``FermatSqCoprimePA.Peanis.Term.mul #[← termM x,← termM y]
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

end FermatSqCoprimePA.PeanisMeta.Direct

open FermatSqCoprimePA.Peanis Lean
namespace FermatSqCoprimePA.PeanisMeta.Checked
open FermatSqCoprimePA.PeanisMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (FermatSqCoprimePA.Peanis.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : FermatSqCoprimePA.Peanis.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : FermatSqCoprimePA.Peanis.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end FermatSqCoprimePA.PeanisMeta.Checked

namespace FermatSqCoprimePA.PeanisMeta.Checked
open FermatSqCoprimePA.Peanis Lean Direct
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
end FermatSqCoprimePA.PeanisMeta.Checked



namespace FermatSqCoprimeReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : FermatSqCoprimePA.Peanis.Form :=
  fermat_sq_coprime_pa_table% "v n1
v n0
* 0 1
v n2
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n3
= 2 9
imp 10 5
all 11
imp 12 5
z
s 14
= 1 15
imp 13 16
imp 8 17
all 18
* 9 9
* 3 3
+ 20 21
= 2 22
imp 23 5
all 24
imp 25 5
imp 26 17
all 27
imp 19 28
imp 8 16
imp 13 30
all 31
* 9 3
= 2 33
imp 34 5
all 35
imp 36 5
imp 37 16
imp 26 38
all 39
imp 32 40
imp 41 5
imp 29 42
imp 43 5
all 44
all 45"
noncomputable def certificate : FermatSqCoprimePA.Peanis.Proof :=
  fermat_sq_coprime_pa_table% "z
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
imp 188 123
all 246
all 247
s 51
+ 249 1
= 250 5
imp 251 89
all 252
imp 253 89
= 59 17
imp 255 89
all 256
imp 257 89
= 1 51
imp 259 89
= 1 5
imp 260 261
imp 258 262
all 263
imp 264 89
imp 254 265
imp 266 89
imp 267 89
imp 261 89
imp 269 89
imp 260 270
imp 271 89
imp 272 89
imp 258 273
imp 274 89
imp 275 89
all 276
imp 277 89
imp 268 278
imp 254 279
all 280
= 48 5
imp 282 89
all 283
imp 284 89
imp 285 206
all 286
= 70 5
imp 288 89
all 289
imp 290 89
= 5 0
imp 292 89
imp 207 293
imp 291 294
all 295
all 296
+ 51 1
= 298 5
imp 299 89
all 300
imp 301 89
= 25 69
imp 303 89
all 304
imp 305 89
imp 302 306
all 307
all 308
imp 207 123
imp 291 310
all 311
all 312
= 7 17
imp 314 89
all 315
imp 316 89
imp 317 89
imp 254 318
imp 319 89
imp 320 89
imp 258 321
imp 322 89
imp 323 89
all 324
imp 325 89
imp 268 326
imp 254 327
all 328
* 127 1
= 330 17
imp 331 89
all 332
imp 333 89
= 330 5
imp 335 89
all 336
imp 337 89
imp 291 338
imp 334 339
all 340
all 341
all 342
* 0 0
+ 344 1
= 345 0
imp 346 89
all 347
imp 348 89
* 51 51
= 298 350
imp 351 89
all 352
imp 353 89
imp 354 89
imp 349 355
imp 356 89
imp 215 317
all 358
all 359
imp 201 89
imp 361 219
all 362
all 363
* 5 5
s 365
+ 366 1
* 6 6
= 367 368
imp 369 89
all 370
imp 371 89
all 372
+ 365 1
= 374 365
imp 375 89
all 376
imp 377 89
imp 372 89
imp 378 379
imp 380 89
all 381
= 374 17
imp 383 89
all 384
imp 385 89
= 184 368
imp 387 89
all 388
imp 389 89
imp 390 89
imp 386 391
imp 392 89
s 127
= 374 394
imp 395 89
all 396
imp 397 89
s 394
+ 399 1
= 400 368
imp 401 89
all 402
imp 403 89
imp 404 89
imp 398 405
imp 406 89
imp 407 89
all 408
imp 409 89
imp 393 410
all 411
all 412
imp 393 89
all 414
imp 415 89
all 416
= 5 51
imp 418 89
imp 202 268
imp 419 420
imp 291 421
all 422
all 423
= 250 17
imp 425 89
all 426
imp 427 89
imp 201 268
imp 428 429
imp 291 430
all 431
all 432
s 142
+ 434 1
= 435 127
imp 436 89
all 437
imp 438 89
= 298 17
imp 440 89
all 441
imp 442 89
s 161
+ 444 1
= 445 163
imp 446 89
all 447
imp 448 89
imp 123 449
imp 443 450
imp 439 451
all 452
all 453
all 454
all 455
= 7 365
imp 457 89
all 458
imp 459 89
imp 254 460
all 461
imp 393 317
imp 428 463
all 464
all 465
all 463
imp 254 467
all 468
* 17 17
+ 470 1
= 471 127
imp 472 89
all 473
imp 474 89
= 374 127
imp 476 89
all 477
imp 478 89
+ 394 1
= 480 368
imp 481 89
all 482
imp 483 89
imp 484 89
imp 479 485
imp 486 89
imp 487 123
imp 475 488
all 489
all 490
all 491
all 488
imp 258 89
imp 493 494
imp 254 495
all 496
imp 497 89
imp 254 498
imp 499 89
imp 267 500
imp 500 267
imp 502 89
imp 501 503
imp 504 89
all 505
= 59 127
imp 507 89
all 508
imp 509 89
imp 510 89
imp 219 511
imp 254 512
all 513
= 1 17
imp 260 515
imp 510 516
all 517
imp 518 89
imp 428 519
imp 520 89
imp 514 521
imp 390 522
imp 428 523
all 524
all 525
= 250 249
imp 527 89
all 528
imp 529 89
= 59 249
imp 531 89
all 532
imp 533 89
= 1 249
imp 260 535
imp 534 536
all 537
imp 538 89
imp 530 539
imp 540 89
imp 267 494
imp 542 89
imp 543 89
all 544
imp 545 89
imp 260 546
all 547
imp 510 494
imp 267 549
all 550
imp 258 259
imp 510 552
all 553
imp 551 554
all 555
all 556
imp 267 260
all 558
= 59 142
imp 560 89
all 561
imp 562 89
imp 510 259
imp 563 564
all 565
imp 566 553
all 567
all 568
all 569
imp 231 89
all 571
imp 572 89
imp 573 206
all 574
imp 258 258
imp 102 576
all 577
imp 578 89
imp 92 579
imp 580 89
imp 581 89
imp 102 582
imp 583 89
all 584
imp 302 212
all 586
= 298 6
imp 588 89
all 589
imp 590 89
all 591
= 7 394
imp 593 89
all 594
imp 595 89
* 394 1
+ 597 5
= 598 17
imp 599 89
all 600
imp 601 89
imp 602 89
imp 596 603
imp 604 89
imp 605 89
all 606
imp 607 89
all 608
all 609
= 7 127
imp 611 89
all 612
imp 613 89
+ 69 1
= 615 127
imp 616 89
imp 614 617
imp 618 89
imp 619 89
all 620
imp 621 89
imp 622 89
all 623
imp 624 89
imp 302 625
all 626
all 627
= 17 0
= 1 127
imp 629 630
= 298 127
imp 632 89
all 633
imp 634 89
+ 330 5
= 636 142
imp 637 89
all 638
imp 639 89
imp 640 89
imp 614 641
imp 642 89
imp 635 643
imp 644 89
imp 631 645
imp 646 89
imp 619 647
all 648
all 649
all 650
all 651
imp 292 515
+ 70 5
= 654 127
imp 655 89
all 656
imp 657 89
imp 658 89
imp 317 659
imp 660 89
imp 443 661
imp 662 89
imp 653 663
imp 664 89
imp 665 89
all 666
imp 667 89
all 668
all 669
imp 510 258
imp 563 671
all 672
imp 673 89
imp 258 674
imp 675 89
imp 676 89
imp 510 677
imp 678 89
imp 563 258
imp 510 680
all 681
imp 682 89
imp 510 683
imp 684 89
imp 685 89
imp 258 686
imp 687 89
imp 679 688
all 689
all 690
all 691
= 330 18
imp 693 89
all 694
imp 695 89
imp 696 338
imp 334 697
all 698
all 699
all 700
imp 696 334
imp 338 702
all 703
all 704
all 705
+ 17 163
+ 0 330
= 707 708
imp 709 89
all 710
imp 711 89
imp 712 89
all 713
imp 714 89
imp 715 291
all 716
all 717
v n5
* 719 5
+ 142 720
* 719 1
+ 127 722
= 721 723
imp 724 89
all 725
imp 726 89
imp 727 89
all 728
imp 729 89
+ 127 720
+ 17 722
= 731 732
imp 733 89
all 734
imp 735 89
imp 736 89
all 737
imp 738 89
= 721 732
imp 740 89
all 741
imp 742 89
imp 743 89
all 744
imp 745 89
imp 739 746
imp 730 747
all 748
all 749
all 750
all 751
* 142 5
+ 127 753
* 142 1
+ 17 755
= 754 756
imp 757 89
all 758
imp 759 89
imp 760 89
all 761
imp 762 89
+ 17 753
+ 127 755
= 764 765
imp 766 89
all 767
imp 768 89
imp 769 89
all 770
imp 771 89
imp 763 772
all 773
all 774
all 775
= 755 127
imp 777 89
all 778
imp 779 89
imp 763 739
imp 780 781
all 782
all 783
all 784
all 785
imp 291 715
all 787
all 788
= 59 719
imp 790 89
all 791
imp 792 89
imp 793 258
imp 563 794
all 795
imp 796 89
imp 563 797
imp 798 89
imp 799 89
imp 510 800
imp 801 89
imp 510 794
all 803
imp 804 89
imp 563 805
imp 806 89
imp 807 89
imp 258 808
imp 809 89
imp 802 810
imp 730 811
all 812
all 813
all 814
all 815
imp 629 292
= 7 142
imp 818 89
all 819
imp 820 89
* 127 17
+ 822 1
= 823 142
imp 824 89
imp 821 825
imp 826 89
imp 827 89
all 828
imp 829 89
imp 635 830
imp 831 89
imp 817 832
imp 833 89
imp 619 834
all 835
all 836
all 837
all 838
imp 292 206
imp 443 622
imp 841 89
imp 840 842
imp 843 89
imp 844 89
all 845
imp 846 89
all 847
all 848
s 719
= 435 850
imp 851 89
all 852
imp 853 89
* 434 5
+ 855 127
= 856 719
* 434 1
+ 858 17
= 859 719
imp 860 219
imp 857 861
imp 854 862
all 863
all 864
all 865
all 866
all 867
all 868
= 480 719
imp 870 89
all 871
imp 872 89
* 142 127
+ 874 17
= 875 719
imp 876 89
imp 873 877
imp 878 89
= 7 719
imp 880 89
all 881
imp 882 89
+ 753 1
= 884 719
imp 885 89
imp 883 886
imp 887 89
= 127 5
= 17 1
imp 890 89
imp 889 891
imp 892 89
imp 888 893
imp 879 894
all 895
all 896
all 897
all 898
all 899
all 900
imp 647 619
imp 834 902
imp 635 903
all 904
all 905
all 906
all 907
imp 647 616
imp 834 909
all 910
all 911
all 912
all 913
+ 142 330
= 707 915
imp 916 89
all 917
imp 918 89
imp 919 89
all 920
imp 921 89
imp 665 922
all 923
all 924
all 925
= 127 0
= 5 17
imp 927 928
= 298 142
imp 930 89
all 931
imp 932 89
= 184 142
imp 934 89
all 935
imp 936 89
+ 755 17
= 938 127
imp 939 89
all 940
imp 941 89
imp 942 89
imp 937 943
imp 944 89
imp 933 945
imp 946 89
imp 929 947
imp 948 89
imp 793 680
all 950
imp 951 89
imp 510 952
imp 953 89
imp 954 89
imp 563 955
imp 956 89
imp 810 957
imp 949 958
all 959
all 960
all 961
all 962
= 25 127
imp 964 89
all 965
imp 966 89
imp 679 89
all 968
imp 969 89
imp 967 970
all 971
all 972
all 973
all 970
all 975
* 822 1
= 977 163
imp 978 89
all 979
imp 980 89
imp 291 981
all 982
all 983
all 984
imp 629 89
imp 981 291
imp 986 987
all 988
all 989
all 990
= 330 719
imp 992 89
all 993
imp 994 89
= 330 142
imp 996 89
all 997
imp 998 89
v n6
= 59 1000
imp 1001 89
all 1002
imp 1003 89
imp 793 563
imp 1004 1005
all 1006
imp 1007 89
imp 999 1008
imp 1009 89
imp 1010 89
imp 995 1011
imp 1012 89
* 17 719
= 59 1014
imp 1015 89
all 1016
imp 1017 89
* 17 142
= 59 1019
imp 1020 89
all 1021
imp 1022 89
* 17 127
= 59 1024
imp 1025 89
all 1026
imp 1027 89
imp 1023 1028
imp 1018 1029
imp 1013 1030
all 1031
all 1032
all 1033
all 1034
all 1035
imp 119 291
all 1037
all 1038
= 55 17
imp 1040 89
all 1041
imp 1042 89
= 59 51
imp 1044 89
all 1045
imp 1046 89
imp 258 1047
imp 510 1048
all 1049
imp 1050 89
imp 97 1051
imp 1052 89
imp 1053 89
imp 1043 1054
imp 1055 89
imp 554 1056
all 1057
all 1058
= 330 69
imp 1060 89
all 1061
imp 1062 89
imp 334 1063
all 1064
all 1065
all 1066
imp 258 564
all 1068
= 59 822
imp 1070 89
all 1071
imp 1072 89
imp 1073 510
imp 510 1073
imp 1075 89
imp 1074 1076
imp 1077 89
imp 1069 1078
all 1079
all 1080
all 1081
imp 563 259
imp 258 1083
all 1084
imp 1073 258
imp 258 1073
imp 1087 89
imp 1086 1088
imp 1089 89
imp 1085 1090
all 1091
all 1092
all 1093
= 250 127
imp 1095 89
all 1096
imp 1097 89
imp 260 630
imp 563 1099
all 1100
imp 1101 89
imp 1098 1102
imp 1103 89
imp 334 89
imp 338 89
imp 1063 89
imp 1106 1107
imp 1105 1108
imp 1104 1109
all 1110
all 1111
all 1112
* 127 127
+ 1114 470
= 59 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 564
all 1120
imp 1069 1121
all 1122
all 1123
imp 1105 338
imp 1063 1125
imp 1125 1063
imp 1127 89
imp 1126 1128
imp 1129 89
imp 1104 1130
all 1131
all 1132
all 1133
imp 554 1069
all 1135
all 1136
imp 1073 259
imp 1119 1138
all 1139
imp 554 1140
all 1141
all 1142
hyp
* 142 142
+ 1145 470
= 59 1146
imp 1147 89
all 1148
imp 1149 89
imp 1150 1083
all 1151
imp 1085 1152
spec 1123 5 1144
spec 1153 1 1154
mp 1069 1155 1144
intro 1156
mp 1122 1144 1157
imp 563 552
all 1159
= 59 161
imp 1161 89
all 1162
imp 1163 89
imp 1164 259
imp 1150 1165
all 1166
imp 1160 1167
spec 1142 5 1144
spec 1168 1 1169
mp 554 1170 1144
intro 1171
mp 1141 1158 1172
intro 1173
gen 1174
gen 1175
intro 1176
imp 1073 89
imp 1119 1178
imp 267 1179
all 1180
+ 1145 1114
= 59 1182
imp 1183 89
all 1184
imp 1185 89
imp 1186 494
imp 267 1187
all 1188
imp 1186 552
all 1190
imp 1189 1191
* 1 1
+ 365 1193
spec 556 1194 1144
spec 1192 59 1195
imp 511 258
spec 558 1 1144
mp 267 1198 1144
imp 1186 564
all 1200
* 719 719
+ 1202 1145
= 59 1203
imp 1204 89
all 1205
imp 1206 89
imp 1207 1083
all 1208
imp 1209 1200
* 1000 1000
+ 1211 1202
= 59 1212
imp 1213 89
all 1214
imp 1215 89
imp 1216 564
all 1217
imp 1207 552
imp 1218 1219
all 1220
+ 470 365
spec 569 1222 1144
spec 1221 5 1223
spec 1210 1 1224
+ 365 470
= 1 1115
+ 1114 1
+ 1 1114
= 1228 1229
spec 15 470 1144
spec 1230 365 1231
refl 1222
law 1233
subst 1227 1222 1226 1232 1234
spec 1153 17 1154
mp 566 1236 1144
subst 1085 1226 1222 1235 1237
mp 1201 1225 1238
mp 1119 1239 1144
mp 258 1240 1144
mp 259 1199 1241
intro 1242
mp 511 1144 1144
mp 258 1243 1244
mp 89 1144 1245
intro 1246
imp 1186 1083
all 1248
imp 793 259
imp 1207 1250
all 1251
imp 1252 1248
spec 1221 17 1223
spec 1253 1 1254
imp 510 1083
all 1256
imp 258 1250
all 1258
+ 1202 470
= 59 1260
imp 1261 89
all 1262
imp 1263 89
imp 1264 1250
all 1265
imp 1259 1266
spec 1123 17 1144
spec 1267 5 1268
imp 793 552
all 1270
imp 1271 1259
spec 1136 17 1144
spec 1272 5 1273
mp 566 1274 1144
mp 1257 1269 1275
mp 1249 1255 1276
mp 1119 1277 1144
mp 510 1278 1144
mp 259 1199 1279
mp 89 1144 1280
intro 1281
mp 511 1247 1282
intro 1283
dne 1284
intro 1285
imp 1073 1197
imp 1197 1073
imp 1288 89
imp 1287 1289
= 70 753
imp 1291 89
all 1292
imp 1293 89
= 70 142
imp 1295 89
all 1296
imp 1297 89
imp 1298 89
imp 1299 291
imp 1294 1300
imp 1300 1294
imp 1302 89
imp 1301 1303
imp 1304 89
imp 521 1305
spec 1133 1 1144
spec 1132 17 1307
spec 1306 5 1308
mp 267 1309 1144
mp 1287 1144 1144
intro 1311
intro 1312
mp 1290 1310 1313
intro 1314
dne 1315
mp 1073 1316 1144
mp 1197 1286 1317
intro 1318
intro 1319
intro 1320
gen 1321
mp 1181 1196 1322
intro 1323
gen 1324
gen 1325
mp 1143 1177 1326
intro 1327
spec 565 1 1144
mp 510 1329 1144
mp 258 1330 1144
intro 1331
intro 1332
gen 1333
intro 1334
gen 1335
gen 1336
mp 1137 1328 1337
intro 1338
imp 1063 338
imp 338 1063
imp 1341 89
imp 1340 1342
imp 1164 258
imp 258 1164
imp 1345 89
imp 1344 1346
imp 1347 89
imp 1259 1348
all 1349
spec 1093 5 1144
spec 1350 1 1351
spec 1091 17 1352
= 1 142
imp 260 1354
imp 793 1355
= 250 142
imp 1357 89
all 1358
imp 1359 89
all 1356
imp 1361 89
imp 1360 1362
mp 1361 1144 1144
intro 1364
intro 1365
mp 1363 1144 1366
intro 1367
dne 1368
spec 1356 1 1369
mp 563 1370 1144
mp 260 1371 1144
subst 563 1 127 1372 1144
mp 780 1144 1373
intro 1374
dne 1375
intro 1376
intro 1377
gen 1378
mp 566 1353 1379
mp 1340 1144 1144
intro 1381
intro 1382
mp 1343 1380 1383
intro 1384
dne 1385
mp 1063 1386 1144
intro 1387
intro 1388
mp 1126 1144 1389
= 755 5
imp 1391 89
all 1392
imp 1393 89
= 1 69
* 1 17
= 70 1396
spec 66 5 1144
spec 1397 1 1398
refl 59
law 1400
subst 1395 59 64 1399 1401
= 755 17
imp 1403 89
all 1404
imp 1405 89
= 755 69
imp 1407 89
all 1408
imp 1409 89
imp 1406 1410
= 722 17
imp 1412 89
all 1413
imp 1414 89
= 722 69
imp 1416 89
all 1417
imp 1418 89
imp 1415 1419
all 1420
spec 1066 17 1144
spec 1421 1 1422
spec 1411 5 1423
mp 1105 1144 1144
mp 338 1424 1425
subst 1394 64 59 1402 1426
mp 1063 1144 1427
intro 1428
= 755 163
imp 1430 89
all 1431
imp 1432 89
imp 780 1433
spec 1421 5 1422
spec 1434 1 1435
mp 334 1436 1144
mp 1063 1144 1437
intro 1438
mp 1105 1429 1439
intro 1440
dne 1441
intro 1442
mp 1127 1390 1443
intro 1444
intro 1445
gen 1446
gen 1447
gen 1448
mp 1134 1339 1449
intro 1450
imp 1119 511
imp 267 1452
all 1453
spec 1192 5 1195
= 59 470
imp 1456 89
all 1457
imp 1458 89
= 70 127
imp 1460 89
all 1461
imp 1462 89
imp 1463 89
imp 291 89
= 70 163
imp 1466 89
all 1467
imp 1468 89
imp 1469 89
imp 1465 1470
imp 1464 1471
imp 521 1472
spec 1112 1 1144
spec 1111 5 1474
spec 1473 5 1475
mp 267 1476 1144
mp 494 1477 1144
mp 494 1478 1144
= 59 1114
imp 1480 89
all 1481
imp 1482 89
= 70 1145
imp 1484 89
all 1485
imp 1486 89
+ 1145 5
= 70 1488
imp 1489 89
all 1490
imp 1491 89
imp 1492 291
imp 1487 1493
spec 700 1 1144
spec 699 470 1495
spec 1494 365 1496
imp 1298 1294
spec 1066 1 1144
spec 1065 17 1499
spec 1498 17 1500
mp 510 1501 1144
mp 1483 1497 1502
mp 1119 1503 1144
mp 1459 1479 1504
intro 1505
imp 563 1250
all 1507
imp 1508 1256
imp 793 564
all 1510
imp 1511 1159
all 1512
spec 569 5 1144
spec 1513 17 1514
spec 1509 1 1515
mp 1257 1516 1144
mp 258 1517 1144
mp 510 1518 1144
mp 259 1199 1519
intro 1520
mp 494 1506 1521
intro 1522
intro 1523
intro 1524
gen 1525
mp 1454 1455 1526
intro 1527
gen 1528
gen 1529
mp 1124 1451 1530
intro 1531
mp 338 1144 1387
intro 1533
intro 1534
intro 1535
intro 1536
gen 1537
gen 1538
gen 1539
mp 1113 1532 1540
intro 1541
imp 1028 258
imp 258 1028
imp 1544 89
imp 1543 1545
* 127 142
= 59 1547
imp 1548 89
all 1549
imp 1550 89
imp 1551 510
imp 510 1551
imp 1553 89
imp 1552 1554
imp 1555 89
imp 1259 1556
imp 1164 563
imp 563 1164
imp 1559 89
imp 1558 1560
imp 1561 89
imp 1069 1562
all 1563
spec 1081 5 1144
spec 1564 17 1565
spec 1557 1 1566
mp 1085 1567 1144
mp 1543 1144 1144
intro 1569
intro 1570
mp 1546 1568 1571
intro 1572
dne 1573
* 5 17
* 1 127
= 330 1576
spec 66 17 1144
spec 1577 5 1578
subst 291 69 1575 1579 1144
mp 1028 1574 1580
intro 1581
mp 1086 1144 1582
= 1 822
refl 69
law 1585
subst 1584 69 1575 1579 1586
imp 1463 1469
spec 1065 5 1499
spec 1588 17 1589
mp 258 1590 1144
subst 291 1575 69 1587 1591
intro 1592
mp 1087 1583 1593
intro 1594
intro 1595
gen 1596
gen 1597
gen 1598
mp 1094 1542 1599
intro 1600
* 17 51
spec 53 17 1144
= 59 163
imp 1604 89
all 1605
imp 1606 89
imp 510 1047
imp 258 1608
all 1609
imp 1610 89
imp 1043 1611
imp 1612 89
imp 1613 89
imp 97 1614
imp 1615 89
= 55 127
imp 1617 89
all 1618
imp 1619 89
imp 563 1047
imp 510 1621
all 1622
imp 1623 89
imp 1620 1624
imp 1625 89
imp 1626 89
imp 1043 1627
imp 1628 89
= 59 874
imp 1630 89
all 1631
imp 1632 89
* 142 51
= 59 1634
imp 1635 89
all 1636
imp 1637 89
imp 1633 1638
imp 1164 1639
imp 1629 1640
= 55 142
imp 1642 89
all 1643
imp 1644 89
imp 793 1047
imp 563 1646
all 1647
imp 1648 89
imp 1645 1649
imp 1650 89
imp 1651 89
imp 1620 1652
imp 1653 89
= 59 1602
imp 1655 89
all 1656
imp 1657 89
imp 1023 1658
imp 1028 1659
imp 1654 1660
all 1661
imp 1004 563
imp 793 1663
all 1664
imp 1665 89
imp 995 1666
imp 1667 89
imp 1668 89
imp 999 1669
imp 1670 89
imp 1018 1028
imp 1023 1672
imp 1671 1673
all 1674
all 1675
spec 1035 1 1144
spec 1034 5 1677
spec 1676 51 1678
spec 1662 17 1679
spec 1641 1 1680
spec 1058 1 1144
spec 1057 5 1682
mp 1069 1683 1144
mp 1616 1681 1684
= 1396 70
spec 1605 17 1144
= 1 163
spec 1577 1 1578
refl 70
law 1690
subst 1688 70 1396 1689 1691
mp 1686 1687 1692
intro 1693
mp 1607 1685 1694
mp 1073 1695 1144
subst 291 1602 17 1603 1696
intro 1697
mp 1074 1144 1698
spec 1498 5 1500
mp 510 1700 1144
intro 1701
mp 1075 1699 1702
intro 1703
intro 1704
gen 1705
gen 1706
gen 1707
mp 1082 1601 1708
intro 1709
= 755 822
imp 1711 89
all 1712
imp 1713 89
* 127 64
= 1715 69
spec 1712 64 1144
* 142 1575
= 1718 1
* 330 5
* 753 17
= 1721 1396
refl 1720
law 1723
subst 1722 330 17 1144 1724
= 1 1721
* 753 1
* 142 59
= 1727 1728
* 720 1
* 719 59
= 1730 1731
all 1732
spec 86 127 1144
spec 1733 1 1734
spec 1729 5 1735
subst 1726 1720 1715 1736 1724
subst 1719 1720 69 1725 1737
mp 1716 1717 1738
intro 1739
mp 1714 1144 1740
intro 1741
gen 1742
mp 333 1144 1743
intro 1744
dne 1745
intro 1746
gen 1747
gen 1748
gen 1749
mp 1067 1710 1750
intro 1751
spec 97 5 1144
mp 1043 1144 1753
spec 97 1 1144
mp 97 1144 1755
spec 1038 1 1144
spec 1037 51 1757
mp 259 1758 1331
intro 1759
intro 1760
gen 1761
mp 1050 1756 1762
intro 1763
mp 1053 1754 1764
intro 1765
intro 1766
gen 1767
gen 1768
mp 1059 1752 1769
intro 1770
spec 92 5 1144
subst 338 5 1 1144 1772
intro 1773
gen 1774
gen 1775
mp 1039 1771 1776
intro 1777
* 127 1000
= 59 1779
imp 1780 89
all 1781
imp 1782 89
* 127 719
= 59 1784
imp 1785 89
all 1786
imp 1787 89
v n7
* 142 1789
= 59 1790
imp 1791 89
all 1792
imp 1793 89
* 142 1000
= 59 1795
imp 1796 89
all 1797
imp 1798 89
imp 1799 258
imp 1794 1800
all 1801
imp 1802 89
imp 1788 1803
imp 1804 89
imp 1805 89
imp 1783 1806
imp 1807 89
imp 1808 89
all 1809
v n8
* 719 1811
= 59 1812
imp 1813 89
all 1814
imp 1815 89
imp 1816 671
all 1817
imp 1818 89
imp 258 1819
imp 1820 89
imp 1821 89
imp 1794 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
* 5 127
* 5 142
spec 975 1829 1144
spec 1827 1828 1830
= 70 1547
imp 1832 89
all 1833
imp 1834 89
= 330 1784
imp 1836 89
all 1837
imp 1838 89
= 330 1779
imp 1840 89
all 1841
imp 1842 89
mp 1805 1144 1144
intro 1844
intro 1845
mp 1807 1144 1846
intro 1847
dne 1848
mp 1802 1144 1144
intro 1850
intro 1851
mp 1804 1849 1852
intro 1853
dne 1854
spec 1801 17 1855
= 1014 1014
spec 1841 719 1144
refl 1014
law 1859
mp 1857 1858 1860
intro 1861
mp 1843 1856 1862
= 1019 1019
spec 1837 142 1144
refl 1019
law 1866
mp 1864 1865 1867
intro 1868
mp 1839 1863 1869
* 142 719
= 330 1871
imp 1872 89
all 1873
imp 1874 89
= 70 1871
imp 1876 89
all 1877
imp 1878 89
imp 338 1394
imp 780 1880
= 722 5
imp 1882 89
all 1883
imp 1884 89
imp 291 1885
imp 1415 1886
all 1887
spec 342 17 1144
spec 1888 5 1889
spec 1881 1547 1890
= 330 1795
imp 1892 89
all 1893
imp 1894 89
= 330 1790
imp 1896 89
all 1897
imp 1898 89
* 719 1789
= 59 1900
imp 1901 89
all 1902
imp 1903 89
imp 1904 510
imp 1816 1905
= 70 1795
imp 1907 89
all 1908
imp 1909 89
all 1906
imp 1911 89
imp 1910 1912
= 70 1790
imp 1914 89
all 1915
imp 1916 89
imp 1913 89
imp 1918 89
imp 1917 1919
mp 1918 1144 1144
intro 1921
intro 1922
mp 1920 1144 1923
intro 1924
dne 1925
mp 1911 1144 1144
intro 1927
intro 1928
mp 1913 1926 1929
intro 1930
dne 1931
spec 1906 17 1932
mp 1899 1933 1144
mp 1895 1934 1144
mp 334 1891 1935
* 719 1000
= 59 1937
imp 1938 89
all 1939
imp 1940 89
* 719 17
* 1942 1
= 1943 720
imp 1944 89
all 1945
imp 1946 89
imp 291 1947
* 1000 17
* 1949 1
* 1000 5
= 1950 1951
imp 1952 89
all 1953
imp 1954 89
imp 291 1955
all 1956
spec 984 127 1144
spec 1957 1 1958
spec 1948 142 1959
= 59 1789
imp 1961 89
all 1962
imp 1963 89
= 59 1811
imp 1965 89
all 1966
imp 1967 89
imp 1964 1004
imp 1968 1969
= 722 1000
imp 1971 89
all 1972
imp 1973 89
all 1970
imp 1975 89
imp 1974 1976
= 722 1789
imp 1978 89
all 1979
imp 1980 89
imp 1977 89
imp 1982 89
imp 1981 1983
mp 1982 1144 1144
intro 1985
intro 1986
mp 1984 1144 1987
intro 1988
dne 1989
mp 1975 1144 1144
intro 1991
intro 1992
mp 1977 1990 1993
intro 1994
dne 1995
spec 1970 1 1996
= 1727 1790
imp 1998 89
all 1999
imp 2000 89
imp 927 89
= 142 0
imp 2003 89
imp 1947 291
imp 2004 2005
= 719 0
imp 2007 89
imp 1955 291
imp 2008 2009
all 2010
spec 990 127 1144
spec 2011 1 2012
spec 2006 1000 2013
mp 2002 2014 1144
= 1 753
refl 330
law 2017
subst 2016 330 5 1144 2018
mp 1917 1144 1144
intro 2020
intro 2021
mp 1920 1144 2022
intro 2023
dne 2024
subst 1816 5 330 2019 2025
mp 2001 2015 2026
mp 1964 1997 2027
= 1727 1795
imp 2029 89
all 2030
imp 2031 89
spec 2006 719 2013
mp 2002 2033 1144
mp 1910 1144 1144
intro 2035
intro 2036
mp 1913 1926 2037
intro 2038
dne 2039
subst 1904 5 330 2019 2040
mp 2032 2034 2041
mp 1004 2028 2042
mp 793 1960 2043
subst 1941 330 5 1144 2044
mp 1879 1936 2045
mp 1875 1144 2046
intro 2047
gen 2048
mp 337 1870 2049
intro 2050
dne 2051
mp 1835 1144 2052
intro 2053
gen 2054
mp 1810 1831 2055
intro 2056
dne 2057
mp 1028 1144 2058
intro 2059
= 1 1024
= 1576 0
refl 5
law 2063
subst 515 5 0 1144 2064
spec 49 17 1144
subst 2062 0 5 2065 2066
refl 1575
law 2068
subst 2061 1575 0 2067 2069
spec 102 1 1144
subst 291 0 1575 2070 2071
mp 1028 1144 2072
intro 2073
mp 293 2060 2074
intro 2075
dne 2076
intro 2077
intro 2078
intro 2079
gen 2080
gen 2081
gen 2082
gen 2083
gen 2084
mp 1036 1778 2085
intro 2086
spec 332 1 1144
= 142 208
imp 2089 89
all 2090
spec 213 127 1144
mp 2002 2092 1144
= 163 17
* 163 208
= 2095 235
* 161 208
* 127 208
= 2097 2098
= 161 127
imp 2099 2100
* 719 127
* 2102 208
= 2103 236
= 2102 5
imp 2104 2105
all 2106
spec 244 163 1144
spec 2107 17 2108
spec 2101 1 2109
* 161 1
= 2111 330
* 161 719
= 2113 1
* 874 5
* 719 142
* 2116 17
= 2117 1
* 1 719
= 722 2119
spec 66 142 1144
spec 2120 17 2121
subst 2118 161 1019 2122 1144
* 5 1547
= 1 2117
* 1547 5
* 1871 17
= 2127 1
* 127 1829
* 142 1014
= 2130 1
* 1828 142
* 1019 1
* 17 755
= 2133 2134
* 163 1
* 127 59
= 2136 2137
all 2138
spec 86 5 1144
spec 2139 127 2140
spec 2135 142 2141
* 163 142
= 2113 2119
* 1 142
= 755 2145
spec 66 127 1144
spec 2146 5 2147
refl 2143
law 2149
subst 2144 163 1828 2148 2150
= 1 2113
* 142 70
= 2111 2153
spec 1733 5 1734
spec 2154 142 2155
subst 2152 2143 2129 2156 2150
subst 2131 2143 2132 2151 2157
subst 2131 2132 2124 2142 2158
* 127 753
* 142 1942
= 2161 755
spec 2120 5 2121
refl 2160
law 2164
subst 2162 753 1829 2163 2165
* 1871 1
* 142 722
= 2167 2168
spec 1733 142 1734
spec 2169 5 2170
subst 2128 2160 2129 2166 2171
subst 2128 2129 2124 2159 2172
= 2117 1396
spec 2120 127 2121
refl 2115
law 2176
subst 2174 874 1547 2175 2177
subst 2118 2126 2124 2173 2178
subst 2125 2115 2124 2179 2177
subst 2114 2132 2124 2142 2151
subst 2114 2124 2115 2180 2181
subst 2114 2115 1019 2123 2182
subst 2112 142 208 1144 2183
mp 2096 2110 2184
mp 2094 1144 2185
intro 2186
gen 2187
mp 2091 2093 2188
intro 2189
dne 2190
mp 288 2088 2191
intro 2192
mp 334 1144 2193
intro 2194
gen 2195
mp 980 1144 2196
intro 2197
dne 2198
intro 2199
intro 2200
gen 2201
gen 2202
gen 2203
mp 991 2087 2204
intro 2205
* 874 1
= 2207 161
imp 2208 89
all 2209
imp 2210 89
spec 2209 1 1144
= 2115 1
* 127 70
* 142 163
= 2215 755
refl 2214
law 2217
subst 2216 70 5 1144 2218
* 1 1024
= 1 2215
= 2215 1
* 127 1396
* 142 1828
= 2224 1
* 1 822
* 5 874
= 2227 59
spec 2146 17 2147
refl 2226
law 2230
subst 2228 822 1024 2229 2231
* 1576 17
* 1829 1
* 5 755
= 2234 2235
spec 86 1 1144
spec 85 127 2237
spec 2236 17 2238
* 330 17
* 753 127
= 2241 1576
spec 2146 1 2147
refl 2240
law 2244
subst 2242 330 1576 2243 2245
= 1 2241
spec 1729 17 1735
subst 2247 2240 2223 2248 2245
subst 2225 2240 2233 2246 2249
subst 2225 2233 2226 2239 2250
subst 2225 2226 2220 2232 2251
subst 2216 70 1396 1689 2218
subst 2222 2223 2220 2252 2253
subst 2221 2214 2220 2254 2218
* 1024 1
= 2126 1
* 17 1576
= 2129 1
* 1396 127
* 1828 1
* 5 330
= 2261 2262
spec 85 17 2237
spec 2263 127 2264
* 70 127
= 2143 2145
refl 2266
law 2268
subst 2267 70 1396 1689 2269
= 1 2143
all 1729
spec 86 17 1144
spec 2272 1 2273
spec 2138 127 2274
subst 2271 2266 2258 2275 2269
subst 2259 2266 2260 2270 2276
subst 2259 2260 2220 2265 2277
* 17 330
= 2160 330
refl 2279
law 2281
subst 2280 330 1576 2243 2282
* 1547 1
* 127 755
= 2284 2285
spec 2272 127 2273
spec 2286 1 2287
subst 2257 2279 2258 2283 2288
subst 2257 2258 2220 2278 2289
= 2115 64
refl 977
law 2292
subst 2291 822 1024 2229 2293
subst 2213 2256 2220 2290 2294
subst 2213 2220 2214 2255 2295
subst 2213 2214 163 2219 2296
mp 978 2212 2297
intro 2298
mp 2211 1144 2299
intro 2300
gen 2301
mp 290 1144 2302
intro 2303
dne 2304
intro 2305
gen 2306
gen 2307
gen 2308
mp 985 2206 2309
intro 2310
= 25 17
imp 2312 89
all 2313
imp 2314 89
= 128 127
imp 2316 89
all 2317
imp 2318 89
imp 793 671
all 2320
imp 2321 89
imp 258 2322
imp 2323 89
imp 2324 89
imp 563 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
imp 2319 2330
= 25 142
imp 2332 89
all 2333
imp 2334 89
imp 2335 970
all 2336
spec 973 5 1144
spec 2337 5 2338
spec 2331 1 2339
spec 107 5 1144
mp 2315 2340 2341
gen 2342
gen 2343
mp 976 2311 2344
intro 2345
= 25 394
imp 2347 89
all 2348
imp 2349 89
imp 2350 970
all 2351
all 2352
imp 973 2353
all 2354
= 25 0
imp 2356 89
all 2357
imp 2358 89
imp 2359 970
all 2360
all 2361
ind 973
imp 510 576
all 2364
imp 2365 89
imp 92 2366
imp 2367 89
imp 2368 89
imp 258 2369
imp 2370 89
spec 968 1 1144
= 70 17
imp 2373 89
all 2374
imp 2375 89
imp 510 510
imp 258 2377
all 2378
imp 2379 89
imp 2376 2380
imp 2381 89
imp 2382 89
imp 291 2383
imp 2384 89
spec 574 5 1144
mp 2359 2386 1144
subst 515 5 0 2387 2064
spec 584 1 1144
subst 2385 0 5 2388 2389
mp 2371 2372 2390
intro 2391
intro 2392
gen 2393
gen 2394
mp 2362 2363 2395
imp 629 261
= 636 17
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
imp 614 2402
imp 2403 89
imp 635 2404
imp 2405 89
imp 2397 2406
imp 2407 89
imp 2408 89
all 2409
spec 669 1 1144
spec 668 5 2411
imp 957 89
all 2413
imp 2414 89
imp 810 89
all 2416
= 8 142
imp 2418 89
all 2419
imp 2420 89
= 25 719
imp 2422 89
all 2423
imp 2424 89
imp 2425 970
= 25 1000
imp 2427 89
all 2428
imp 2429 89
imp 2430 970
all 2431
spec 2432 1 1144
spec 2426 17 2433
= 7 434
imp 2435 89
all 2436
imp 2437 89
spec 247 1 1144
spec 246 127 2439
= 128 434
imp 2441 89
all 2442
imp 2443 89
= 143 5
imp 2445 89
all 2446
imp 2447 89
imp 2448 201
imp 937 2449
= 480 17
imp 2451 89
all 2452
imp 2453 89
= 480 5
imp 2455 89
all 2456
imp 2457 89
imp 123 2458
imp 2454 2459
all 2460
spec 140 208 1144
spec 2461 17 2462
spec 2450 394 2463
mp 2405 1144 1144
intro 2465
intro 2466
mp 2407 1144 2467
intro 2468
dne 2469
= 0 17
imp 2471 89
= 2 127
imp 2473 89
all 2474
imp 2475 89
= 0 1
imp 2477 89
imp 2478 302
imp 112 2479
spec 225 0 1144
spec 2480 17 2481
spec 112 17 1144
mp 2476 2482 2483
refl 0
law 2485
subst 206 0 17 1144 2486
mp 629 1144 2487
intro 2488
mp 2472 2484 2489
mp 635 2470 2490
mp 614 1144 1144
intro 2492
intro 2493
mp 2403 2491 2494
intro 2495
dne 2496
mp 614 2464 2497
mp 2444 2498 1144
mp 2438 2440 2499
mp 2421 2434 2500
imp 1004 794
all 2502
imp 2503 89
imp 563 2504
imp 2505 89
imp 2506 89
imp 793 2507
imp 2508 89
imp 2509 89
all 2510
imp 2511 89
spec 2510 1 1144
= 17 127
imp 2003 2514
= 298 719
imp 2516 89
all 2517
imp 2518 89
+ 722 127
= 2520 142
imp 2521 89
all 2522
imp 2523 89
imp 2524 89
imp 873 2525
imp 2526 89
imp 2519 2527
imp 2528 89
imp 2515 2529
imp 2530 89
imp 1004 258
imp 563 2532
all 2533
imp 2534 89
imp 793 2535
imp 2536 89
imp 2537 89
imp 510 2538
imp 2539 89
imp 2540 2509
imp 2531 2541
= 5 142
imp 2007 2543
= 298 1000
imp 2545 89
all 2546
imp 2547 89
= 184 1000
imp 2549 89
all 2550
imp 2551 89
* 1000 1
+ 2553 17
= 2554 719
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
imp 2552 2559
imp 2560 89
imp 2548 2561
imp 2562 89
imp 2544 2563
imp 2564 89
imp 1964 258
imp 510 2566
all 2567
imp 2568 89
imp 1004 2569
imp 2570 89
imp 2571 89
imp 258 2572
imp 2573 89
imp 1964 2532
all 2575
imp 2576 89
imp 793 2577
imp 2578 89
imp 2579 89
imp 1004 2580
imp 2581 89
imp 2574 2582
imp 2565 2583
all 2584
= 1000 0
imp 2586 928
= 298 1789
imp 2588 89
all 2589
imp 2590 89
= 184 1789
imp 2592 89
all 2593
imp 2594 89
* 1789 1
+ 2596 17
= 2597 127
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
imp 2595 2602
imp 2603 89
imp 2591 2604
imp 2605 89
imp 2587 2606
imp 2607 89
imp 1968 258
imp 510 2609
all 2610
imp 2611 89
imp 1964 2612
imp 2613 89
imp 2614 89
imp 258 2615
imp 2616 89
imp 1968 680
all 2618
imp 2619 89
imp 510 2620
imp 2621 89
imp 2622 89
imp 1964 2623
imp 2624 89
imp 2617 2625
imp 2608 2626
all 2627
all 2628
spec 962 127 1144
spec 2629 17 2630
spec 2585 5 2631
spec 2542 1 2632
mp 949 2633 1144
mp 810 2634 1144
mp 957 2513 2635
intro 2636
mp 2512 1144 2637
intro 2638
gen 2639
mp 2417 2501 2640
intro 2641
dne 2642
mp 2415 1144 2643
intro 2644
gen 2645
mp 2410 2412 2646
intro 2647
dne 2648
mp 970 1144 2649
intro 2650
subst 2385 0 5 2065 2389
mp 2371 2372 2652
intro 2653
mp 970 1144 2654
intro 2655
mp 293 2651 2656
intro 2657
dne 2658
intro 2659
gen 2660
gen 2661
intro 2662
gen 2663
mp 2355 2396 2664
mp 974 2346 2665
intro 2666
imp 793 2532
all 2668
imp 2669 89
imp 793 2670
imp 2671 89
imp 2672 89
imp 563 2673
imp 2674 89
imp 2675 2509
imp 1004 671
all 2677
imp 2678 89
imp 258 2679
imp 2680 89
imp 2681 89
imp 793 2682
imp 2683 89
imp 510 2532
all 2685
imp 2686 89
imp 793 2687
imp 2688 89
imp 2689 89
imp 258 2690
imp 2691 89
imp 2684 2692
all 2693
spec 691 17 1144
spec 2694 127 2695
spec 2676 1 2696
+ 142 722
= 731 2698
imp 2699 89
all 2700
imp 2701 89
imp 2702 89
all 2703
imp 2704 89
+ 142 1951
+ 719 2553
= 2706 2707
imp 2708 89
all 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
imp 2540 2675
imp 2714 2715
* 1789 5
+ 719 2717
+ 127 2596
= 2718 2719
imp 2720 89
all 2721
imp 2722 89
imp 2723 89
all 2724
imp 2725 89
imp 793 2566
all 2727
imp 2728 89
imp 1004 2729
imp 2730 89
imp 2731 89
imp 563 2732
imp 2733 89
imp 2734 2574
imp 2726 2735
all 2736
* 1811 5
+ 142 2738
* 1811 1
+ 127 2740
= 2739 2741
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
imp 563 2609
all 2749
imp 2750 89
imp 1964 2751
imp 2752 89
imp 2753 89
imp 510 2754
imp 2755 89
imp 2756 2617
imp 2748 2757
all 2758
all 2759
spec 815 127 1144
spec 2760 5 2761
spec 2737 17 2762
spec 2716 1 2763
imp 2003 630
+ 722 5
= 2766 142
imp 2767 89
all 2768
imp 2769 89
imp 2770 89
imp 883 2771
imp 2772 89
imp 2519 2773
imp 2774 89
imp 2765 2775
imp 2776 89
+ 17 1951
= 2778 2707
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
imp 2777 2785
imp 292 1354
= 654 719
imp 2788 89
all 2789
imp 2790 89
imp 2791 89
imp 317 2792
imp 2793 89
imp 443 2794
imp 2795 89
imp 2787 2796
imp 2797 89
+ 1000 330
= 707 2799
imp 2800 89
all 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
imp 2798 2806
all 2807
spec 925 17 1144
spec 2808 127 2809
spec 2786 5 2810
mp 949 2811 1144
mp 2705 2764 2812
mp 810 2813 1144
mp 802 2697 2814
intro 2815
intro 2816
gen 2817
gen 2818
gen 2819
gen 2820
mp 963 2667 2821
intro 2822
imp 629 206
+ 163 1
= 2825 142
imp 2826 89
imp 821 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
imp 635 2832
imp 2833 89
imp 2824 2834
imp 2835 89
imp 2836 89
all 2837
= 615 719
imp 2839 89
imp 614 2840
imp 2841 89
imp 2842 89
all 2843
imp 2844 89
imp 443 2845
imp 2846 89
imp 840 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
spec 848 17 1144
spec 2852 5 2853
+ 719 755
= 754 2855
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
spec 2860 1 1144
+ 5 70
* 17 0
+ 127 2865
= 2864 2866
spec 917 0 1144
= 707 1
+ 163 17
= 2870 1
* 127 0
+ 142 2872
= 1 2873
= 2873 1
+ 127 0
add0 127
law 2877
= 2873 143
mul0 17
law 2880
refl 2866
law 2882
subst 2879 2865 0 2881 2883
subst 2875 2876 127 2878 2884
subst 2874 2866 127 2885 2883
= 5 127
imp 629 2887
= 184 127
imp 2889 89
all 2890
imp 2891 89
+ 330 17
= 2893 142
imp 2894 89
all 2895
imp 2896 89
imp 2897 89
imp 2892 2898
imp 2899 89
imp 635 2900
imp 2901 89
imp 2888 2902
imp 2903 89
imp 927 292
= 162 719
imp 2906 89
imp 883 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
imp 933 2912
imp 2913 89
imp 2905 2914
imp 2915 89
imp 927 1354
+ 755 5
= 2918 719
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
imp 821 2923
imp 2924 89
imp 933 2925
imp 2926 89
imp 2917 2927
imp 2928 89
imp 2929 2826
imp 2916 2930
imp 2003 292
= 7 1000
imp 2933 89
all 2934
imp 2935 89
+ 1942 1
= 2937 1000
imp 2938 89
imp 2936 2939
imp 2940 89
imp 2941 89
all 2942
imp 2943 89
imp 2519 2944
imp 2945 89
imp 2932 2946
imp 2947 89
= 1 719
imp 2003 2949
= 2766 1000
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
imp 883 2955
imp 2956 89
imp 2519 2957
imp 2958 89
imp 2950 2959
imp 2960 89
imp 2961 885
imp 2948 2962
all 2963
= 823 1789
imp 2965 89
imp 821 2966
imp 2967 89
imp 2968 89
all 2969
imp 2970 89
imp 635 2971
imp 2972 89
imp 817 2973
imp 2974 89
= 1 1000
imp 629 2976
= 636 1789
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
imp 614 2982
imp 2983 89
imp 635 2984
imp 2985 89
imp 2977 2986
imp 2987 89
= 615 1000
imp 2988 2989
imp 2975 2990
all 2991
all 2992
spec 913 127 1144
spec 2993 17 2994
spec 2964 1 2995
spec 2931 5 2996
mp 2836 2997 1144
mp 2904 2998 1144
subst 2871 127 2866 2886 2999
+ 1396 5
= 1 2870
= 2870 42
refl 654
law 3004
subst 3003 70 1396 1689 3005
subst 3002 654 3001 3006 3005
+ 5 1396
= 25 42
spec 15 5 1144
spec 3009 1396 3010
= 707 25
refl 2864
law 3013
subst 3012 70 1396 1689 3014
subst 2869 3008 3001 3011 3015
subst 2869 3001 654 3007 3016
subst 2869 654 2866 3000 3017
mp 2867 2868 3018
intro 3019
mp 919 2863 3020
intro 3021
mp 2862 1144 3022
intro 3023
gen 3024
mp 2838 2854 3025
intro 3026
dne 3027
intro 3028
gen 3029
gen 3030
gen 3031
mp 926 2823 3032
intro 3033
imp 927 629
+ 874 1
= 3036 719
imp 3037 89
imp 883 3038
imp 3039 89
imp 3040 89
all 3041
imp 3042 89
imp 933 3043
imp 3044 89
imp 3035 3045
imp 3046 89
imp 2929 827
imp 3047 3048
imp 933 3049
imp 2961 888
imp 2948 3051
imp 2519 3052
all 3053
imp 2989 89
imp 614 3055
imp 3056 89
imp 2988 3057
imp 2975 3058
imp 635 3059
all 3060
all 3061
spec 907 127 1144
spec 3062 17 3063
spec 3054 5 3064
spec 3050 1 3065
mp 635 3066 2490
mp 834 3067 1144
mp 647 3068 1144
mp 616 1144 1144
intro 3070
intro 3071
mp 618 3069 3072
intro 3073
dne 3074
mp 616 1144 3075
intro 3076
+ 822 5
= 3078 1
mp 631 1144 1144
intro 3080
intro 3081
mp 646 1144 3082
intro 3083
dne 3084
mp 629 3085 1144
spec 3 1 1144
= 3078 13
= 822 1
* 0 5
spec 49 5 1144
= 822 1396
subst 3092 17 0 1144 1586
subst 3089 3090 0 3091 3093
refl 615
law 3095
subst 3088 69 0 3094 3096
subst 3079 2 1 3087 3097
subst 3079 1 127 3086 3098
mp 616 1144 3099
intro 3100
mp 986 3077 3101
intro 3102
dne 3103
intro 3104
intro 3105
gen 3106
gen 3107
gen 3108
gen 3109
mp 914 3034 3110
intro 3111
mp 831 1144 1144
intro 3113
intro 3114
mp 833 1144 3115
intro 3116
dne 3117
mp 635 3118 1144
= 3078 142
imp 3120 89
imp 937 3121
imp 3122 89
= 938 719
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
imp 937 3128
imp 3129 89
imp 873 3125
imp 3131 89
+ 2116 1
= 3133 1000
imp 3134 89
imp 2936 3135
imp 3136 89
= 127 1
imp 928 89
imp 3138 3139
= 184 719
imp 3141 89
all 3142
imp 3143 89
+ 874 5
= 3145 719
imp 3146 89
imp 3144 3147
imp 3148 89
= 480 1000
imp 3150 89
all 3151
imp 3152 89
+ 2116 17
= 3154 1000
imp 3155 89
imp 3153 3156
imp 3157 89
+ 720 1
= 3159 1000
imp 3160 89
imp 2936 3161
imp 3162 89
= 142 5
imp 3164 891
imp 3165 89
imp 3163 3166
imp 3158 3167
= 435 1789
imp 3169 89
all 3170
imp 3171 89
* 1000 719
+ 3173 127
= 3174 1789
imp 3175 89
imp 3172 3176
imp 3177 89
= 7 1789
imp 3179 89
all 3180
imp 3181 89
+ 1951 1
= 3183 1789
imp 3184 89
imp 3182 3185
imp 3186 89
= 719 5
imp 3138 89
imp 3188 3189
imp 3190 89
imp 3187 3191
imp 3178 3192
all 3193
= 480 1811
imp 3195 89
all 3196
imp 3197 89
* 1789 1000
+ 3199 17
= 3200 1811
imp 3201 89
imp 3198 3202
imp 3203 89
= 7 1811
imp 3205 89
all 3206
imp 3207 89
+ 2717 1
= 3209 1811
imp 3210 89
imp 3208 3211
imp 3212 89
= 1000 5
imp 3214 891
imp 3215 89
imp 3213 3216
imp 3204 3217
all 3218
all 3219
v n9
= 480 3221
imp 3222 89
all 3223
imp 3224 89
* 1811 127
+ 3226 17
= 3227 3221
imp 3228 89
imp 3225 3229
imp 3230 89
= 7 3221
imp 3232 89
all 3233
imp 3234 89
+ 2738 1
= 3236 3221
imp 3237 89
imp 3235 3238
imp 3239 89
imp 3240 893
imp 3231 3241
all 3242
all 3243
all 3244
v n10
= 875 3246
imp 3247 89
imp 873 3248
imp 3249 89
= 884 3246
imp 3251 89
imp 883 3252
imp 3253 89
imp 3254 893
imp 3250 3255
all 3256
all 3257
all 3258
all 3259
spec 900 719 1144
spec 3260 142 3261
spec 3245 127 3262
spec 3220 5 3263
spec 3194 1 3264
spec 3168 17 3265
mp 3149 3266 1144
mp 3132 3267 1144
mp 928 1144 1144
intro 3269
intro 3270
mp 3140 3268 3271
intro 3272
dne 3273
subst 3137 5 17 3274 1144
intro 3275
mp 873 1144 1144
mp 3124 3277 1144
intro 3278
mp 3132 3276 3279
mp 879 1144 3280
intro 3281
gen 3282
mp 3126 1144 3283
intro 3284
dne 3285
intro 3286
mp 3127 1144 1144
intro 3288
intro 3289
mp 3129 1144 3290
intro 3291
dne 3292
mp 3127 3287 3293
intro 3294
mp 937 1144 1144
intro 3296
intro 3297
mp 3129 1144 3298
intro 3299
dne 3300
mp 937 3295 3301
intro 3302
imp 927 2543
imp 933 3130
imp 3305 89
imp 3304 3306
mp 3305 1144 1144
intro 3308
intro 3309
mp 3307 1144 3310
intro 3311
dne 3312
mp 933 3313 1144
mp 3130 3303 3314
intro 3315
mp 824 1144 1144
intro 3317
intro 3318
mp 826 1144 3319
intro 3320
dne 3321
mp 824 3316 3322
intro 3323
mp 821 1144 1144
intro 3325
intro 3326
mp 826 1144 3327
intro 3328
dne 3329
mp 821 3324 3330
intro 3331
mp 827 3332 1144
mp 3123 1144 3333
intro 3334
gen 3335
mp 829 3119 3336
intro 3337
dne 3338
intro 3339
intro 3340
intro 3341
gen 3342
gen 3343
gen 3344
gen 3345
mp 908 3112 3346
intro 3347
= 719 208
imp 3349 89
all 3350
spec 586 142 1144
= 298 394
imp 3353 89
all 3354
imp 3355 89
= 298 434
imp 3357 89
all 3358
imp 3359 89
= 435 5
imp 3361 89
all 3362
imp 3363 89
imp 3364 302
imp 3360 3365
imp 123 302
imp 443 3367
all 3368
spec 140 51 1144
spec 3369 183 3370
spec 3366 142 3371
imp 112 591
spec 190 0 1144
spec 3373 17 3374
mp 2476 3375 2483
mp 3356 3372 3376
intro 3277
intro 3378
mp 878 1144 3379
intro 3380
dne 3381
mp 873 3377 3382
mp 2519 3352 3383
= 142 17
imp 889 89
imp 3385 3386
imp 3387 89
= 435 6
imp 3389 89
all 3390
imp 3391 89
* 208 142
+ 3393 127
= 3394 1000
imp 3395 89
imp 3392 3396
imp 3397 89
* 208 17
+ 3399 5
= 3400 1000
imp 3401 89
imp 188 3402
imp 3403 89
= 128 719
imp 3405 89
all 3406
imp 3407 89
+ 719 1
= 3409 127
imp 3410 89
all 3411
imp 3412 89
+ 1000 1
= 3414 5
imp 3415 89
all 3416
imp 3417 89
= 8 1000
imp 3419 89
all 3420
imp 3421 89
= 719 1
imp 3422 3423
imp 3418 3424
spec 229 142 1144
spec 3425 17 3426
= 480 183
imp 3428 89
all 3429
imp 3430 89
* 6 127
+ 3432 17
= 3433 1789
+ 58 142
= 3435 1789
imp 3436 2421
imp 3434 3437
imp 3431 3438
= 435 394
imp 3440 89
all 3441
imp 3442 89
* 183 5
+ 3444 127
= 3445 1811
* 183 1
+ 3447 719
= 3448 1811
imp 3449 219
imp 3446 3450
imp 3443 3451
all 3452
+ 850 1
= 3454 434
imp 3455 89
all 3456
imp 3457 89
* 394 5
+ 3459 142
= 3460 3221
+ 597 17
= 3462 3221
imp 3463 219
imp 3461 3464
imp 3458 3465
all 3466
all 3467
= 856 3246
= 859 3246
imp 3470 219
imp 3469 3471
imp 854 3472
all 3473
all 3474
all 3475
v n11
= 856 3477
= 859 3477
imp 3479 219
imp 3478 3480
imp 854 3481
all 3482
all 3483
all 3484
all 3485
spec 868 1000 1144
spec 3486 1 3487
spec 3476 5 3488
spec 3468 127 3489
spec 3453 17 3490
spec 3439 142 3491
mp 188 3492 1144
mp 3401 3493 1144
mp 3395 3494 1144
mp 3413 3427 3495
= 3454 183
imp 3497 89
all 3498
imp 3499 89
* 6 719
+ 3501 142
= 3502 1789
+ 58 17
= 3504 1789
imp 3505 3422
imp 3503 3506
imp 3500 3507
s 1000
+ 3509 1
= 3510 394
imp 3511 89
all 3512
imp 3513 89
+ 3444 719
= 3515 1811
+ 3447 127
= 3517 1811
imp 3518 219
imp 3516 3519
imp 3514 3520
all 3521
s 1789
+ 3523 1
= 3524 434
imp 3525 89
all 3526
imp 3527 89
+ 3459 1000
= 3529 3221
imp 3530 3464
imp 3528 3531
all 3532
all 3533
spec 3476 127 3488
spec 3534 5 3535
spec 3522 142 3536
spec 3508 17 3537
mp 3392 3538 1144
mp 3395 3539 1144
mp 3401 3540 1144
mp 3408 3496 3541
mp 3385 1144 3542
+ 3393 5
= 3394 3544
+ 1 142
= 3546 42
imp 3547 3385
+ 1 719
= 3549 13
imp 3550 3188
all 3551
spec 46 127 1144
spec 3552 5 3553
spec 3548 3393 3554
= 3502 1
= 1789 1
= 3433 3504
refl 142
law 3559
subst 2949 142 17 3542 3560
refl 3400
law 3562
subst 3558 17 142 3561 3563
= 1 3433
subst 3565 3400 1000 1144 3563
subst 3557 3400 3544 3564 3566
subst 3556 1000 3544 3567 1144
mp 3545 3555 3568
mp 889 3543 3569
intro 3570
intro 3571
mp 3401 1144 1144
intro 3573
intro 3574
mp 3403 1144 3575
intro 3576
dne 3577
mp 3401 3572 3578
intro 3579
mp 188 1144 1144
intro 3581
intro 3582
mp 3403 1144 3583
intro 3584
dne 3585
mp 188 3580 3586
intro 3587
+ 1576 17
= 3589 1789
imp 3590 89
imp 2458 3591
imp 3592 89
subst 3593 719 208 1144 1144
mp 3404 3588 3594
intro 3595
mp 3395 1144 1144
intro 3597
intro 3598
mp 3397 1144 3599
intro 3600
dne 3601
mp 3395 3596 3602
intro 3603
mp 3392 1144 1144
intro 3605
intro 3606
mp 3397 1144 3607
intro 3608
dne 3609
mp 3392 3604 3610
intro 3611
= 3454 5
imp 3613 89
all 3614
imp 3615 89
+ 2119 142
= 3617 1789
imp 3618 89
imp 3616 3619
imp 3620 89
subst 3621 719 208 1144 1144
mp 3398 3612 3622
mp 3388 1144 3623
intro 3624
gen 3625
mp 3351 3384 3626
intro 3627
dne 3628
intro 3629
intro 3630
gen 3631
gen 3632
gen 3633
gen 3634
gen 3635
gen 3636
mp 901 3348 3637
intro 3638
* 850 17
+ 3640 142
s 3641
+ 3642 1
= 3643 3641
imp 3644 89
all 3645
imp 3646 89
spec 196 856 1144
* 850 5
+ 3649 127
+ 3650 1
= 3651 3641
imp 3652 89
all 3653
imp 3654 89
= 3643 3650
imp 3656 89
all 3657
imp 3658 89
* 3509 127
+ 3660 719
s 3661
+ 3662 1
* 3509 17
+ 3664 142
= 3663 3665
imp 3666 89
all 3667
imp 3668 89
+ 3665 1
= 3670 5
imp 3671 89
all 3672
imp 3673 89
= 3663 5
imp 3675 89
all 3676
imp 3677 89
imp 3674 3678
imp 3669 3679
* 3523 142
+ 3681 1000
s 3682
+ 3683 1
= 3684 17
imp 3685 89
all 3686
imp 3687 89
= 3684 5
imp 3689 89
all 3690
imp 3691 89
imp 123 3692
imp 3688 3693
all 3694
s 856
spec 140 3696 1144
spec 3695 859 3697
spec 3680 856 3698
+ 3640 850
+ 3700 1
= 3701 3650
imp 3702 89
all 3703
imp 3704 89
= 3643 3700
imp 3706 89
all 3707
imp 3708 89
+ 3660 3509
= 3663 3710
imp 3711 89
all 3712
imp 3713 89
+ 3710 1
= 3715 5
imp 3716 89
all 3717
imp 3718 89
imp 3719 3678
imp 3714 3720
+ 855 434
spec 3695 3722 3697
spec 3721 859 3723
+ 3640 434
+ 3725 1
= 3726 3700
imp 3727 89
all 3728
imp 3729 89
= 3643 3725
imp 3731 89
all 3732
imp 3733 89
+ 3660 850
= 3663 3735
imp 3736 89
all 3737
imp 3738 89
+ 3735 1
= 3740 5
imp 3741 89
all 3742
imp 3743 89
imp 3744 3678
imp 3739 3745
+ 855 394
spec 3695 3747 3697
spec 3746 3722 3748
= 3696 3747
= 3642 1
imp 3751 3678
spec 125 3696 1144
spec 3752 3747 3753
= 1 3725
addS 855 127
law 3756
refl 3747
law 3758
subst 3755 3747 3696 3757 3759
mp 3750 3754 3760
mp 3734 3749 3761
+ 3640 1
= 3763 3640
imp 3764 89
all 3765
imp 3766 89
+ 3660 1
= 3768 3660
imp 3769 89
all 3770
imp 3771 89
+ 3660 5
= 3740 3773
imp 3774 89
all 3775
imp 3776 89
imp 3616 3777
imp 3772 3778
+ 3681 1
= 3780 3681
imp 3781 89
all 3782
imp 3783 89
+ 3681 17
+ 3785 1
+ 3681 5
= 3786 3787
imp 3788 89
all 3789
imp 3790 89
imp 123 3791
imp 3784 3792
all 3793
s 1811
* 3795 719
+ 3796 1
= 3797 127
imp 3798 89
all 3799
imp 3800 89
+ 3796 17
+ 3802 1
= 3803 150
imp 3804 89
all 3805
imp 3806 89
imp 123 3807
imp 3801 3808
all 3809
all 3810
spec 159 855 1144
spec 3811 855 3812
spec 3794 394 3813
spec 3779 434 3814
spec 107 855 1144
mp 3767 3815 3816
mp 854 3817 1144
mp 3730 3762 3818
mp 3709 3724 3819
+ 3649 1
= 3821 3650
imp 3822 89
all 3823
imp 3824 89
= 3701 3649
imp 3826 89
all 3827
imp 3828 89
= 3715 3664
imp 3830 89
all 3831
imp 3832 89
+ 3664 1
= 3834 5
imp 3835 89
all 3836
imp 3837 89
imp 3838 3719
imp 3833 3839
+ 3681 3523
+ 3841 1
= 3842 17
imp 3843 89
all 3844
imp 3845 89
= 3842 5
imp 3847 89
all 3848
imp 3849 89
imp 123 3850
imp 3846 3851
all 3852
spec 140 3722 1144
spec 3853 858 3854
spec 3840 859 3855
* 850 183
+ 3857 1
= 3858 3649
imp 3859 89
all 3860
imp 3861 89
= 3701 3857
imp 3863 89
all 3864
imp 3865 89
* 3509 394
= 3715 3867
imp 3868 89
all 3869
imp 3870 89
+ 3867 1
= 3872 5
imp 3873 89
all 3874
imp 3875 89
imp 3876 3719
imp 3871 3877
* 434 6
spec 3853 3879 3854
spec 3878 858 3880
= 3722 3879
= 3700 1
imp 3883 3719
spec 125 3722 1144
spec 3884 3879 3885
= 1 3857
mulS 434 5
law 3888
refl 3879
law 3890
subst 3887 3879 3722 3889 3891
mp 3882 3886 3892
mp 3866 3881 3893
= 3454 850
imp 3895 89
all 3896
imp 3897 89
= 3510 3509
imp 3899 89
all 3900
imp 3901 89
* 3509 5
= 3872 3903
imp 3904 89
all 3905
imp 3906 89
imp 2458 3907
imp 3902 3908
= 3524 3523
imp 3910 89
all 3911
imp 3912 89
* 3523 17
+ 3914 1
* 3523 5
= 3915 3916
imp 3917 89
all 3918
imp 3919 89
imp 123 3920
imp 3913 3921
all 3922
+ 3795 1
= 3924 127
imp 3925 89
all 3926
imp 3927 89
* 3795 17
+ 3929 1
= 3930 163
imp 3931 89
all 3932
imp 3933 89
imp 123 3934
imp 3928 3935
all 3936
all 3937
spec 172 434 1144
spec 3938 434 3939
spec 3923 6 3940
spec 3909 1 3941
spec 107 434 1144
mp 3898 3942 3943
mp 201 3944 1144
mp 3862 3894 3945
mp 3829 3856 3946
= 859 859
spec 3823 17 1144
refl 859
law 3950
mp 3948 3949 3951
intro 3952
mp 3825 3947 3953
mp 3705 3820 3954
mp 3659 3699 3955
= 859 856
= 3650 1
imp 3958 3674
spec 125 859 1144
spec 3959 856 3960
= 1 3641
refl 856
law 3963
subst 3962 856 719 1144 3964
subst 3958 719 856 3965 1144
mp 3957 3961 3966
mp 3655 3956 3967
mp 3647 3648 3968
intro 3969
imp 219 89
spec 359 1 1144
spec 358 5 3972
mp 3971 3973 1144
mp 201 3970 3974
intro 3975
dne 3976
intro 3977
intro 3978
intro 3979
gen 3980
gen 3981
gen 3982
gen 3983
gen 3984
gen 3985
mp 869 3639 3986
intro 3987
= 615 142
imp 3989 89
imp 614 3990
imp 3991 89
imp 3992 89
all 3993
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
imp 302 3998
spec 627 5 1144
spec 3999 1 4000
spec 2480 1 2481
spec 112 1 1144
mp 112 4002 4003
subst 206 0 1 1144 2486
mp 206 1144 4005
intro 4006
mp 2478 4004 4007
mp 302 4001 4008
imp 2838 89
imp 927 206
imp 888 89
all 4012
imp 4013 89
imp 933 4014
imp 4015 89
imp 4011 4016
imp 4017 89
imp 4018 89
all 4019
imp 4020 89
spec 4019 5 1144
imp 827 3047
imp 888 2948
all 4024
imp 3057 2975
all 4026
all 4027
spec 838 127 1144
spec 4028 17 4029
spec 4025 5 4030
spec 4023 1 4031
mp 619 4032 1144
mp 834 4022 4033
intro 4034
mp 4021 1144 4035
intro 4036
gen 4037
mp 621 1144 4038
intro 4039
dne 4040
mp 4010 1144 4041
intro 4042
gen 4043
mp 624 4009 4044
intro 4045
dne 4046
mp 847 1144 4047
intro 4048
= 0 0
imp 206 4050
* 5 0
+ 4052 1
= 4053 17
imp 4054 89
imp 317 4055
imp 4056 89
imp 4057 89
all 4058
imp 4059 89
imp 302 4060
imp 4061 89
imp 4051 4062
imp 4063 89
spec 845 0 1144
intro 2486
mp 4051 1144 4066
imp 302 2478
spec 204 0 1144
spec 4068 1 4069
mp 302 4070 1144
refl 1
law 4072
subst 261 1 0 1144 4073
mp 2477 4071 4074
intro 4075
dne 4076
intro 4077
mp 4061 4067 4078
intro 4079
mp 4064 4065 4080
intro 4081
mp 847 1144 4082
intro 4083
mp 207 4049 4084
intro 4085
dne 4086
gen 4087
gen 4088
mp 849 3988 4089
intro 4090
spec 4068 17 4069
= 298 183
imp 4093 89
all 4094
imp 4095 89
imp 201 302
imp 4096 4097
spec 3369 208 3370
spec 4098 17 4099
spec 3373 1 3374
mp 112 4101 4003
mp 591 4100 4102
mp 618 1144 2494
intro 4104
dne 4105
mp 614 4103 4106
mp 635 4092 4107
refl 17
law 4109
subst 630 17 0 1144 4110
mp 2471 4108 4111
intro 4112
dne 4113
intro 4114
mp 817 1144 4115
spec 828 1 1144
mp 619 4117 1144
intro 4118
intro 4119
mp 831 4116 4120
intro 4121
intro 4122
gen 4123
gen 4124
gen 4125
gen 4126
mp 839 4091 4127
intro 4128
+ 127 69
+ 0 70
= 4130 4131
imp 4132 89
all 4133
imp 4134 89
imp 4135 89
all 4136
imp 4137 89
spec 717 1 1144
spec 716 5 4139
+ 142 69
= 4141 4131
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
+ 142 70
= 4130 4149
imp 4150 89
all 4151
imp 4152 89
imp 4153 89
all 4154
imp 4155 89
+ 142 163
+ 719 330
= 4157 4158
imp 4159 89
all 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
+ 719 163
+ 17 330
= 4166 4167
imp 4168 89
all 4169
imp 4170 89
imp 4171 89
all 4172
imp 4173 89
= 4157 4167
imp 4175 89
all 4176
imp 4177 89
imp 4178 89
all 4179
imp 4180 89
imp 4174 4181
imp 4165 4182
+ 719 753
= 4184 765
imp 4185 89
all 4186
imp 4187 89
imp 4188 89
all 4189
imp 4190 89
= 4184 756
imp 4192 89
all 4193
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
imp 763 4198
imp 4191 4199
all 4200
spec 751 1 1144
spec 750 5 4202
spec 4201 17 4203
spec 4183 0 4204
+ 127 70
= 4141 4206
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
= 707 4158
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
all 4218
imp 4219 89
imp 4174 4220
spec 775 1 1144
spec 774 17 4222
spec 4221 5 4223
= 70 719
imp 4225 89
all 4226
imp 4227 89
+ 719 1951
+ 17 2553
= 4229 4230
imp 4231 89
all 4232
imp 4233 89
imp 4234 89
all 4235
imp 4236 89
imp 4237 4174
imp 4228 4238
= 330 1000
imp 4240 89
all 4241
imp 4242 89
+ 127 2717
+ 17 2596
= 4244 4245
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 4252 763
imp 4243 4253
all 4254
spec 785 1 1144
spec 784 127 4256
spec 4255 17 4257
spec 4239 5 4258
mp 799 1144 1144
intro 4260
intro 4261
mp 801 1144 4262
intro 4263
dne 4264
mp 563 1144 1144
intro 4266
intro 4267
mp 798 4265 4268
intro 4269
dne 4270
mp 563 4259 4271
mp 730 4272 1144
mp 4213 4224 4273
mp 4156 4205 4274
spec 788 1 1144
spec 787 17 4276
mp 510 1144 1144
intro 4278
intro 4279
mp 801 1144 4280
intro 4281
dne 4282
mp 510 4277 4283
mp 4148 4275 4284
mp 4138 4140 4285
mp 258 1144 4286
mp 563 1144 4271
imp 1004 510
imp 793 4289
all 4290
imp 4291 89
imp 4228 4292
imp 4293 89
imp 4294 89
imp 1298 4295
mp 4294 1144 1144
intro 4297
intro 4298
mp 4296 1144 4299
intro 4300
dne 4301
mp 4291 1144 1144
intro 4303
intro 4304
mp 4293 4302 4305
intro 4306
dne 4307
spec 4290 1 4308
+ 719 69
= 4310 4131
imp 4311 89
all 4312
imp 4313 89
imp 4314 89
all 4315
imp 4316 89
spec 716 127 4139
= 4310 4149
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
all 4323
imp 4324 89
+ 1000 163
= 4326 4158
imp 4327 89
all 4328
imp 4329 89
imp 4330 89
all 4331
imp 4332 89
= 4326 4167
imp 4334 89
all 4335
imp 4336 89
imp 4337 89
all 4338
imp 4339 89
imp 4174 4340
imp 4333 4341
+ 1789 753
= 4343 765
imp 4344 89
all 4345
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
= 4343 756
imp 4351 89
all 4352
imp 4353 89
imp 4354 89
all 4355
imp 4356 89
imp 763 4357
imp 4350 4358
all 4359
spec 750 127 4202
spec 4360 17 4361
spec 4342 0 4362
+ 719 70
= 4141 4364
imp 4365 89
all 4366
imp 4367 89
imp 4368 89
all 4369
imp 4370 89
spec 4221 127 4223
= 70 1000
imp 4373 89
all 4374
imp 4375 89
= 2718 4245
imp 4377 89
all 4378
imp 4379 89
imp 4380 89
all 4381
imp 4382 89
imp 4383 4174
imp 4376 4384
= 330 1789
imp 4386 89
all 4387
imp 4388 89
+ 127 2738
+ 17 2740
= 4390 4391
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
imp 4398 763
imp 4389 4399
all 4400
spec 784 142 4256
spec 4401 17 4402
spec 4385 127 4403
mp 793 4404 1144
+ 142 2553
= 4229 4406
imp 4407 89
all 4408
imp 4409 89
imp 4410 89
all 4411
imp 4412 89
+ 1000 2717
= 4414 4245
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
+ 17 2717
+ 1000 2596
= 4422 4423
imp 4424 89
all 4425
imp 4426 89
imp 4427 89
all 4428
imp 4429 89
imp 4421 4430
+ 17 2738
= 4432 2741
imp 4433 89
all 4434
imp 4435 89
imp 4436 89
all 4437
imp 4438 89
imp 4398 4439
all 4440
spec 775 142 1144
spec 4441 127 4442
spec 4431 17 4443
mp 4413 4444 1144
mp 2714 4405 4445
mp 4371 4372 4446
mp 4325 4363 4447
mp 510 4277 1144
mp 4148 4448 4449
mp 4317 4318 4450
mp 563 4309 4451
mp 793 4452 1144
intro 4453
intro 4454
gen 4455
mp 804 4288 4456
intro 4457
mp 807 4287 4458
intro 4459
intro 4460
intro 4461
gen 4462
gen 4463
gen 4464
gen 4465
mp 816 4129 4466
intro 4467
+ 0 755
= 754 4469
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
all 4474
imp 4475 89
+ 17 2872
= 4477 708
imp 4478 89
all 4479
imp 4480 89
spec 4474 0 1144
+ 5 2865
= 4483 4131
spec 4479 1 1144
= 4477 1
= 163 1
+ 0 163
= 1 4488
= 4488 1
+ 0 1396
spec 3 1396 1144
= 4488 2
refl 4131
law 4494
subst 4493 70 1396 1689 4495
subst 4490 4491 1396 4492 4496
subst 4489 4131 1396 4497 4495
subst 4487 1396 4131 4498 1689
subst 1688 70 5 1144 1691
subst 890 70 4131 4499 4500
+ 5 0
add0 5
law 4503
= 4477 25
refl 4483
law 4506
subst 4505 2865 0 2881 4507
subst 4486 4502 5 4504 4508
subst 4486 5 4131 4501 4509
mp 4484 4485 4510
intro 4511
mp 4481 4482 4512
intro 4513
mp 4476 1144 4514
intro 4515
gen 4516
mp 290 1144 4517
intro 4518
dne 4519
intro 4520
gen 4521
gen 4522
mp 789 4468 4523
intro 4524
+ 127 2553
= 2706 4526
imp 4527 89
all 4528
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
+ 142 2596
= 2718 4534
imp 4535 89
all 4536
imp 4537 89
imp 4538 89
all 4539
imp 4540 89
+ 1000 2738
+ 719 2740
= 4542 4543
imp 4544 89
all 4545
imp 4546 89
imp 4547 89
all 4548
imp 4549 89
* 1789 822
+ 719 4551
= 4552 4534
imp 4553 89
all 4554
imp 4555 89
spec 4548 69 1144
* 1000 69
+ 142 4558
* 1000 70
+ 127 4560
= 4559 4561
spec 4554 70 1144
= 4552 1
* 1949 5
+ 142 4565
* 1789 127
* 4567 17
+ 719 4568
= 4569 1
+ 719 1949
= 4571 1
= 2706 1
+ 127 1950
* 4567 5
+ 142 4575
= 4576 1
* 17 1000
* 1 4578
+ 4579 127
* 1789 163
+ 142 4581
= 1 4582
= 4582 1
+ 127 4579
= 143 3546
spec 15 127 1144
spec 4586 4579 4587
= 4582 143
= 4581 1
* 1000 1396
* 1789 1828
= 4592 1
* 1 1949
* 5 4567
= 4595 59
* 1 1789
= 2596 4597
spec 66 1000 1144
spec 4598 17 4599
refl 4594
law 4601
subst 4596 1949 4578 4600 4602
* 1 1000
* 4604 17
* 5 1789
* 4606 1
* 5 2596
= 4607 4608
spec 85 1000 2237
spec 4609 17 4610
* 2553 17
* 2717 127
= 4613 1576
spec 4598 1 4599
refl 4612
law 4616
subst 4614 2553 4604 4615 4617
= 1 4613
* 2717 1
* 1789 59
= 4620 4621
* 2738 1
* 1811 59
= 4623 4624
all 4625
spec 86 1000 1144
spec 4626 1 4627
spec 4622 17 4628
subst 4619 4612 4591 4629 4617
subst 4593 4612 4605 4618 4630
subst 4593 4605 4594 4611 4631
subst 4593 4594 4579 4603 4632
= 4581 2596
refl 4560
law 4635
subst 4634 70 1396 1689 4636
subst 4590 4591 4579 4633 4637
refl 4561
law 4639
subst 4589 4560 4579 4638 4640
subst 4584 4585 4580 4588 4641
subst 4583 4561 4580 4642 4640
= 4576 143
= 4575 1
* 4578 1
* 127 1789
* 4647 5
= 4648 1
* 17 4604
* 127 4606
= 4651 1
* 1396 1000
spec 2263 1000 2264
* 70 1000
* 163 1789
= 4656 4597
refl 4655
law 4658
subst 4657 70 1396 1689 4659
= 1 4656
spec 2138 1000 2274
subst 4661 4655 4650 4662 4659
subst 4652 4655 4653 4660 4663
subst 4652 4653 4579 4654 4664
* 17 2553
* 127 2717
= 4667 330
refl 4666
law 4669
subst 4668 2553 4604 4615 4670
* 4647 1
* 127 2596
= 4672 4673
spec 2272 1000 2273
spec 4674 1 4675
subst 4649 4666 4650 4671 4676
subst 4649 4650 4579 4665 4677
= 4575 64
refl 1950
law 4680
subst 4679 1949 4578 4600 4681
subst 4645 4646 4579 4678 4682
refl 4574
law 4684
subst 4644 1950 4579 4683 4685
subst 4577 4585 4580 4588 4686
subst 4577 4580 4561 4643 4687
+ 142 64
= 2706 4689
= 1 4567
refl 1949
law 4692
subst 4691 1949 719 1144 4693
refl 723
law 4695
subst 4690 719 1949 4694 4696
subst 4573 4574 4561 4688 4697
subst 4572 723 4561 4698 1144
+ 719 1396
= 4569 4700
refl 4566
law 4702
subst 4701 1949 719 1144 4703
subst 4570 721 4561 4699 4704
* 5 4578
+ 4706 142
= 1 4569
+ 142 4706
= 3409 3549
spec 15 142 1144
spec 4710 4706 4711
= 4569 3409
= 4568 1
* 4578 5
* 4647 17
= 4716 1
* 5 1000
* 17 4718
* 17 1789
* 127 4720
= 4721 1
* 1575 1000
= 2256 2279
spec 2139 17 2140
spec 4724 1000 4725
* 69 1000
* 822 1789
= 4728 4597
refl 4727
law 4730
subst 4729 69 1575 1579 4731
= 1 4728
= 977 2214
spec 2272 5 2273
spec 4734 1000 4735
subst 4733 4727 4719 4736 4731
subst 4722 4727 4723 4732 4737
subst 4722 4723 4706 4726 4738
* 17 1951
* 1789 17
* 127 4741
= 4742 330
spec 4598 5 4599
refl 4740
law 4745
subst 4743 1951 4718 4744 4746
spec 4674 5 4675
subst 4717 4740 4719 4747 4748
subst 4717 4719 4706 4739 4749
= 4568 1396
refl 4565
law 4752
subst 4751 1949 4578 4600 4753
subst 4714 4715 4706 4750 4754
subst 4713 4565 4706 4755 4703
subst 4570 4709 4707 4712 4756
subst 4708 4566 4707 4757 4703
= 4552 3409
= 4551 1
* 1000 1575
* 1789 1024
= 4762 1
* 5 1949
* 17 4567
= 4765 70
refl 4764
law 4767
subst 4766 1949 4578 4600 4768
* 4718 17
* 4720 1
* 17 2596
= 4771 4772
spec 2139 1000 2140
spec 4773 17 4774
* 1951 17
* 4741 127
= 4777 1576
refl 4776
law 4779
subst 4778 1951 4718 4744 4780
= 1 4777
* 4741 1
* 1789 70
= 4783 4784
spec 4626 5 4627
spec 4785 17 4786
subst 4782 4776 4761 4787 4780
subst 4763 4776 4770 4781 4788
subst 4763 4770 4764 4775 4789
subst 4763 4764 4706 4769 4790
= 4551 2596
refl 4558
law 4793
subst 4792 69 1575 1579 4794
subst 4760 4761 4706 4791 4795
refl 4559
law 4797
subst 4759 4558 4706 4796 4798
subst 4564 4709 4707 4712 4799
subst 4564 4707 4566 4758 4800
subst 4564 4566 4561 4705 4801
mp 4562 4563 4802
intro 4803
mp 4556 4557 4804
intro 4805
mp 4550 1144 4806
intro 4807
gen 4808
mp 726 1144 4809
intro 4810
dne 4811
mp 4541 1144 4812
intro 4813
gen 4814
mp 729 1144 4815
intro 4816
dne 4817
mp 4533 1144 4818
intro 4819
gen 4820
mp 779 1144 4821
intro 4822
dne 4823
intro 4824
intro 4825
gen 4826
gen 4827
gen 4828
gen 4829
mp 786 4525 4830
intro 4831
spec 2712 1 1144
= 756 754
spec 2700 5 1144
+ 142 1942
= 1 4836
refl 754
law 4838
subst 4837 754 756 1144 4839
mp 4834 4835 4840
intro 4841
mp 2702 4833 4842
intro 4843
mp 2714 1144 4844
intro 4845
gen 4846
mp 759 1144 4847
intro 4848
dne 4849
mp 2705 1144 4850
intro 4851
gen 4852
mp 762 1144 4853
intro 4854
dne 4855
intro 4856
gen 4857
gen 4858
gen 4859
mp 776 4832 4860
intro 4861
= 4229 4526
imp 4863 89
all 4864
imp 4865 89
imp 4866 89
all 4867
imp 4868 89
= 4414 4534
imp 4870 89
all 4871
imp 4872 89
imp 4873 89
all 4874
imp 4875 89
+ 1789 2738
= 4877 4543
imp 4878 89
all 4879
imp 4880 89
imp 4881 89
all 4882
imp 4883 89
* 3221 5
+ 1811 4885
* 3221 1
+ 1000 4887
= 4886 4888
imp 4889 89
all 4890
imp 4891 89
imp 4892 89
all 4893
imp 4894 89
* 1811 148
+ 1789 4896
= 4897 4543
imp 4898 89
all 4899
imp 4900 89
spec 4893 150 1144
* 1789 150
+ 1000 4903
* 1789 25
+ 142 4905
= 4904 4906
spec 4899 25 1144
= 4897 1
+ 1000 4567
+ 4910 2717
* 1811 142
+ 1789 4912
* 1811 17
+ 4913 4914
= 4915 1
+ 719 4741
+ 4917 2717
+ 1000 3226
+ 4919 4914
= 4920 1
+ 2718 4741
+ 1000 4914
+ 4923 3226
= 4924 1
+ 4534 4741
+ 719 2738
+ 4927 3226
= 4928 1
+ 4720 142
+ 4597 4930
* 1811 150
+ 719 4932
= 1 4933
= 4933 1
+ 4597 4720
+ 142 4936
* 5 1811
* 127 1811
+ 4938 4939
+ 719 4940
= 4941 1
+ 142 4720
+ 4597 4943
+ 719 4939
+ 4938 4945
+ 4938 1
= 4946 4947
spec 4710 4720 4711
refl 4944
law 4950
subst 4948 4943 4930 4949 4951
+ 719 4947
+ 4938 3409
= 4953 4954
+ 1000 8
+ 5 3414
= 4956 4957
all 4958
spec 34 142 1144
spec 4959 4597 4960
spec 4955 4720 4961
subst 4942 4944 4931 4952 4962
= 4933 3409
= 4932 1
* 1789 42
+ 5 127
* 1811 4967
= 4968 1
+ 2596 4741
+ 2738 3226
= 4971 1
+ 4597 4741
+ 4938 3226
= 4974 4947
* 1 1811
= 2740 4976
spec 66 1789 1144
spec 4977 17 4978
refl 4973
law 4980
subst 4975 4741 4720 4979 4981
+ 1 3226
= 4971 4983
spec 4977 1 4978
refl 4970
law 4986
subst 4984 2596 4597 4985 4987
subst 4972 4973 4936 4982 4988
* 1811 8
+ 2738 2740
= 4990 4991
* 3221 8
+ 4885 4887
= 4993 4994
all 4995
spec 74 1789 1144
spec 4996 1 4997
spec 4992 17 4998
subst 4969 4970 4936 4989 4999
= 4932 2740
+ 1 127
= 128 5002
spec 15 17 1144
spec 5003 1 5004
refl 4905
law 5006
subst 5001 25 42 5005 5007
subst 4965 4966 4936 5000 5008
refl 4906
law 5010
subst 4964 4905 4936 5009 5011
subst 4935 4937 4931 4963 5012
subst 4934 4906 4931 5013 5011
+ 4597 142
+ 5015 4720
+ 4938 719
+ 5017 4939
= 5018 1
+ 5017 1
= 5020 4954
* 17 3221
+ 5022 5
+ 5023 1
+ 5022 8
= 5024 5025
all 5026
spec 23 4597 1144
spec 5027 142 5028
spec 5021 4720 5029
subst 5019 4944 4931 4952 5030
+ 5015 4741
+ 5017 3226
= 5033 5020
refl 5032
law 5035
subst 5034 4741 4720 4979 5036
= 4928 4983
= 4927 1
+ 142 4597
spec 4710 4597 4711
= 4927 3409
refl 4534
law 5043
subst 5042 2596 4597 4985 5044
subst 5039 5040 5015 5041 5045
refl 4926
law 5047
subst 5038 4534 5015 5046 5048
subst 4929 5032 5016 5037 5049
subst 4929 5016 4931 5031 5050
subst 4929 4931 4906 5014 5051
= 4924 4983
refl 4922
law 5054
subst 5053 2718 4534 1144 5055
subst 4925 4926 4906 5052 5056
+ 4720 719
+ 4606 5058
= 1 4924
+ 4606 719
+ 5061 4720
* 17 1811
+ 5063 1000
+ 5064 4939
= 5065 1
+ 719 4720
+ 4606 5067
+ 1000 4939
+ 5063 5069
+ 5063 1
= 5070 5071
+ 1 1000
= 3414 5073
spec 15 719 1144
spec 5074 4720 5075
refl 5068
law 5077
subst 5072 5067 5058 5076 5078
+ 5064 1
+ 5063 3414
= 5080 5081
* 127 3221
+ 5083 5
+ 5084 1
+ 5083 8
= 5085 5086
all 5087
spec 23 4606 1144
spec 5088 719 5089
spec 5082 4720 5090
subst 5066 5068 5059 5079 5091
+ 5061 4741
+ 5064 3226
= 5094 5080
refl 5093
law 5096
subst 5095 4741 4720 4979 5097
= 4923 1
+ 719 4606
spec 5074 4606 5075
= 4923 3414
spec 4977 5 4978
refl 2718
law 5104
subst 5102 2717 4606 5103 5105
subst 5099 5100 5061 5101 5106
subst 5053 2718 5061 5107 5055
subst 4925 5093 5062 5098 5108
subst 4925 5062 5059 5092 5109
subst 5060 4922 5059 5110 5055
+ 5058 4606
+ 4939 1000
+ 5113 5063
= 5114 1
+ 4720 5061
+ 4939 5071
+ 4939 1
+ 5063 5118
= 5117 5119
* 142 3221
+ 5121 8
+ 5121 1
+ 5 5123
= 5122 5124
all 5125
spec 34 4720 1144
spec 5126 4606 5127
spec 5120 719 5128
+ 4720 5100
+ 1000 5063
+ 4939 5131
= 5132 5118
refl 5130
law 5134
subst 5133 5100 5061 5101 5135
+ 5113 1
+ 4939 3414
= 5137 5138
+ 5121 5
+ 5140 1
= 5141 5122
all 5142
spec 23 4720 1144
spec 5143 719 5144
spec 5139 4606 5145
subst 5115 5130 5116 5136 5146
subst 5115 5116 5059 5129 5147
+ 5058 2717
+ 5113 4914
= 5150 5137
refl 5149
law 5152
subst 5151 2717 4606 5103 5153
+ 1 4914
= 4920 5155
= 4919 1
= 4919 3414
refl 4917
law 5159
subst 5158 4741 4720 4979 5160
subst 5157 5067 5058 5076 5161
refl 4918
law 5163
subst 5156 4917 5058 5162 5164
subst 4921 5149 5112 5154 5165
subst 4921 5112 5059 5148 5166
subst 4921 5059 4922 5111 5167
subst 4921 4922 4906 5057 5168
= 4915 5155
refl 4911
law 5171
subst 5170 4910 4917 1144 5172
subst 4916 4918 4906 5169 5173
+ 4647 1000
+ 4606 5175
= 1 4915
+ 5175 4606
* 142 1811
+ 5179 1789
+ 5180 5063
= 5181 1
+ 4606 1000
+ 4647 5183
+ 5179 5071
+ 5179 1
+ 5063 5186
= 5185 5187
* 719 3221
+ 5189 8
+ 5189 1
+ 5 5191
= 5190 5192
all 5193
spec 34 4647 1144
spec 5194 4606 5195
spec 5188 1000 5196
+ 1000 4606
+ 4647 5198
+ 1789 5063
+ 5179 5200
= 5201 5186
+ 1789 1
+ 1 1789
= 5203 5204
spec 15 1000 1144
spec 5205 4606 5206
refl 5199
law 5208
subst 5202 5198 5183 5207 5209
+ 5180 1
+ 5179 5203
= 5211 5212
+ 5189 5
+ 5214 1
= 5215 5190
all 5216
spec 23 4647 1144
spec 5217 1000 5218
spec 5213 4606 5219
subst 5182 5199 5184 5210 5220
subst 5182 5184 5176 5197 5221
+ 5175 2717
+ 5180 4914
= 5224 5211
refl 5223
law 5226
subst 5225 2717 4606 5103 5227
= 4913 1
+ 1000 4647
spec 5205 4647 5206
= 4913 5203
spec 4977 127 4978
refl 4910
law 5234
subst 5232 4567 4647 5233 5235
subst 5229 5230 5175 5231 5236
subst 5170 4910 5175 5237 5172
subst 4916 5223 5178 5228 5238
subst 4916 5178 5176 5222 5239
subst 5177 4911 5176 5240 5172
+ 4606 4647
+ 1000 5242
+ 5063 5179
+ 1789 5244
= 5245 1
+ 4606 5230
+ 1789 5179
+ 5063 5248
= 5249 5071
refl 5247
law 5251
subst 5250 5230 5175 5231 5252
+ 1789 5071
+ 5063 5203
= 5254 5255
+ 1811 8
+ 1811 1
+ 5 5258
= 5257 5259
all 5260
spec 34 1000 1144
spec 5261 4606 5262
spec 5256 4647 5263
subst 5246 5247 5176 5253 5264
= 4897 5203
= 4896 1
* 1789 4967
+ 17 142
* 1811 5269
= 5270 1
+ 2717 4567
+ 4914 4912
= 5273 1
+ 4606 4567
+ 5063 4912
= 5276 5071
refl 5275
law 5278
subst 5277 4567 4647 5233 5279
+ 1 4912
= 5273 5281
refl 5272
law 5283
subst 5282 2717 4606 5103 5284
subst 5274 5275 5242 5280 5285
* 1811 25
+ 4914 2740
= 5287 5288
spec 4996 5 4997
spec 5289 127 5290
subst 5271 5272 5242 5286 5291
= 4896 2740
spec 4586 5 4587
refl 4903
law 5295
subst 5293 150 4967 5294 5296
subst 5267 5268 5242 5292 5297
refl 4904
law 5299
subst 5266 4903 5242 5298 5300
subst 4909 5243 5176 5265 5301
subst 4909 5176 4911 5241 5302
subst 4909 4911 4906 5174 5303
mp 4907 4908 5304
intro 5305
mp 4901 4902 5306
intro 5307
mp 4895 1144 5308
intro 5309
gen 5310
mp 4537 1144 5311
intro 5312
dne 5313
mp 4884 1144 5314
intro 5315
gen 5316
mp 4540 1144 5317
intro 5318
dne 5319
mp 4876 1144 5320
intro 5321
gen 5322
mp 726 1144 5323
intro 5324
dne 5325
mp 4869 1144 5326
intro 5327
gen 5328
mp 729 1144 5329
intro 5330
dne 5331
intro 5332
intro 5333
gen 5334
gen 5335
gen 5336
gen 5337
mp 752 4862 5338
intro 5339
+ 127 161
= 755 5341
imp 5342 89
all 5343
imp 5344 89
= 755 161
imp 5346 89
all 5347
imp 5348 89
+ 142 5
= 722 5350
imp 5351 89
all 5352
imp 5353 89
= 722 142
imp 5355 89
all 5356
imp 5357 89
imp 5354 5358
imp 1885 5359
= 2553 5
imp 5361 89
all 5362
imp 5363 89
= 2553 18
imp 5365 89
all 5366
imp 5367 89
= 2553 17
imp 5369 89
all 5370
imp 5371 89
imp 5368 5372
imp 5364 5373
all 5374
spec 705 127 1144
spec 5375 17 5376
spec 5360 163 5377
= 163 163
spec 5347 5 1144
refl 163
law 5381
mp 5379 5380 5382
intro 5383
mp 5349 5378 5384
= 330 707
spec 5343 1 1144
= 753 1
= 1 5341
refl 707
law 5390
subst 5389 707 708 1144 5391
+ 0 753
= 1 5393
= 5393 1
+ 0 1576
spec 3 1576 1144
= 5393 2
refl 708
law 5399
subst 5398 330 1576 2243 5400
subst 5395 5396 1576 5397 5401
subst 5394 708 1576 5402 5400
subst 5388 1576 708 5403 2243
subst 5388 708 707 5392 5404
mp 5386 5387 5405
intro 5406
mp 5345 5385 5407
mp 780 1144 5408
intro 5409
gen 5410
mp 711 1144 5411
intro 5412
dne 5413
mp 334 1144 5414
intro 5415
gen 5416
mp 714 1144 5417
intro 5418
dne 5419
intro 5420
gen 5421
gen 5422
mp 718 5340 5423
intro 5424
+ 5 17
= 330 5426
imp 5427 89
all 5428
imp 5429 89
= 755 18
imp 5431 89
all 5432
imp 5433 89
imp 5434 1394
imp 1406 5435
= 722 18
imp 5437 89
all 5438
imp 5439 89
imp 5440 1885
imp 1415 5441
all 5442
spec 700 17 1144
spec 5443 1 5444
spec 5436 5 5445
mp 338 5446 1144
spec 3009 1 3010
subst 1394 8 13 5448 1144
mp 5430 5447 5449
intro 5450
intro 5451
gen 5452
gen 5453
gen 5454
mp 706 5425 5455
intro 5456
+ 127 17
= 755 5458
imp 5459 89
all 5460
= 722 127
imp 5462 89
all 5463
imp 5464 89
+ 142 127
+ 5466 1
= 5467 142
imp 5468 89
all 5469
imp 5470 89
spec 102 142 1144
subst 5364 0 17 4111 5472
intro 5473
= 128 0
imp 5475 89
all 5476
imp 5477 89
spec 574 17 1144
+ 127 142
+ 5480 1
+ 0 142
= 5481 5482
imp 5483 89
all 5484
imp 5485 89
+ 5350 1
+ 0 5
= 5487 5488
imp 5489 89
all 5490
imp 5491 89
= 143 0
imp 5493 89
all 5494
imp 5495 89
imp 5492 5496
+ 719 5
+ 5498 1
= 5499 18
imp 5500 89
all 5501
imp 5502 89
= 3409 17
imp 5504 89
all 5505
imp 5506 89
imp 5503 5507
all 5508
spec 181 17 1144
spec 5509 0 5510
spec 5497 127 5511
= 5467 5482
imp 5513 89
all 5514
imp 5515 89
= 5481 5466
imp 5517 89
all 5518
imp 5519 89
+ 142 719
+ 5521 1
+ 719 142
= 5522 5523
imp 5524 89
all 5525
imp 5526 89
+ 5523 1
= 5528 5
imp 5529 89
all 5530
imp 5531 89
= 5522 5
imp 5533 89
all 5534
imp 5535 89
imp 5532 5536
imp 5527 5537
+ 0 127
+ 719 1000
+ 5540 1
= 5541 17
imp 5542 89
all 5543
imp 5544 89
= 5541 5
imp 5546 89
all 5547
imp 5548 89
imp 123 5549
imp 5545 5550
all 5551
+ 17 127
spec 140 5553 1144
spec 5552 5458 5554
spec 5538 5539 5555
= 5553 5458
= 5480 1
imp 5558 5536
spec 125 5553 1144
spec 5559 5458 5560
= 1 5466
spec 4586 17 4587
refl 5458
law 5564
subst 5562 5458 5553 5563 5565
mp 5557 5561 5566
mp 5520 5556 5567
= 143 5482
imp 5569 89
all 5570
imp 5571 89
= 5528 719
imp 5573 89
all 5574
imp 5575 89
= 3409 5
imp 5577 89
all 5578
imp 5579 89
imp 5580 5532
imp 5576 5581
+ 1000 719
+ 5583 1
= 5584 17
imp 5585 89
all 5586
imp 5587 89
= 5584 5
imp 5589 89
all 5590
imp 5591 89
imp 123 5592
imp 5588 5593
all 5594
spec 140 5458 1144
spec 5595 127 5596
spec 5582 5539 5597
mp 5471 5598 1144
= 127 5539
= 142 1
imp 5601 5580
spec 125 127 1144
spec 5602 5539 5603
= 1 5482
spec 3 127 1144
refl 5539
law 5607
subst 5605 5539 127 5606 5608
mp 5600 5604 5609
mp 5572 5599 5610
mp 5516 5568 5611
mp 5486 5512 5612
mp 5478 5479 5613
mp 629 5474 5614
intro 5615
= 3159 142
imp 5617 89
all 5618
imp 5619 89
= 5467 720
imp 5621 89
all 5622
imp 5623 89
= 5528 1949
imp 5625 89
all 5626
imp 5627 89
+ 1949 1
= 5629 5
imp 5630 89
all 5631
imp 5632 89
imp 5633 5532
imp 5628 5634
spec 5595 755 5596
spec 5635 127 5636
= 5458 755
= 5466 1
imp 5639 5532
spec 125 5458 1144
spec 5640 755 5641
= 1 720
refl 755
law 5644
subst 5643 755 5458 1144 5645
mp 5638 5642 5646
mp 5624 5637 5647
= 2937 142
imp 5649 89
all 5650
imp 5651 89
= 3159 1942
imp 5653 89
all 5654
imp 5655 89
* 1000 127
= 5629 5657
imp 5658 89
all 5659
imp 5660 89
+ 5657 1
= 5662 5
imp 5663 89
all 5664
imp 5665 89
imp 5666 5633
imp 5661 5667
+ 4567 1
= 5669 17
imp 5670 89
all 5671
imp 5672 89
= 5669 5
imp 5674 89
all 5675
imp 5676 89
imp 123 5677
imp 5673 5678
all 5679
spec 140 755 1144
spec 5680 753 5681
spec 5668 127 5682
= 3409 719
imp 5684 89
all 5685
imp 5686 89
= 3414 1000
imp 5688 89
all 5689
imp 5690 89
= 5629 1951
imp 5692 89
all 5693
imp 5694 89
imp 123 5695
imp 5691 5696
= 5203 1789
imp 5698 89
all 5699
imp 5700 89
+ 4741 1
= 5702 2717
imp 5703 89
all 5704
imp 5705 89
imp 123 5706
imp 5701 5707
all 5708
= 5258 127
imp 5710 89
all 5711
imp 5712 89
+ 4914 1
= 5714 163
imp 5715 89
all 5716
imp 5717 89
imp 123 5718
imp 5713 5719
all 5720
all 5721
spec 172 142 1144
spec 5722 142 5723
spec 5709 1 5724
spec 5697 5 5725
spec 107 142 1144
mp 5687 5726 5727
imp 136 89
= 8 127
imp 5730 89
all 5731
imp 5732 89
imp 5729 5733
spec 221 5 1144
spec 5734 1 5735
mp 215 5736 1144
mp 219 5728 5737
mp 5656 5683 5738
= 753 127
= 1942 1
imp 5741 5666
spec 125 753 1144
spec 5742 127 5743
mp 5740 5744 1144
mp 5652 5739 5745
mp 5620 5648 5746
mp 5471 5616 5747
mp 5465 1144 5748
intro 5749
= 2553 142
imp 5751 89
all 5752
imp 5753 89
spec 5752 1 1144
= 2698 5466
+ 1 1951
= 5757 3546
= 1951 142
imp 5758 5759
+ 1 4741
= 5761 13
= 4741 5
imp 5762 5763
all 5764
spec 46 722 1144
spec 5765 127 5766
spec 5760 142 5767
= 4229 1
+ 1942 722
+ 5657 1951
= 5771 1
* 719 25
* 1000 150
= 5774 1
= 5774 2553
refl 5773
law 5777
subst 5776 25 5 1144 5778
subst 5775 720 5466 1144 5779
= 1 5774
* 1000 128
+ 5657 2553
= 5782 5783
* 1789 8
+ 2717 2596
= 5785 5786
all 5787
spec 74 719 1144
spec 5788 17 5789
spec 5784 1 5790
subst 5781 5773 5770 5791 5778
subst 5772 5773 5466 5780 5792
= 4229 5757
= 1 5657
refl 1942
law 5796
subst 5795 1942 142 1144 5797
refl 2698
law 5799
subst 5794 142 1942 5798 5800
subst 5769 5770 5466 5793 5801
mp 5756 5768 5802
mp 5462 5755 5803
intro 5804
mp 5754 1144 5805
intro 5806
gen 5807
mp 122 1144 5808
intro 5809
dne 5810
mp 5465 1144 5811
intro 5812
mp 215 5750 5813
intro 5814
dne 5815
mp 5465 1144 5816
intro 5817
gen 5818
mp 5461 1144 5819
intro 5820
dne 5821
mp 1406 1144 5822
intro 5823
gen 5824
mp 333 1144 5825
intro 5826
dne 5827
intro 5828
intro 5829
gen 5830
gen 5831
gen 5832
mp 701 5457 5833
intro 5834
mp 676 1144 1144
intro 5836
intro 5837
mp 678 1144 5838
intro 5839
dne 5840
mp 258 1144 1144
intro 5842
intro 5843
mp 675 5841 5844
intro 5845
dne 5846
mp 258 1144 5847
mp 678 1144 4280
intro 5849
dne 5850
mp 510 1144 5851
imp 563 510
imp 793 5853
all 5854
imp 5855 89
imp 1463 5856
imp 5857 89
imp 5858 89
imp 1298 5859
mp 5858 1144 1144
intro 5861
intro 5862
mp 5860 1144 5863
intro 5864
dne 5865
mp 5855 1144 1144
intro 5867
intro 5868
mp 5857 5866 5869
intro 5870
dne 5871
spec 5854 1 5872
mp 563 5873 1144
mp 510 5874 1144
intro 5875
intro 5876
gen 5877
mp 682 5852 5878
intro 5879
mp 685 5848 5880
intro 5881
intro 5882
gen 5883
gen 5884
gen 5885
mp 692 5835 5886
intro 5887
imp 647 89
all 5889
imp 5890 89
imp 2929 89
all 5892
imp 5893 89
spec 5892 1 1144
imp 827 2929
imp 888 2961
all 5897
imp 3057 2988
all 5899
all 5900
spec 651 127 1144
spec 5901 17 5902
spec 5898 5 5903
spec 5896 1 5904
mp 619 5905 1144
mp 647 5895 5906
intro 5907
mp 5894 1144 5908
intro 5909
gen 5910
mp 621 1144 5911
intro 5912
dne 5913
mp 5891 1144 5914
intro 5915
gen 5916
mp 624 4009 5917
intro 5918
dne 5919
mp 668 1144 5920
intro 5921
= 5 5
imp 206 5923
+ 59 17
= 5925 17
imp 5926 89
all 5927
imp 5928 89
imp 5929 89
imp 201 5930
imp 5931 89
imp 302 5932
imp 5933 89
imp 5924 5934
imp 5935 89
spec 666 5 1144
intro 2064
mp 5924 1144 5938
mp 5933 5939 4078
intro 5940
mp 5936 5937 5941
intro 5942
mp 668 1144 5943
intro 5944
mp 207 5922 5945
intro 5946
dne 5947
gen 5948
gen 5949
mp 670 5888 5950
intro 5951
mp 631 1144 4115
mp 614 1144 4106
spec 638 5 1144
mp 618 1144 3072
intro 5956
dne 5957
mp 616 5955 5958
intro 5959
mp 640 5954 5960
intro 5961
intro 5962
mp 644 5953 5963
intro 5964
intro 5965
gen 5966
gen 5967
gen 5968
gen 5969
mp 652 5952 5970
intro 5971
spec 586 1 1144
mp 302 5973 1144
imp 2832 89
all 5975
imp 5976 89
imp 2845 89
all 5978
imp 5979 89
subst 515 5 208 1144 2064
= 7 183
imp 5982 89
all 5983
imp 5984 89
+ 3447 5
= 5986 142
imp 5987 89
all 5988
imp 5989 89
imp 5990 89
imp 5985 5991
imp 5992 89
imp 5993 89
all 5994
spec 609 1 1144
spec 608 17 5996
+ 3459 1
= 5998 719
imp 5999 89
imp 2438 6000
imp 6001 89
imp 6002 89
all 6003
imp 6004 89
imp 6005 89
all 6006
imp 6007 89
= 7 850
imp 6009 89
all 6010
imp 6011 89
+ 855 1
= 6013 1000
imp 6014 89
imp 6012 6015
imp 6016 89
imp 6017 89
all 6018
imp 6019 89
imp 6020 89
all 6021
imp 6022 89
spec 6021 1 1144
= 184 394
imp 6025 89
all 6026
imp 6027 89
imp 6028 5988
imp 6029 89
spec 6003 5 1144
mp 6028 1144 1144
mp 5987 6032 1144
intro 6033
mp 6030 6031 6034
intro 6035
mp 6005 6024 6036
intro 6037
mp 6023 1144 6038
intro 6039
gen 6040
mp 5989 1144 6041
intro 6042
dne 6043
intro 6044
mp 5990 1144 1144
intro 6046
intro 6047
mp 5992 1144 6048
intro 6049
dne 6050
mp 5990 6045 6051
intro 6052
mp 5985 1144 1144
intro 6054
intro 6055
mp 5992 1144 6056
intro 6057
dne 6058
mp 5985 6053 6059
intro 6060
mp 5993 6061 1144
mp 6008 1144 6062
intro 6063
gen 6064
mp 5995 5997 6065
intro 6066
dne 6067
subst 5980 208 5 5981 6068
mp 5977 1144 6069
intro 6070
gen 6071
mp 211 5974 6072
intro 6073
dne 6074
intro 6075
gen 6076
gen 6077
mp 628 5972 6078
intro 6079
= 598 183
imp 6081 89
all 6082
imp 6083 89
imp 6084 89
imp 596 6085
imp 6086 89
imp 6087 89
all 6088
imp 6089 89
imp 608 6090
all 6091
= 5986 0
imp 6093 89
all 6094
imp 6095 89
imp 6096 89
imp 5985 6097
imp 6098 89
imp 6099 89
all 6100
imp 6101 89
ind 608
+ 58 0
= 6104 0
imp 6105 89
all 6106
imp 6107 89
imp 6108 89
imp 591 6109
imp 6110 89
spec 6100 0 1144
spec 591 1 1144
mp 591 1144 6113
* 208 0
+ 6115 0
= 6116 0
spec 6106 0 1144
* 6 0
+ 6119 0
= 6120 1
mul0 208
law 6122
add0 6115
law 6124
subst 6121 6115 0 6123 6125
mp 6117 6118 6126
intro 6127
mp 6108 6114 6128
intro 6129
mp 6111 6112 6130
intro 6131
mp 6102 6103 6132
+ 858 5
= 6134 394
imp 6135 89
all 6136
imp 6137 89
imp 6138 89
imp 2438 6139
imp 6140 89
imp 6141 89
all 6142
imp 6143 89
mp 602 1144 1144
intro 6145
intro 6146
mp 604 1144 6147
intro 6148
dne 6149
* 850 1
+ 6151 5
= 6152 434
imp 6153 89
all 6154
imp 6155 89
imp 6156 89
imp 6012 6157
imp 6158 89
imp 6159 89
all 6160
imp 6161 89
= 6 394
imp 6163 89
s 183
+ 6165 1
= 6166 434
imp 6167 89
all 6168
imp 6169 89
+ 858 183
= 6171 394
imp 6172 89
all 6173
imp 6174 89
imp 6175 89
imp 6170 6176
imp 6177 89
spec 6160 6 1144
= 184 434
imp 6180 89
all 6181
imp 6182 89
= 183 1
imp 6184 89
= 400 5
imp 6186 89
all 6187
imp 6188 89
imp 6185 6189
imp 2458 6190
spec 225 6 1144
spec 6191 394 6192
mp 6183 6193 1144
mp 6164 6194 1144
mp 6170 1144 6195
+ 597 6
= 6197 183
spec 6173 1 1144
+ 855 183
= 6200 1
s 598
+ 855 17
s 6203
= 6204 208
refl 6202
law 6206
subst 6205 598 17 1144 6207
addS 597 5
law 6209
subst 6201 6202 183 6208 6210
mp 6198 6199 6211
intro 6212
mp 6175 6196 6213
intro 6214
mp 6178 6179 6215
intro 6216
mp 6162 1144 6217
intro 6218
+ 858 0
= 6220 394
imp 6221 89
all 6222
imp 6223 89
imp 6224 89
imp 3360 6225
imp 6226 89
spec 6160 0 1144
spec 591 127 1144
mp 3360 1144 6229
* 394 208
+ 6231 0
= 6232 183
spec 6222 208 1144
+ 3879 0
= 6235 1
+ 597 394
= 3722 1
+ 64 1
+ 64 183
= 6239 6240
= 1 434
= 1 183
refl 6
law 6244
subst 6243 6 394 1144 6245
refl 394
law 6247
subst 6242 394 6 6246 6248
+ 58 6
refl 6250
law 6251
subst 6241 6 394 6249 6252
subst 6238 6197 183 6211 6253
mulS 394 1
law 6255
add0 6231
law 6257
subst 6236 6231 6237 6256 6258
subst 6236 6237 183 6254 6259
mp 6233 6234 6260
intro 6261
mp 6224 6230 6262
intro 6263
mp 6227 6228 6264
intro 6265
mp 6162 1144 6266
intro 6267
mp 6164 6219 6268
intro 6269
dne 6270
mp 6162 1144 6271
intro 6272
gen 6273
mp 601 6150 6274
intro 6275
dne 6276
intro 6277
mp 596 1144 1144
intro 6279
intro 6280
mp 604 1144 6281
intro 6282
dne 6283
mp 596 6278 6284
mp 6144 1144 6285
intro 6286
gen 6287
mp 607 1144 6288
intro 6289
dne 6290
intro 6291
gen 6292
mp 6092 6133 6293
gen 6294
mp 610 6080 6295
intro 6296
gen 4102
mp 592 6297 6298
intro 6299
spec 213 1 1144
mp 207 6301 4076
intro 6302
gen 6303
mp 587 6300 6304
intro 6305
mp 102 1144 2071
spec 92 1 1144
mp 92 1144 6308
intro 1144
intro 6310
gen 6311
mp 578 6309 6312
intro 6313
mp 581 6307 6314
intro 6315
gen 6316
mp 585 6306 6317
intro 6318
spec 229 1 1144
spec 228 0 6320
mp 573 6321 1144
mp 112 6322 4003
intro 6323
gen 6324
mp 575 6319 6325
intro 6326
intro 1333
gen 6328
gen 6329
gen 6330
mp 570 6327 6331
intro 6332
= 51 1
imp 6334 89
imp 254 6335
spec 204 51 1144
spec 6336 1 6337
mp 254 1144 1144
intro 6339
intro 6340
mp 266 1144 6341
intro 6342
dne 6343
mp 254 6338 6344
subst 261 1 51 1144 4073
mp 6334 6345 6346
intro 6347
intro 6348
gen 6349
mp 559 6333 6350
intro 6351
spec 547 1 1144
mp 260 6353 1144
imp 563 89
imp 793 6355
imp 267 6356
spec 6357 1 1144
mp 267 6358 1144
imp 338 291
imp 1463 6360
spec 342 1 1144
spec 341 5 6362
spec 6361 127 6363
mp 258 6364 1144
mp 1298 6365 1144
mp 563 6359 6366
spec 6361 17 6363
mp 258 6368 1144
mp 1463 6369 1144
mp 510 6367 6370
intro 6371
mp 542 1144 5844
intro 6373
dne 6374
mp 258 6372 6375
intro 6376
mp 267 1144 1144
intro 6378
intro 6379
mp 542 1144 6380
intro 6381
dne 6382
mp 267 6377 6383
intro 6384
mp 543 6385 1144
mp 89 1144 6386
intro 6387
gen 6388
mp 545 6354 6389
intro 6390
dne 6391
intro 6392
dne 6393
intro 6394
intro 6395
gen 6396
intro 6397
gen 6398
gen 6399
mp 557 6352 6400
intro 6401
imp 317 547
all 6403
all 6404
= 7 6
imp 6406 89
all 6407
imp 6408 89
imp 5985 547
spec 6404 208 1144
spec 6410 1 6411
spec 107 208 1144
mp 6409 6412 6413
gen 6414
intro 6415
all 6410
imp 6404 6417
all 6418
= 7 0
imp 6420 89
all 6421
imp 6422 89
imp 6423 547
all 6424
ind 6404
spec 196 1 1144
= 184 0
imp 6428 89
all 6429
imp 6430 89
imp 112 201
imp 6431 6432
spec 2461 0 2462
spec 6433 1 6434
mp 6423 6435 1144
mp 112 6436 4003
mp 195 6427 6437
intro 6438
dne 6439
intro 6440
gen 6441
mp 6425 6426 6442
spec 328 1 1144
imp 6335 254
imp 302 6445
spec 225 51 1144
spec 6446 1 6447
mp 302 6448 4008
refl 51
law 6450
subst 259 51 1 1144 6451
mp 259 1144 6452
intro 6453
mp 6335 6449 6454
mp 254 6444 6455
mp 268 6456 1144
imp 267 511
imp 6458 89
imp 6459 89
all 6460
imp 6461 89
imp 614 547
spec 6463 1 1144
mp 317 6464 1144
mp 254 6338 1144
mp 6334 6466 6346
intro 6467
mp 260 6465 6468
imp 267 6355
imp 6470 89
imp 6471 89
all 6472
imp 6473 89
spec 6472 1 1144
mp 510 6378 6370
intro 6476
mp 6459 6475 6477
intro 6478
intro 6479
mp 258 6480 6375
intro 6481
mp 267 6482 6383
intro 6483
mp 543 6484 1144
mp 6474 1144 6485
intro 6486
gen 6487
mp 545 6469 6488
intro 6489
dne 6490
intro 6491
mp 317 1144 1144
intro 6493
intro 6494
mp 319 1144 6495
intro 6496
dne 6497
mp 317 6492 6498
intro 6499
mp 319 1144 6341
intro 6501
dne 6502
mp 254 6500 6503
intro 6504
mp 320 1144 1144
intro 6506
intro 6507
mp 322 1144 6508
intro 6509
dne 6510
mp 320 6505 6511
intro 6512
mp 322 1144 5844
intro 6514
dne 6515
mp 258 6513 6516
intro 6517
mp 323 6518 1144
mp 6462 1144 6519
intro 6520
gen 6521
mp 325 6457 6522
intro 6523
dne 6524
mp 546 1144 6525
intro 6526
imp 92 89
imp 267 6528
imp 6529 89
spec 544 1 1144
mp 92 6378 6308
intro 6532
mp 6530 6531 6533
intro 6534
mp 546 1144 6535
intro 6536
mp 268 6527 6537
intro 6538
dne 6539
mp 546 1144 6540
intro 6541
* 249 1
= 6543 5
imp 6544 89
all 6545
imp 6546 89
imp 6547 89
imp 541 6548
imp 6549 89
spec 544 249 1144
mp 541 1144 1144
spec 102 249 1144
subst 6547 0 1 4074 6553
mp 6547 6552 6554
intro 6555
mp 6550 6551 6556
intro 6557
mp 546 1144 6558
intro 6559
mp 207 6542 6560
intro 6561
dne 6562
intro 6563
intro 6564
imp 821 547
spec 6566 1 1144
imp 136 201
imp 2892 6568
spec 2461 5 2462
spec 6569 17 6570
mp 317 6571 1144
= 480 6
imp 6573 89
all 6574
imp 6575 89
imp 6576 136
spec 247 5 1144
spec 6577 17 6578
mp 6028 6579 1144
mp 967 6572 6580
mp 614 6567 6581
intro 6582
gen 6583
mp 6404 6565 6584
intro 6585
gen 6586
intro 6587
gen 6588
mp 6419 6443 6589
mp 6405 6416 6590
mp 548 6402 6591
intro 6592
= 8 51
imp 6594 89
all 6595
imp 6596 89
imp 534 89
imp 6597 6598
imp 254 6599
all 6600
s 249
+ 6602 1
* 249 249
= 6603 6604
imp 6605 89
all 6606
imp 6607 89
= 6603 368
imp 6609 89
all 6610
imp 6611 89
imp 219 6598
imp 254 6613
all 6614
imp 6615 541
imp 6612 6616
imp 530 6617
spec 525 249 1144
spec 6618 51 6619
+ 249 0
= 6621 249
spec 528 0 1144
= 6621 1
+ 51 51
= 1 6625
= 6625 1
+ 51 0
s 6628
= 6629 208
add0 51
law 6631
refl 6629
law 6633
subst 6630 6628 51 6632 6634
addS 51 0
law 6636
subst 6627 6629 249 6635 6637
refl 6625
law 6639
subst 6626 6625 249 6638 6640
refl 249
law 6642
subst 535 249 6625 6641 6643
+ 6625 0
add0 6625
law 6646
+ 1 0
= 6621 6648
refl 6621
law 6650
subst 6649 249 6625 6641 6651
subst 6624 6645 6625 6647 6652
subst 6624 6625 249 6644 6653
mp 6622 6623 6654
intro 6655
mp 530 6620 6656
+ 6602 51
= 6658 6604
spec 6606 51 1144
= 6658 1
+ 51 6625
+ 51 6662
= 1 6604
= 6604 1
* 6625 6625
= 6666 1
+ 6625 6625
+ 6625 1
+ 51 298
= 6669 6670
+ 51 5
+ 6672 1
+ 51 8
= 6673 6674
all 6675
spec 23 51 1144
spec 6676 51 6677
spec 6671 6625 6678
* 51 6625
+ 6680 6680
= 6681 1
+ 6625 6680
= 6683 6669
= 6680 1
+ 350 350
= 6686 1
+ 51 350
= 6688 298
spec 56 51 1144
refl 6688
law 6691
subst 6689 350 51 6690 6692
+ 1 350
= 6686 6694
refl 6686
law 6696
subst 6695 350 51 6690 6697
subst 6687 6688 6625 6693 6698
* 51 298
+ 350 55
= 6700 6701
* 51 8
* 51 5
+ 6704 55
= 6703 6705
all 6706
spec 74 51 1144
spec 6707 51 6708
spec 6702 51 6709
subst 6685 6686 6625 6699 6710
refl 6683
law 6712
subst 6684 6680 6625 6711 6713
+ 1 6680
= 6681 6715
refl 6681
law 6717
subst 6716 6680 6625 6711 6718
subst 6682 6683 6668 6714 6719
* 6625 1
+ 55 55
= 6721 6722
* 6672 1
+ 55 59
= 6724 6725
all 6726
spec 80 51 1144
spec 6727 51 6728
spec 6723 6625 6729
subst 6667 6681 6668 6720 6730
subst 6667 6668 6663 6679 6731
* 6625 249
= 6733 6721
refl 6733
law 6735
subst 6734 249 6625 6641 6736
* 1 249
= 6604 6738
refl 6604
law 6740
subst 6739 249 6625 6641 6741
subst 6665 6733 6666 6737 6742
subst 6665 6666 6663 6732 6743
subst 6664 6604 6663 6744 6741
+ 6662 51
= 6746 1
+ 6625 51
+ 51 6748
= 6749 298
spec 6671 51 6678
refl 6749
law 6752
subst 6750 6748 6662 6751 6753
+ 6662 1
+ 51 6669
= 6755 6756
spec 6676 6625 6677
spec 6757 51 6758
subst 6747 6749 6663 6754 6759
+ 1 51
= 6658 6761
= 6602 1
s 6625
= 1 6748
= 6748 1
s 6645
= 6767 208
refl 6767
law 6769
subst 6768 6645 6625 6647 6770
addS 6625 0
law 6772
subst 6766 6767 6764 6771 6773
refl 6748
law 6775
subst 6765 6748 6764 6774 6776
= 6602 208
refl 6602
law 6779
subst 6778 249 6625 6641 6780
subst 6763 6764 6748 6777 6781
subst 6763 6748 6662 6751 6782
refl 6658
law 6784
subst 6762 6602 6662 6783 6785
subst 6661 6746 6663 6760 6786
subst 6661 6663 6604 6745 6787
mp 6659 6660 6788
intro 6789
mp 6608 6657 6790
= 250 51
imp 6792 89
all 6793
imp 6794 89
spec 196 51 1144
imp 123 254
imp 428 6797
all 6798
spec 140 249 1144
spec 6799 1 6800
spec 6798 51 6801
mp 254 6802 1144
mp 6597 6803 1144
mp 6795 6796 6804
intro 6805
intro 6806
intro 6807
gen 6808
mp 6601 6791 6809
mp 541 6593 6810
intro 6811
= 374 142
imp 6813 89
all 6814
imp 6815 89
= 435 368
imp 6817 89
all 6818
imp 6819 89
imp 6820 89
imp 6816 6821
imp 6822 89
imp 6823 123
all 6824
imp 6825 511
imp 254 6826
all 6827
imp 6828 89
imp 428 6829
imp 6830 89
imp 521 6831
imp 6831 521
imp 6833 89
imp 6832 6834
spec 505 5 1144
mp 6833 1144 1144
intro 6837
intro 6838
mp 6835 6836 6839
intro 6840
dne 6841
mp 428 1144 1144
imp 5733 6355
imp 254 6844
spec 6845 1 1144
mp 254 6846 1144
imp 2458 89
imp 6848 5733
spec 363 5 1144
spec 6849 1 6850
imp 6823 89
all 6852
spec 416 17 1144
= 435 142
imp 6855 89
all 6856
imp 6857 89
spec 196 127 1144
* 394 394
+ 6860 1
= 6861 142
imp 6862 89
all 6863
imp 6864 89
= 435 6860
imp 6866 89
all 6867
imp 6868 89
* 434 434
= 3454 6870
imp 6871 89
all 6872
imp 6873 89
+ 6870 1
= 6875 5
imp 6876 89
all 6877
imp 6878 89
imp 6879 3616
imp 6874 6880
= 3510 17
imp 6882 89
all 6883
imp 6884 89
= 3510 5
imp 6886 89
all 6887
imp 6888 89
imp 123 6889
imp 6885 6890
all 6891
* 183 183
spec 140 394 1144
spec 6892 6893 6894
spec 6881 127 6895
mp 6869 6896 1144
= 6861 365
imp 6898 89
all 6899
imp 6900 89
= 6875 470
imp 6902 89
all 6903
imp 6904 89
= 471 5
imp 6906 89
all 6907
imp 6908 89
imp 6909 6879
imp 6905 6910
* 850 850
+ 6912 1
= 6913 17
imp 6914 89
all 6915
imp 6916 89
= 6913 5
imp 6918 89
all 6919
imp 6920 89
imp 123 6921
imp 6917 6922
all 6923
spec 140 6893 1144
spec 6924 1193 6925
spec 6911 127 6926
= 435 17
imp 6928 89
all 6929
imp 6930 89
= 6875 69
imp 6932 89
all 6933
imp 6934 89
imp 3364 6935
imp 6931 6936
= 3454 127
imp 6938 89
all 6939
imp 6940 89
= 3763 163
imp 6942 89
all 6943
imp 6944 89
imp 123 6945
imp 6941 6946
all 6947
= 3510 127
imp 6949 89
all 6950
imp 6951 89
= 3834 163
imp 6953 89
all 6954
imp 6955 89
imp 123 6956
imp 6952 6957
all 6958
all 6959
spec 172 183 1144
spec 6960 1 6961
spec 6948 183 6962
spec 6937 1 6963
imp 136 3364
imp 439 6965
= 3454 17
imp 6967 89
all 6968
imp 6969 89
imp 123 3616
imp 6970 6971
all 6972
spec 140 183 1144
spec 6973 5 6974
spec 6966 1 6975
mp 2454 6976 1144
= 374 719
imp 6978 89
all 6979
imp 6980 89
= 3454 368
imp 6982 89
all 6983
imp 6984 89
imp 6985 89
imp 6981 6986
imp 6987 89
imp 6988 136
spec 6989 1 1144
mp 6823 6990 1144
mp 123 6977 6991
mp 2458 6964 6992
mp 2458 6993 6992
mp 6901 6927 6994
mp 6816 1144 1144
intro 6996
intro 6997
mp 6822 1144 6998
intro 6999
dne 7000
mp 6816 6995 7001
mp 6865 6897 7002
mp 6858 6859 7003
mp 89 1144 7004
intro 7005
gen 7006
mp 6853 6854 7007
intro 7008
dne 7009
intro 7010
mp 361 6851 7011
mp 219 6847 7012
mp 510 7013 1144
intro 7014
intro 7015
intro 7016
gen 7017
mp 6828 6843 7018
intro 7019
mp 6831 6842 7020
intro 7021
intro 7022
intro 7023
gen 7024
gen 7025
mp 526 6812 7026
intro 7027
mp 254 1144 6344
imp 487 89
all 7030
spec 416 5 1144
imp 2458 268
imp 1098 7033
imp 338 7034
spec 432 5 1144
spec 7035 17 7036
mp 1463 7037 1144
mp 428 7038 1144
imp 201 2458
imp 3431 7040
imp 123 3364
imp 6931 7042
all 7043
spec 140 6 1144
spec 7044 208 7045
spec 7041 17 7046
imp 136 6576
spec 190 5 1144
spec 7048 1 7049
imp 6823 136
spec 7051 1 1144
mp 487 7052 1144
mp 123 7050 7053
mp 188 7047 7054
imp 6823 821
spec 468 17 1144
mp 1098 1144 1144
intro 7058
intro 7059
mp 1103 1144 7060
intro 7061
dne 7062
mp 1098 7057 7063
spec 7056 1 7064
mp 487 7065 1144
mp 614 7055 7066
mp 2892 7039 7067
mp 1104 7068 1144
mp 89 1144 7069
intro 7070
gen 7071
mp 7031 7032 7072
intro 7073
dne 7074
intro 7075
intro 7076
intro 7077
gen 7078
mp 497 7029 7079
intro 7080
intro 7081
mp 501 1144 7082
mp 254 6444 1144
mp 268 7084 1144
imp 6988 123
all 7086
imp 7087 6355
imp 254 7088
spec 7089 1 1144
spec 296 1 1144
spec 295 17 7091
= 64 17
spec 508 5 1144
= 1575 1
subst 7095 59 17 1144 1402
mp 7093 7094 7096
intro 7097
mp 510 7092 7098
= 298 249
imp 7100 89
all 7101
imp 7102 89
imp 254 302
imp 7103 7104
spec 3369 249 3370
spec 7105 17 7106
spec 117 51 1144
mp 7103 7107 7108
mp 1098 7109 1144
mp 635 4092 7110
mp 2471 7111 4111
intro 7112
mp 986 7099 7113
mp 206 7114 4005
intro 7115
mp 2478 4004 7116
mp 302 6448 7117
imp 2458 891
spec 204 5 1144
spec 7119 17 7120
mp 2892 7121 1144
spec 53 5 1144
subst 2373 51 1 6346 7123
subst 1395 59 5 7124 1401
subst 890 59 17 1144 7125
mp 928 7122 7126
intro 7127
mp 259 7128 6452
intro 7129
mp 6335 7118 7130
mp 254 7090 7131
= 471 142
imp 7133 89
all 7134
imp 7135 89
= 1228 719
imp 7137 89
all 7138
imp 7139 89
imp 7140 6989
= 471 1000
imp 7142 89
all 7143
imp 7144 89
= 374 1000
imp 7146 89
all 7147
imp 7148 89
= 3510 368
imp 7150 89
all 7151
imp 7152 89
imp 7153 89
imp 7149 7154
imp 7155 89
imp 7156 123
imp 7145 7157
all 7158
spec 491 127 1144
spec 7159 5 7160
spec 7141 1 7161
all 825
imp 7163 89
= 471 822
imp 7165 89
all 7166
imp 7167 89
= 1228 874
imp 7169 89
all 7170
imp 7171 89
= 3036 5
imp 7173 89
all 7174
imp 7175 89
= 1228 5
imp 7177 89
all 7178
imp 7179 89
imp 7176 7180
imp 7172 7181
+ 1145 1
= 7183 17
imp 7184 89
all 7185
imp 7186 89
= 7183 5
imp 7188 89
all 7189
imp 7190 89
imp 123 7191
imp 7187 7192
all 7193
spec 140 365 1144
spec 7194 69 7195
spec 7182 127 7196
= 128 142
imp 7198 89
all 7199
imp 7200 89
= 1228 753
imp 7202 89
all 7203
imp 7204 89
imp 136 7205
imp 7201 7206
= 143 719
imp 7208 89
all 7209
imp 7210 89
= 162 720
imp 7212 89
all 7213
imp 7214 89
imp 123 7215
imp 7211 7216
all 7217
= 2937 163
imp 7219 89
all 7220
imp 7221 89
imp 123 7222
imp 3413 7223
all 7224
all 7225
spec 172 5 1144
spec 7226 17 7227
spec 7218 5 7228
spec 7207 5 7229
imp 132 89
imp 2448 89
imp 7232 2421
spec 221 17 1144
spec 7233 5 7234
mp 7231 7235 1144
mp 967 7230 7236
mp 2315 7237 2341
mp 7168 7197 7238
= 69 127
imp 3089 7176
spec 125 69 1144
spec 7241 127 7242
mp 7240 7243 1144
mp 7164 7239 7244
mp 7136 7162 7245
mp 6823 7246 1144
intro 7247
gen 7248
mp 6825 7132 7249
mp 510 7250 7098
mp 89 1144 7251
intro 7252
all 7051
spec 7089 5 1144
mp 428 7255 1144
= 1228 142
imp 7257 89
all 7258
imp 7259 89
= 7183 719
imp 7261 89
all 7262
imp 7263 89
imp 6988 2448
imp 7264 7265
spec 7159 17 7160
spec 7266 1 7267
= 1228 822
imp 7269 89
all 7270
imp 7271 89
= 7183 874
imp 7273 89
all 7274
imp 7275 89
imp 7176 7191
imp 7276 7277
+ 1202 1
= 7279 17
imp 7280 89
all 7281
imp 7282 89
= 7279 5
imp 7284 89
all 7285
imp 7286 89
imp 123 7287
imp 7283 7288
all 7289
spec 140 470 1144
spec 7290 69 7291
spec 7278 127 7292
= 143 142
imp 7294 89
all 7295
imp 7296 89
= 7183 753
imp 7298 89
all 7299
imp 7300 89
imp 2448 7301
imp 7297 7302
= 2937 720
imp 7304 89
all 7305
imp 7306 89
imp 123 7307
imp 5687 7308
all 7309
= 3414 127
imp 7311 89
all 7312
imp 7313 89
= 5629 163
imp 7315 89
all 7316
imp 7317 89
imp 123 7318
imp 7314 7319
all 7320
all 7321
spec 172 17 1144
spec 7322 17 7323
spec 7310 17 7324
spec 7303 5 7325
spec 107 17 1144
mp 2319 7326 7327
mp 132 7328 1144
mp 7272 7293 7329
mp 7164 7330 7244
mp 7260 7268 7331
mp 6823 7332 1144
intro 7333
gen 7334
mp 7254 7256 7335
mp 1463 7336 1144
mp 89 1144 7337
intro 7338
mp 215 7253 7339
intro 7340
dne 7341
mp 89 1144 7342
intro 7343
gen 7344
mp 257 1144 7345
intro 7346
dne 7347
intro 7348
mp 317 7349 6498
intro 7350
mp 254 7351 6503
intro 7352
mp 320 7353 6511
intro 7354
mp 258 7355 6516
intro 7356
mp 323 7357 1144
mp 89 1144 7358
intro 7359
gen 7360
mp 325 7085 7361
intro 7362
dne 7363
intro 7364
dne 7365
intro 7366
mp 497 1144 1144
intro 7368
intro 7369
mp 499 1144 7370
intro 7371
dne 7372
mp 497 7367 7373
intro 7374
mp 499 1144 6341
intro 7376
dne 7377
mp 254 7375 7378
intro 7379
mp 500 7380 1144
intro 7381
mp 502 7083 7382
intro 7383
gen 7384
mp 506 7028 7385
intro 7386
spec 363 1 1144
spec 362 5 7388
= 480 127
imp 7390 89
all 7391
imp 7392 89
spec 196 17 1144
+ 368 1
= 7395 127
imp 7396 89
all 7397
imp 7398 89
= 435 6893
imp 7400 89
all 7401
imp 7402 89
+ 6893 1
= 7404 5
imp 7405 89
all 7406
imp 7407 89
imp 7408 3364
imp 7403 7409
* 208 208
spec 6973 7411 6974
spec 7410 17 7412
mp 484 1144 1144
intro 7414
intro 7415
mp 486 1144 7416
intro 7417
dne 7418
mp 484 7413 7419
= 7395 470
imp 7421 89
all 7422
imp 7423 89
= 7404 1114
imp 7425 89
all 7426
imp 7427 89
imp 7180 7408
imp 7428 7429
= 6861 17
imp 7431 89
all 7432
imp 7433 89
= 6861 5
imp 7435 89
all 7436
imp 7437 89
imp 123 7438
imp 7434 7439
all 7440
spec 140 7411 1144
spec 7441 365 7442
spec 7430 17 7443
= 7404 163
imp 7445 89
all 7446
imp 7447 89
imp 201 7448
imp 2892 7449
= 480 142
imp 7451 89
all 7452
imp 7453 89
* 394 17
+ 7455 1
= 7456 753
imp 7457 89
all 7458
imp 7459 89
imp 123 7460
imp 7454 7461
all 7462
* 434 17
+ 7464 1
= 7465 163
imp 7466 89
all 7467
imp 7468 89
imp 123 7469
imp 439 7470
all 7471
all 7472
spec 172 208 1144
spec 7473 5 7474
spec 7463 208 7475
spec 7450 5 7476
mp 317 7477 1144
mp 317 7478 1144
mp 7424 7444 7479
mp 475 7480 1144
mp 7399 7420 7481
mp 7393 7394 7482
intro 7483
mp 318 7389 7484
intro 7485
intro 7486
gen 7487
gen 7488
gen 7489
mp 492 7387 7490
intro 7491
imp 487 614
imp 1098 7493
spec 465 5 1144
spec 7494 1 7495
mp 428 7496 1144
mp 393 7497 1144
intro 7498
gen 7499
intro 7500
gen 7501
mp 469 7492 7502
intro 7503
imp 5729 614
spec 359 5 1144
spec 7505 1 7506
= 184 17
imp 7508 89
all 7509
imp 7510 89
spec 196 5 1144
= 471 17
imp 7513 89
all 7514
imp 7515 89
= 184 470
imp 7517 89
all 7518
imp 7519 89
= 480 1114
imp 7521 89
all 7522
imp 7523 89
imp 7180 2458
imp 7524 7525
spec 7044 365 7045
spec 7526 5 7527
spec 461 5 1144
mp 428 7529 1144
mp 7520 7528 7530
= 471 365
imp 7532 89
all 7533
imp 7534 89
= 1228 470
imp 7536 89
all 7537
imp 7538 89
imp 6909 7180
imp 7539 7540
spec 7194 1193 7195
spec 7541 5 7542
= 1228 69
imp 7544 89
all 7545
imp 7546 89
imp 136 7547
imp 132 7548
spec 7226 1 7227
spec 170 5 7550
spec 7549 1 7551
mp 123 7552 1144
mp 123 7553 1144
mp 7535 7543 7554
mp 386 1144 1144
intro 7556
intro 7557
mp 392 1144 7558
intro 7559
dne 7560
mp 386 7555 7561
mp 7516 7531 7562
mp 7511 7512 7563
intro 7564
mp 215 7507 7565
intro 7566
intro 7567
gen 7568
gen 7569
mp 466 7504 7570
intro 7571
s 6704
+ 7573 1
= 7574 365
imp 7575 89
all 7576
imp 7577 89
= 7 7573
imp 7579 89
all 7580
imp 7581 89
* 51 17
s 7583
= 184 7584
imp 7585 89
all 7586
imp 7587 89
+ 7584 1
= 7589 5
imp 7590 89
all 7591
imp 7592 89
imp 7593 201
imp 7588 7594
s 55
spec 2461 7596 2462
spec 7595 1193 7597
= 208 7596
= 6 1
imp 7600 201
spec 125 208 1144
spec 7601 7596 7602
= 1 7573
= 7573 1
spec 15 1 1144
spec 14 51 7606
+ 5 51
= 1 7608
= 7608 1
s 6648
s 4502
= 7612 208
add0 1
law 7614
refl 7611
law 7616
subst 7613 6648 1 7615 7617
addS 1 0
law 7619
subst 7610 7611 208 7618 7620
refl 6761
law 7622
subst 7609 6761 208 7621 7623
= 7573 208
spec 56 1 1144
refl 7596
law 7627
subst 7625 55 1 7626 7628
subst 7605 208 6761 7624 7629
subst 7605 6761 298 7607 7630
subst 7604 7596 298 7631 7628
subst 7600 6761 298 7607 7624
subst 7600 298 7596 7632 7633
mp 7599 7603 7634
mp 7582 7598 7635
= 7589 470
imp 7637 89
all 7638
imp 7639 89
imp 6909 7593
imp 7640 7641
* 51 127
s 7643
+ 7644 1
= 7645 17
imp 7646 89
all 7647
imp 7648 89
= 7645 5
imp 7650 89
all 7651
imp 7652 89
imp 123 7653
imp 7649 7654
all 7655
spec 140 7596 1144
spec 7656 1193 7657
spec 7642 1193 7658
= 7589 69
imp 7660 89
all 7661
imp 7662 89
imp 123 7663
imp 443 7664
imp 428 7665
= 7589 163
imp 7667 89
all 7668
imp 7669 89
imp 123 7670
imp 443 7671
imp 1098 7672
all 7673
all 7674
spec 455 51 1144
spec 7675 1 7676
spec 7674 1 7677
spec 7666 1 7678
mp 254 7679 1144
spec 7105 1 7106
mp 7103 7681 7108
mp 254 7682 1144
mp 302 7680 7683
spec 107 1 1144
mp 107 7684 7685
mp 7578 7659 7686
= 1193 1193
= 365 1
imp 7689 6909
spec 125 1193 1144
spec 7690 1193 7691
refl 1193
law 7693
mp 7688 7692 7694
mp 378 7687 7695
mp 7578 7636 7696
intro 7697
gen 7698
mp 462 7572 7699
intro 7700
= 445 7464
imp 7702 89
all 7703
imp 7704 89
s 2102
+ 7706 1
* 850 127
= 7707 7708
imp 7709 89
all 7710
imp 7711 89
+ 7708 1
= 7713 5
imp 7714 89
all 7715
imp 7716 89
= 7707 5
imp 7718 89
all 7719
imp 7720 89
imp 7717 7721
imp 7712 7722
* 1000 142
s 7724
+ 7725 1
= 7726 17
imp 7727 89
all 7728
imp 7729 89
= 7726 5
imp 7731 89
all 7732
imp 7733 89
imp 123 7734
imp 7730 7735
all 7736
s 163
spec 140 7738 1144
spec 7737 3459 7739
spec 7723 70 7740
+ 161 51
+ 7742 1
= 7743 7464
imp 7744 89
all 7745
imp 7746 89
= 445 7742
imp 7748 89
all 7749
imp 7750 89
+ 2102 51
= 7707 7752
imp 7753 89
all 7754
imp 7755 89
+ 7752 1
= 7757 5
imp 7758 89
all 7759
imp 7760 89
imp 7761 7721
imp 7756 7762
+ 163 51
spec 7737 7764 7739
spec 7763 3459 7765
= 7738 7764
= 444 1
imp 7768 7721
spec 125 7738 1144
spec 7769 7764 7770
+ 51 1828
= 1 7742
= 7742 1
+ 1828 51
+ 1019 1
+ 1 1019
= 7776 7777
spec 15 1828 1144
spec 7778 51 7779
= 7742 6761
refl 7764
law 7782
subst 7781 163 1828 2148 7783
subst 7774 7775 7772 7780 7784
subst 7773 7764 7772 7785 7783
s 1828
+ 1019 51
= 1 7788
= 7788 1
+ 1828 0
s 7791
+ 1019 0
s 7793
= 7794 208
add0 1828
law 7796
refl 7792
law 7798
subst 7795 7791 1828 7797 7799
addS 1828 0
law 7801
subst 7790 7792 7787 7800 7802
refl 7775
law 7804
subst 7789 7775 7787 7803 7805
= 444 208
refl 7738
law 7808
subst 7807 163 1828 2148 7809
subst 7768 7787 7775 7806 7810
subst 7768 7775 7772 7780 7811
subst 7768 7772 7764 7786 7812
mp 7767 7771 7813
mp 7751 7766 7814
+ 161 17
+ 7816 1
= 7817 7464
imp 7818 89
all 7819
imp 7820 89
= 7743 7816
imp 7822 89
all 7823
imp 7824 89
+ 2102 127
= 7757 7826
imp 7827 89
all 7828
imp 7829 89
+ 7826 1
= 7831 5
imp 7832 89
all 7833
imp 7834 89
imp 7835 7761
imp 7830 7836
+ 7724 51
+ 7838 1
= 7839 17
imp 7840 89
all 7841
imp 7842 89
= 7839 5
imp 7844 89
all 7845
imp 7846 89
imp 123 7847
imp 7843 7848
all 7849
+ 163 5
spec 140 7764 1144
spec 7850 7851 7852
spec 7837 3459 7853
= 162 161
imp 7855 89
all 7856
imp 7857 89
+ 2102 1
= 7859 2102
imp 7860 89
all 7861
imp 7862 89
+ 2102 5
= 7757 7864
imp 7865 89
all 7866
imp 7867 89
imp 302 7868
imp 7863 7869
+ 7724 1
= 7871 7724
imp 7872 89
all 7873
imp 7874 89
+ 7724 17
+ 7876 1
+ 7724 5
= 7877 7878
imp 7879 89
all 7880
imp 7881 89
imp 123 7882
imp 7875 7883
all 7884
* 1789 719
+ 7886 1
= 7887 127
imp 7888 89
all 7889
imp 7890 89
+ 7886 17
+ 7892 1
= 7893 150
imp 7894 89
all 7895
imp 7896 89
imp 123 7897
imp 7891 7898
all 7899
all 7900
spec 159 163 1144
spec 7901 163 7902
spec 7885 51 7903
spec 7870 5 7904
spec 107 163 1144
mp 7858 7905 7906
mp 443 7907 1144
mp 7825 7854 7908
= 7851 3459
= 7816 1
imp 7911 7835
spec 125 7851 1144
spec 7912 3459 7913
+ 5 1828
= 1 7464
= 7464 1
+ 51 127
* 7918 5
+ 51 142
* 7920 17
= 7921 1
+ 6704 163
+ 7583 161
= 7924 1
+ 5 163
+ 17 161
= 7927 25
refl 7926
law 7929
subst 7928 163 1828 2148 7930
+ 1 161
= 7924 7932
spec 56 5 1144
refl 7923
law 7935
subst 7933 6704 5 7934 7936
subst 7925 7926 7915 7931 7937
* 7920 1
+ 55 755
= 7939 7940
spec 6727 127 6728
spec 7941 5 7942
subst 7922 7923 7915 7938 7943
= 7464 1396
= 434 1
+ 127 51
spec 4586 51 4587
+ 142 51
= 1 7949
= 7949 1
s 2876
+ 142 0
s 7953
= 7954 208
refl 7952
law 7956
subst 7955 2876 127 2878 7957
addS 127 0
law 7959
subst 7951 7952 394 7958 7960
refl 7947
law 7962
subst 7950 7947 394 7961 7963
subst 7946 7947 7918 7948 7964
refl 3459
law 7966
subst 7945 394 7918 7965 7967
subst 7917 7919 7915 7944 7968
subst 7916 3459 7915 7969 7967
+ 1828 5
spec 7778 5 7779
= 7816 42
refl 7851
law 7974
subst 7973 163 1828 2148 7975
subst 7911 7971 7915 7972 7976
subst 7911 7915 3459 7970 7977
mp 7910 7914 7978
mp 7821 7909 7979
mp 7747 7815 7980
mp 7705 7741 7981
= 3454 142
imp 7983 89
all 7984
imp 7985 89
= 7713 753
imp 7987 89
all 7988
imp 7989 89
imp 136 7990
imp 7986 7991
= 3510 719
imp 7993 89
all 7994
imp 7995 89
= 3834 720
imp 7997 89
all 7998
imp 7999 89
imp 123 8000
imp 7996 8001
all 8002
= 3524 127
imp 8004 89
all 8005
imp 8006 89
= 3915 163
imp 8008 89
all 8009
imp 8010 89
imp 123 8011
imp 8007 8012
all 8013
all 8014
spec 172 394 1144
spec 8015 17 8016
spec 8003 5 8017
spec 7992 1 8018
mp 439 8019 1144
mp 123 8020 1144
mp 7469 7982 8021
intro 8022
intro 8023
intro 8024
gen 8025
gen 8026
gen 8027
gen 8028
mp 456 7701 8029
intro 8030
= 17 51
imp 8032 89
imp 891 268
imp 8033 8034
imp 338 8035
spec 423 5 1144
spec 8036 1 8037
mp 291 8038 1144
= 51 5
spec 6336 5 6337
mp 428 8041 1144
subst 515 5 51 1144 2064
mp 8040 8042 8043
intro 8044
mp 419 8039 8045
spec 7119 1 7120
mp 201 8047 1144
mp 202 8046 8048
intro 8049
intro 8050
intro 8051
gen 8052
gen 8053
mp 433 8031 8054
intro 8055
mp 264 1144 1144
intro 8057
intro 8058
mp 266 1144 8059
intro 8060
dne 8061
spec 263 5 8062
mp 291 8063 1144
mp 419 8064 1144
mp 119 1144 8065
intro 8066
intro 8067
intro 8068
intro 8069
gen 8070
gen 8071
mp 424 8056 8072
intro 8073
= 374 183
imp 8075 89
all 8076
imp 8077 89
= 6166 368
imp 8079 89
all 8080
imp 8081 89
imp 8082 89
imp 8078 8083
imp 8084 89
imp 8085 89
all 8086
imp 8087 89
imp 416 8088
all 8089
= 374 0
imp 8091 89
all 8092
imp 8093 89
= 298 368
imp 8095 89
all 8096
imp 8097 89
imp 8098 89
imp 8094 8099
imp 8100 89
imp 8101 89
all 8102
imp 8103 89
ind 416
spec 8102 0 1144
mp 357 8106 1144
intro 8107
mp 8104 8105 8108
= 374 434
imp 8110 89
all 8111
imp 8112 89
s 434
+ 8114 1
= 8115 368
imp 8116 89
all 8117
imp 8118 89
imp 8119 89
imp 8113 8120
imp 8121 89
imp 8122 89
all 8123
imp 8124 89
imp 487 8125
spec 412 5 1144
spec 8126 1 8127
mp 393 8128 1144
mp 410 1144 8129
intro 8130
gen 8131
mp 415 1144 8132
intro 8133
dne 8134
intro 8135
gen 8136
mp 8090 8109 8137
mp 417 8074 8138
intro 8139
= 7395 183
imp 8141 89
all 8142
imp 8143 89
s 6
* 8145 8145
= 6166 8146
imp 8147 89
all 8148
imp 8149 89
imp 8150 89
imp 8144 8151
imp 8152 89
spec 408 208 1144
* 6165 6165
= 7 8155
imp 8156 89
all 8157
imp 8158 89
imp 8159 89
imp 7408 8160
imp 8161 89
= 8 6893
imp 8163 89
all 8164
imp 8165 89
= 368 1
imp 8166 8167
imp 7408 8168
spec 229 7411 1144
spec 8169 6 8170
imp 6189 89
= 8 394
imp 8173 89
all 8174
imp 8175 89
imp 8172 8176
spec 363 6 1144
spec 8177 7411 8178
mp 8083 8179 1144
mp 8144 8171 8180
mp 390 1144 1144
intro 8182
intro 8183
mp 392 1144 8184
intro 8185
dne 8186
mp 390 8181 8187
spec 381 208 1144
subst 8162 7411 6 8188 8189
mp 8153 8154 8190
intro 8191
mp 410 1144 8192
intro 8193
spec 408 1 1144
= 25 183
imp 8196 89
all 8197
imp 8198 89
imp 136 6909
imp 475 8200
= 1228 17
imp 8202 89
all 8203
imp 8204 89
imp 123 7180
imp 8205 8206
all 8207
spec 140 1193 1144
spec 8208 5 8209
spec 8201 6 8210
mp 386 8211 7561
spec 117 5 1144
mp 8199 8212 8213
mp 8078 1144 8214
mp 8082 8215 1144
intro 8216
mp 8085 8195 8217
intro 8218
mp 410 1144 8219
intro 8220
mp 8083 8194 8221
intro 8222
dne 8223
intro 8224
gen 8225
gen 8226
mp 413 8140 8227
intro 8228
spec 107 1193 1144
mp 378 1144 8230
spec 372 1 1144
mp 372 8231 8232
intro 8233
gen 8234
mp 382 8229 8235
intro 8236
s 1193
+ 1 1
+ 8238 8239
= 8240 7411
spec 370 8239 1144
+ 5 5
+ 366 8243
= 8244 1
+ 1 1193
+ 1 8246
+ 51 8247
= 1 368
* 298 298
* 6672 6672
= 8251 1
+ 298 8246
spec 6676 1 6677
spec 6675 8246 8254
* 1 298
+ 6700 8256
* 51 6672
* 5 6672
+ 8258 8259
= 8260 1
+ 298 8256
+ 6672 8259
= 8263 6673
= 8259 1
+ 52 1193
* 5 51
+ 8267 365
+ 1 365
= 8268 8269
spec 53 1 1144
refl 8266
law 8272
subst 8270 52 1 8271 8273
* 5 298
+ 8267 59
= 8275 8276
spec 74 1 1144
spec 73 51 8278
spec 8277 1 8279
subst 8265 8266 8246 8274 8280
refl 8262
law 8282
subst 8264 8256 8246 8281 8283
+ 1 8259
= 8260 8285
= 8258 1
+ 350 6704
= 8288 1
+ 51 55
+ 51 6704
= 8291 298
refl 8290
law 8293
subst 8292 55 1 7626 8294
+ 1 6704
= 8288 8296
refl 6701
law 8298
subst 8297 350 51 6690 8299
subst 8289 8290 298 8295 8300
spec 6702 1 6709
subst 8287 6701 298 8301 8302
refl 8257
law 8304
subst 8286 6700 298 8303 8305
subst 8261 8262 8253 8284 8306
spec 6727 1 6728
spec 6726 298 8308
subst 8252 8257 8253 8307 8309
subst 8252 8253 8248 8255 8310
* 298 208
* 6672 6
= 8313 6724
refl 8312
law 8315
subst 8314 208 298 7633 8316
* 1 6
= 368 8318
refl 7411
law 8320
subst 8319 208 298 7633 8321
subst 8167 8312 8250 8317 8322
subst 8167 8250 8248 8311 8323
subst 8249 7411 8248 8324 8321
+ 51 1193
+ 8326 8239
+ 51 365
+ 8328 8243
= 8329 1
+ 1193 8239
+ 51 8331
+ 365 8243
+ 51 8333
= 8334 298
= 8333 1
+ 1193 1
+ 1 8337
+ 365 5
+ 5 8339
= 8340 8
= 374 8269
spec 15 1193 1144
spec 8342 1 8343
refl 8338
law 8345
subst 8341 8337 8246 8344 8346
+ 365 8
+ 5 374
= 8348 8349
+ 470 8
+ 5 471
= 8351 8352
all 8353
spec 34 1193 1144
spec 8354 1 8355
spec 8350 1 8356
subst 8336 8338 8247 8347 8357
refl 8332
law 8359
subst 8335 8331 8247 8358 8360
+ 8328 1
+ 51 374
= 8362 8363
spec 6676 1193 6677
spec 8364 8239 8365
subst 8330 8332 8248 8361 8366
+ 1 8243
= 8244 8368
= 366 1
+ 1193 51
spec 8342 51 8343
+ 365 51
= 1 8373
= 8373 1
+ 1193 0
s 8376
+ 365 0
s 8378
= 8379 208
add0 1193
law 8381
refl 8377
law 8383
subst 8380 8376 1193 8382 8384
addS 1193 0
law 8386
subst 8375 8377 8238 8385 8387
refl 8371
law 8389
subst 8374 8371 8238 8388 8390
subst 8370 8371 8326 8372 8391
refl 8240
law 8393
subst 8369 8238 8326 8392 8394
subst 8245 8327 8248 8367 8395
subst 8245 8248 7411 8325 8396
mp 8241 8242 8397
intro 8398
gen 8399
mp 373 8237 8400
intro 8401
mp 201 1144 3974
intro 8403
dne 8404
intro 8405
gen 8406
gen 8407
mp 364 8402 8408
intro 8409
spec 225 1 1144
spec 224 5 8411
mp 219 8412 5737
imp 890 136
spec 125 5 1144
spec 8414 1 8415
subst 261 1 5 1144 4073
mp 119 8416 8417
mp 123 1144 8418
intro 8419
mp 269 8413 8420
intro 8421
gen 8422
gen 8423
mp 360 8410 8424
intro 8425
+ 344 0
= 8427 0
spec 347 0 1144
= 8427 1
+ 0 0
add0 0
law 8432
= 8427 6648
mul0 0
law 8435
refl 8427
law 8437
subst 8434 344 0 8436 8438
subst 8430 8431 0 8433 8439
mp 8428 8429 8440
intro 8441
mp 349 1144 8442
= 6628 350
spec 352 0 1144
= 6628 1
= 1 350
refl 350
law 8448
subst 8447 350 51 6690 8449
subst 8446 51 350 8450 6632
mp 8444 8445 8451
intro 8452
mp 354 8443 8453
intro 8454
mp 357 8426 8455
intro 8456
= 1728 17
spec 5463 59 1144
* 719 69
= 8460 1
* 1942 5
= 8462 1
= 8462 64
refl 1727
law 8465
subst 8464 753 127 1144 8466
subst 8463 330 17 1144 8467
= 1 8462
* 719 70
= 1943 8470
* 1951 1
* 1000 59
= 8472 8473
all 8474
spec 86 142 1144
spec 8475 5 8476
spec 8471 1 8477
subst 8469 1727 1728 8478 8466
subst 8461 1727 17 8468 8479
mp 8458 8459 8480
intro 8481
mp 5465 1144 8482
intro 8483
gen 8484
mp 333 1144 8485
intro 8486
dne 8487
mp 1406 1144 8488
intro 8489
gen 8490
mp 333 1144 8491
intro 8492
dne 8493
intro 8494
intro 8495
gen 8496
gen 8497
gen 8498
mp 343 8457 8499
intro 8500
spec 280 1 1144
mp 254 8502 1144
mp 268 8503 1144
imp 614 89
imp 254 8505
imp 8506 89
imp 8507 89
imp 510 8508
imp 8509 89
imp 8510 89
all 8511
imp 8512 89
spec 8511 1 1144
spec 295 5 7091
mp 258 8515 1144
= 0 5
spec 4068 5 4069
spec 7105 5 7106
mp 7103 8519 7108
mp 428 8520 1144
mp 443 8518 8521
mp 8517 8522 2065
intro 8523
mp 293 8516 8524
mp 206 8525 4005
intro 8526
mp 2478 4004 8527
mp 302 6448 8528
mp 6335 8529 6454
mp 254 1144 8530
spec 312 1 1144
spec 311 5 8532
mp 258 8533 1144
mp 293 8534 8524
mp 219 8412 8535
mp 269 8536 1144
mp 317 8531 8537
intro 8538
mp 320 5842 8539
intro 8540
mp 323 8514 8541
intro 8542
intro 8543
mp 269 1144 1144
intro 8545
intro 8546
mp 271 1144 8547
intro 8548
dne 8549
mp 269 8544 8550
intro 8551
mp 260 1144 1144
intro 8553
intro 8554
mp 271 1144 8555
intro 8556
dne 8557
mp 260 8552 8558
intro 8559
mp 272 1144 1144
intro 8561
intro 8562
mp 274 1144 8563
intro 8564
dne 8565
mp 272 8560 8566
intro 8567
mp 274 1144 5844
intro 8569
dne 8570
mp 258 8568 8571
intro 8572
mp 275 8573 1144
mp 8513 1144 8574
intro 8575
gen 8576
mp 277 8504 8577
intro 8578
dne 8579
intro 8580
intro 8581
gen 8582
mp 329 8501 8583
intro 8584
= 2825 17
imp 8586 89
all 8587
imp 8588 89
= 128 163
imp 8590 89
all 8591
imp 8592 89
= 143 161
imp 8594 89
all 8595
imp 8596 89
= 162 5
imp 8598 89
all 8599
imp 8600 89
imp 8601 2448
imp 8597 8602
imp 123 5580
imp 5507 8604
all 8605
spec 140 17 1144
spec 8606 70 8607
spec 8603 5 8608
= 143 753
imp 8610 89
all 8611
imp 8612 89
imp 302 8613
spec 308 17 1144
spec 8614 1 8615
mp 302 8616 4008
mp 8593 8609 8617
imp 4487 8601
spec 125 70 1144
spec 8619 5 8620
mp 288 8621 1144
mp 8589 8618 8622
intro 8623
= 163 330
subst 8625 1 0 1144 1691
subst 4487 2865 0 2881 8626
subst 890 70 0 8627 4500
mp 292 1144 8628
intro 8629
mp 207 8624 8630
mp 132 1144 8631
intro 8632
gen 8633
mp 290 1144 8634
intro 8635
dne 8636
intro 8637
intro 8638
gen 8639
gen 8640
mp 313 8585 8641
intro 8642
+ 1602 1
= 8644 69
imp 8645 89
all 8646
imp 8647 89
= 25 1602
imp 8649 89
all 8650
imp 8651 89
* 127 51
= 128 8653
imp 8654 89
all 8655
imp 8656 89
+ 8653 1
= 8658 5
imp 8659 89
all 8660
imp 8661 89
imp 8662 136
imp 8657 8663
= 143 17
imp 8665 89
all 8666
imp 8667 89
imp 123 2448
imp 8668 8669
all 8670
spec 140 5 1144
spec 8671 8267 8672
spec 8664 59 8673
= 5 8267
spec 8414 8267 8415
= 1 1602
refl 8267
law 8678
subst 8677 8267 5 7123 8679
mp 8675 8676 8680
mp 8652 8674 8681
= 8658 163
imp 8683 89
all 8684
imp 8685 89
imp 302 8686
imp 2319 8687
= 162 753
imp 8689 89
all 8690
imp 8691 89
imp 123 8692
imp 7297 8693
all 8694
spec 7226 5 7227
spec 8695 51 8696
spec 8688 1 8697
mp 2315 8698 2341
mp 302 8699 1144
mp 8648 8682 8700
intro 8701
gen 8702
gen 8703
mp 309 8643 8704
intro 8705
spec 286 1 1144
subst 258 5 0 1144 1144
mp 285 8707 8708
mp 206 1144 8709
intro 8710
intro 8711
intro 8712
gen 8713
gen 8714
mp 297 8706 8715
intro 8716
spec 49 1 1144
= 1 3090
refl 48
law 8720
subst 8719 48 5 1144 8721
subst 890 48 0 8718 8722
mp 292 1144 8723
intro 8724
gen 8725
mp 284 1144 8726
intro 8727
dne 8728
intro 8729
gen 8730
mp 287 8717 8731
intro 8732
imp 515 89
imp 8734 89
imp 260 8735
imp 8736 89
imp 8737 89
imp 510 8738
imp 8739 89
imp 8740 89
all 8741
imp 8742 89
spec 8741 1 1144
mp 269 8553 1144
intro 8745
mp 272 5842 8746
intro 8747
mp 275 8744 8748
intro 8749
mp 8743 1144 8750
intro 8751
dne 8752
intro 8753
intro 8754
gen 8755
mp 264 6339 8756
intro 8757
mp 267 1144 8758
intro 8759
dne 8760
intro 8761
intro 8762
gen 8763
mp 281 8733 8764
intro 8765
+ 17 51
+ 8767 1
= 8768 7608
imp 8769 89
all 8770
imp 8771 89
= 5487 18
imp 8773 89
all 8774
imp 8775 89
imp 8776 8668
all 8777
spec 181 5 1144
spec 8778 1 8779
spec 179 51 8780
= 184 7608
imp 8782 89
all 8783
imp 8784 89
= 8768 183
imp 8786 89
all 8787
imp 8788 89
+ 7947 1
= 8790 394
imp 8791 89
all 8792
imp 8793 89
= 8790 5
imp 8795 89
all 8796
imp 8797 89
imp 2458 8798
imp 8794 8799
+ 7949 1
= 8801 17
imp 8802 89
all 8803
imp 8804 89
= 8801 5
imp 8806 89
all 8807
imp 8808 89
imp 123 8809
imp 8805 8810
all 8811
spec 140 7608 1144
spec 8812 6 8813
spec 8800 6761 8814
= 7608 6
= 8767 1
imp 8817 8798
spec 125 7608 1144
spec 8818 6 8819
spec 3009 51 3010
= 1 8767
+ 17 0
s 8823
= 8824 208
refl 7612
law 8826
subst 8825 4502 5 4504 8827
addS 5 0
law 8829
subst 8817 7612 6 8828 8830
refl 7608
law 8832
subst 8822 7608 6 8831 8833
subst 6184 7608 6672 8821 8834
subst 6243 6 6672 8835 6245
subst 8817 6672 6 8836 8821
mp 8816 8820 8837
mp 8789 8815 8838
= 7 7608
imp 8840 89
all 8841
imp 8842 89
spec 7041 6761 7046
mp 188 8844 1144
= 208 6761
spec 7601 6761 7602
subst 7609 6761 298 7607 7623
subst 7600 298 6761 8848 7633
mp 8846 8847 8849
mp 8843 8845 8850
mp 8785 8839 8851
mp 8772 8781 8852
intro 8853
gen 8854
gen 8855
mp 248 8766 8856
intro 8857
= 236 235
= 235 2098
imp 8860 2514
imp 7201 8861
= 2098 236
imp 8863 889
imp 8668 8864
all 8865
spec 241 5 1144
spec 8866 17 8867
spec 8862 1 8868
mp 967 8869 7236
* 127 6
= 1 8871
refl 235
law 8873
subst 8872 235 236 1144 8874
mp 8859 8870 8875
subst 515 5 17 8876 2064
mp 37 1144 8877
intro 8878
= 2098 235
= 127 17
imp 8880 8881
imp 147 8882
* 142 208
= 8884 236
imp 8885 3164
imp 5507 8886
all 8887
spec 241 17 1144
spec 8888 5 8889
spec 8883 1 8890
mp 132 8891 1144
mp 237 8892 1144
mp 37 1144 8893
intro 8894
mp 7231 8879 8895
intro 8896
dne 8897
intro 8898
gen 8899
gen 8900
gen 8901
mp 245 8858 8902
intro 8903
= 8318 0
= 142 143
= 1 7953
refl 2876
law 8908
subst 8907 2876 127 2878 8909
subst 8906 0 1 4074 8910
subst 5601 128 17 1144 8911
intro 8912
= 6239 0
+ 1575 1
= 8915 0
imp 8916 206
spec 233 64 1144
spec 8917 1 8918
+ 1575 5
= 8920 1
* 5 183
= 1 8922
mulS 1 5
law 8924
refl 8318
law 8926
subst 8923 8318 6239 8925 8927
subst 8921 8318 0 1144 8928
mp 8914 8919 8929
mp 206 8913 8930
intro 8931
+ 8871 8318
+ 8871 0
= 8933 8934
+ 1 8922
= 8936 6648
= 8922 0
imp 8937 8938
* 17 394
+ 1 8940
= 8941 13
= 8940 5
imp 8942 8943
all 8944
spec 46 8318 1144
spec 8945 0 8946
spec 8939 8871 8947
* 142 183
+ 8949 8922
= 8950 1
* 128 6
* 5350 183
= 8953 1
* 17 6
* 127 183
= 8956 1
+ 8949 0
= 1 8958
add0 8871
law 8960
refl 8934
law 8962
subst 8959 8934 8871 8961 8963
= 1 8949
refl 8871
law 8966
subst 8965 8871 8955 1144 8967
subst 8957 8871 8934 8964 8968
* 1 183
= 8953 8970
refl 8952
law 8972
subst 8971 128 17 1144 8973
subst 8954 8955 8934 8969 8974
+ 1828 127
+ 64 8976
+ 1 8977
= 1 8953
* 5002 6672
+ 5 142
+ 51 17
* 8981 8982
= 8983 1
+ 1 64
+ 8985 8976
+ 5 1575
+ 8987 1
+ 5 8915
= 8988 8989
spec 23 1 1144
spec 22 64 8991
spec 8990 8976 8992
* 1 6672
* 127 6672
+ 8994 8995
* 5 8982
* 142 8982
+ 8997 8998
= 8999 1
+ 8985 8995
+ 8987 8998
= 9002 8988
= 8998 1
+ 127 1828
spec 4586 1828 4587
+ 8653 163
+ 1634 161
= 9008 1
+ 127 163
+ 142 161
= 9011 143
refl 9010
law 9013
subst 9012 163 1828 2148 9014
= 9008 7932
spec 53 127 1144
refl 9007
law 9018
subst 9016 8653 127 9017 9019
subst 9009 9010 9005 9015 9020
* 142 298
+ 1634 755
= 9022 9023
* 719 8
+ 720 722
= 9025 9026
all 9027
spec 74 127 1144
spec 9028 51 9029
spec 9024 5 9030
subst 9004 9007 9005 9021 9031
subst 9004 9005 8976 9006 9032
refl 9001
law 9034
subst 9003 8995 8976 9033 9035
+ 1 8998
= 8999 9037
= 8997 1
+ 52 64
+ 8267 1575
+ 1 1575
= 9041 9042
refl 9040
law 9044
subst 9043 52 1 8271 9045
spec 8277 5 8279
subst 9039 9040 8985 9046 9047
refl 8996
law 9049
subst 9038 8994 8985 9048 9050
subst 9000 9001 8986 9036 9051
* 8981 1
+ 59 755
= 9053 9054
spec 80 1 1144
spec 79 127 9056
spec 9055 6672 9057
subst 8984 8996 8986 9052 9058
subst 8984 8986 8978 8993 9059
* 5002 6
* 8981 183
= 9062 9053
refl 9061
law 9064
subst 9063 6 6672 8835 9065
spec 4586 1 4587
subst 8971 128 5002 9067 8973
subst 8954 9061 8980 9066 9068
subst 8954 8980 8978 9060 9069
subst 8979 8952 8978 9070 8973
+ 8976 8985
+ 1019 142
+ 9073 8987
= 9074 1
+ 64 127
+ 1 9076
+ 1828 9077
+ 1575 142
+ 5 9079
+ 1019 9080
= 9081 1
+ 1828 9076
+ 1 9083
+ 1019 9079
+ 5 9085
= 9086 8
+ 1019 8915
+ 1575 7776
= 9088 9089
+ 1784 8
+ 1784 1
+ 5 9092
= 9091 9093
all 9094
spec 34 1828 1144
spec 9095 64 9096
spec 9090 127 9097
refl 9084
law 9099
subst 9087 9083 8977 9098 9100
+ 1019 8
+ 5 7776
= 9102 9103
spec 9095 1 9096
spec 9104 9076 9105
subst 9082 9084 8978 9101 9106
+ 127 8985
+ 1828 9108
+ 142 8987
+ 1019 9110
= 9111 7776
= 9110 1
+ 127 64
+ 1 9114
+ 142 1575
+ 5 9116
= 9117 8
spec 4586 64 4587
refl 9115
law 9120
subst 9118 9114 9076 9119 9121
+ 142 8
+ 5 143
= 9123 9124
+ 719 8
+ 5 3409
= 9126 9127
all 9128
spec 34 127 1144
spec 9129 1 9130
spec 9125 64 9131
subst 9113 9115 9077 9122 9132
refl 9109
law 9134
subst 9112 9108 9077 9133 9135
+ 9073 1
+ 1019 143
= 9137 9138
+ 1784 5
+ 9140 1
= 9141 9091
all 9142
spec 23 1828 1144
spec 9143 127 9144
spec 9139 8985 9145
subst 9075 9109 9078 9136 9146
subst 9075 9078 8978 9107 9147
+ 8976 8318
+ 9073 8922
= 9150 9137
= 8922 1
= 8922 59
subst 9153 6 6672 8835 8927
subst 9152 8994 8985 9048 9154
refl 9149
law 9156
subst 9151 8318 8985 9155 9157
= 8950 8936
= 8949 1
= 8949 755
subst 9161 6 6672 8835 8967
subst 9160 8995 8976 9033 9162
refl 8933
law 9164
subst 9159 8871 8976 9163 9165
subst 8951 9149 9072 9158 9166
subst 8951 9072 8978 9148 9167
subst 8951 8978 8952 9071 9168
subst 8951 8952 8934 8975 9169
mp 8935 8948 9170
mp 8905 8932 9171
mp 8881 1144 9172
intro 9173
gen 9174
mp 131 1144 9175
intro 9176
dne 9177
intro 9178
intro 9179
gen 9180
gen 9181
gen 9182
mp 242 8904 9183
intro 9184
+ 5 208
= 9186 0
= 208 0
imp 9187 9188
imp 232 9189
all 9190
= 6648 0
imp 9192 4050
ind 232
mp 9193 9194 4066
= 9 0
nz 8
law 9197
s 18
= 9199 1
+ 17 6
= 1 9201
addS 5 1
law 9203
refl 9186
law 9205
subst 9202 9186 9 9204 9206
subst 9200 9186 0 1144 9207
mp 9196 9198 9208
intro 9209
dne 9210
intro 9211
intro 9212
gen 9213
mp 9191 9195 9214
gen 9215
mp 234 9185 9216
intro 9217
spec 7044 1 7045
spec 2460 5 9219
imp 891 2458
imp 136 9221
spec 225 5 1144
spec 9222 1 9223
mp 123 9224 1144
mp 202 9225 1144
mp 201 9220 9226
mp 219 9227 1144
mp 7511 7512 9228
intro 9229
dne 9230
intro 9231
intro 9232
gen 9233
gen 9234
mp 230 9218 9235
intro 9236
mp 207 6301 1144
spec 437 1 1144
+ 434 5
= 9240 1
= 1 148
refl 150
law 9243
subst 9242 150 17 1144 9244
subst 630 17 150 9245 4110
= 9240 143
+ 51 5002
+ 127 208
+ 142 6
= 1 9250
= 9250 1
+ 127 298
+ 142 6672
= 9254 1
+ 51 128
+ 51 5350
= 9257 298
refl 9256
law 9259
subst 9258 128 5002 9067 9260
+ 142 298
+ 51 143
= 9262 9263
spec 9129 51 9130
spec 9264 1 9265
subst 9255 9256 9248 9261 9266
= 9250 143
refl 9249
law 9269
subst 9268 208 298 7633 9270
subst 9252 9253 9248 9267 9271
subst 9251 9249 9248 9272 9270
+ 7918 1
+ 7920 5
= 9275 1
+ 7920 1
= 9277 9263
spec 6676 127 6677
spec 9278 1 9279
subst 9276 9256 9248 9261 9280
= 9240 13
refl 480
law 9283
subst 9282 394 7918 7965 9284
subst 9241 9274 9248 9281 9285
subst 9241 9248 9249 9273 9286
subst 9247 208 5 5981 9287
subst 9241 150 17 9246 9288
mp 2451 9239 9289
intro 9290
mp 439 1144 9291
intro 9292
gen 9293
mp 211 9238 9294
intro 9295
dne 9296
mp 2454 1144 9297
intro 9298
= 127 128
= 1 2876
add0 17
law 9302
refl 8823
law 9304
subst 9301 8823 17 9303 9305
subst 9300 0 1 4074 9306
subst 3138 25 5 1144 9307
mp 37 1144 9308
intro 9309
dne 9310
mp 2454 1144 9311
intro 9312
mp 207 9299 9313
intro 9314
dne 9315
mp 2454 1144 9316
intro 9317
gen 9318
mp 122 1144 9319
intro 9320
dne 9321
intro 9322
intro 9323
gen 9324
gen 9325
mp 226 9237 9326
intro 9327
= 8 183
imp 9329 89
all 9330
imp 9331 89
imp 361 9332
all 9333
imp 221 9334
all 9335
imp 112 89
imp 9337 573
all 9338
ind 221
mp 112 1144 4003
intro 9341
dne 9342
intro 9343
gen 9344
mp 9339 9340 9345
= 8 434
imp 9347 89
all 9348
imp 9349 89
spec 190 1 1144
spec 189 17 9351
spec 7233 1 1144
imp 2448 3392
spec 190 17 1144
spec 9354 1 9355
mp 136 9356 1144
subst 3364 208 5 5981 9357
mp 2454 1144 9358
intro 9359
mp 5729 9353 9360
mp 5733 9352 9361
subst 9350 208 5 5981 9362
mp 2350 1144 9363
intro 9364
gen 9365
mp 211 9238 9366
intro 9367
dne 9368
mp 9332 1144 9369
intro 9370
spec 112 6 1144
subst 8176 0 1 4074 9372
mp 9332 1144 9373
intro 9374
mp 207 9371 9375
intro 9376
dne 9377
intro 9378
gen 9379
intro 9380
gen 9381
mp 9336 9346 9382
mp 222 9328 9383
intro 9384
imp 9188 89
= 6 208
imp 9387 89
all 9388
imp 9389 89
imp 9386 9390
imp 213 9391
all 9392
imp 4050 89
= 0 208
imp 9395 89
all 9396
imp 9397 89
imp 9394 9398
ind 213
mp 4050 1144 2486
intro 9401
dne 9402
intro 9403
mp 9399 9400 9404
= 208 208
spec 9388 1 1144
refl 208
law 9408
mp 9406 9407 9409
intro 9410
intro 9411
intro 9412
gen 9413
mp 9393 9405 9414
mp 214 9385 9415
intro 9416
mp 201 9220 1144
spec 125 1 1144
spec 124 5 9419
subst 515 5 1 1144 2064
mp 261 9420 9421
mp 219 9418 9422
mp 7511 7512 9423
intro 9424
intro 9425
gen 9426
gen 9427
mp 205 9417 9428
intro 9429
nz 1
law 9431
= 9186 4502
+ 1 6
= 9434 6648
= 6 0
imp 9435 9436
+ 1 183
= 9438 13
= 183 5
imp 9439 9440
all 9441
spec 46 208 1144
spec 9442 0 9443
spec 9437 5 9444
= 9201 1
+ 183 5
= 9447 1
= 1 8823
refl 4502
law 9450
subst 9449 4502 5 4504 9451
subst 9448 5 4502 9452 1144
+ 51 13
= 1 9447
+ 8982 5
= 9456 1
+ 51 18
= 9458 298
refl 6674
law 9460
subst 9459 8 13 5448 9461
+ 8982 1
+ 51 25
= 9463 9464
spec 6676 5 6677
spec 9465 1 9466
subst 9457 6674 9454 9462 9467
= 9447 13
refl 7
law 9470
subst 9469 6 6672 8835 9471
subst 9448 6673 9454 9468 9472
subst 9455 7 9454 9473 9471
+ 5 298
+ 17 6672
= 9476 1
+ 17 298
= 9478 9464
+ 127 8
+ 5 128
= 9480 9481
all 9482
spec 34 5 1144
spec 9483 51 9484
spec 9479 1 9485
subst 9477 6674 9454 9462 9486
= 9201 25
subst 9488 208 298 7633 9206
subst 9446 9475 9454 9487 9489
subst 9446 9454 7 9474 9490
subst 9446 7 4502 9453 9491
mp 9433 9445 9492
mp 9188 9432 9493
mp 89 1144 9494
intro 9495
gen 9496
mp 194 1144 9497
intro 9498
dne 9499
intro 9500
gen 9501
mp 197 9430 9502
intro 9503
spec 3429 1 1144
+ 394 5
= 9506 208
= 1 150
refl 25
law 9509
subst 9508 25 5 1144 9510
subst 515 5 25 9511 2064
= 9506 1
+ 51 42
s 25
s 150
= 1 9516
= 9516 1
+ 42 51
+ 4967 51
= 9520 1
+ 1 8982
= 9475 6674
spec 34 1 1144
spec 33 51 9524
spec 9523 17 9525
+ 1 8767
+ 5 7947
= 9528 8
spec 5003 51 5004
refl 9527
law 9531
subst 9529 8767 8982 9530 9532
+ 4967 1
= 9534 9481
spec 22 17 8991
spec 9535 51 9536
subst 9521 9527 9522 9533 9537
subst 9521 9522 9514 9526 9538
s 42
= 1 9520
+ 42 0
s 9542
+ 4967 0
s 9544
= 9545 208
add0 42
law 9547
refl 9543
law 9549
subst 9546 9542 42 9548 9550
addS 42 0
law 9552
subst 9521 9543 9540 9551 9553
refl 9519
law 9555
subst 9541 9519 9540 9554 9556
= 9516 208
refl 9515
law 9559
subst 9558 25 42 5005 9560
subst 9518 9540 9519 9557 9561
subst 9518 9519 9514 9539 9562
subst 9517 9515 9514 9563 9560
+ 7918 5
= 9565 1
+ 51 150
= 9567 298
refl 9464
law 9569
subst 9568 25 42 5005 9570
= 9274 9256
spec 6676 17 6677
spec 9572 1 9573
subst 9566 9464 9514 9571 9574
= 9506 13
= 394 1
= 1 7947
= 7947 1
= 7952 208
refl 8824
law 9581
subst 9580 8823 17 9303 9582
addS 17 0
law 9584
subst 9579 8824 183 9583 9585
refl 8767
law 9587
subst 9578 8767 183 9586 9588
subst 9577 8767 8982 9530 9589
refl 184
law 9591
subst 9576 183 8982 9590 9592
subst 9513 9463 9514 9575 9593
subst 9513 9514 9515 9564 9594
subst 9507 25 5 9512 9595
mp 185 9505 9596
intro 9597
mp 3431 1144 9598
intro 9599
gen 9600
mp 122 1144 9601
intro 9602
dne 9603
intro 9604
gen 9605
gen 9606
mp 191 9504 9607
intro 9608
spec 145 1 1144
+ 128 5
= 9611 18
= 5487 128
= 5350 127
imp 9613 9614
+ 719 17
+ 9616 1
= 9617 8
= 9616 5
imp 9618 9619
all 9620
spec 40 128 1144
spec 9621 17 9622
spec 9615 5 9623
+ 5350 17
= 9625 1
+ 1 4967
+ 148 5
= 1 9628
= 9628 1
+ 5269 5
= 9631 1
+ 5 5002
spec 9483 1 9484
spec 32 127 9634
+ 17 5350
= 9636 25
refl 9481
law 9638
subst 9637 128 5002 9067 9639
+ 5269 1
+ 17 143
= 9641 9642
= 174 9480
all 9644
spec 23 5 1144
spec 9645 127 9646
spec 9643 1 9647
subst 9632 9481 9633 9640 9648
subst 9632 9633 9627 9635 9649
= 9628 13
refl 174
law 9652
subst 9651 150 4967 5294 9653
subst 9630 9534 9627 9650 9654
subst 9629 174 9627 9655 9653
+ 5002 5
+ 8981 17
= 9658 1
+ 1 150
+ 5 148
= 9661 8
refl 9660
law 9663
subst 9662 150 4967 5294 9664
+ 8981 1
= 9666 9124
spec 22 127 8991
spec 9667 5 9668
subst 9659 9660 9627 9665 9669
= 9625 42
refl 9611
law 9672
subst 9671 128 5002 9067 9673
subst 9626 9657 9627 9670 9674
subst 9626 9627 174 9656 9675
subst 9626 174 18 1144 9676
mp 9612 9624 9677
mp 129 9610 9678
intro 9679
mp 147 1144 9680
intro 9681
gen 9682
mp 177 1144 9683
intro 9684
dne 9685
intro 9686
gen 9687
gen 9688
gen 9689
mp 182 9609 9690
intro 9691
= 7859 161
imp 9693 89
all 9694
imp 9695 89
= 7871 2102
imp 9697 89
all 9698
imp 9699 89
+ 1828 755
+ 2102 9701
= 9702 161
spec 9698 9701 1144
+ 1019 64
+ 7724 9705
= 9706 1576
+ 1000 17
= 1 9708
refl 5498
law 9710
subst 9709 5498 142 1144 9711
subst 2949 142 5498 9712 3560
* 9708 5
+ 1019 9714
+ 7724 9715
* 9708 1
= 9716 9717
= 1 5350
refl 128
law 9720
subst 9719 128 17 1144 9721
subst 630 17 128 9722 4110
= 9716 1
+ 1828 1784
+ 2119 9725
+ 64 9726
* 5498 128
* 9708 5350
= 1 9729
= 9729 1
+ 5 719
* 9732 5002
+ 17 1000
* 9734 8981
= 9735 1
+ 64 1828
+ 2119 1784
+ 9737 9738
+ 1575 1019
+ 4718 1795
+ 9740 9741
= 9742 1
+ 1828 9738
+ 64 9744
+ 1019 9741
+ 1575 9746
= 9747 8915
+ 4718 1
+ 1019 9749
+ 4718 7776
= 9750 9751
spec 9095 2119 9096
spec 9752 1784 9753
refl 9745
law 9755
subst 9748 9744 9726 9754 9756
+ 9740 1
= 9758 9089
+ 1024 5
+ 9760 1
+ 1024 8
= 9761 9762
all 9763
spec 23 64 1144
spec 9764 1828 9765
spec 9759 9738 9766
subst 9743 9745 9727 9757 9767
* 5 5002
* 719 5002
+ 9769 9770
* 17 8981
* 1000 8981
+ 9772 9773
= 9774 1
+ 9737 9770
+ 9740 9773
= 9777 9758
= 9773 1
+ 722 2102
+ 1951 7724
= 9781 1
+ 2119 2102
+ 4718 7724
= 9784 9749
= 2553 4604
spec 66 719 1144
spec 9786 127 9787
refl 9783
law 9789
subst 9785 2102 1784 9788 9790
+ 1 7724
= 9781 9792
spec 9786 1 9787
refl 9780
law 9795
subst 9793 722 2119 9794 9796
subst 9782 9783 9738 9791 9797
* 1000 8
+ 1951 2553
= 9799 9800
spec 5788 1 5789
spec 9801 127 9802
subst 9779 9780 9738 9798 9803
refl 9776
law 9805
subst 9778 9770 9738 9804 9806
+ 1 9773
= 9774 9808
= 9772 1
+ 59 1828
+ 69 1019
= 9812 7777
refl 9811
law 9814
subst 9813 59 64 1399 9815
* 127 8
+ 163 330
= 9817 9818
all 9819
spec 74 5 1144
spec 9820 1 9821
spec 72 127 9822
subst 9810 9811 9737 9816 9823
refl 9771
law 9825
subst 9809 9769 9737 9824 9826
subst 9775 9776 9739 9807 9827
* 9734 1
+ 70 2553
= 9829 9830
* 150 1
+ 330 59
= 9832 9833
all 9834
spec 80 5 1144
spec 9835 719 9836
spec 9831 5002 9837
subst 9736 9771 9739 9828 9838
subst 9736 9739 9727 9768 9839
* 9732 128
* 9734 5350
= 9842 9829
refl 9841
law 9844
subst 9843 128 5002 9067 9845
* 1 5350
= 9729 9847
spec 5074 5 5075
refl 9728
law 9850
subst 9848 5498 9732 9849 9851
subst 9731 9841 9733 9846 9852
subst 9731 9733 9727 9840 9853
subst 9730 9728 9727 9854 9851
+ 2119 1828
+ 64 9856
+ 1784 9857
+ 4718 1019
+ 1575 9859
+ 1795 9860
= 9861 1
+ 1784 9856
+ 64 9863
+ 1795 9859
+ 1575 9865
= 9866 8915
= 9865 1
+ 1784 1828
+ 2119 9869
+ 1795 1019
+ 4718 9871
= 9872 9749
+ 1795 1
+ 1 1795
= 9874 9875
spec 15 1784 1144
spec 9876 1828 9877
refl 9870
law 9879
subst 9873 9869 9725 9878 9880
+ 1795 9749
+ 4718 9874
= 9882 9883
+ 1900 8
+ 1900 1
+ 5 9886
= 9885 9887
all 9888
spec 34 1784 1144
spec 9889 2119 9890
spec 9884 1828 9891
subst 9868 9870 9726 9881 9892
refl 9864
law 9894
subst 9867 9863 9726 9893 9895
+ 1795 8915
+ 1575 9874
= 9897 9898
spec 9889 64 9890
spec 9899 9856 9900
subst 9862 9864 9727 9896 9901
* 5498 1
+ 1828 9903
+ 1784 9904
+ 1795 9715
= 9906 9874
= 9715 1
+ 64 2119
+ 1828 9909
+ 1575 4718
+ 1019 9911
= 9912 1
+ 1828 2119
+ 64 9914
+ 1019 4718
+ 1575 9916
= 9917 8915
spec 7778 2119 7779
refl 9915
law 9920
subst 9918 9914 9856 9919 9921
spec 9090 2119 9097
subst 9913 9915 9857 9922 9923
= 9715 7776
= 9714 1
* 9732 1
* 9734 5
= 9928 1
+ 59 722
+ 69 1951
= 9931 1
+ 64 722
+ 1575 1951
= 9934 8915
refl 9933
law 9936
subst 9935 722 2119 9794 9937
= 9931 5757
refl 9930
law 9940
subst 9939 59 64 1399 9941
subst 9932 9933 9909 9938 9942
spec 9831 1 9837
subst 9929 9930 9909 9943 9944
= 9714 64
refl 9903
law 9947
subst 9946 5498 9732 9849 9948
subst 9926 9927 9909 9945 9949
refl 9904
law 9951
subst 9925 9903 9909 9950 9952
subst 9908 9910 9857 9924 9953
refl 9905
law 9955
subst 9907 9904 9857 9954 9956
+ 1 9715
= 9716 9958
+ 2102 9904
refl 9960
law 9961
subst 9959 2102 1784 9788 9962
subst 9724 9905 9858 9957 9963
subst 9724 9858 9727 9902 9964
subst 9724 9727 9728 9855 9965
subst 9718 128 17 9723 9966
subst 9707 5498 142 9713 9967
mp 9703 9704 9968
intro 9969
mp 9700 1144 9970
intro 9971
gen 9972
mp 131 1144 9973
intro 9974
dne 9975
mp 9696 1144 9976
intro 9977
gen 9978
mp 146 1144 9979
intro 9980
dne 9981
intro 9982
intro 9983
gen 9984
gen 9985
gen 9986
gen 9987
mp 173 9692 9988
intro 9989
+ 719 127
+ 9991 1
= 9992 148
imp 9993 89
all 9994
imp 9995 89
+ 1000 142
+ 9997 1
= 9998 9991
imp 9999 89
all 10000
imp 10001 89
+ 9991 8
= 10003 148
spec 10000 8 1144
+ 9997 18
= 10006 5002
+ 9708 1
= 10006 10008
= 10006 1
+ 127 719
+ 5 10011
+ 1 10012
+ 5498 128
+ 9708 5350
= 1 10015
= 10015 1
+ 9732 5002
+ 9734 8981
= 10019 1
+ 1 10011
+ 5 10021
spec 32 10011 9634
+ 719 5002
+ 5 10024
+ 1000 8981
+ 17 10026
= 10027 25
= 10026 1
+ 1 9991
+ 5 9997
= 10031 8
spec 5074 127 5075
refl 10030
law 10034
subst 10032 9991 10011 10033 10035
+ 1789 8
+ 5 5203
= 10037 10038
all 10039
spec 34 719 1144
spec 10040 1 10041
spec 4958 127 10042
subst 10029 10030 10021 10036 10043
refl 10025
law 10045
subst 10028 10024 10021 10044 10046
+ 9734 1
+ 17 3414
= 10048 10049
spec 9645 719 9646
spec 10050 5002 10051
subst 10020 10025 10022 10047 10052
subst 10020 10022 10013 10023 10053
+ 9732 128
+ 9734 5350
= 10056 10048
refl 10055
law 10058
subst 10057 128 5002 9067 10059
+ 1 5350
= 10015 10061
refl 10014
law 10063
subst 10062 5498 9732 9849 10064
subst 10017 10055 10018 10060 10065
subst 10017 10018 10013 10054 10066
subst 10016 10014 10013 10067 10064
+ 10011 13
+ 142 1000
+ 10070 5426
= 10071 1
+ 1 9732
+ 127 10073
+ 5 9734
+ 142 10075
= 10076 1
+ 127 9732
+ 1 10078
+ 142 9734
+ 5 10080
= 10081 8
+ 142 25
= 10083 9642
spec 9129 5 9130
spec 10084 719 10085
refl 10079
law 10087
subst 10082 10078 10012 10086 10088
spec 9125 9732 9131
subst 10077 10079 10013 10089 10090
+ 719 13
+ 127 10092
+ 1000 5426
+ 142 10094
= 10095 143
= 10094 1
+ 1 5498
+ 5 9708
= 10099 8
refl 10098
law 10101
subst 10100 5498 9732 9849 10102
spec 4958 5 10042
subst 10097 10098 10073 10103 10104
refl 10093
law 10106
subst 10096 10092 10073 10105 10107
+ 10070 1
+ 142 3414
= 10109 10110
= 5499 9126
all 10112
spec 23 127 1144
spec 10113 719 10114
spec 10111 13 10115
subst 10072 10093 10074 10108 10116
subst 10072 10074 10013 10091 10117
+ 10011 8
+ 10070 18
= 10120 10109
refl 10119
law 10122
subst 10121 8 13 5448 10123
+ 1 18
= 10006 10125
refl 10003
law 10127
subst 10126 9991 10011 10033 10128
subst 10010 10119 10069 10124 10129
subst 10010 10069 10013 10118 10130
subst 10010 10013 10014 10068 10131
subst 10009 128 17 9723 10132
subst 10007 5498 142 9713 10133
mp 10004 10005 10134
intro 10135
mp 10002 1144 10136
intro 10137
gen 10138
mp 131 1144 10139
intro 10140
dne 10141
mp 9996 1144 10142
intro 10143
gen 10144
mp 146 1144 10145
intro 10146
dne 10147
intro 10148
intro 10149
gen 10150
gen 10151
gen 10152
gen 10153
mp 160 9990 10154
intro 10155
= 9123 17
spec 3411 8 1144
+ 719 18
= 10159 1
= 10159 13
= 1 9616
refl 5350
law 10163
subst 10162 5350 127 1144 10164
refl 127
law 10166
subst 1354 127 5350 10165 10167
+ 1 8981
+ 9616 5
= 1 10170
= 10170 1
+ 17 719
+ 10173 5
= 10174 1
+ 5 3546
spec 32 142 9634
+ 17 5498
= 10178 25
spec 4710 1 4711
refl 9124
law 10181
subst 10179 143 3546 10180 10182
+ 10173 1
+ 17 3409
= 10184 10185
spec 9645 142 9646
spec 10186 1 10187
subst 10175 9124 10176 10183 10188
subst 10175 10176 10169 10177 10189
= 10170 13
spec 4710 5 4711
refl 5487
law 10193
subst 10191 5350 8981 10192 10194
subst 10172 9666 10169 10190 10195
subst 10171 5487 10169 10196 10194
+ 142 13
+ 719 5426
= 10199 1
+ 5 9616
= 10201 8
refl 10061
law 10203
subst 10202 5350 8981 10192 10204
spec 4959 1 4960
spec 9128 5 10206
subst 10200 10061 10169 10205 10207
= 10159 3409
refl 9123
law 10210
subst 10209 8 13 5448 10211
subst 10160 10198 10169 10208 10212
subst 10160 10169 5487 10197 10213
subst 10161 5350 127 10168 10214
subst 10160 128 17 9723 10215
mp 10157 10158 10216
intro 10217
mp 3413 1144 10218
intro 10219
gen 10220
mp 131 1144 10221
intro 10222
dne 10223
mp 8668 1144 10224
intro 10225
gen 10226
mp 131 1144 10227
intro 10228
dne 10229
intro 10230
intro 10231
gen 10232
gen 10233
gen 10234
mp 141 10156 10235
intro 10236
= 4502 1
spec 121 0 1144
= 8823 1
subst 10240 5 1 1144 4504
mp 10238 10239 10241
intro 10242
intro 10243
gen 10244
gen 10245
mp 126 10237 10246
intro 10247
= 6761 208
spec 115 51 1144
= 1 6
subst 10251 208 298 7633 9409
subst 7610 298 208 10252 7607
mp 10249 10250 10253
intro 10254
gen 10255
mp 118 10248 10256
intro 10257
spec 110 1 1144
mp 3 10259 3087
intro 10260
gen 10261
mp 113 10258 10262
intro 10263
= 6648 1
spec 105 0 1144
mp 10265 10266 7615
intro 10267
gen 10268
mp 108 10264 10269
intro 10270
* 1 0
= 10272 0
spec 100 0 1144
mul0 1
law 10275
mp 10273 10274 10276
intro 10277
gen 10278
mp 103 10271 10279
intro 10280
spec 95 1 1144
mp 56 10282 7626
intro 10283
gen 10284
mp 98 10281 10285
intro 10286
spec 90 51 1144
mp 53 10288 8271
intro 10289
gen 10290
mp 93 10287 10291
intro 10292
* 69 208
* 17 236
= 10294 10295
imp 84 10296
all 10297
* 59 0
* 5 10272
= 10299 10300
ind 84
* 69 0
= 10303 1
= 2865 70
= 1 4052
refl 10272
law 10307
subst 10306 10272 0 10276 10308
refl 4052
law 10310
subst 10305 0 10272 10309 10311
= 1 2865
mul0 5
law 10314
subst 10313 4052 0 10315 10311
subst 2477 4052 10300 10312 10316
mul0 59
law 10318
subst 10304 0 10300 10317 10319
mp 10301 10302 10320
* 822 6
= 10322 1
+ 82 69
* 822 5
+ 10325 822
= 10326 1
+ 83 69
* 127 69
+ 10329 822
= 10330 1
+ 59 5
* 17 10332
+ 69 17
* 127 10334
= 10335 330
= 1 8955
mulS 5 1
law 10338
refl 236
law 10340
subst 10337 236 10332 10339 10341
refl 10333
law 10343
subst 10336 10332 236 10342 10344
= 1 10335
* 127 615
+ 10329 330
= 10347 10348
* 142 8
+ 753 755
= 10350 10351
all 10352
spec 74 17 1144
spec 10353 59 10354
spec 10349 5 10355
subst 10346 10333 10328 10356 10344
subst 10331 10333 10295 10345 10357
+ 1 822
= 10326 10359
refl 10324
law 10361
subst 10360 82 83 1144 10362
subst 10327 10328 10295 10358 10363
mulS 69 1
law 10365
subst 10323 10324 10295 10364 10366
intro 10367
gen 10368
mp 10298 10321 10369
gen 10370
gen 10371
mp 87 10293 10372
intro 10373
* 5458 5
= 10375 1
* 1 18
* 5 5458
= 10378 1
+ 1396 64
+ 1828 1575
= 10381 1
+ 70 64
+ 163 1575
= 10384 2825
spec 66 1 1144
spec 65 5 10386
refl 10383
law 10388
subst 10385 64 59 10387 10389
= 10381 9042
spec 65 17 10386
refl 10380
law 10393
subst 10391 1396 70 10392 10394
subst 10382 10383 77 10390 10395
* 5 128
+ 1828 59
= 10397 10398
spec 73 17 8278
spec 10399 5 10400
subst 10379 10380 77 10396 10401
* 5458 1
* 1 5458
= 10403 10404
spec 66 18 1144
spec 10405 1 10406
subst 10376 10377 77 10402 10407
gen 10408
gen 10409
gen 10410
mp 81 10374 10411
intro 10412
* 17 9186
+ 69 235
= 10414 10415
imp 72 10416
all 10417
* 5 6648
+ 59 4052
= 10419 10420
ind 72
* 17 4502
= 10423 1
= 69 1
+ 59 0
+ 69 0
= 10427 615
refl 10426
law 10429
subst 10428 0 4052 10316 10430
= 1 10427
add0 59
law 10433
subst 10432 10426 59 10434 10430
subst 10425 10426 10420 10431 10435
= 10423 70
refl 10419
law 10438
subst 10437 6648 1 7615 10439
subst 10424 59 10420 10436 10440
mp 10421 10422 10441
* 127 9201
= 10443 1
* 17 9
* 127 9199
= 10446 1
+ 68 17
* 127 18
+ 10449 127
= 10450 1
+ 71 17
+ 822 163
+ 10453 127
= 10454 1
+ 70 17
+ 69 10456
+ 163 127
+ 822 10458
= 10459 823
mulS 17 1
law 10461
subst 8872 235 10456 10462 8874
refl 10457
law 10464
subst 10460 10456 235 10463 10465
+ 10453 1
+ 822 2825
= 10467 10468
+ 3145 1
+ 874 8
= 10470 10471
all 10472
spec 23 69 1144
spec 10473 70 10474
spec 10469 17 10475
subst 10455 10457 10415 10466 10476
= 10450 5002
refl 10448
law 10479
subst 10478 68 71 1144 10480
subst 10451 10452 10415 10477 10481
mulS 17 8
law 10483
subst 10447 10448 10415 10482 10484
= 10443 330
refl 10414
law 10487
subst 10486 9186 9 9204 10488
subst 10444 10445 10415 10485 10489
intro 10490
gen 10491
mp 10418 10442 10492
gen 10493
gen 10494
mp 75 10413 10495
intro 10496
* 208 5
= 236 10498
imp 65 10499
all 10500
= 10272 48
ind 65
= 4052 1
subst 8719 48 0 8718 8721
subst 10504 0 48 10505 10276
mp 10502 10503 10506
= 8955 1
= 10334 1
+ 64 5
* 6 17
= 1 10511
spec 62 1 1144
spec 61 5 10513
refl 10498
law 10515
subst 10512 10498 10510 10514 10516
= 10334 42
refl 10332
law 10519
subst 10518 59 64 1144 10520
subst 10509 10510 10498 10517 10521
subst 10508 10332 10498 10522 10339
intro 10523
gen 10524
mp 10501 10507 10525
gen 10526
mp 67 10497 10527
intro 10528
* 6 208
+ 236 208
= 10530 10531
imp 61 10532
all 10533
+ 10272 0
= 6115 10535
ind 61
= 6119 1
+ 4052 0
= 1 10539
add0 10272
law 10541
refl 10535
law 10543
subst 10540 10535 10272 10542 10544
subst 2477 10272 10535 10545 10309
subst 10538 0 10535 10546 6123
mp 10536 10537 10547
* 183 6
= 10549 1
+ 3444 183
= 10551 1
+ 60 6
+ 69 5
+ 10554 183
= 10555 1
+ 60 5
s 10557
+ 10554 17
s 10559
= 10560 1
+ 10332 1
s 10562
+ 10334 5
s 10564
= 10565 1
+ 10332 208
+ 10334 6
= 10568 9434
refl 10567
law 10570
subst 10569 10332 236 10342 10571
= 1 10568
addS 10332 1
law 10574
subst 10573 10567 10563 10575 10571
subst 10566 10567 10531 10572 10576
= 10560 208
+ 10554 1
+ 615 5
= 10579 10580
+ 3078 1
+ 823 5
= 10582 10583
all 10584
spec 29 59 1144
spec 10585 1 10586
spec 10581 5 10587
refl 10558
law 10589
subst 10578 10557 10562 10588 10590
subst 10561 10563 10531 10577 10591
addS 60 5
law 10593
subst 10556 10558 10531 10592 10594
= 10551 9438
subst 10596 58 60 1144 6252
subst 10552 10553 10531 10595 10597
mulS 6 1
law 10599
subst 10550 6250 10531 10598 10600
intro 10601
gen 10602
mp 10534 10548 10603
gen 10604
mp 63 10529 10605
intro 10606
* 51 208
= 10608 208
imp 56 10609
all 10610
* 51 0
= 10612 0
ind 56
mul0 51
law 10615
mp 10613 10614 10616
* 51 6
= 10618 1
+ 55 51
+ 6704 51
= 10621 1
+ 55 0
s 10623
+ 6704 0
s 10625
= 10626 1
subst 7625 55 1 1144 7628
= 10626 208
add0 55
law 10630
refl 10624
law 10632
subst 10629 10623 55 10631 10633
subst 10627 7596 208 10628 10634
addS 55 0
law 10636
subst 10622 10624 208 10635 10637
mulS 51 1
law 10639
subst 10619 10620 208 10638 10640
intro 10641
gen 10642
mp 10611 10617 10643
mp 57 10607 10644
intro 10645
= 8267 1
+ 10272 1
+ 4052 5
= 10649 1
= 10649 13
refl 10648
law 10652
subst 10651 10272 0 10276 10653
subst 10650 2 1 3087 10654
mulS 1 0
law 10656
subst 10647 10648 1 10655 10657
gen 10658
mp 54 10646 10659
intro 10660
* 0 208
= 10662 0
imp 49 10663
all 10664
= 344 0
ind 49
mp 10666 10667 8436
* 0 6
= 10669 1
+ 48 0
+ 3090 0
= 10672 1
add0 48
law 10674
subst 10673 48 0 1144 10675
mulS 0 1
law 10677
subst 10670 10671 0 10676 10678
intro 10679
gen 10680
mp 10665 10668 10681
mp 50 10661 10682
intro 10683
= 128 25
imp 10685 8881
= 143 8
imp 10687 3164
all 10688
spec 40 17 1144
spec 10689 5 10690
spec 10686 1 10691
= 150 1
= 4967 1
spec 14 5 7606
subst 10694 13 8 10695 1144
subst 10693 42 8 10696 5005
mp 36 10692 10697
intro 10698
gen 10699
gen 10700
gen 10701
mp 47 10684 10702
intro 10703
+ 17 208
= 10705 9186
imp 10706 37
imp 38 10707
all 10708
= 4502 6648
imp 10710 119
ind 38
subst 10240 6648 1 7615 1144
subst 890 4502 1 10713 9452
intro 10714
mp 10711 10712 10715
= 9515 9
inj 25 8
law 10718
+ 127 6
= 10720 1
subst 10721 9186 9 9204 1144
= 1 10720
addS 17 1
law 10724
refl 10705
law 10726
subst 10723 10705 9515 10725 10727
subst 9518 10705 9 10722 10728
mp 10717 10719 10729
mp 36 1144 10730
intro 10731
intro 10732
gen 10733
mp 10709 10716 10734
gen 10735
gen 10736
mp 41 10704 10737
intro 10738
+ 127 18
= 10740 1
+ 5458 5
= 10742 1
+ 5426 1
+ 5553 1
+ 17 128
= 10745 10746
spec 9645 17 9646
spec 10747 1 10748
= 10742 13
spec 5003 5 5004
refl 19
law 10752
subst 10750 18 5426 10751 10753
subst 10743 10744 31 10749 10754
= 1 10742
+ 5458 1
+ 127 25
= 10757 10758
= 5487 9123
all 10760
spec 23 17 1144
spec 10761 5 10762
spec 10759 1 10763
subst 10756 19 20 10764 10753
subst 10741 19 31 10755 10765
gen 10766
gen 10767
gen 10768
mp 35 10739 10769
intro 10770
+ 17 13
+ 150 17
= 1 10773
spec 10761 1 10762
spec 9644 5 10775
refl 26
law 10777
subst 10774 26 10772 10776 10778
= 10740 128
refl 20
law 10781
subst 10780 8 13 5448 10782
subst 10741 10772 26 10779 10783
subst 10743 20 26 10784 10764
gen 10785
gen 10786
gen 10787
mp 30 10771 10788
intro 10789
+ 18 208
+ 17 9186
= 10791 10792
imp 21 10793
all 10794
+ 8 0
+ 5 6648
= 10796 10797
ind 21
+ 18 0
= 10800 1
= 18 25
= 1 4502
refl 6648
law 10804
subst 10803 6648 1 7615 10805
refl 8
law 10807
subst 10802 1 6648 10806 10808
add0 8
law 10810
subst 10801 8 10797 10809 10811
mp 10798 10799 10812
+ 5458 6
= 10814 1
s 19
s 10742
= 10817 1
s 20
s 10740
= 10820 1
+ 17 9
+ 127 9199
= 10823 128
refl 10822
law 10825
subst 10824 9 9186 9207 10826
= 1 10823
addS 17 8
law 10829
subst 10828 10822 10819 10830 10826
subst 10821 10822 10792 10827 10831
= 10817 208
refl 10816
law 10834
subst 10833 19 20 1144 10835
subst 10818 10819 10792 10832 10836
addS 18 1
law 10838
subst 10815 10816 10792 10837 10839
intro 10840
gen 10841
mp 10795 10813 10842
gen 10843
gen 10844
mp 24 10790 10845
intro 10846
+ 208 5
= 9186 10848
imp 14 10849
all 10850
= 6648 2
ind 14
= 1 5488
refl 2
law 10855
subst 10854 2 1 3087 10856
subst 10238 1 2 10857 7615
mp 10852 10853 10858
s 13
+ 6 17
= 1 10861
spec 11 1 1144
spec 10 5 10863
refl 10848
law 10865
subst 10862 10848 10860 10864 10866
= 9199 208
refl 9
law 10869
subst 10868 8 13 1144 10870
subst 9200 10860 10848 10867 10871
subst 9446 9 10848 10872 9204
intro 10873
gen 10874
mp 10851 10859 10875
gen 10876
mp 16 10847 10877
intro 10878
+ 6 208
s 9186
= 10880 10881
imp 10 10882
all 10883
+ 208 0
= 10885 7611
ind 10
+ 6 0
= 10888 1
subst 9387 1 6648 10806 9409
add0 208
law 10891
subst 10889 208 7611 10890 10892
mp 10886 10887 10893
+ 183 6
= 10895 1
s 7
s 9447
= 10898 1
s 9
s 9199
= 10901 208
refl 10900
law 10903
subst 10902 9 9186 9207 10904
= 10898 208
refl 10897
law 10907
subst 10906 7 9 1144 10908
subst 10899 10900 10881 10905 10909
addS 6 1
law 10911
subst 10896 10897 10881 10910 10912
intro 10913
gen 10914
mp 10884 10894 10915
gen 10916
mp 12 10879 10917
intro 10918
+ 0 208
= 10920 208
imp 3 10921
all 10922
= 8431 0
ind 3
mp 10924 10925 8433
+ 0 6
= 10927 1
s 2
s 5488
= 10930 208
refl 10929
law 10932
subst 10931 2 1 1144 10933
addS 0 1
law 10935
subst 10928 10929 208 10934 10936
intro 10937
gen 10938
mp 10923 10926 10939
mp 4 10919 10940"
run_cmd FermatSqCoprimePA.PeanisMeta.Checked.install ``target ``certificate `FermatSqCoprimeReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ FermatSqCoprimePA.Peanis.Derives .pa [] target :=
  (FermatSqCoprimePA.Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : FermatSqCoprimePA.Peanis.Env) : FermatSqCoprimePA.Peanis.Holds ρ target :=
  FermatSqCoprimePA.Peanis.accept_sound verified ρ
theorem paConsistent : ¬ FermatSqCoprimePA.Peanis.Derives .pa [] .bot := FermatSqCoprimePA.Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = ((n0 * n0) + (n1 * n1))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (n2 = (Nat.succ 0)))))) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = ((n0 * n0) + (n1 * n1))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = (n0 * n1)) → False)) → False) → (n2 = (Nat.succ 0)))))) → False)) → False))) :=
  FermatSqCoprimePA.Peanis.export_negative verified FermatSqCoprimePA.Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = ((n0 * n0) + (n1 * n1)))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → (n2 = (Nat.succ 0)))))) ∧ ((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = ((n0 * n0) + (n1 * n1)))) → ((∃ n3 : Nat, ((n2 * n3) = (n0 * n1))) → (n2 = (Nat.succ 0))))))))) :=
  FermatSqCoprimePA.Peanis.export_correct verified FermatSqCoprimePA.Peanis.emptyEnv em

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
end FermatSqCoprimeReplay
