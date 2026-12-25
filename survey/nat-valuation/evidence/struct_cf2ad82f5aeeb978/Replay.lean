-- Self-contained Peanis certificate. Use Lean 4.33.1. See exported at the end.
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace Peanis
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

end Peanis



namespace Peanis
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

end Peanis



namespace Peanis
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

end Peanis



namespace Peanis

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

end Peanis



namespace Peanis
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

end Peanis



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace Peanis.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``Peanis.Term.var
  | "z" => some ``Peanis.Term.zero
  | "s" => some ``Peanis.Term.succ
  | "+" => some ``Peanis.Term.add
  | "*" => some ``Peanis.Term.mul
  | "bot" => some ``Peanis.Form.bot
  | "=" => some ``Peanis.Form.eq
  | "in" => some ``Peanis.Form.mem
  | "imp" => some ``Peanis.Form.imp
  | "all" => some ``Peanis.Form.allN
  | "allS" => some ``Peanis.Form.allS
  | "refl" => some ``Peanis.Law.refl
  | "inj" => some ``Peanis.Law.injective
  | "nz" => some ``Peanis.Law.nonzero
  | "add0" => some ``Peanis.Law.addZero
  | "addS" => some ``Peanis.Law.addSucc
  | "mul0" => some ``Peanis.Law.mulZero
  | "mulS" => some ``Peanis.Law.mulSucc
  | "?" => some ``Peanis.Proof.hole
  | "hyp" => some ``Peanis.Proof.hyp
  | "law" => some ``Peanis.Proof.law
  | "intro" => some ``Peanis.Proof.intro
  | "mp" => some ``Peanis.Proof.app
  | "dne" => some ``Peanis.Proof.dne
  | "gen" => some ``Peanis.Proof.genN
  | "genS" => some ``Peanis.Proof.genS
  | "spec" => some ``Peanis.Proof.specN
  | "specS" => some ``Peanis.Proof.specS
  | "subst" => some ``Peanis.Proof.subst
  | "ind" => some ``Peanis.Proof.ind
  | "comp" => some ``Peanis.Proof.comp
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

end Peanis.Export



/- Reduce memory during independent replay. Each block discharges only
   ordinary cuts in the given proof, in order. A non-cut leaves the whole
   remaining proof for the original checker. -/
namespace Peanis.ReplayBlock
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

end Peanis.ReplayBlock


namespace Replay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n6
v n0
+ 0 1
z
s 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
v n3
= 10 3
imp 9 11
v n4
= 13 3
imp 14 11
s 4
+ 16 1
v n1
* 4 18
s 19
= 17 20
imp 21 6
all 22
imp 23 6
v n2
* 1 20
+ 26 4
= 25 27
imp 28 6
all 29
imp 30 6
imp 31 6
imp 24 32
imp 33 6
s 25
+ 35 1
v n9
= 36 37
imp 38 6
all 39
imp 40 6
s 18
+ 42 1
* 35 10
s 44
= 43 45
imp 46 6
all 47
imp 48 6
* 1 45
+ 50 18
= 13 51
imp 52 6
all 53
imp 54 6
imp 55 6
imp 49 56
imp 57 6
v n11
* 18 59
s 60
+ 61 1
s 35
* 63 10
s 64
= 62 65
imp 66 6
all 67
imp 68 6
* 1 65
+ 70 60
= 13 71
imp 72 6
all 73
imp 74 6
imp 75 6
imp 69 76
imp 77 6
imp 58 78
imp 41 79
all 80
all 81
s 10
+ 83 1
v n7
s 85
* 86 18
s 87
= 84 88
imp 89 6
all 90
imp 91 6
* 1 88
+ 93 10
= 25 94
imp 95 6
all 96
imp 97 6
imp 98 6
imp 92 99
imp 100 6
imp 101 6
imp 82 102
imp 103 6
imp 104 6
imp 34 105
imp 106 6
imp 107 6
all 108
imp 109 6
imp 110 6
all 111
imp 112 6
* 1 18
v n5
= 114 115
imp 116 6
imp 113 117
imp 118 6
imp 119 6
all 120
imp 121 6
= 17 0
imp 123 6
all 124
imp 125 6
imp 14 6
* 0 1
= 128 18
imp 129 6
all 130
imp 131 6
imp 132 6
imp 127 133
imp 126 134
imp 135 6
imp 122 136
imp 137 6
imp 138 6
imp 15 139
imp 140 6
imp 141 6
imp 12 142
imp 143 6
imp 144 6
all 145
imp 146 6
= 36 85
imp 148 6
all 149
imp 150 6
* 18 37
s 152
+ 153 1
= 154 65
imp 155 6
all 156
imp 157 6
+ 70 152
= 13 159
imp 160 6
all 161
imp 162 6
imp 163 6
imp 158 164
imp 165 6
imp 58 166
imp 151 167
all 168
all 169
s 13
+ 171 1
s 115
* 173 18
s 174
= 172 175
imp 176 6
all 177
imp 178 6
* 1 175
+ 180 13
= 25 181
imp 182 6
all 183
imp 184 6
imp 185 6
imp 179 186
imp 187 6
imp 188 6
imp 170 189
imp 190 6
imp 191 6
imp 34 192
imp 193 6
imp 194 6
all 195
imp 196 6
imp 197 6
all 198
imp 199 6
= 1 3
imp 9 201
imp 14 201
= 36 0
imp 204 6
all 205
imp 206 6
imp 207 79
all 208
all 209
* 171 18
s 211
= 84 212
imp 213 6
all 214
imp 215 6
* 1 212
+ 217 10
= 25 218
imp 219 6
all 220
imp 221 6
imp 222 6
imp 216 223
imp 224 6
imp 225 6
imp 210 226
imp 227 6
imp 228 6
imp 34 229
imp 230 6
imp 231 6
all 232
imp 233 6
imp 234 6
all 235
imp 236 6
* 1 25
= 238 115
imp 239 6
imp 237 240
imp 241 6
imp 242 6
all 243
imp 244 6
= 128 25
imp 246 6
all 247
imp 248 6
imp 249 6
imp 127 250
imp 126 251
imp 252 6
imp 245 253
imp 254 6
imp 255 6
imp 203 256
imp 257 6
imp 258 6
imp 202 259
imp 260 6
imp 261 6
all 262
imp 263 6
* 18 1
= 265 10
imp 264 266
imp 200 267
imp 147 268
all 269
all 270
all 271
all 272
all 273"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "z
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
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
= 8 0
imp 216 191
all 217
all 218
* 17 193
* 5 193
= 220 221
imp 222 37
imp 117 223
all 224
all 225
all 226
all 223
all 228
all 229
s 51
+ 231 1
* 51 5
s 233
= 232 234
imp 235 89
all 236
imp 237 89
* 1 234
+ 239 51
= 17 240
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 169 0
imp 248 89
all 249
imp 250 89
* 168 112
s 252
= 7 253
imp 254 89
all 255
imp 256 89
* 1 253
+ 258 5
= 127 259
imp 260 89
all 261
imp 262 89
imp 263 89
imp 257 264
imp 265 89
v n5
* 5 267
s 268
+ 269 1
s 168
* 271 112
s 272
= 270 273
imp 274 89
all 275
imp 276 89
* 1 273
+ 278 268
= 127 279
imp 280 89
all 281
imp 282 89
imp 283 89
imp 277 284
imp 285 89
imp 266 286
imp 251 287
all 288
all 289
imp 247 89
imp 290 291
imp 292 89
imp 293 89
imp 247 294
imp 295 89
imp 296 89
all 297
imp 298 89
imp 299 89
all 300
imp 301 89
all 302
+ 51 1
= 304 6
imp 305 89
all 306
imp 307 89
all 308
= 304 17
imp 310 89
all 311
imp 312 89
= 304 5
imp 314 89
all 315
imp 316 89
= 304 69
imp 318 89
all 319
imp 320 89
imp 317 321
imp 313 322
all 323
all 324
* 112 1
= 326 17
imp 327 89
all 328
imp 329 89
= 326 69
imp 331 89
all 332
imp 333 89
imp 330 334
all 335
all 336
all 337
imp 173 108
all 339
all 340
= 25 69
imp 342 89
all 343
imp 344 89
imp 317 345
all 346
all 347
= 8 112
imp 349 89
all 350
imp 351 89
= 59 17
imp 353 89
all 354
imp 355 89
imp 352 356
imp 317 357
all 358
imp 121 89
imp 359 360
imp 361 89
imp 362 89
imp 317 363
imp 364 89
imp 365 89
all 366
imp 367 89
all 368
all 369
s 112
= 7 371
imp 372 89
all 373
imp 374 89
* 371 1
+ 376 5
= 377 17
imp 378 89
all 379
imp 380 89
imp 381 89
imp 375 382
imp 383 89
imp 384 89
all 385
imp 386 89
all 387
all 388
* 253 1
+ 390 5
= 391 127
imp 392 89
all 393
imp 394 89
imp 395 89
imp 257 396
imp 397 89
imp 398 266
all 399
all 400
all 401
all 402
imp 266 89
all 404
imp 405 89
all 406
all 407
all 408
imp 317 197
all 410
* 5 5
* 5 412
s 413
= 58 414
imp 415 89
all 416
imp 417 89
imp 317 418
all 419
* 112 17
* 421 59
* 148 70
= 422 423
all 424
all 425
all 426
all 427
= 304 127
imp 429 89
all 430
imp 431 89
= 8 127
imp 433 89
all 434
imp 435 89
= 59 267
imp 437 89
all 438
imp 439 89
imp 436 440
imp 317 441
all 442
= 25 112
imp 444 89
all 445
imp 446 89
= 7 17
imp 448 89
all 449
imp 450 89
* 168 267
s 452
* 453 5
* 371 267
s 455
* 456 1
s 457
= 454 458
imp 459 89
all 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 451 465
imp 447 466
imp 443 467
imp 432 468
all 469
all 470
all 471
all 472
s 70
* 5 474
+ 475 1
* 17 476
s 477
s 69
* 479 474
= 478 480
all 481
all 482
all 483
= 59 112
imp 485 89
all 486
imp 487 89
imp 204 488
imp 317 489
all 490
= 7 112
imp 492 89
all 493
imp 494 89
* 6 127
s 496
* 497 1
* 371 127
s 499
* 500 17
s 501
= 498 502
imp 503 89
all 504
imp 505 89
imp 495 506
all 507
imp 508 89
all 509
imp 510 89
imp 491 511
imp 313 512
all 513
all 514
s 376
+ 421 5
* 516 517
+ 17 518
* 1 517
+ 520 17
* 521 371
+ 522 5
= 519 523
all 524
all 525
all 526
all 527
= 169 500
imp 529 89
all 530
imp 531 89
* 1 500
+ 533 17
= 267 534
imp 535 89
all 536
imp 537 89
imp 538 89
imp 532 539
imp 540 89
* 500 1
= 542 5
imp 543 89
all 544
imp 545 89
+ 267 5
= 547 534
imp 548 89
all 549
imp 550 89
imp 551 89
imp 532 552
imp 553 89
imp 546 554
imp 541 555
all 556
all 557
all 558
all 559
all 560
= 304 112
imp 562 89
all 563
imp 564 89
= 59 127
imp 566 89
all 567
imp 568 89
imp 352 569
imp 317 570
all 571
= 5 534
imp 573 89
all 574
imp 575 89
imp 576 89
imp 532 577
imp 578 89
= 169 267
imp 580 89
all 581
imp 582 89
v n6
* 168 584
s 585
= 7 586
imp 587 89
all 588
imp 589 89
v n7
* 1 586
+ 592 5
= 591 593
imp 594 89
all 595
imp 596 89
imp 597 89
imp 590 598
imp 599 89
= 112 593
imp 601 89
all 602
imp 603 89
imp 604 89
imp 590 605
imp 606 89
imp 600 607
imp 583 608
all 609
all 610
imp 611 89
imp 579 612
imp 613 89
imp 614 89
all 615
imp 616 89
imp 352 617
imp 572 618
imp 565 619
all 620
all 621
all 622
all 623
imp 266 436
all 625
all 626
all 627
all 628
imp 200 451
all 630
all 631
s 127
+ 633 1
s 267
= 634 635
imp 636 89
all 637
imp 638 89
* 633 5
+ 640 112
= 641 267
* 633 1
+ 643 17
= 644 267
imp 645 204
imp 642 646
imp 639 647
all 648
all 649
all 650
all 651
all 652
all 653
= 169 371
imp 655 89
all 656
imp 657 89
+ 376 17
= 659 127
imp 660 89
all 661
imp 662 89
imp 663 89
imp 658 664
imp 665 89
= 377 127
imp 667 89
all 668
imp 669 89
imp 670 89
imp 375 671
imp 672 89
imp 673 104
imp 666 674
all 675
all 676
all 677
all 678
imp 266 398
all 680
all 681
all 682
all 683
= 7 500
imp 685 89
all 686
imp 687 89
+ 533 5
= 267 689
imp 690 89
all 691
imp 692 89
imp 693 89
imp 688 694
imp 695 89
imp 696 104
imp 541 697
all 698
all 699
all 700
all 701
all 702
= 128 5
imp 704 89
all 705
imp 706 89
* 168 127
s 708
= 7 709
imp 710 89
all 711
imp 712 89
* 1 709
+ 714 5
= 112 715
imp 716 89
all 717
imp 718 89
imp 719 89
imp 713 720
imp 721 89
imp 600 722
imp 583 723
all 724
all 725
imp 726 89
all 727
imp 728 89
imp 707 729
imp 359 730
imp 317 731
all 732
all 733
all 734
all 735
+ 371 1
s 640
= 737 738
imp 739 89
all 740
imp 741 89
* 1 738
+ 743 112
= 17 744
imp 745 89
all 746
imp 747 89
imp 748 89
imp 742 749
imp 750 89
= 169 584
imp 752 89
all 753
imp 754 89
* 168 591
s 756
= 7 757
imp 758 89
all 759
imp 760 89
v n8
* 1 757
+ 763 5
= 762 764
imp 765 89
all 766
imp 767 89
imp 768 89
imp 761 769
imp 770 89
imp 771 266
imp 755 772
all 773
all 774
imp 775 89
imp 751 776
imp 777 89
imp 778 89
all 779
imp 780 89
imp 781 89
all 782
imp 783 89
all 784
all 785
all 786
all 787
* 168 762
s 789
= 7 790
imp 791 89
all 792
imp 793 89
v n9
* 1 790
+ 796 5
= 795 797
imp 798 89
all 799
imp 800 89
imp 801 89
imp 794 802
imp 803 89
imp 804 600
imp 583 805
all 806
all 807
= 169 112
imp 809 89
all 810
imp 811 89
= 267 715
imp 813 89
all 814
imp 815 89
imp 816 89
imp 713 817
imp 818 89
imp 819 600
imp 812 820
imp 808 821
all 822
all 823
all 824
all 825
all 826
all 827
all 828
* 5 591
s 830
+ 831 1
= 832 273
imp 833 89
all 834
imp 835 89
+ 278 830
= 127 837
imp 838 89
all 839
imp 840 89
imp 841 89
imp 836 842
imp 843 89
imp 266 844
imp 755 845
all 846
all 847
imp 751 89
imp 848 849
imp 850 89
imp 851 89
imp 247 852
imp 853 89
imp 854 89
all 855
imp 856 89
imp 857 89
all 858
imp 859 89
s 584
= 169 861
imp 862 89
all 863
imp 864 89
imp 865 845
all 866
all 867
* 112 267
s 869
+ 870 1
s 633
* 872 5
s 873
= 871 874
imp 875 89
all 876
imp 877 89
* 1 874
+ 879 869
= 17 880
imp 881 89
all 882
imp 883 89
imp 884 89
imp 878 885
imp 886 89
imp 887 89
imp 868 888
imp 889 89
imp 890 89
imp 247 891
imp 892 89
imp 893 89
all 894
imp 895 89
imp 896 89
all 897
imp 898 89
imp 860 899
all 900
all 901
all 902
imp 860 89
all 904
imp 905 89
all 906
all 907
* 5 584
s 909
+ 910 1
= 911 273
imp 912 89
all 913
imp 914 89
+ 278 909
= 127 916
imp 917 89
all 918
imp 919 89
imp 920 89
imp 915 921
imp 922 89
imp 266 923
imp 251 924
all 925
all 926
= 737 234
imp 928 89
all 929
imp 930 89
+ 239 112
= 17 932
imp 933 89
all 934
imp 935 89
imp 936 89
imp 931 937
imp 938 89
imp 939 89
imp 927 940
imp 941 89
imp 942 89
imp 247 943
imp 944 89
imp 945 89
all 946
imp 947 89
imp 948 89
all 949
imp 950 89
= 1 51
imp 951 952
all 953
all 954
= 737 874
imp 956 89
all 957
imp 958 89
+ 879 112
= 17 960
imp 961 89
all 962
imp 963 89
imp 964 89
imp 959 965
imp 966 89
imp 967 89
imp 868 968
imp 969 89
imp 970 89
imp 247 971
imp 972 89
imp 973 89
all 974
imp 975 89
imp 976 89
all 977
imp 978 89
= 169 591
imp 980 89
all 981
imp 982 89
* 5 762
s 984
+ 985 1
= 986 273
imp 987 89
all 988
imp 989 89
+ 278 984
= 127 991
imp 992 89
all 993
imp 994 89
imp 995 89
imp 990 996
imp 997 89
imp 266 998
imp 983 999
all 1000
all 1001
* 635 5
s 1003
= 737 1004
imp 1005 89
all 1006
imp 1007 89
* 1 1004
+ 1009 112
= 17 1010
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
imp 1008 1015
imp 1016 89
imp 1017 89
imp 1002 1018
imp 1019 89
imp 1020 89
imp 247 1021
imp 1022 89
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
all 1027
imp 1028 89
* 1 112
= 5 1030
imp 1031 89
imp 1029 1032
imp 1033 89
imp 1034 89
all 1035
imp 1036 89
imp 979 1037
all 1038
all 1039
all 1040
imp 860 317
all 1042
all 1043
imp 317 1044
all 1045
= 128 51
imp 1047 89
all 1048
imp 1049 89
= 5 0
imp 1050 1051
= 17 0
imp 1053 1051
* 5 795
s 1055
+ 1056 1
= 1057 273
imp 1058 89
all 1059
imp 1060 89
+ 278 1055
= 127 1062
imp 1063 89
all 1064
imp 1065 89
imp 1066 89
imp 1061 1067
imp 1068 89
imp 266 1069
imp 983 1070
all 1071
all 1072
imp 1073 1018
imp 1074 89
imp 1075 89
imp 247 1076
imp 1077 89
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
all 1082
imp 1083 89
= 64 112
imp 1085 89
imp 1084 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
= 232 127
imp 1092 89
all 1093
imp 1094 89
imp 1053 89
* 127 1
= 1097 5
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
imp 1096 1102
imp 1095 1103
imp 1104 89
imp 1091 1105
imp 1106 89
imp 1107 89
imp 1054 1108
imp 1109 89
imp 1110 89
imp 1052 1111
imp 1112 89
imp 1113 1052
all 1114
all 1115
all 1116
all 1117
+ 267 1
= 1119 51
imp 1120 89
all 1121
imp 1122 89
imp 1123 1053
= 112 0
imp 1125 1053
= 169 762
imp 1127 89
all 1128
imp 1129 89
v n10
* 5 1131
s 1132
+ 1133 1
= 1134 273
imp 1135 89
all 1136
imp 1137 89
+ 278 1132
= 127 1139
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
imp 1138 1144
imp 1145 89
imp 266 1146
imp 1130 1147
all 1148
all 1149
* 861 5
s 1151
= 737 1152
imp 1153 89
all 1154
imp 1155 89
* 1 1152
+ 1157 112
= 17 1158
imp 1159 89
all 1160
imp 1161 89
imp 1162 89
imp 1156 1163
imp 1164 89
imp 1165 89
imp 1150 1166
imp 1167 89
imp 1168 89
imp 247 1169
imp 1170 89
imp 1171 89
all 1172
imp 1173 89
imp 1174 89
all 1175
imp 1176 89
* 1 17
= 1178 127
imp 1179 89
imp 1177 1180
imp 1181 89
imp 1182 89
all 1183
imp 1184 89
= 232 267
imp 1186 89
all 1187
imp 1188 89
imp 1125 89
* 267 1
= 1191 17
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
imp 1190 1196
imp 1189 1197
imp 1198 89
imp 1185 1199
imp 1200 89
imp 1201 89
imp 1126 1202
imp 1203 89
imp 1204 89
imp 1124 1205
imp 1206 89
imp 1084 317
imp 1207 1208
all 1209
all 1210
all 1211
all 1212
all 1213
= 634 1004
imp 1215 89
all 1216
imp 1217 89
+ 1009 127
= 17 1219
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
imp 1218 1224
imp 1225 89
imp 1226 89
imp 1002 1227
imp 1228 89
imp 1229 89
imp 247 1230
imp 1231 89
imp 1232 89
all 1233
imp 1234 89
imp 1235 89
all 1236
imp 1237 89
imp 1029 104
imp 1238 1239
all 1240
all 1241
all 1242
all 1243
imp 1084 1085
imp 1207 1245
all 1246
all 1247
all 1248
all 1249
all 1250
= 70 5
imp 1252 89
all 1253
imp 1254 89
= 326 5
imp 1256 89
all 1257
imp 1258 89
imp 1255 1259
imp 330 1260
all 1261
all 1262
all 1263
imp 755 1070
all 1265
all 1266
imp 1267 849
imp 1268 89
imp 1269 89
imp 247 1270
imp 1271 89
imp 1272 89
all 1273
imp 1274 89
imp 1275 89
all 1276
imp 1277 89
+ 762 584
= 169 1279
imp 1280 89
all 1281
imp 1282 89
imp 1283 1070
all 1284
all 1285
* 267 112
s 1287
+ 1288 1
+ 584 127
s 1290
* 1291 5
s 1292
= 1289 1293
imp 1294 89
all 1295
imp 1296 89
* 1 1293
+ 1298 1287
= 17 1299
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
imp 1297 1304
imp 1305 89
imp 1306 89
imp 1286 1307
imp 1308 89
imp 1309 89
imp 247 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
all 1316
imp 1317 89
imp 1278 1318
all 1319
all 1320
imp 860 1321
all 1322
all 1323
all 1324
imp 1130 1070
all 1326
all 1327
= 634 1152
imp 1329 89
all 1330
imp 1331 89
+ 1157 127
= 17 1333
imp 1334 89
all 1335
imp 1336 89
imp 1337 89
imp 1332 1338
imp 1339 89
imp 1340 89
imp 1328 1341
imp 1342 89
imp 1343 89
imp 247 1344
imp 1345 89
imp 1346 89
all 1347
imp 1348 89
imp 1349 89
all 1350
imp 1351 89
imp 1084 1255
imp 1352 1353
imp 132 1354
all 1355
all 1356
all 1357
all 1358
all 1359
* 421 1
= 1361 148
imp 1362 89
all 1363
imp 1364 89
imp 1365 1255
imp 1096 1366
all 1367
all 1368
all 1369
imp 983 1147
all 1371
all 1372
imp 1373 1018
imp 1374 89
imp 1375 89
imp 247 1376
imp 1377 89
imp 1378 89
all 1379
imp 1380 89
imp 1381 89
all 1382
imp 1383 89
imp 1384 1085
all 1385
= 1191 5
imp 1387 89
all 1388
imp 1389 89
imp 1390 89
= 169 795
imp 1392 89
all 1393
imp 1394 89
imp 1395 1147
all 1396
all 1397
s 591
* 1399 5
s 1400
= 737 1401
imp 1402 89
all 1403
imp 1404 89
* 1 1401
+ 1406 112
= 17 1407
imp 1408 89
all 1409
imp 1410 89
imp 1411 89
imp 1405 1412
imp 1413 89
imp 1414 89
imp 1398 1415
imp 1416 89
imp 1417 89
imp 247 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 1423 89
all 1424
imp 1425 89
imp 1426 569
all 1427
= 128 17
imp 1429 89
all 1430
imp 1431 89
imp 1428 1432
imp 1432 1428
imp 1434 89
imp 1433 1435
imp 1436 89
imp 1391 1437
imp 1386 1438
imp 1096 1439
imp 1189 1440
all 1441
all 1442
all 1443
all 1444
all 1445
all 1245
imp 1113 1447
all 1448
all 1449
all 1450
all 1451
imp 1113 1104
all 1453
all 1454
all 1455
all 1456
imp 1084 569
all 1458
imp 1113 1459
all 1460
all 1461
all 1462
all 1463
= 113 51
imp 1465 89
all 1466
imp 1467 89
imp 1468 1051
= 0 0
imp 1470 1051
= 64 0
imp 1472 89
imp 1029 1473
imp 1474 89
imp 1475 89
all 1476
imp 1477 89
= 232 112
imp 1479 89
all 1480
imp 1481 89
imp 1470 89
imp 1259 89
imp 1483 1484
imp 1482 1485
imp 1486 89
imp 1478 1487
imp 1488 89
imp 1489 89
imp 1471 1490
imp 1491 89
imp 1492 89
imp 1469 1493
imp 1494 89
imp 1495 1051
all 1496
all 1497
all 1498
+ 584 1
= 1500 51
imp 1501 89
all 1502
imp 1503 89
imp 1504 1125
= 127 0
imp 1506 1125
v n11
* 5 1508
s 1509
+ 1510 1
= 1511 273
imp 1512 89
all 1513
imp 1514 89
+ 278 1509
= 127 1516
imp 1517 89
all 1518
imp 1519 89
imp 1520 89
imp 1515 1521
imp 1522 89
imp 266 1523
imp 1395 1524
all 1525
all 1526
imp 1527 1415
imp 1528 89
imp 1529 89
imp 247 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
= 1030 267
imp 1539 89
imp 1538 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
= 232 584
imp 1546 89
all 1547
imp 1548 89
imp 1506 89
* 584 1
= 1551 112
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
imp 1550 1556
imp 1549 1557
imp 1558 89
imp 1545 1559
imp 1560 89
imp 1561 89
imp 1507 1562
imp 1563 89
imp 1564 89
imp 1505 1565
imp 1566 89
imp 1504 1051
imp 1506 1051
imp 983 1524
all 1570
all 1571
imp 1572 1018
imp 1573 89
imp 1574 89
imp 247 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
= 64 267
imp 1584 89
imp 1583 1585
imp 1586 89
imp 1587 89
all 1588
imp 1589 89
= 1551 5
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
imp 1550 1595
imp 1549 1596
imp 1597 89
imp 1590 1598
imp 1599 89
imp 1600 89
imp 1569 1601
imp 1602 89
imp 1603 89
imp 1568 1604
imp 1605 89
= 112 5
imp 1606 1607
imp 1567 1608
all 1609
all 1610
all 1611
all 1612
all 1613
all 1614
= 17 1
imp 1606 1616
imp 1567 1617
all 1618
all 1619
all 1620
all 1621
all 1622
all 1623
imp 1538 1585
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1629 1598
imp 1630 89
imp 1631 89
imp 1507 1632
imp 1633 89
imp 1634 89
imp 1505 1635
imp 1636 89
imp 1637 89
all 1638
hyp
= 69 127
+ 591 1
= 1642 51
imp 1643 89
all 1644
imp 1645 89
imp 1646 191
= 267 0
imp 1648 191
v n12
* 5 1650
s 1651
+ 1652 1
= 1653 273
imp 1654 89
all 1655
imp 1656 89
+ 278 1651
= 127 1658
imp 1659 89
all 1660
imp 1661 89
imp 1662 89
imp 1657 1663
imp 1664 89
imp 266 1665
imp 755 1666
all 1667
all 1668
imp 1669 849
imp 1670 89
imp 1671 89
imp 247 1672
imp 1673 89
imp 1674 89
all 1675
imp 1676 89
imp 1677 89
all 1678
imp 1679 89
= 1030 584
imp 1681 89
imp 1680 1682
imp 1683 89
imp 1684 89
all 1685
imp 1686 89
= 232 591
imp 1688 89
all 1689
imp 1690 89
imp 1648 89
* 591 1
= 1693 112
imp 1694 89
all 1695
imp 1696 89
imp 1697 89
imp 1692 1698
imp 1691 1699
imp 1700 89
imp 1687 1701
imp 1702 89
imp 1703 89
imp 1649 1704
imp 1705 89
imp 1706 89
imp 1647 1707
imp 1708 89
imp 1709 89
all 1710
= 421 267
* 127 112
= 1713 1
+ 861 1
= 1715 1401
imp 1716 89
all 1717
imp 1718 89
+ 1406 584
= 17 1720
imp 1721 89
all 1722
imp 1723 89
imp 1724 89
imp 1719 1725
imp 1726 89
imp 1727 89
imp 1527 1728
imp 1729 89
imp 1730 89
imp 247 1731
imp 1732 89
imp 1733 89
all 1734
imp 1735 89
imp 1736 89
all 1737
imp 1738 89
imp 1646 1506
imp 1648 1506
= 169 1131
imp 1742 89
all 1743
imp 1744 89
imp 1745 1666
all 1746
all 1747
s 762
* 1749 5
s 1750
= 737 1751
imp 1752 89
all 1753
imp 1754 89
* 1 1751
+ 1756 112
= 17 1757
imp 1758 89
all 1759
imp 1760 89
imp 1761 89
imp 1755 1762
imp 1763 89
imp 1764 89
imp 1748 1765
imp 1766 89
imp 1767 89
imp 247 1768
imp 1769 89
imp 1770 89
all 1771
imp 1772 89
imp 1773 89
all 1774
imp 1775 89
= 1178 584
imp 1777 89
imp 1776 1778
imp 1779 89
imp 1780 89
all 1781
imp 1782 89
= 1693 17
imp 1784 89
all 1785
imp 1786 89
imp 1787 89
imp 1692 1788
imp 1691 1789
imp 1790 89
imp 1783 1791
imp 1792 89
imp 1793 89
imp 1741 1794
imp 1795 89
imp 1796 89
imp 1740 1797
imp 1798 89
+ 762 1
= 1800 51
imp 1801 89
all 1802
imp 1803 89
imp 1804 1648
= 584 0
imp 1806 1648
= 169 1508
imp 1808 89
all 1809
imp 1810 89
v n13
* 5 1812
s 1813
+ 1814 1
= 1815 273
imp 1816 89
all 1817
imp 1818 89
+ 278 1813
= 127 1820
imp 1821 89
all 1822
imp 1823 89
imp 1824 89
imp 1819 1825
imp 1826 89
imp 266 1827
imp 1811 1828
all 1829
all 1830
s 795
* 1832 5
s 1833
= 737 1834
imp 1835 89
all 1836
imp 1837 89
* 1 1834
+ 1839 112
= 17 1840
imp 1841 89
all 1842
imp 1843 89
imp 1844 89
imp 1838 1845
imp 1846 89
imp 1847 89
imp 1831 1848
imp 1849 89
imp 1850 89
imp 247 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
= 1030 591
imp 1860 89
imp 1859 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
= 232 762
imp 1867 89
all 1868
imp 1869 89
imp 1806 89
* 762 1
= 1872 112
imp 1873 89
all 1874
imp 1875 89
imp 1876 89
imp 1871 1877
imp 1870 1878
imp 1879 89
imp 1866 1880
imp 1881 89
imp 1882 89
imp 1807 1883
imp 1884 89
imp 1885 89
imp 1805 1886
imp 1887 89
imp 1776 1777
imp 1888 1889
+ 795 1
= 1891 51
imp 1892 89
all 1893
imp 1894 89
imp 1895 1806
= 591 0
imp 1897 1806
= 169 1650
imp 1899 89
all 1900
imp 1901 89
v n14
* 5 1903
s 1904
+ 1905 1
= 1906 273
imp 1907 89
all 1908
imp 1909 89
+ 278 1904
= 127 1911
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
imp 1910 1916
imp 1917 89
imp 266 1918
imp 1902 1919
all 1920
all 1921
s 1131
* 1923 5
s 1924
= 737 1925
imp 1926 89
all 1927
imp 1928 89
* 1 1925
+ 1930 112
= 17 1931
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
imp 1929 1936
imp 1937 89
imp 1938 89
imp 1922 1939
imp 1940 89
imp 1941 89
imp 247 1942
imp 1943 89
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
all 1948
imp 1949 89
= 1178 762
imp 1951 89
imp 1950 1952
imp 1953 89
imp 1954 89
all 1955
imp 1956 89
= 232 795
imp 1958 89
all 1959
imp 1960 89
imp 1897 89
* 795 1
= 1963 17
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
imp 1962 1968
imp 1961 1969
imp 1970 89
imp 1957 1971
imp 1972 89
imp 1973 89
imp 1898 1974
imp 1975 89
imp 1976 89
imp 1896 1977
imp 1978 89
= 64 591
imp 1859 1980
imp 1979 1981
all 1982
+ 1131 1
= 1984 51
imp 1985 89
all 1986
imp 1987 89
imp 1988 1053
= 762 0
imp 1990 1053
v n15
* 5 1992
s 1993
+ 1994 1
= 1995 273
imp 1996 89
all 1997
imp 1998 89
+ 278 1993
= 127 2000
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
imp 1999 2005
imp 2006 89
imp 266 2007
imp 1130 2008
all 2009
all 2010
imp 2011 1166
imp 2012 89
imp 2013 89
imp 247 2014
imp 2015 89
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
= 1178 795
imp 2023 89
imp 2022 2024
imp 2025 89
imp 2026 89
all 2027
imp 2028 89
= 232 1131
imp 2030 89
all 2031
imp 2032 89
imp 1990 89
* 1131 1
= 2035 17
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
imp 2034 2040
imp 2033 2041
imp 2042 89
imp 2029 2043
imp 2044 89
imp 2045 89
imp 1991 2046
imp 2047 89
imp 2048 89
imp 1989 2049
imp 2050 89
imp 983 1919
all 2052
all 2053
imp 2054 1018
imp 2055 89
imp 2056 89
imp 247 2057
imp 2058 89
imp 2059 89
all 2060
imp 2061 89
imp 2062 89
all 2063
imp 2064 89
= 64 762
imp 2065 2066
imp 2051 2067
all 2068
all 2069
+ 1508 1
= 2071 51
imp 2072 89
all 2073
imp 2074 89
imp 2075 1053
v n16
* 5 2077
s 2078
+ 2079 1
= 2080 273
imp 2081 89
all 2082
imp 2083 89
+ 278 2078
= 127 2085
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
imp 2084 2090
imp 2091 89
imp 266 2092
imp 1130 2093
all 2094
all 2095
imp 2096 1166
imp 2097 89
imp 2098 89
imp 247 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
imp 2107 1180
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
= 232 1508
imp 2113 89
all 2114
imp 2115 89
* 1508 1
= 2117 17
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
imp 1190 2122
imp 2116 2123
imp 2124 89
imp 2112 2125
imp 2126 89
imp 2127 89
imp 1126 2128
imp 2129 89
imp 2130 89
imp 2076 2131
imp 2132 89
imp 983 2008
all 2134
all 2135
imp 2136 1018
imp 2137 89
imp 2138 89
imp 247 2139
imp 2140 89
imp 2141 89
all 2142
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
imp 2147 1085
imp 2133 2148
all 2149
all 2150
all 2151
spec 1250 584 1640
spec 2152 267 2153
spec 2070 127 2154
spec 1983 5 2155
spec 1890 112 2156
mp 1799 2157 1640
mp 1739 2158 1640
= 1713 1097
= 1 17
imp 1804 1051
imp 1806 1051
imp 983 1828
all 2164
all 2165
imp 2166 1018
imp 2167 89
imp 2168 89
imp 247 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
imp 2174 89
all 2175
imp 2176 89
imp 1980 89
imp 2177 2178
imp 2179 89
imp 2180 89
all 2181
imp 2182 89
= 1872 5
imp 2184 89
all 2185
imp 2186 89
imp 2187 89
imp 1871 2188
imp 1870 2189
imp 2190 89
imp 2183 2191
imp 2192 89
imp 2193 89
imp 2163 2194
imp 2195 89
imp 2196 89
imp 2162 2197
imp 2198 89
imp 2199 1616
imp 1888 2200
* 1 127
= 2202 762
imp 2203 89
imp 1950 2204
imp 2205 89
imp 2206 89
all 2207
imp 2208 89
= 1963 127
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
imp 1962 2214
imp 1961 2215
imp 2216 89
imp 2209 2217
imp 2218 89
imp 2219 89
imp 1898 2220
imp 2221 89
imp 2222 89
imp 1896 2223
imp 2224 89
imp 1895 1051
imp 1897 1051
imp 2066 89
imp 2065 2228
imp 2229 89
imp 2230 89
all 2231
imp 2232 89
= 1963 5
imp 2234 89
all 2235
imp 2236 89
imp 2237 89
imp 1962 2238
imp 1961 2239
imp 2240 89
imp 2233 2241
imp 2242 89
imp 2243 89
imp 2227 2244
imp 2245 89
imp 2246 89
imp 2226 2247
imp 2248 89
= 112 1
imp 2249 2250
imp 2225 2251
all 2252
imp 1988 1897
imp 1990 1897
= 169 1812
imp 2256 89
all 2257
imp 2258 89
imp 2259 2008
all 2260
all 2261
s 1508
* 2263 5
s 2264
= 737 2265
imp 2266 89
all 2267
imp 2268 89
* 1 2265
+ 2270 112
= 17 2271
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
imp 2269 2276
imp 2277 89
imp 2278 89
imp 2262 2279
imp 2280 89
imp 2281 89
imp 247 2282
imp 2283 89
imp 2284 89
all 2285
imp 2286 89
imp 2287 89
all 2288
imp 2289 89
= 1030 795
imp 2291 89
imp 2290 2292
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
= 2035 112
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
imp 2034 2302
imp 2033 2303
imp 2304 89
imp 2297 2305
imp 2306 89
imp 2307 89
imp 2255 2308
imp 2309 89
imp 2310 89
imp 2254 2311
imp 2312 89
imp 1988 1051
imp 1990 1051
= 64 795
imp 2316 89
imp 2147 2317
imp 2318 89
imp 2319 89
all 2320
imp 2321 89
= 2035 5
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
imp 2034 2327
imp 2033 2328
imp 2329 89
imp 2322 2330
imp 2331 89
imp 2332 89
imp 2315 2333
imp 2334 89
imp 2335 89
imp 2314 2336
imp 2337 89
imp 2338 1616
imp 2313 2339
all 2340
all 2341
imp 2075 1125
= 795 0
imp 2344 1125
imp 1395 2093
all 2346
all 2347
imp 2348 1415
imp 2349 89
imp 2350 89
imp 247 2351
imp 2352 89
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
all 2357
imp 2358 89
= 1030 1131
imp 2360 89
imp 2359 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
imp 2344 89
= 2117 112
imp 2368 89
all 2369
imp 2370 89
imp 2371 89
imp 2367 2372
imp 2116 2373
imp 2374 89
imp 2366 2375
imp 2376 89
imp 2377 89
imp 2345 2378
imp 2379 89
imp 2380 89
imp 2343 2381
imp 2382 89
imp 2075 1051
imp 2344 1051
imp 983 2093
all 2386
all 2387
imp 2388 1018
imp 2389 89
imp 2390 89
imp 247 2391
imp 2392 89
imp 2393 89
all 2394
imp 2395 89
imp 2396 89
all 2397
imp 2398 89
= 64 1131
imp 2400 89
imp 2399 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
= 2117 5
imp 2407 89
all 2408
imp 2409 89
imp 2410 89
imp 2367 2411
imp 2116 2412
imp 2413 89
imp 2406 2414
imp 2415 89
imp 2416 89
imp 2385 2417
imp 2418 89
imp 2419 89
imp 2384 2420
imp 2421 89
imp 2422 1616
imp 2383 2423
all 2424
all 2425
all 2426
+ 1650 1
= 2428 51
imp 2429 89
all 2430
imp 2431 89
imp 2432 1125
v n17
* 5 2434
s 2435
+ 2436 1
= 2437 273
imp 2438 89
all 2439
imp 2440 89
+ 278 2435
= 127 2442
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
imp 2441 2447
imp 2448 89
imp 266 2449
imp 1395 2450
all 2451
all 2452
imp 2453 1415
imp 2454 89
imp 2455 89
imp 247 2456
imp 2457 89
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
all 2462
imp 2463 89
imp 2464 1540
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
= 232 1650
imp 2470 89
all 2471
imp 2472 89
* 1650 1
= 2474 112
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
imp 1550 2479
imp 2473 2480
imp 2481 89
imp 2469 2482
imp 2483 89
imp 2484 89
imp 1507 2485
imp 2486 89
imp 2487 89
imp 2433 2488
imp 2489 89
imp 2432 1051
imp 983 2450
all 2492
all 2493
imp 2494 1018
imp 2495 89
imp 2496 89
imp 247 2497
imp 2498 89
imp 2499 89
all 2500
imp 2501 89
imp 2502 89
all 2503
imp 2504 89
imp 2505 1585
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
= 2474 5
imp 2511 89
all 2512
imp 2513 89
imp 2514 89
imp 1550 2515
imp 2473 2516
imp 2517 89
imp 2510 2518
imp 2519 89
imp 2520 89
imp 1569 2521
imp 2522 89
imp 2523 89
imp 2491 2524
imp 2525 89
imp 2526 1616
imp 2490 2527
all 2528
all 2529
all 2530
all 2531
spec 1623 584 1640
spec 2532 267 2533
spec 2427 127 2534
spec 2342 5 2535
spec 2253 1 2536
spec 2201 17 2537
mp 1799 2538 1640
mp 1709 2539 1640
refl 5
law 2541
subst 2161 5 17 2540 2542
refl 421
law 2544
subst 2160 17 5 2543 2545
subst 1714 148 267 2159 2546
mp 1712 1640 2547
intro 2548
gen 2549
mp 1711 1640 2550
intro 2551
dne 2552
mp 1641 1640 2553
intro 2554
gen 2555
mp 1639 1640 2556
intro 2557
dne 2558
intro 2559
intro 2560
intro 2561
gen 2562
gen 2563
gen 2564
gen 2565
gen 2566
intro 2567
imp 1538 89
all 2569
imp 1680 89
all 2571
imp 2572 89
spec 907 267 1640
spec 2573 112 2574
spec 198 1 1640
= 0 1
imp 2577 89
imp 317 2578
spec 189 0 1640
spec 2579 1 2580
= 2202 584
imp 2582 89
imp 1776 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
= 1693 127
imp 2589 89
all 2590
imp 2591 89
imp 2592 89
imp 1692 2593
imp 1691 2594
imp 2595 89
imp 2588 2596
imp 2597 89
imp 2598 89
imp 1741 2599
imp 2600 89
imp 2601 89
imp 1740 2602
imp 2603 89
* 1 267
= 2605 591
imp 2606 89
imp 1859 2607
imp 2608 89
imp 2609 89
all 2610
imp 2611 89
= 1872 267
imp 2613 89
all 2614
imp 2615 89
imp 2616 89
imp 1871 2617
imp 1870 2618
imp 2619 89
imp 2612 2620
imp 2621 89
imp 2622 89
imp 1807 2623
imp 2624 89
imp 2625 89
imp 1805 2626
imp 2627 89
imp 1776 317
imp 2628 2629
imp 1859 317
imp 1979 2631
all 2632
imp 2065 317
imp 2051 2634
all 2635
all 2636
imp 2147 317
imp 2133 2638
all 2639
all 2640
all 2641
spec 1213 584 1640
spec 2642 267 2643
spec 2637 127 2644
spec 2633 112 2645
spec 2630 1 2646
mp 2604 2647 1640
mp 1538 2648 1640
mp 317 2581 2649
= 1 5
refl 1
law 2652
subst 2651 1 0 1640 2653
mp 2577 2650 2654
intro 2655
mp 192 2576 2656
= 127 17
* 127 193
= 2659 220
* 267 193
* 112 193
= 2661 2662
= 267 112
imp 2663 2664
* 584 193
= 2666 221
= 584 5
imp 2667 2668
all 2669
spec 229 127 1640
spec 2670 17 2671
spec 2665 1 2672
= 1191 326
* 267 17
= 2675 1
* 5 127
* 17 267
= 2678 1
= 591 1
* 5 17
= 1 421
= 326 1030
spec 66 17 1640
spec 2683 5 2684
refl 69
law 2686
subst 2682 69 2681 2685 2687
* 17 112
= 1 2689
imp 1130 1666
all 2691
all 2692
imp 2693 1341
imp 2694 89
imp 2695 89
imp 247 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
all 2702
imp 2703 89
imp 1804 1125
imp 1806 1125
imp 1395 1828
all 2707
all 2708
imp 2709 1415
imp 2710 89
imp 2711 89
imp 247 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
imp 2720 1861
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
imp 2725 1880
imp 2726 89
imp 2727 89
imp 2706 2728
imp 2729 89
imp 2730 89
imp 2705 2731
imp 2732 89
imp 1895 1506
imp 1897 1506
imp 1745 1919
all 2736
all 2737
imp 2738 1765
imp 2739 89
imp 2740 89
imp 247 2741
imp 2742 89
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
imp 2749 2204
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
imp 2754 2217
imp 2755 89
imp 2756 89
imp 2735 2757
imp 2758 89
imp 2759 89
imp 2734 2760
imp 2761 89
imp 2720 1860
imp 2762 2763
imp 1988 1648
imp 1990 1648
imp 1811 2008
all 2767
all 2768
imp 2769 1848
imp 2770 89
imp 2771 89
imp 247 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
all 2778
imp 2779 89
imp 2780 2024
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
imp 2785 2043
imp 2786 89
imp 2787 89
imp 2766 2788
imp 2789 89
imp 2790 89
imp 2765 2791
imp 2792 89
imp 2749 2066
imp 2793 2794
all 2795
imp 2344 1053
= 1178 1131
imp 2798 89
imp 2107 2799
imp 2800 89
imp 2801 89
all 2802
imp 2803 89
imp 2367 2122
imp 2116 2805
imp 2806 89
imp 2804 2807
imp 2808 89
imp 2809 89
imp 2797 2810
imp 2811 89
imp 2812 89
imp 2076 2813
imp 2814 89
imp 2147 2316
imp 2815 2816
all 2817
all 2818
imp 2432 1053
imp 1130 2450
all 2821
all 2822
imp 2823 1166
imp 2824 89
imp 2825 89
imp 247 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 2834 1180
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
= 2474 17
imp 2840 89
all 2841
imp 2842 89
imp 2843 89
imp 1190 2844
imp 2473 2845
imp 2846 89
imp 2839 2847
imp 2848 89
imp 2849 89
imp 1126 2850
imp 2851 89
imp 2852 89
imp 2820 2853
imp 2854 89
imp 2399 1085
imp 2855 2856
all 2857
all 2858
all 2859
spec 1250 591 1640
spec 2860 584 2861
spec 2819 112 2862
spec 2796 17 2863
spec 2764 5 2864
mp 2733 2865 1640
imp 583 1828
all 2867
all 2868
+ 635 1
* 371 5
s 2871
= 2870 2872
imp 2873 89
all 2874
imp 2875 89
* 1 2872
+ 2877 267
= 17 2878
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
imp 2876 2883
imp 2884 89
imp 2885 89
imp 2869 2886
imp 2887 89
imp 2888 89
imp 247 2889
imp 2890 89
imp 2891 89
all 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
* 1 584
= 2898 762
imp 2899 89
imp 1950 2900
imp 2901 89
imp 2902 89
all 2903
imp 2904 89
= 1963 584
imp 2906 89
all 2907
imp 2908 89
imp 2909 89
imp 1962 2910
imp 1961 2911
imp 2912 89
imp 2905 2913
imp 2914 89
imp 2915 89
imp 1898 2916
imp 2917 89
imp 2918 89
imp 1896 2919
imp 2920 89
imp 2749 2228
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
imp 2926 2241
imp 2927 89
imp 2928 89
imp 2735 2929
imp 2930 89
imp 2931 89
imp 2734 2932
imp 2933 89
= 584 127
imp 2934 2935
imp 2921 2936
* 1 591
= 2938 795
imp 2939 89
imp 2290 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
= 2035 591
imp 2946 89
all 2947
imp 2948 89
imp 2949 89
imp 2034 2950
imp 2033 2951
imp 2952 89
imp 2945 2953
imp 2954 89
imp 2955 89
imp 2255 2956
imp 2957 89
imp 2958 89
imp 2254 2959
imp 2960 89
= 591 5
imp 2338 2962
imp 2961 2963
all 2964
imp 2075 1990
imp 2344 1990
= 169 1903
imp 2968 89
all 2969
imp 2970 89
imp 2971 2093
all 2972
all 2973
s 1650
* 2975 5
s 2976
= 737 2977
imp 2978 89
all 2979
imp 2980 89
* 1 2977
+ 2982 112
= 17 2983
imp 2984 89
all 2985
imp 2986 89
imp 2987 89
imp 2981 2988
imp 2989 89
imp 2990 89
imp 2974 2991
imp 2992 89
imp 2993 89
imp 247 2994
imp 2995 89
imp 2996 89
all 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
imp 3002 2361
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
imp 3007 2375
imp 3008 89
imp 3009 89
imp 2967 3010
imp 3011 89
imp 3012 89
imp 2966 3013
imp 3014 89
= 762 5
imp 2422 3016
imp 3015 3017
all 3018
all 3019
= 1131 0
imp 3021 1125
= 1030 1508
imp 3023 89
imp 2464 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
imp 3021 89
imp 3030 2479
imp 2473 3031
imp 3032 89
imp 3029 3033
imp 3034 89
imp 3035 89
imp 3022 3036
imp 3037 89
imp 3038 89
imp 2433 3039
imp 3040 89
imp 3021 1051
= 64 1508
imp 3043 89
imp 2505 3044
imp 3045 89
imp 3046 89
all 3047
imp 3048 89
imp 3030 2515
imp 2473 3050
imp 3051 89
imp 3049 3052
imp 3053 89
imp 3054 89
imp 3042 3055
imp 3056 89
imp 3057 89
imp 2491 3058
imp 3059 89
imp 3060 1607
imp 3041 3061
all 3062
all 3063
all 3064
+ 1812 1
= 3066 51
imp 3067 89
all 3068
imp 3069 89
imp 3070 1125
v n18
* 5 3072
s 3073
+ 3074 1
= 3075 273
imp 3076 89
all 3077
imp 3078 89
+ 278 3073
= 127 3080
imp 3081 89
all 3082
imp 3083 89
imp 3084 89
imp 3079 3085
imp 3086 89
imp 266 3087
imp 1395 3088
all 3089
all 3090
imp 3091 1415
imp 3092 89
imp 3093 89
imp 247 3094
imp 3095 89
imp 3096 89
all 3097
imp 3098 89
imp 3099 89
all 3100
imp 3101 89
imp 3102 1540
imp 3103 89
imp 3104 89
all 3105
imp 3106 89
= 232 1812
imp 3108 89
all 3109
imp 3110 89
* 1812 1
= 3112 112
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
imp 1550 3117
imp 3111 3118
imp 3119 89
imp 3107 3120
imp 3121 89
imp 3122 89
imp 1507 3123
imp 3124 89
imp 3125 89
imp 3071 3126
imp 3127 89
imp 3070 1051
imp 983 3088
all 3130
all 3131
imp 3132 1018
imp 3133 89
imp 3134 89
imp 247 3135
imp 3136 89
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
all 3141
imp 3142 89
imp 3143 1585
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
= 3112 5
imp 3149 89
all 3150
imp 3151 89
imp 3152 89
imp 1550 3153
imp 3111 3154
imp 3155 89
imp 3148 3156
imp 3157 89
imp 3158 89
imp 1569 3159
imp 3160 89
imp 3161 89
imp 3129 3162
imp 3163 89
imp 3164 1607
imp 3128 3165
all 3166
all 3167
all 3168
all 3169
spec 1614 591 1640
spec 3170 584 3171
spec 3065 267 3172
spec 3020 127 3173
spec 2965 112 3174
spec 2937 17 3175
mp 2628 3176 1640
mp 2733 3177 1640
subst 2897 267 112 3178 1640
mp 2704 2866 3179
refl 2681
law 3181
subst 2690 2681 584 3180 3182
subst 2680 2681 69 2688 3183
= 634 1751
imp 3185 89
all 3186
imp 3187 89
+ 1756 127
= 17 3189
imp 3190 89
all 3191
imp 3192 89
imp 3193 89
imp 3188 3194
imp 3195 89
imp 3196 89
imp 1748 3197
imp 3198 89
imp 3199 89
imp 247 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
imp 3205 89
all 3206
imp 3207 89
imp 1859 2606
imp 2921 3209
imp 2290 2024
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 3215 2043
imp 3216 89
imp 3217 89
imp 2255 3218
imp 3219 89
imp 3220 89
imp 2254 3221
imp 3222 89
imp 1950 2066
imp 3223 3224
all 3225
spec 2819 267 2862
spec 3226 127 3227
spec 3210 5 3228
mp 2628 3229 1640
mp 3208 3230 1640
subst 2679 584 69 3184 3231
= 1191 2605
spec 66 127 1640
spec 3233 5 3234
subst 2676 2677 69 3232 3235
subst 2674 5 193 1640 3236
mp 2660 2673 3237
mp 2658 1640 3238
intro 3239
gen 3240
mp 196 2657 3241
intro 3242
dne 3243
mp 1607 1640 3244
intro 3245
gen 3246
mp 2570 2575 3247
intro 3248
dne 3249
intro 3250
intro 3251
gen 3252
gen 3253
gen 3254
gen 3255
gen 3256
gen 3257
mp 1624 2568 3258
intro 3259
imp 1504 89
= 25 127
imp 3262 89
all 3263
imp 3264 89
= 1119 5
imp 3266 89
all 3267
imp 3268 89
= 8 267
imp 3270 89
all 3271
imp 3272 89
= 127 1
imp 3273 3274
imp 3269 3275
spec 214 112 1640
spec 3276 5 3277
= 59 584
imp 3279 89
all 3280
imp 3281 89
imp 1538 3282
all 3283
imp 3284 1432
imp 1432 3284
imp 3286 89
imp 3285 3287
imp 1583 1584
all 3289
imp 2693 1166
imp 3291 89
imp 3292 89
imp 247 3293
imp 3294 89
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
= 64 584
imp 3301 3302
all 3303
= 1693 5
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
= 59 591
imp 3310 89
all 3311
imp 3312 89
imp 1776 3313
all 3314
= 1119 112
imp 3316 89
all 3317
imp 3318 89
imp 3315 3319
imp 3319 3315
imp 3321 89
imp 3320 3322
imp 3323 89
imp 3309 3324
imp 3304 3325
imp 1692 3326
imp 1691 3327
imp 2177 1980
all 3329
= 59 762
imp 3331 89
all 3332
imp 3333 89
imp 1859 3334
all 3335
= 1500 17
imp 3337 89
all 3338
imp 3339 89
imp 3336 3340
imp 3340 3336
imp 3342 89
imp 3341 3343
imp 3344 89
imp 2188 3345
imp 3330 3346
imp 1871 3347
imp 1870 3348
all 3349
imp 2065 1085
all 3351
imp 1950 569
all 3353
= 1642 17
imp 3355 89
all 3356
imp 3357 89
imp 3354 3358
imp 3358 3354
imp 3360 89
imp 3359 3361
imp 3362 89
imp 2238 3363
imp 3352 3364
imp 1096 3365
imp 1961 3366
all 3367
all 3368
all 2148
imp 1395 2008
all 3371
all 3372
imp 3373 1415
imp 3374 89
imp 3375 89
imp 247 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
all 3382
imp 3383 89
imp 3384 569
all 3385
imp 3386 1432
imp 1432 3386
imp 3388 89
imp 3387 3389
imp 3390 89
imp 2327 3391
imp 3370 3392
imp 1096 3393
imp 2033 3394
all 3395
all 3396
all 3397
spec 1445 267 1640
spec 3398 112 3399
spec 3369 127 3400
spec 3350 5 3401
spec 3328 1 3402
= 1642 5
imp 3404 89
all 3405
imp 3406 89
imp 3407 89
= 7 591
imp 3409 89
all 3410
imp 3411 89
imp 3408 3412
spec 631 267 1640
spec 3413 51 3414
mp 3261 3415 1640
mp 1549 3403 3416
mp 1550 3417 1640
imp 1646 1053
imp 1648 1053
imp 3302 89
imp 3301 3421
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
imp 1692 3309
imp 1691 3427
imp 3428 89
imp 3426 3429
imp 3430 89
imp 3431 89
imp 3420 3432
imp 3433 89
imp 3434 89
imp 3419 3435
imp 3436 89
imp 3437 3304
imp 2199 3330
all 3439
imp 2065 1086
imp 3441 89
imp 3442 89
all 3443
imp 3444 89
imp 1096 2238
imp 1961 3446
imp 3447 89
imp 3445 3448
imp 3449 89
imp 3450 89
imp 1054 3451
imp 3452 89
imp 3453 89
imp 2226 3454
imp 3455 89
imp 3456 3352
all 3457
all 3458
spec 1451 267 1640
spec 3459 127 3460
spec 3440 5 3461
spec 3438 1 3462
mp 1606 3463 1640
mp 3290 3418 3464
imp 3437 3428
imp 2199 2190
all 3467
imp 3456 3447
all 3469
all 3470
spec 1456 267 1640
spec 3471 127 3472
spec 3468 5 3473
spec 3466 1 3474
mp 1606 3475 1640
mp 1549 3476 3416
mp 1550 3477 1640
mp 1595 3465 3478
mp 3285 1640 1640
intro 3480
intro 3481
mp 3288 3479 3482
intro 3483
dne 3484
imp 1776 3421
imp 3486 89
imp 3487 89
all 3488
imp 3489 89
imp 3490 3429
imp 3491 89
imp 3492 89
imp 1741 3493
imp 3494 89
imp 3495 89
imp 1740 3496
imp 3497 89
imp 3498 3315
imp 2177 3334
all 3500
imp 2199 3501
all 3502
imp 2065 569
all 3504
imp 3456 3505
all 3506
all 3507
spec 1463 267 1640
spec 3508 127 3509
spec 3503 112 3510
spec 3499 17 3511
mp 1567 3512 1640
mp 3284 3485 3513
mp 1432 3278 3514
imp 1583 3282
all 3516
imp 3517 3265
imp 3265 3517
imp 3519 89
imp 3518 3520
imp 1538 1539
all 3522
imp 1776 3302
all 3524
imp 3301 3313
all 3526
= 113 267
imp 3528 89
all 3529
imp 3530 89
imp 3527 3531
imp 3531 3527
imp 3533 89
imp 3532 3534
imp 3535 89
imp 3309 3536
imp 3525 3537
imp 1692 3538
imp 1691 3539
imp 2720 3334
all 3541
imp 3542 1432
imp 1432 3542
imp 3544 89
imp 3543 3545
imp 3546 89
imp 2188 3547
imp 3330 3548
imp 1871 3549
imp 1870 3550
all 3551
imp 2749 569
all 3553
= 1119 17
imp 3555 89
all 3556
imp 3557 89
imp 3554 3558
imp 3558 3554
imp 3560 89
imp 3559 3561
imp 3562 89
imp 2238 3563
imp 3352 3564
imp 1096 3565
imp 1961 3566
all 3567
all 3568
spec 3398 5 3399
spec 3569 127 3570
spec 3552 112 3571
spec 3540 17 3572
mp 1549 3573 3416
mp 1550 3574 1640
imp 3498 3525
spec 3440 112 3461
spec 3576 17 3577
mp 1567 3578 1640
mp 3523 3575 3579
imp 3498 3428
spec 3468 112 3473
spec 3581 17 3582
mp 1567 3583 1640
mp 1549 3584 3416
mp 1550 3585 1640
mp 1556 3580 3586
mp 3518 1640 1640
intro 3588
intro 3589
mp 3521 3587 3590
intro 3591
dne 3592
imp 3437 3527
spec 3503 5 3510
spec 3594 1 3595
mp 1606 3596 1640
mp 3517 3593 3597
mp 3265 3515 3598
mp 1607 1640 3599
intro 3600
imp 1583 1473
imp 3602 89
imp 3603 89
all 3604
imp 3605 89
imp 1483 1595
imp 1549 3607
imp 3608 89
imp 3606 3609
imp 3610 89
imp 3611 89
imp 1471 3612
imp 3613 89
imp 3614 89
imp 1568 3615
imp 3616 89
imp 1470 1053
imp 3301 1473
imp 3619 89
imp 3620 89
all 3621
imp 3622 89
imp 1483 3309
imp 1691 3624
imp 3625 89
imp 3623 3626
imp 3627 89
imp 3628 89
imp 3618 3629
imp 3630 89
imp 3631 89
imp 3419 3632
imp 3633 89
imp 3634 1053
imp 2177 1473
imp 3636 89
imp 3637 89
all 3638
imp 3639 89
imp 1483 2188
imp 1870 3641
imp 3642 89
imp 3640 3643
imp 3644 89
imp 3645 89
imp 1471 3646
imp 3647 89
imp 3648 89
imp 2162 3649
imp 3650 89
imp 3651 1051
all 3652
spec 1498 267 1640
spec 3653 5 3654
spec 3635 1 3655
imp 191 1053
= 1178 5
imp 3658 89
imp 3301 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
imp 192 1788
imp 1691 3665
imp 3666 89
imp 3664 3667
imp 3668 89
imp 3669 89
imp 3657 3670
imp 3671 89
imp 3672 89
imp 3419 3673
imp 3674 89
subst 3675 127 0 1640 1640
mp 3617 3656 3676
subst 2161 5 0 3677 2542
imp 1470 1125
= 1030 0
imp 3680 89
imp 1538 3681
imp 3682 89
imp 3683 89
all 3684
imp 3685 89
imp 1483 1556
imp 1549 3687
imp 3688 89
imp 3686 3689
imp 3690 89
imp 3691 89
imp 3679 3692
imp 3693 89
imp 3694 89
imp 1505 3695
imp 3696 89
imp 1470 1506
imp 1776 1473
imp 3699 89
imp 3700 89
all 3701
imp 3702 89
imp 3703 3626
imp 3704 89
imp 3705 89
imp 3698 3706
imp 3707 89
imp 3708 89
imp 1740 3709
imp 3710 89
imp 3711 1506
spec 3653 112 3654
spec 3712 17 3713
imp 191 1506
= 2202 5
imp 3716 89
imp 1776 3717
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
imp 192 2593
imp 1691 3723
imp 3724 89
imp 3722 3725
imp 3726 89
imp 3727 89
imp 3715 3728
imp 3729 89
imp 3730 89
imp 1740 3731
imp 3732 89
subst 3733 127 0 1640 1640
mp 3697 3714 3734
subst 3274 0 5 3678 3735
mp 1607 1640 3736
intro 3737
mp 1550 3601 3738
intro 3739
dne 3740
mp 1607 1640 3741
intro 3742
imp 3437 3419
imp 2199 2162
all 3745
imp 3456 2226
all 3747
all 3748
spec 1117 267 1640
spec 3749 127 3750
spec 3746 5 3751
spec 3744 1 3752
mp 1606 3753 1640
mp 1504 3754 1640
subst 2161 5 0 3755 2542
imp 3498 1740
spec 3746 112 3751
spec 3757 17 3758
mp 1567 3759 1640
mp 1504 3760 1640
subst 3274 0 5 3756 3761
mp 1607 1640 3762
intro 3763
mp 3261 3743 3764
intro 3765
dne 3766
intro 3767
intro 3768
gen 3769
gen 3770
gen 3771
gen 3772
gen 3773
gen 3774
mp 1615 3260 3775
intro 3776
refl 0
law 3778
mp 1470 1640 3779
intro 3780
mp 1486 1640 1640
intro 3782
intro 3783
mp 1488 1640 3784
intro 3785
dne 3786
mp 1486 3781 3787
intro 3788
mp 1478 1640 1640
intro 3790
intro 3791
mp 1488 1640 3792
intro 3793
dne 3794
mp 1478 3789 3795
intro 3796
mp 1489 1640 1640
intro 3798
intro 3799
mp 1491 1640 3800
intro 3801
dne 3802
mp 1489 3797 3803
intro 3804
mp 1471 1640 1640
intro 3806
intro 3807
mp 1491 1640 3808
intro 3809
dne 3810
mp 1471 3805 3811
intro 3812
mp 1492 1640 1640
intro 3814
intro 3815
mp 1494 1640 3816
intro 3817
dne 3818
mp 1492 3813 3819
intro 3820
mp 1469 1640 1640
intro 3822
intro 3823
mp 1494 1640 3824
intro 3825
dne 3826
mp 1469 3821 3827
intro 3828
mp 1495 3829 1640
intro 3830
gen 3831
gen 3832
gen 3833
mp 1499 3777 3834
intro 3835
spec 567 5 1640
imp 1177 1179
imp 1567 3838
imp 1538 1584
imp 1799 3840
all 3841
imp 1804 1053
imp 1806 1053
imp 1130 1828
all 3845
all 3846
imp 3847 1166
imp 3848 89
imp 3849 89
imp 247 3850
imp 3851 89
imp 3852 89
all 3853
imp 3854 89
imp 3855 89
all 3856
imp 3857 89
= 1178 591
imp 3859 89
imp 3858 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
= 1872 17
imp 3866 89
all 3867
imp 3868 89
imp 3869 89
imp 1871 3870
imp 1870 3871
imp 3872 89
imp 3865 3873
imp 3874 89
imp 3875 89
imp 3844 3876
imp 3877 89
imp 3878 89
imp 3843 3879
imp 3880 89
imp 983 1666
all 3882
all 3883
imp 3884 1018
imp 3885 89
imp 3886 89
imp 247 3887
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
imp 3892 89
all 3893
imp 3894 89
imp 3895 3302
imp 3881 3896
all 3897
all 3898
imp 1895 1053
imp 1130 1919
all 3901
all 3902
imp 3903 1166
imp 3904 89
imp 3905 89
imp 247 3906
imp 3907 89
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
imp 3914 1180
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
imp 1190 1968
imp 1961 3920
imp 3921 89
imp 3919 3922
imp 3923 89
imp 3924 89
imp 1126 3925
imp 3926 89
imp 3927 89
imp 3900 3928
imp 3929 89
imp 2177 1085
imp 3930 3931
all 3932
all 3933
all 3934
spec 1250 127 1640
spec 3935 112 3936
spec 3899 17 3937
spec 3842 5 3938
spec 3839 1 3939
mp 1207 3940 1640
mp 1084 3941 1640
mp 1085 3837 3942
intro 3943
intro 3944
gen 3945
intro 3946
gen 3947
gen 3948
gen 3949
gen 3950
mp 1464 3836 3951
intro 3952
mp 1095 1640 1640
mp 1096 3954 1640
intro 3955
mp 1104 1640 1640
intro 3957
intro 3958
mp 1106 1640 3959
intro 3960
dne 3961
mp 1104 3956 3962
intro 3963
mp 1091 1640 1640
intro 3965
intro 3966
mp 1106 1640 3967
intro 3968
dne 3969
mp 1091 3964 3970
intro 3971
mp 1107 1640 1640
intro 3973
intro 3974
mp 1109 1640 3975
intro 3976
dne 3977
mp 1107 3972 3978
intro 3979
mp 1054 1640 1640
intro 3981
intro 3982
mp 1109 1640 3983
intro 3984
dne 3985
mp 1054 3980 3986
intro 3987
mp 1110 1640 1640
intro 3989
intro 3990
mp 1112 1640 3991
intro 3992
dne 3993
mp 1110 3988 3994
intro 3995
mp 1052 1640 1640
intro 3997
intro 3998
mp 1112 1640 3999
intro 4000
dne 4001
mp 1052 3996 4002
intro 4003
mp 1113 4004 1640
intro 4005
intro 4006
intro 4007
gen 4008
gen 4009
gen 4010
gen 4011
mp 1457 3953 4012
intro 4013
intro 3942
gen 4015
intro 4016
gen 4017
gen 4018
gen 4019
gen 4020
mp 1452 4014 4021
intro 4022
imp 1384 89
all 4024
imp 755 1524
all 4026
all 4027
imp 4028 849
imp 4029 89
imp 4030 89
imp 247 4031
imp 4032 89
imp 4033 89
all 4034
imp 4035 89
imp 4036 89
all 4037
imp 4038 89
imp 4039 89
all 4040
imp 4041 89
spec 907 127 1640
spec 4042 5 4043
imp 1745 1524
all 4045
all 4046
imp 4047 1765
imp 4048 89
imp 4049 89
imp 247 4050
imp 4051 89
imp 4052 89
all 4053
imp 4054 89
imp 4055 89
all 4056
imp 4057 89
imp 4058 89
all 4059
spec 2573 127 2574
= 2681 127
* 17 591
* 4063 1
= 4064 267
imp 4065 89
all 4066
imp 4067 89
= 4064 2689
imp 4069 89
all 4070
imp 4071 89
imp 1051 89
* 112 762
* 4074 1
= 4075 148
imp 4076 89
all 4077
imp 4078 89
imp 4079 2187
imp 1096 4080
* 146 1
* 127 5
= 4082 4083
imp 4084 89
all 4085
imp 4086 89
imp 4087 1255
imp 1190 4088
all 4089
spec 1369 5 1640
spec 4090 584 4091
spec 4081 17 4092
= 267 1
subst 2161 5 0 1640 2542
spec 49 17 1640
subst 3680 0 5 4095 4096
subst 2690 2681 127 1640 3182
subst 4094 2681 0 4097 4098
mp 1506 1640 4099
intro 4100
mp 4073 4093 4101
= 4075 5
imp 4103 89
all 4104
imp 4105 89
subst 4106 127 2681 4098 1640
mp 4072 4102 4107
mp 1697 1640 4108
intro 4109
= 4064 5
imp 4111 89
all 4112
imp 4113 89
= 4075 17
imp 4115 89
all 4116
imp 4117 89
imp 1255 4106
imp 4118 4119
* 127 795
* 4121 1
= 4122 17
imp 4123 89
all 4124
imp 4125 89
= 4122 5
imp 4127 89
all 4128
imp 4129 89
imp 1255 4130
imp 4126 4131
all 4132
spec 1263 909 1640
spec 4133 1 4134
spec 4120 127 4135
= 169 1749
imp 4137 89
all 4138
imp 4139 89
imp 4140 1524
all 4141
all 4142
s 4121
+ 4144 1
s 861
* 4146 5
s 4147
= 4145 4148
imp 4149 89
all 4150
imp 4151 89
* 1 4148
+ 4153 4121
= 17 4154
imp 4155 89
all 4156
imp 4157 89
imp 4158 89
imp 4152 4159
imp 4160 89
imp 4161 89
imp 4143 4162
imp 4163 89
imp 4164 89
imp 247 4165
imp 4166 89
imp 4167 89
all 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
= 634 584
imp 4174 89
all 4175
imp 4176 89
= 2870 591
imp 4178 89
all 4179
imp 4180 89
= 169 1832
imp 4182 89
all 4183
imp 4184 89
imp 4185 1666
all 4186
all 4187
* 267 1131
s 4189
+ 4190 1
s 1399
* 4192 5
s 4193
= 4191 4194
imp 4195 89
all 4196
imp 4197 89
* 1 4194
+ 4199 4189
= 17 4200
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
imp 4198 4205
imp 4206 89
imp 4207 89
imp 4188 4208
imp 4209 89
imp 4210 89
imp 247 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
imp 1811 1666
all 4220
all 4221
imp 4222 1848
imp 4223 89
imp 4224 89
imp 247 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
imp 4233 4106
imp 4219 4234
imp 4181 4235
= 1715 762
imp 4237 89
all 4238
imp 4239 89
= 169 1923
imp 4241 89
all 4242
imp 4243 89
imp 4244 1828
all 4245
all 4246
s 1749
* 4248 5
s 4249
= 634 4250
imp 4251 89
all 4252
imp 4253 89
* 1 4250
+ 4255 127
= 17 4256
imp 4257 89
all 4258
imp 4259 89
imp 4260 89
imp 4254 4261
imp 4262 89
imp 4263 89
imp 4247 4264
imp 4265 89
imp 4266 89
imp 247 4267
imp 4268 89
imp 4269 89
all 4270
imp 4271 89
imp 4272 89
all 4273
imp 4274 89
imp 1902 1828
all 4276
all 4277
imp 4278 1939
imp 4279 89
imp 4280 89
imp 247 4281
imp 4282 89
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
all 4287
imp 4288 89
imp 4289 1255
imp 4275 4290
imp 4240 4291
all 4292
+ 1399 1
= 4294 112
imp 4295 89
all 4296
imp 4297 89
= 169 2263
imp 4299 89
all 4300
imp 4301 89
imp 4302 1919
all 4303
all 4304
s 1832
* 4306 5
s 4307
= 634 4308
imp 4309 89
all 4310
imp 4311 89
* 1 4308
+ 4313 127
= 17 4314
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
imp 4312 4319
imp 4320 89
imp 4321 89
imp 4305 4322
imp 4323 89
imp 4324 89
imp 247 4325
imp 4326 89
imp 4327 89
all 4328
imp 4329 89
imp 4330 89
all 4331
imp 4332 89
imp 2065 1255
imp 4333 4334
imp 4298 4335
all 4336
all 4337
imp 2011 1341
imp 4339 89
imp 4340 89
imp 247 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
imp 4346 89
all 4347
imp 4348 89
imp 2147 1255
imp 4349 4350
imp 132 4351
all 4352
all 4353
all 4354
spec 1359 584 1640
spec 4355 371 4356
spec 4338 267 4357
spec 4293 909 4358
spec 4236 1 4359
= 1500 127
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
spec 3413 112 3414
mp 4365 4366 1640
mp 4177 4360 4367
imp 1130 1524
all 4369
all 4370
imp 4371 1341
imp 4372 89
imp 4373 89
imp 247 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
imp 4379 89
all 4380
imp 4381 89
imp 1395 1666
all 4383
all 4384
imp 4385 1415
imp 4386 89
imp 4387 89
imp 247 4388
imp 4389 89
imp 4390 89
all 4391
imp 4392 89
imp 4393 89
all 4394
imp 4395 89
* 112 1131
s 4397
+ 4398 1
= 4399 4194
imp 4400 89
all 4401
imp 4402 89
+ 4199 4397
= 17 4404
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
imp 4403 4409
imp 4410 89
imp 4411 89
imp 4188 4412
imp 4413 89
imp 4414 89
imp 247 4415
imp 4416 89
imp 4417 89
all 4418
imp 4419 89
imp 4420 89
all 4421
imp 4422 89
imp 4396 4423
imp 755 1828
all 4425
all 4426
imp 4427 849
imp 4428 89
imp 4429 89
imp 247 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
imp 4435 89
all 4436
imp 4437 89
imp 865 1828
all 4439
all 4440
* 112 1508
s 4442
+ 4443 1
= 4444 874
imp 4445 89
all 4446
imp 4447 89
+ 879 4442
= 17 4449
imp 4450 89
all 4451
imp 4452 89
imp 4453 89
imp 4448 4454
imp 4455 89
imp 4456 89
imp 4441 4457
imp 4458 89
imp 4459 89
imp 247 4460
imp 4461 89
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
imp 4438 4468
all 4469
spec 902 584 1640
spec 4470 112 4471
spec 4424 5 4472
mp 4382 4473 1640
mp 4173 4368 4474
mp 4058 4475 1640
mp 4114 4136 4476
imp 4233 3282
spec 4478 1 1640
mp 4058 4479 1640
mp 440 4477 4480
mp 4068 4110 4481
intro 4482
imp 4396 1539
spec 4484 5 1640
mp 4382 4485 1640
mp 4062 4483 4486
mp 89 1640 4487
intro 4488
gen 4489
mp 4060 4061 4490
intro 4491
dne 4492
mp 89 1640 4493
intro 4494
gen 4495
mp 4025 4044 4496
intro 4497
dne 4498
intro 4499
dne 4500
intro 4501
mp 1433 1640 4502
imp 4371 1166
imp 4504 89
imp 4505 89
imp 247 4506
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
all 4515
spec 2573 17 2574
= 70 267
imp 4518 89
all 4519
imp 4520 89
= 1097 17
imp 4522 89
all 4523
imp 4524 89
imp 1255 1101
imp 4525 4526
all 4527
spec 1263 5 1640
spec 4528 1 4529
spec 1261 127 4530
imp 4047 3197
imp 4532 89
imp 4533 89
imp 247 4534
imp 4535 89
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
all 4540
imp 4541 89
= 1642 267
imp 4543 89
all 4544
imp 4545 89
= 2870 1834
imp 4547 89
all 4548
imp 4549 89
+ 1839 267
= 17 4551
imp 4552 89
all 4553
imp 4554 89
imp 4555 89
imp 4550 4556
imp 4557 89
imp 4558 89
imp 4222 4559
imp 4560 89
imp 4561 89
imp 247 4562
imp 4563 89
imp 4564 89
all 4565
imp 4566 89
imp 4567 89
all 4568
imp 4569 89
imp 4396 1259
imp 4570 4571
imp 4546 4572
= 1800 584
imp 4574 89
all 4575
imp 4576 89
= 634 1925
imp 4578 89
all 4579
imp 4580 89
+ 1930 127
= 17 4582
imp 4583 89
all 4584
imp 4585 89
imp 4586 89
imp 4581 4587
imp 4588 89
imp 4589 89
imp 4278 4590
imp 4591 89
imp 4592 89
imp 247 4593
imp 4594 89
imp 4595 89
all 4596
imp 4597 89
imp 4598 89
all 4599
imp 4600 89
imp 1745 1828
all 4602
all 4603
imp 4604 1765
imp 4605 89
imp 4606 89
imp 247 4607
imp 4608 89
imp 4609 89
all 4610
imp 4611 89
imp 4612 89
all 4613
imp 4614 89
imp 4615 1255
imp 4601 4616
imp 4577 4617
all 4618
= 1891 112
imp 4620 89
all 4621
imp 4622 89
imp 2259 1919
all 4624
all 4625
= 634 2265
imp 4627 89
all 4628
imp 4629 89
+ 2270 127
= 17 4631
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
imp 4630 4636
imp 4637 89
imp 4638 89
imp 4626 4639
imp 4640 89
imp 4641 89
imp 247 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
all 4648
imp 4649 89
imp 4650 4334
imp 4623 4651
all 4652
all 4653
spec 4355 267 4356
spec 4654 112 4655
spec 4619 5 4656
spec 4573 1 4657
mp 4364 4658 1640
mp 4542 4659 1640
mp 4514 4660 1640
mp 1255 4531 4661
spec 438 17 1640
spec 4484 1 1640
mp 4514 4664 1640
mp 1179 4663 4665
intro 4666
mp 440 4662 4667
mp 4521 1640 4668
intro 4669
gen 4670
mp 4516 4517 4671
intro 4672
dne 4673
intro 4674
gen 4675
intro 4676
mp 1434 4503 4677
intro 4678
intro 4679
intro 4680
intro 4681
intro 4682
gen 4683
gen 4684
gen 4685
gen 4686
gen 4687
mp 1446 4023 4688
intro 4689
spec 328 1 1640
= 127 193
imp 4692 89
all 4693
spec 198 112 1640
mp 1190 4695 1640
= 148 17
* 148 193
= 4698 220
* 146 193
= 4700 2662
= 146 112
imp 4701 4702
* 1287 193
= 4704 221
= 1287 5
imp 4705 4706
all 4707
spec 229 148 1640
spec 4708 17 4709
spec 4703 1 4710
= 4082 326
* 146 267
= 4713 1
* 1713 5
* 17 127
* 267 127
* 4717 17
= 4718 1
spec 3233 17 3234
subst 4719 146 4716 4720 1640
* 112 127
* 5 4722
= 1 4718
* 4722 5
* 127 267
* 4726 17
= 4727 1
* 112 2677
* 127 2678
= 4730 1
* 5 112
* 4732 127
* 4716 1
* 17 1097
= 4734 4735
* 148 1
* 112 59
= 4737 4738
all 4739
spec 86 5 1640
spec 4740 112 4741
spec 4736 127 4742
* 148 127
= 4713 2605
= 1097 2202
spec 66 112 1640
spec 4746 5 4747
refl 4744
law 4749
subst 4745 148 4732 4748 4750
= 1 4713
* 127 70
= 4082 4753
* 267 5
* 4755 1
* 267 59
= 4756 4757
all 4758
spec 86 112 1640
spec 4759 5 4760
spec 4754 127 4761
subst 4752 4744 4729 4762 4750
subst 4731 4744 4733 4751 4763
subst 4731 4733 4723 4743 4764
* 112 4083
* 127 2675
= 4767 1097
refl 4766
law 4769
subst 4768 4083 2677 3235 4770
* 4726 1
* 127 1191
= 4772 4773
spec 4759 127 4760
spec 4774 5 4775
subst 4728 4766 4729 4771 4776
subst 4728 4729 4723 4765 4777
= 4718 1178
spec 3233 112 3234
refl 4715
law 4781
subst 4779 1713 4722 4780 4782
subst 4719 4725 4723 4778 4783
subst 4724 4715 4723 4784 4782
subst 4714 4733 4723 4743 4751
subst 4714 4723 4715 4785 4786
subst 4714 4715 4716 4721 4787
subst 4712 127 193 1640 4788
mp 4699 4711 4789
mp 4697 1640 4790
intro 4791
gen 4792
mp 4694 4696 4793
intro 4794
dne 4795
mp 1252 4691 4796
intro 4797
mp 330 1640 4798
intro 4799
gen 4800
mp 1364 1640 4801
intro 4802
dne 4803
intro 4804
intro 4805
gen 4806
gen 4807
gen 4808
mp 1370 4690 4809
intro 4810
spec 2573 1 2574
= 1097 112
imp 4813 89
all 4814
imp 4815 89
= 2870 1401
imp 4817 89
all 4818
imp 4819 89
+ 1406 267
= 17 4821
imp 4822 89
all 4823
imp 4824 89
imp 4825 89
imp 4820 4826
imp 4827 89
imp 4828 89
imp 1527 4829
imp 4830 89
imp 4831 89
imp 247 4832
imp 4833 89
imp 4834 89
all 4835
imp 4836 89
imp 4837 89
all 4838
imp 4839 89
* 584 112
s 4841
+ 4842 1
= 4843 1401
imp 4844 89
all 4845
imp 4846 89
+ 1406 4841
= 17 4848
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
imp 4847 4853
imp 4854 89
imp 4855 89
imp 1527 4856
imp 4857 89
imp 4858 89
imp 247 4859
imp 4860 89
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
all 4865
imp 4866 89
* 591 127
s 4868
+ 4869 1
= 4870 1751
imp 4871 89
all 4872
imp 4873 89
+ 1756 4868
= 17 4875
imp 4876 89
all 4877
imp 4878 89
imp 4879 89
imp 4874 4880
imp 4881 89
imp 4882 89
imp 1748 4883
imp 4884 89
imp 4885 89
imp 247 4886
imp 4887 89
imp 4888 89
all 4889
imp 4890 89
imp 4891 89
all 4892
imp 4893 89
= 4083 1
imp 1776 4895
imp 4894 4896
= 634 1834
imp 4898 89
all 4899
imp 4900 89
+ 1839 127
= 17 4902
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
imp 4901 4907
imp 4908 89
imp 4909 89
imp 1831 4910
imp 4911 89
imp 4912 89
imp 247 4913
imp 4914 89
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
imp 1859 104
imp 4921 4922
all 4923
imp 2054 1227
imp 4925 89
imp 4926 89
imp 247 4927
imp 4928 89
imp 4929 89
all 4930
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
imp 2065 104
imp 4935 4936
all 4937
all 4938
spec 1243 584 1640
spec 4939 127 4940
spec 4924 326 4941
spec 4897 17 4942
imp 583 1666
all 4944
all 4945
= 4870 2872
imp 4947 89
all 4948
imp 4949 89
+ 2877 4868
= 17 4951
imp 4952 89
all 4953
imp 4954 89
imp 4955 89
imp 4950 4956
imp 4957 89
imp 4958 89
imp 4946 4959
imp 4960 89
imp 4961 89
imp 247 4962
imp 4963 89
imp 4964 89
all 4965
imp 4966 89
imp 4967 89
all 4968
imp 4969 89
+ 1508 591
= 169 4971
imp 4972 89
all 4973
imp 4974 89
imp 4975 1666
all 4976
all 4977
* 591 112
s 4979
+ 4980 1
+ 795 267
s 4982
* 4983 5
s 4984
= 4981 4985
imp 4986 89
all 4987
imp 4988 89
* 1 4985
+ 4990 4979
= 17 4991
imp 4992 89
all 4993
imp 4994 89
imp 4995 89
imp 4989 4996
imp 4997 89
imp 4998 89
imp 4978 4999
imp 5000 89
imp 5001 89
imp 247 5002
imp 5003 89
imp 5004 89
all 5005
imp 5006 89
imp 5007 89
all 5008
imp 5009 89
imp 3895 5010
+ 1650 584
= 169 5012
imp 5013 89
all 5014
imp 5015 89
imp 5016 1828
all 5017
all 5018
* 762 112
s 5020
+ 5021 1
+ 1131 127
s 5023
* 5024 5
s 5025
= 5022 5026
imp 5027 89
all 5028
imp 5029 89
* 1 5026
+ 5031 5020
= 17 5032
imp 5033 89
all 5034
imp 5035 89
imp 5036 89
imp 5030 5037
imp 5038 89
imp 5039 89
imp 5019 5040
imp 5041 89
imp 5042 89
imp 247 5043
imp 5044 89
imp 5045 89
all 5046
imp 5047 89
imp 5048 89
all 5049
imp 5050 89
imp 4438 5051
all 5052
= 1715 1751
imp 5054 89
all 5055
imp 5056 89
+ 1756 584
= 17 5058
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
imp 5057 5063
imp 5064 89
imp 5065 89
imp 4047 5066
imp 5067 89
imp 5068 89
imp 247 5069
imp 5070 89
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
all 5075
imp 5076 89
imp 755 1919
all 5078
all 5079
imp 5080 849
imp 5081 89
imp 5082 89
imp 247 5083
imp 5084 89
imp 5085 89
all 5086
imp 5087 89
imp 5088 89
all 5089
imp 5090 89
+ 1812 584
= 169 5092
imp 5093 89
all 5094
imp 5095 89
imp 5096 1919
all 5097
all 5098
+ 1508 127
s 5100
* 5101 5
s 5102
= 1289 5103
imp 5104 89
all 5105
imp 5106 89
* 1 5103
+ 5108 1287
= 17 5109
imp 5110 89
all 5111
imp 5112 89
imp 5113 89
imp 5107 5114
imp 5115 89
imp 5116 89
imp 5099 5117
imp 5118 89
imp 5119 89
imp 247 5120
imp 5121 89
imp 5122 89
all 5123
imp 5124 89
imp 5125 89
all 5126
imp 5127 89
imp 5091 5128
all 5129
all 5130
imp 4233 5131
imp 755 2008
all 5133
all 5134
imp 5135 849
imp 5136 89
imp 5137 89
imp 247 5138
imp 5139 89
imp 5140 89
all 5141
imp 5142 89
imp 5143 89
all 5144
imp 5145 89
imp 1283 2008
all 5147
all 5148
imp 5149 1307
imp 5150 89
imp 5151 89
imp 247 5152
imp 5153 89
imp 5154 89
all 5155
imp 5156 89
imp 5157 89
all 5158
imp 5159 89
imp 5146 5160
all 5161
all 5162
imp 4438 5163
all 5164
spec 1324 584 1640
spec 5165 267 5166
spec 5132 112 5167
mp 5077 5168 1640
spec 5053 5 5169
spec 5011 1 5170
mp 4039 5171 1640
subst 4970 547 127 1640 5172
mp 4867 4943 5173
mp 4840 5174 1640
= 326 326
= 1097 4083
imp 5177 89
spec 5178 1 1640
refl 326
law 5180
mp 5176 5179 5181
intro 5182
subst 1390 326 17 5175 5183
mp 4816 1640 5184
intro 5185
gen 5186
mp 4041 4812 5187
intro 5188
dne 5189
mp 330 1640 5190
intro 5191
gen 5192
mp 131 1640 5193
intro 5194
dne 5195
intro 5196
intro 5197
intro 5198
gen 5199
gen 5200
gen 5201
gen 5202
gen 5203
mp 1360 4811 5204
intro 5205
imp 865 1070
all 5207
all 5208
imp 5209 968
imp 5210 89
imp 5211 89
imp 247 5212
imp 5213 89
imp 5214 89
all 5215
imp 5216 89
imp 5217 89
all 5218
imp 5219 89
+ 762 861
= 169 5221
imp 5222 89
all 5223
imp 5224 89
imp 5225 1070
all 5226
all 5227
+ 584 633
s 5229
* 5230 5
s 5231
= 1289 5232
imp 5233 89
all 5234
imp 5235 89
* 1 5232
+ 5237 1287
= 17 5238
imp 5239 89
all 5240
imp 5241 89
imp 5242 89
imp 5236 5243
imp 5244 89
imp 5245 89
imp 5228 5246
imp 5247 89
imp 5248 89
imp 247 5249
imp 5250 89
imp 5251 89
all 5252
imp 5253 89
imp 5254 89
all 5255
imp 5256 89
imp 5220 5257
all 5258
imp 1320 5259
all 5260
imp 251 999
all 5262
all 5263
imp 5264 940
imp 5265 89
imp 5266 89
imp 247 5267
imp 5268 89
imp 5269 89
all 5270
imp 5271 89
imp 5272 89
all 5273
imp 5274 89
+ 591 0
= 169 5276
imp 5277 89
all 5278
imp 5279 89
imp 5280 999
all 5281
all 5282
s 1713
+ 5284 1
+ 267 0
s 5286
* 5287 5
s 5288
= 5285 5289
imp 5290 89
all 5291
imp 5292 89
* 1 5289
+ 5294 1713
= 17 5295
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
imp 5293 5300
imp 5301 89
imp 5302 89
imp 5283 5303
imp 5304 89
imp 5305 89
imp 247 5306
imp 5307 89
imp 5308 89
all 5309
imp 5310 89
imp 5311 89
all 5312
imp 5313 89
imp 5275 5314
all 5315
ind 1320
+ 762 0
= 169 5318
imp 5319 89
all 5320
imp 5321 89
imp 5322 1070
all 5323
all 5324
+ 584 0
s 5326
* 5327 5
s 5328
= 737 5329
imp 5330 89
all 5331
imp 5332 89
* 1 5329
+ 5334 112
= 17 5335
imp 5336 89
all 5337
imp 5338 89
imp 5339 89
imp 5333 5340
imp 5341 89
imp 5342 89
imp 5325 5343
imp 5344 89
imp 5345 89
imp 247 5346
imp 5347 89
imp 5348 89
all 5349
imp 5350 89
imp 5351 89
all 5352
imp 5353 89
= 1 69
= 70 17
imp 251 1070
all 5357
all 5358
imp 5359 940
imp 5360 89
imp 5361 89
imp 247 5362
imp 5363 89
imp 5364 89
all 5365
imp 5366 89
imp 5367 89
all 5368
imp 5369 89
imp 5370 952
spec 954 112 1640
spec 5371 1 5372
mp 5275 5373 1640
subst 2651 1 51 5374 2653
spec 53 5 1640
subst 5356 51 1 5375 5376
refl 59
law 5378
subst 5355 59 5 5377 5379
imp 583 1070
all 5381
all 5382
imp 5383 2886
imp 5384 89
imp 5385 89
imp 247 5386
imp 5387 89
imp 5388 89
all 5389
imp 5390 89
imp 5391 89
all 5392
imp 5393 89
+ 17 0
+ 112 0
= 1 5396
add0 17
law 5398
refl 5395
law 5400
subst 5397 5395 17 5399 5401
subst 5394 17 5395 5402 1640
subst 5354 5 59 5380 5403
intro 5404
gen 5405
mp 5316 5317 5406
= 5 2605
imp 5408 89
imp 1384 5409
imp 5410 89
imp 5411 89
all 5412
= 169 1399
imp 5414 89
all 5415
imp 5416 89
imp 5417 1147
all 5418
all 5419
s 635
* 5421 5
s 5422
= 737 5423
imp 5424 89
all 5425
imp 5426 89
* 1 5423
+ 5428 112
= 17 5429
imp 5430 89
all 5431
imp 5432 89
imp 5433 89
imp 5427 5434
imp 5435 89
imp 5436 89
imp 5420 5437
imp 5438 89
imp 5439 89
imp 247 5440
imp 5441 89
imp 5442 89
all 5443
imp 5444 89
imp 5445 89
all 5446
imp 5447 89
= 5 2898
imp 5449 89
imp 4514 5450
imp 5451 89
imp 5452 89
all 5453
imp 5454 89
imp 5448 5455
imp 865 1524
all 5457
all 5458
imp 5459 968
imp 5460 89
imp 5461 89
imp 247 5462
imp 5463 89
imp 5464 89
all 5465
imp 5466 89
imp 5467 89
all 5468
imp 5469 89
= 5 2938
imp 5471 89
imp 3895 5472
imp 5473 89
imp 5474 89
all 5475
imp 5476 89
imp 5470 5477
all 5478
spec 1040 127 1640
spec 5479 5 5480
spec 5456 1 5481
mp 5220 5482 1640
+ 795 1399
= 169 5484
imp 5485 89
all 5486
imp 5487 89
imp 5488 1147
all 5489
all 5490
* 584 127
s 5492
+ 5493 1
+ 591 635
s 5495
* 5496 5
s 5497
= 5494 5498
imp 5499 89
all 5500
imp 5501 89
* 1 5498
+ 5503 5492
= 17 5504
imp 5505 89
all 5506
imp 5507 89
imp 5508 89
imp 5502 5509
imp 5510 89
imp 5511 89
imp 5491 5512
imp 5513 89
imp 5514 89
imp 247 5515
imp 5516 89
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
all 5521
imp 5522 89
+ 1131 1749
= 169 5524
imp 5525 89
all 5526
imp 5527 89
imp 5528 1524
all 5529
all 5530
s 5221
* 5532 5
s 5533
= 737 5534
imp 5535 89
all 5536
imp 5537 89
* 1 5534
+ 5539 112
= 17 5540
imp 5541 89
all 5542
imp 5543 89
imp 5544 89
imp 5538 5545
imp 5546 89
imp 5547 89
imp 5531 5548
imp 5549 89
imp 5550 89
imp 247 5551
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
imp 5556 89
all 5557
imp 5558 89
* 326 267
* 4083 584
= 5561 1
* 112 2605
* 127 909
= 5564 1097
subst 2161 5 2605 1640 2542
refl 5563
law 5567
subst 5565 2605 5 5566 5568
* 1 869
= 1 5564
= 5564 1
* 1030 267
* 2677 1
* 5 1097
= 5574 5575
spec 86 1 1640
spec 85 112 5577
spec 5576 267 5578
= 5561 2898
spec 4746 1 4747
refl 5560
law 5582
subst 5580 326 1030 5581 5583
= 1 5561
* 4083 1
* 127 59
= 5586 5587
spec 4759 1 4760
spec 5588 267 5589
subst 5585 5560 5563 5590 5583
subst 5572 5560 5573 5584 5591
subst 5572 5573 5570 5579 5592
subst 5571 5563 5570 5593 5568
subst 5562 5573 5570 5579 5584
subst 5562 5570 5563 5594 5595
subst 5562 5563 148 5569 5596
imp 583 1524
all 5598
all 5599
* 4868 795
s 5601
+ 5602 1
= 5603 2872
imp 5604 89
all 5605
imp 5606 89
+ 2877 5601
= 17 5608
imp 5609 89
all 5610
imp 5611 89
imp 5612 89
imp 5607 5613
imp 5614 89
imp 5615 89
imp 5600 5616
imp 5617 89
imp 5618 89
imp 247 5619
imp 5620 89
imp 5621 89
all 5622
imp 5623 89
imp 5624 89
all 5625
imp 5626 89
s 133
+ 127 168
+ 267 112
s 5630
= 5631 1
+ 17 127
+ 51 5633
+ 267 371
= 1 5635
= 5635 1
+ 51 17
+ 127 5638
+ 51 112
+ 267 5640
= 5641 1
+ 51 133
+ 51 5630
= 5644 304
+ 1 267
= 1119 5646
spec 15 127 1640
spec 5647 17 5648
refl 5643
law 5650
subst 5645 133 5633 5649 5651
+ 267 304
+ 51 1119
= 5653 5654
+ 584 8
+ 5 1500
= 5656 5657
all 5658
spec 34 127 1640
spec 5659 51 5660
spec 5655 17 5661
subst 5642 5643 5634 5652 5662
= 5635 1119
= 371 1
+ 17 51
+ 1 112
= 113 5667
spec 15 17 1640
spec 5668 51 5669
+ 112 51
= 1 5671
= 5671 1
s 5395
s 5396
= 5675 193
refl 5674
law 5677
subst 5676 5395 17 5399 5678
addS 17 0
law 5680
subst 5673 5674 168 5679 5681
refl 5666
law 5683
subst 5672 5666 168 5682 5684
subst 5665 5666 5638 5670 5685
refl 5629
law 5687
subst 5664 168 5638 5686 5688
subst 5637 5639 5634 5663 5689
subst 5636 5629 5634 5690 5688
+ 5633 51
+ 112 267
+ 5693 51
= 5694 1
+ 51 127
+ 17 5696
+ 112 304
+ 51 113
= 5698 5699
+ 127 8
+ 5 128
= 5701 5702
all 5703
spec 34 17 1640
spec 5704 51 5705
spec 5700 127 5706
+ 127 51
+ 17 5708
+ 267 51
+ 112 5710
= 5711 113
spec 5647 51 5648
refl 5709
law 5714
subst 5712 5708 5696 5713 5715
+ 5693 1
+ 112 1119
= 5717 5718
+ 127 5
+ 5720 1
= 5721 5701
all 5722
spec 23 17 1640
spec 5723 127 5724
spec 5719 51 5725
subst 5695 5709 5697 5716 5726
subst 5695 5697 5634 5707 5727
s 5633
= 1 5694
+ 5633 0
s 5731
+ 5693 0
s 5733
= 5734 193
add0 5633
law 5736
refl 5732
law 5738
subst 5735 5731 5633 5737 5739
addS 5633 0
law 5741
subst 5695 5732 5729 5740 5742
refl 5692
law 5744
subst 5730 5692 5729 5743 5745
= 5631 193
refl 5628
law 5748
subst 5747 133 5633 5649 5749
subst 5632 5729 5692 5746 5750
subst 5632 5692 5634 5728 5751
subst 5632 5634 5629 5691 5752
+ 795 591
= 169 5754
imp 5755 89
all 5756
imp 5757 89
imp 5758 1147
all 5759
all 5760
+ 591 267
s 5762
* 5763 5
s 5764
= 4843 5765
imp 5766 89
all 5767
imp 5768 89
* 1 5765
+ 5770 4841
= 17 5771
imp 5772 89
all 5773
imp 5774 89
imp 5775 89
imp 5769 5776
imp 5777 89
imp 5778 89
imp 5761 5779
imp 5780 89
imp 5781 89
imp 247 5782
imp 5783 89
imp 5784 89
all 5785
imp 5786 89
imp 5787 89
all 5788
imp 5789 89
+ 1131 762
= 169 5791
imp 5792 89
all 5793
imp 5794 89
imp 5795 1524
all 5796
all 5797
s 1279
* 5799 5
s 5800
= 737 5801
imp 5802 89
all 5803
imp 5804 89
* 1 5801
+ 5806 112
= 17 5807
imp 5808 89
all 5809
imp 5810 89
imp 5811 89
imp 5805 5812
imp 5813 89
imp 5814 89
imp 5798 5815
imp 5816 89
imp 5817 89
imp 247 5818
imp 5819 89
imp 5820 89
all 5821
imp 5822 89
imp 5823 89
all 5824
imp 5825 89
s 5791
= 169 5827
imp 5828 89
all 5829
imp 5830 89
imp 5831 1524
all 5832
all 5833
* 112 795
s 5835
+ 5836 1
s 5799
* 5838 5
s 5839
= 5837 5840
imp 5841 89
all 5842
imp 5843 89
* 1 5840
+ 5845 5835
= 17 5846
imp 5847 89
all 5848
imp 5849 89
imp 5850 89
imp 5844 5851
imp 5852 89
imp 5853 89
imp 5834 5854
imp 5855 89
imp 5856 89
imp 247 5857
imp 5858 89
imp 5859 89
all 5860
imp 5861 89
imp 5862 89
all 5863
imp 5864 89
imp 5826 5865
imp 865 1666
all 5867
all 5868
= 4399 874
imp 5870 89
all 5871
imp 5872 89
+ 879 4397
= 17 5874
imp 5875 89
all 5876
imp 5877 89
imp 5878 89
imp 5873 5879
imp 5880 89
imp 5881 89
imp 5869 5882
imp 5883 89
imp 5884 89
imp 247 5885
imp 5886 89
imp 5887 89
all 5888
imp 5889 89
imp 5890 89
all 5891
imp 5892 89
imp 1680 5893
all 5894
spec 902 267 1640
spec 5895 133 5896
spec 5866 326 5897
= 4981 5801
imp 5899 89
all 5900
imp 5901 89
+ 5806 4979
= 17 5903
imp 5904 89
all 5905
imp 5906 89
imp 5907 89
imp 5902 5908
imp 5909 89
imp 5910 89
imp 5798 5911
imp 5912 89
imp 5913 89
imp 247 5914
imp 5915 89
imp 5916 89
all 5917
imp 5918 89
imp 5919 89
all 5920
imp 5921 89
imp 4514 5922
spec 5923 1 1640
mp 1384 5924 1640
mp 5790 5898 5925
subst 5627 5628 5629 5753 5926
subst 5559 5560 148 5597 5927
intro 5928
mp 5408 1640 1640
intro 5930
intro 5931
mp 5410 1640 5932
intro 5933
dne 5934
mp 5408 5929 5935
intro 5936
mp 1384 1640 1640
intro 5938
intro 5939
mp 5410 1640 5940
intro 5941
dne 5942
mp 1384 5937 5943
intro 5944
mp 5411 5945 1640
mp 5523 1640 5946
intro 5947
gen 5948
mp 5413 5483 5949
intro 5950
dne 5951
intro 5952
gen 5953
intro 5954
gen 5955
mp 5261 5407 5956
intro 5957
gen 5958
gen 5959
gen 5960
mp 1325 5206 5961
intro 5962
= 1191 112
imp 5964 89
all 5965
imp 5966 89
= 5587 17
spec 5965 59 1640
* 267 69
= 5970 1
* 2675 5
= 5972 1
= 5972 64
refl 5586
law 5975
subst 5974 4083 112 1640 5976
subst 5973 326 17 1640 5977
= 1 5972
* 2675 1
* 267 70
= 5980 5981
* 584 5
* 5983 1
* 584 59
= 5984 5985
all 5986
spec 86 127 1640
spec 5987 5 5988
spec 5982 1 5989
subst 5979 5586 5587 5990 5976
subst 5971 5586 17 5978 5991
mp 5968 5969 5992
intro 5993
mp 5967 1640 5994
intro 5995
gen 5996
mp 329 1640 5997
intro 5998
dne 5999
mp 4525 1640 6000
intro 6001
gen 6002
mp 329 1640 6003
intro 6004
dne 6005
intro 6006
intro 6007
gen 6008
gen 6009
gen 6010
mp 1264 5963 6011
intro 6012
imp 1150 1341
imp 6014 89
imp 6015 89
imp 247 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
= 634 1401
imp 6025 89
all 6026
imp 6027 89
+ 1406 127
= 17 6029
imp 6030 89
all 6031
imp 6032 89
imp 6033 89
imp 6028 6034
imp 6035 89
imp 6036 89
imp 1527 6037
imp 6038 89
imp 6039 89
imp 247 6040
imp 6041 89
imp 6042 89
all 6043
imp 6044 89
imp 6045 89
all 6046
imp 6047 89
imp 1538 104
imp 6048 6049
imp 1776 104
imp 3208 6051
all 6052
imp 2166 1227
imp 6054 89
imp 6055 89
imp 247 6056
imp 6057 89
imp 6058 89
all 6059
imp 6060 89
imp 6061 89
all 6062
imp 6063 89
imp 2177 104
imp 6064 6065
all 6066
all 6067
spec 1243 267 1640
spec 6068 112 6069
spec 6053 1 6070
spec 6050 5 6071
mp 1177 6072 1640
mp 6024 6073 1640
subst 1539 1 5 6074 1640
intro 6075
mp 1179 1640 1640
intro 6077
intro 6078
mp 1181 1640 6079
intro 6080
dne 6081
mp 1179 6076 6082
intro 6083
mp 1177 1640 1640
intro 6085
intro 6086
mp 1181 1640 6087
intro 6088
dne 6089
mp 1177 6084 6090
intro 6091
mp 1182 6092 1640
mp 4062 1640 6093
intro 6094
gen 6095
mp 1184 1640 6096
intro 6097
dne 6098
intro 6099
mp 1198 1640 1640
intro 6101
intro 6102
mp 1200 1640 6103
intro 6104
dne 6105
mp 1198 6100 6106
intro 6107
mp 1185 1640 1640
intro 6109
intro 6110
mp 1200 1640 6111
intro 6112
dne 6113
mp 1185 6108 6114
intro 6115
mp 1201 1640 1640
intro 6117
intro 6118
mp 1203 1640 6119
intro 6120
dne 6121
mp 1201 6116 6122
intro 6123
mp 1126 1640 1640
intro 6125
intro 6126
mp 1203 1640 6127
intro 6128
dne 6129
mp 1126 6124 6130
intro 6131
mp 1204 1640 1640
intro 6133
intro 6134
mp 1206 1640 6135
intro 6136
dne 6137
mp 1204 6132 6138
intro 6139
mp 1124 1640 1640
intro 6141
intro 6142
mp 1206 1640 6143
intro 6144
dne 6145
mp 1124 6140 6146
intro 6147
mp 1207 6148 1640
intro 6149
intro 6150
gen 6151
gen 6152
gen 6153
gen 6154
gen 6155
mp 1251 6013 6156
intro 6157
imp 5417 999
all 6159
all 6160
= 634 5423
imp 6162 89
all 6163
imp 6164 89
+ 5428 127
= 17 6166
imp 6167 89
all 6168
imp 6169 89
imp 6170 89
imp 6165 6171
imp 6172 89
imp 6173 89
imp 6161 6174
imp 6175 89
imp 6176 89
imp 247 6177
imp 6178 89
imp 6179 89
all 6180
imp 6181 89
imp 6182 89
all 6183
imp 6184 89
imp 6161 5437
imp 6186 89
imp 6187 89
imp 247 6188
imp 6189 89
imp 6190 89
all 6191
imp 6192 89
imp 6193 89
all 6194
imp 6195 89
imp 6196 104
imp 6185 6197
all 6198
all 6199
imp 1242 6200
all 6201
imp 251 845
all 6203
all 6204
= 634 234
imp 6206 89
all 6207
imp 6208 89
+ 239 127
= 17 6210
imp 6211 89
all 6212
imp 6213 89
imp 6214 89
imp 6209 6215
imp 6216 89
imp 6217 89
imp 6205 6218
imp 6219 89
imp 6220 89
imp 247 6221
imp 6222 89
imp 6223 89
all 6224
imp 6225 89
imp 6226 89
all 6227
imp 6228 89
imp 6205 940
imp 6230 89
imp 6231 89
imp 247 6232
imp 6233 89
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
all 6238
imp 6239 89
imp 6240 104
imp 6229 6241
all 6242
all 6243
ind 1242
imp 5275 952
spec 954 17 1640
spec 6246 1 6247
mp 6240 6248 1640
subst 2651 1 51 6249 2653
spec 6246 5 6247
mp 6229 6251 1640
subst 1616 51 1 6250 6252
intro 6253
intro 6254
gen 6255
gen 6256
mp 6244 6245 6257
imp 1328 1166
imp 6259 89
imp 6260 89
imp 247 6261
imp 6262 89
imp 6263 89
all 6264
imp 6265 89
imp 6266 89
all 6267
imp 6268 89
= 17 2202
imp 6270 89
imp 6269 6271
imp 6272 89
imp 6273 89
all 6274
imp 4140 1070
all 6276
all 6277
= 737 4148
imp 6279 89
all 6280
imp 6281 89
+ 4153 112
= 17 6283
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
imp 6282 6288
imp 6289 89
imp 6290 89
imp 6278 6291
imp 6292 89
imp 6293 89
imp 247 6294
imp 6295 89
imp 6296 89
all 6297
imp 6298 89
imp 6299 89
all 6300
imp 6301 89
imp 1426 5409
imp 6303 89
imp 6304 89
all 6305
imp 6306 89
imp 6302 6307
imp 865 1147
all 6309
all 6310
imp 6311 968
imp 6312 89
imp 6313 89
imp 247 6314
imp 6315 89
imp 6316 89
all 6317
imp 6318 89
imp 6319 89
all 6320
imp 6321 89
imp 1583 5450
imp 6323 89
imp 6324 89
all 6325
imp 6326 89
imp 6322 6327
all 6328
spec 1040 112 1640
spec 6329 17 6330
spec 6308 5 6331
mp 6185 6332 1640
= 17 2605
imp 6334 89
imp 1426 6335
imp 6336 89
imp 6337 89
all 6338
= 634 4148
imp 6340 89
all 6341
imp 6342 89
+ 4153 127
= 17 6344
imp 6345 89
all 6346
imp 6347 89
imp 6348 89
imp 6343 6349
imp 6350 89
imp 6351 89
imp 6278 6352
imp 6353 89
imp 6354 89
imp 247 6355
imp 6356 89
imp 6357 89
all 6358
imp 6359 89
imp 6360 89
all 6361
imp 6362 89
imp 4185 1147
all 6364
all 6365
= 737 4194
imp 6367 89
all 6368
imp 6369 89
+ 4199 112
= 17 6371
imp 6372 89
all 6373
imp 6374 89
imp 6375 89
imp 6370 6376
imp 6377 89
imp 6378 89
imp 6366 6379
imp 6380 89
imp 6381 89
imp 247 6382
imp 6383 89
imp 6384 89
all 6385
imp 6386 89
imp 6387 89
all 6388
imp 6389 89
imp 4058 5450
imp 6391 89
imp 6392 89
all 6393
imp 6394 89
imp 6390 6395
spec 5479 112 5480
spec 6396 5 6397
mp 6363 6398 1640
= 112 17
* 17 584
= 6401 1
= 1 112
mp 6334 1640 1640
intro 6404
intro 6405
mp 6336 1640 6406
intro 6407
dne 6408
refl 17
law 6410
subst 6403 17 2605 6409 6411
= 6401 2898
imp 1398 6037
imp 6414 89
imp 6415 89
imp 247 6416
imp 6417 89
imp 6418 89
all 6419
imp 6420 89
imp 6421 89
all 6422
imp 6423 89
= 2870 1751
imp 6425 89
all 6426
imp 6427 89
+ 1756 267
= 17 6429
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
imp 6428 6434
imp 6435 89
imp 6436 89
imp 4047 6437
imp 6438 89
imp 6439 89
imp 247 6440
imp 6441 89
imp 6442 89
all 6443
imp 6444 89
imp 6445 89
all 6446
imp 6447 89
imp 4058 1616
imp 6448 6449
imp 4222 4910
imp 6451 89
imp 6452 89
imp 247 6453
imp 6454 89
imp 6455 89
all 6456
imp 6457 89
imp 6458 89
all 6459
imp 6460 89
imp 4233 104
imp 6461 6462
all 6463
spec 6464 5 1640
spec 6450 1 6465
= 112 268
imp 6467 89
imp 6424 6468
mp 6424 1640 1640
intro 6470
intro 6471
mp 6469 1640 6472
intro 6473
dne 6474
mp 6424 6466 6475
mp 1426 1640 1640
intro 6477
intro 6478
mp 6336 1640 6479
intro 6480
dne 6481
mp 1426 6476 6482
refl 268
law 6484
subst 6413 5 1 6483 6485
subst 6402 2605 17 6412 6486
mp 6467 1640 1640
intro 6488
intro 6489
mp 6469 1640 6490
intro 6491
dne 6492
subst 3274 268 17 6487 6493
mp 6400 1640 6494
intro 6495
gen 6496
mp 6339 6399 6497
intro 6498
dne 6499
mp 37 1640 6500
intro 6501
gen 6502
mp 6275 6333 6503
intro 6504
dne 6505
intro 6506
intro 6507
gen 6508
gen 6509
intro 6510
gen 6511
mp 6202 6258 6512
gen 6513
mp 1244 6158 6514
intro 6515
imp 1177 317
imp 4039 317
all 6518
= 304 267
imp 6520 89
all 6521
imp 6522 89
spec 1045 127 1640
= 0 127
imp 6525 89
= 2 267
imp 6527 89
all 6528
imp 6529 89
imp 2578 317
imp 97 6531
spec 210 0 1640
spec 6532 127 6533
spec 97 127 1640
mp 6530 6534 6535
subst 191 0 127 1640 3779
mp 1506 1640 6537
intro 6538
mp 6526 6536 6539
mp 6523 6524 6540
spec 6519 17 6541
spec 6517 1 6542
mp 1084 6543 1640
mp 317 1640 6544
intro 6545
imp 251 1147
all 6547
all 6548
imp 6549 940
imp 6550 89
imp 6551 89
imp 247 6552
imp 6553 89
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
all 6558
imp 6559 89
imp 6560 952
spec 954 127 1640
spec 6561 1 6562
imp 583 1147
all 6564
all 6565
= 634 2872
imp 6567 89
all 6568
imp 6569 89
+ 2877 127
= 17 6571
imp 6572 89
all 6573
imp 6574 89
imp 6575 89
imp 6570 6576
imp 6577 89
imp 6578 89
imp 6566 6579
imp 6580 89
imp 6581 89
imp 247 6582
imp 6583 89
imp 6584 89
all 6585
imp 6586 89
imp 6587 89
all 6588
imp 6589 89
imp 1637 1505
imp 1646 1051
imp 1648 1051
imp 3895 3421
imp 6594 89
imp 6595 89
all 6596
imp 6597 89
imp 6598 3429
imp 6599 89
imp 6600 89
imp 6593 6601
imp 6602 89
imp 6603 89
imp 6592 6604
imp 6605 89
imp 6606 6592
all 6607
imp 2177 1086
imp 6609 89
imp 6610 89
all 6611
imp 6612 89
imp 1096 2188
imp 1870 6614
imp 6615 89
imp 6613 6616
imp 6617 89
imp 6618 89
imp 1054 6619
imp 6620 89
imp 6621 89
imp 2162 6622
imp 6623 89
imp 6624 2162
all 6625
all 6626
spec 1117 127 1640
spec 6627 112 6628
spec 6608 17 6629
spec 6591 5 6630
mp 1207 6631 1640
= 8 51
imp 6633 89
all 6634
imp 6635 89
= 1 267
refl 127
law 6638
subst 6637 127 0 1640 6639
spec 97 51 1640
subst 6636 0 127 6640 6641
mp 1123 6632 6642
subst 6590 17 0 6643 1640
mp 5370 6563 6644
subst 2651 1 51 6645 2653
spec 308 0 1640
subst 317 51 1 6646 6647
mp 317 1640 6648
intro 6649
mp 1550 6546 6650
intro 6651
dne 6652
intro 6653
intro 6654
gen 6655
gen 6656
gen 6657
gen 6658
gen 6659
mp 1214 6516 6660
intro 6661
mp 1050 1640 1640
intro 6663
mp 1104 6664 3962
intro 6665
mp 1091 6666 3970
intro 6667
mp 1107 6668 3978
intro 6669
mp 1054 6670 3986
intro 6671
mp 1110 6672 3994
intro 6673
mp 1052 6674 4002
intro 6675
mp 1113 6676 1640
intro 6677
intro 6678
gen 6679
gen 6680
gen 6681
gen 6682
mp 1118 6662 6683
intro 6684
imp 979 317
all 6686
imp 1043 6687
all 6688
imp 951 317
all 6690
ind 1043
imp 6240 952
spec 954 5 1640
spec 6693 1 6694
mp 951 6695 1640
subst 2651 1 51 6696 2653
spec 92 51 1640
subst 317 51 1 6697 6698
intro 6699
gen 6700
mp 6691 6692 6701
= 5 2202
imp 6703 89
imp 6269 6704
imp 6705 89
imp 6706 89
all 6707
imp 6708 89
imp 6196 6709
imp 5413 89
imp 5220 6711
all 6712
spec 1040 17 1640
spec 6713 5 6714
spec 6710 1 6715
mp 979 6716 1640
mp 1031 1640 1640
intro 6718
intro 6719
mp 1033 1640 6720
intro 6721
dne 6722
subst 2161 5 1030 6723 2542
spec 324 1 1640
spec 323 112 6725
imp 6269 317
spec 6727 1 1640
mp 1029 1640 1640
intro 6729
intro 6730
mp 1033 1640 6731
intro 6732
dne 6733
mp 1029 6728 6734
mp 317 6726 6735
mp 432 6736 1640
subst 317 1030 5 6724 6737
mp 313 1640 6738
intro 6739
gen 6740
mp 1036 6717 6741
intro 6742
dne 6743
intro 6744
gen 6745
intro 6746
gen 6747
mp 6689 6702 6748
intro 6749
gen 6750
mp 1046 6685 6751
intro 6752
imp 6275 89
= 112 2605
imp 6755 89
imp 1426 6756
imp 6757 89
imp 6758 89
all 6759
imp 6760 89
* 635 17
s 6762
= 7 6763
imp 6764 89
all 6765
imp 6766 89
* 1 6763
+ 6768 5
= 112 6769
imp 6770 89
all 6771
imp 6772 89
imp 6773 89
imp 6767 6774
imp 6775 89
imp 6776 89
all 6777
= 267 259
imp 6779 89
all 6780
imp 6781 89
imp 6782 89
imp 257 6783
imp 6784 89
imp 6785 89
all 6786
imp 6787 89
all 6788
spec 408 5 1640
spec 6789 1 6790
spec 406 112 6791
= 127 2898
imp 6793 89
imp 4058 6794
imp 6795 89
imp 6796 89
all 6797
imp 6798 89
spec 6797 1 1640
= 127 240
imp 6801 89
all 6802
imp 6803 89
imp 6804 89
imp 238 6805
imp 6806 89
= 584 259
imp 6808 89
all 6809
imp 6810 89
imp 6811 89
imp 257 6812
imp 6813 89
= 584 1062
imp 6815 89
all 6816
imp 6817 89
imp 6818 89
imp 1061 6819
imp 6820 89
imp 6814 6821
imp 1130 6822
all 6823
all 6824
= 169 1152
imp 6826 89
all 6827
imp 6828 89
+ 1157 17
= 127 6830
imp 6831 89
all 6832
imp 6833 89
imp 6834 89
imp 6829 6835
imp 6836 89
imp 6837 89
imp 6825 6838
imp 6839 89
imp 6840 89
imp 6807 6841
imp 6842 89
imp 6843 89
all 6844
imp 6845 89
spec 1424 17 1640
* 51 17
s 6848
= 232 6849
imp 6850 89
all 6851
imp 6852 89
* 1 6849
+ 6854 51
= 112 6855
imp 6856 89
all 6857
imp 6858 89
imp 6859 89
imp 6853 6860
imp 6861 89
* 271 127
s 6863
= 986 6864
imp 6865 89
all 6866
imp 6867 89
* 1 6864
+ 6869 984
= 267 6870
imp 6871 89
all 6872
imp 6873 89
imp 6874 89
imp 6868 6875
imp 6876 89
imp 819 6877
imp 983 6878
all 6879
all 6880
imp 6881 6777
imp 6882 89
imp 6883 89
imp 6862 6884
imp 6885 89
spec 6844 5 1640
mp 6862 1640 1640
= 737 1749
imp 6889 89
all 6890
imp 6891 89
= 7 456
imp 6893 89
all 6894
imp 6895 89
* 1 456
+ 6897 5
= 584 6898
imp 6899 89
all 6900
imp 6901 89
imp 6902 89
imp 6896 6903
imp 6904 89
s 371
* 6906 267
s 6907
= 1057 6908
imp 6909 89
all 6910
imp 6911 89
* 1 6908
+ 6913 1055
= 584 6914
imp 6915 89
all 6916
imp 6917 89
imp 6918 89
imp 6912 6919
imp 6920 89
imp 6905 6921
imp 6892 6922
* 271 584
s 6924
= 1134 6925
imp 6926 89
all 6927
imp 6928 89
* 1 6925
+ 6930 1132
= 591 6931
imp 6932 89
all 6933
imp 6934 89
imp 6935 89
imp 6929 6936
imp 6937 89
imp 600 6938
imp 4185 6939
all 6940
spec 6941 5 1640
spec 6923 1 6942
= 1642 1399
imp 6944 89
all 6945
imp 6946 89
= 737 762
imp 6948 89
all 6949
imp 6950 89
= 1800 5
imp 6952 89
all 6953
imp 6954 89
= 737 5
imp 6956 89
all 6957
imp 6958 89
imp 6955 6959
imp 6951 6960
= 634 17
imp 6962 89
all 6963
imp 6964 89
= 634 5
imp 6966 89
all 6967
imp 6968 89
imp 108 6969
imp 6965 6970
all 6971
spec 125 6 1640
spec 6972 584 6973
spec 6961 861 6974
mp 983 6975 1640
spec 102 584 1640
mp 6947 6976 6977
mp 5417 6943 6978
mp 819 6979 1640
intro 6980
intro 6981
gen 6982
gen 6983
mp 6881 1640 6984
mp 6776 6985 1640
intro 6986
mp 6883 6888 6987
intro 6988
mp 6886 6887 6989
intro 6990
mp 6846 6847 6991
intro 6992
mp 1426 1640 6993
* 5421 17
s 6995
= 911 6996
imp 6997 89
all 6998
imp 6999 89
* 1 6996
+ 7001 909
= 112 7002
imp 7003 89
all 7004
imp 7005 89
imp 7006 89
imp 7000 7007
imp 7008 89
= 634 6996
imp 7010 89
all 7011
imp 7012 89
+ 7001 127
= 112 7014
imp 7015 89
all 7016
imp 7017 89
imp 7018 89
imp 7013 7019
imp 7020 89
* 4146 112
s 7022
= 2870 7023
imp 7024 89
all 7025
imp 7026 89
* 1 7023
+ 7028 267
= 127 7029
imp 7030 89
all 7031
imp 7032 89
imp 7033 89
imp 7027 7034
imp 7035 89
= 7 7023
imp 7037 89
all 7038
imp 7039 89
+ 7028 5
= 127 7041
imp 7042 89
all 7043
imp 7044 89
imp 7045 89
imp 7040 7046
imp 7047 89
imp 7048 3274
imp 7036 7049
* 4192 127
s 7051
= 169 7052
imp 7053 89
all 7054
imp 7055 89
* 1 7052
+ 7057 17
= 267 7058
imp 7059 89
all 7060
imp 7061 89
imp 7062 89
imp 7056 7063
imp 7064 89
= 7 7052
imp 7066 89
all 7067
imp 7068 89
+ 7057 5
= 267 7070
imp 7071 89
all 7072
imp 7073 89
imp 7074 89
imp 7069 7075
imp 7076 89
imp 7077 104
imp 7065 7078
all 7079
= 169 456
imp 7081 89
all 7082
imp 7083 89
+ 6897 17
= 584 7085
imp 7086 89
all 7087
imp 7088 89
imp 7089 89
imp 7084 7090
imp 7091 89
imp 6905 104
imp 7092 7093
all 7094
all 7095
= 591 534
imp 7097 89
all 7098
imp 7099 89
imp 7100 89
imp 532 7101
imp 7102 89
= 591 689
imp 7104 89
all 7105
imp 7106 89
imp 7107 89
imp 688 7108
imp 7109 89
imp 7110 104
imp 7103 7111
all 7112
all 7113
all 7114
spec 702 17 1640
spec 7115 5 7116
spec 7096 633 7117
spec 7080 112 7118
spec 7050 2605 7119
mp 7021 7120 1640
= 2870 635
imp 7122 89
all 7123
imp 7124 89
= 1715 861
imp 7126 89
all 7127
imp 7128 89
* 861 112
s 7130
= 7 7131
imp 7132 89
all 7133
imp 7134 89
* 1 7131
+ 7136 5
= 127 7137
imp 7138 89
all 7139
imp 7140 89
imp 7141 89
imp 7135 7142
imp 7143 89
= 832 7023
imp 7145 89
all 7146
imp 7147 89
+ 7028 830
= 127 7149
imp 7150 89
all 7151
imp 7152 89
imp 7153 89
imp 7148 7154
imp 7155 89
imp 7144 7156
imp 7129 7157
imp 5417 6878
all 7159
spec 7160 127 1640
spec 7158 1 7161
spec 92 633 1640
mp 7125 7162 7163
mp 6776 7164 1640
mp 7009 7121 7165
mp 6755 6994 7166
intro 7167
mp 6758 6800 7168
intro 7169
mp 6799 1640 7170
intro 7171
gen 7172
mp 6778 6792 7173
intro 7174
dne 7175
intro 7176
mp 967 1640 1640
intro 7178
intro 7179
mp 969 1640 7180
intro 7181
dne 7182
mp 967 7177 7183
intro 7184
mp 868 1640 1640
intro 7186
intro 7187
mp 969 1640 7188
intro 7189
dne 7190
mp 868 7185 7191
intro 7192
mp 970 1640 1640
intro 7194
intro 7195
mp 972 1640 7196
intro 7197
dne 7198
mp 970 7193 7199
intro 7200
mp 247 1640 1640
intro 7202
intro 7203
mp 972 1640 7204
intro 7205
dne 7206
mp 247 7201 7207
intro 7208
mp 973 7209 1640
mp 6761 1640 7210
intro 7211
gen 7212
mp 975 1640 7213
intro 7214
dne 7215
mp 6754 1640 7216
intro 7217
gen 7218
mp 978 1640 7219
intro 7220
dne 7221
intro 7222
gen 7223
gen 7224
gen 7225
mp 1041 6753 7226
intro 7227
= 5 51
= 17 51
= 634 6849
imp 7231 89
all 7232
imp 7233 89
+ 6854 127
= 112 7235
imp 7236 89
all 7237
imp 7238 89
imp 7239 89
imp 7234 7240
imp 7241 89
= 7 6849
imp 7243 89
all 7244
imp 7245 89
+ 6854 5
= 112 7247
imp 7248 89
all 7249
imp 7250 89
imp 7251 89
imp 7246 7252
imp 7253 89
imp 7254 2250
imp 7242 7255
* 51 112
s 7257
= 169 7258
imp 7259 89
all 7260
imp 7261 89
* 1 7258
+ 7263 17
= 127 7264
imp 7265 89
all 7266
imp 7267 89
imp 7268 89
imp 7262 7269
imp 7270 89
= 7 7258
imp 7272 89
all 7273
imp 7274 89
+ 7263 5
= 127 7276
imp 7277 89
all 7278
imp 7279 89
imp 7280 89
imp 7275 7281
imp 7282 89
imp 7283 104
imp 7271 7284
all 7285
= 584 534
imp 7287 89
all 7288
imp 7289 89
imp 7290 89
imp 532 7291
imp 7292 89
= 584 689
imp 7294 89
all 7295
imp 7296 89
imp 7297 89
imp 688 7298
imp 7299 89
imp 7300 104
imp 7293 7301
all 7302
all 7303
all 7304
spec 702 5 1640
spec 7305 1 7306
spec 700 0 7307
spec 7286 17 7308
spec 7256 51 7309
mp 939 7310 1640
mp 247 7311 1640
intro 7312
mp 939 1640 1640
intro 7314
intro 7315
mp 941 1640 7316
intro 7317
dne 7318
mp 939 7313 7319
intro 7320
mp 927 1640 1640
intro 7322
intro 7323
mp 941 1640 7324
intro 7325
dne 7326
mp 927 7321 7327
intro 7328
mp 942 1640 1640
intro 7330
intro 7331
mp 944 1640 7332
intro 7333
dne 7334
mp 942 7329 7335
intro 7336
mp 944 1640 7204
intro 7338
dne 7339
mp 247 7337 7340
intro 7341
mp 945 7342 1640
mp 7230 1640 7343
intro 7344
gen 7345
mp 947 1640 7346
intro 7347
dne 7348
mp 7229 1640 7349
intro 7350
gen 7351
mp 950 1640 7352
intro 7353
dne 7354
intro 7355
gen 7356
gen 7357
mp 955 7228 7358
intro 7359
imp 979 89
all 7361
imp 7362 89
imp 906 7363
all 7364
imp 951 89
all 7366
imp 7367 89
ind 906
spec 7366 51 1640
spec 302 1 1640
mp 302 7370 7371
intro 7372
mp 7368 7369 7373
imp 6196 89
all 7375
imp 7376 89
spec 7375 1178 1640
* 112 584
s 7379
+ 7380 1
= 7381 5423
imp 7382 89
all 7383
imp 7384 89
+ 5428 7379
= 17 7386
imp 7387 89
all 7388
imp 7389 89
imp 7390 89
imp 7385 7391
imp 7392 89
imp 7393 89
imp 6161 7394
imp 7395 89
imp 7396 89
imp 247 7397
imp 7398 89
imp 7399 89
all 7400
imp 7401 89
imp 7402 89
all 7403
imp 7404 89
imp 1029 7405
* 112 591
s 7407
+ 7408 1
= 7409 874
imp 7410 89
all 7411
imp 7412 89
+ 879 7407
= 17 7414
imp 7415 89
all 7416
imp 7417 89
imp 7418 89
imp 7413 7419
imp 7420 89
imp 7421 89
imp 5209 7422
imp 7423 89
imp 7424 89
imp 247 7425
imp 7426 89
imp 7427 89
all 7428
imp 7429 89
imp 7430 89
all 7431
imp 7432 89
imp 1278 7433
all 7434
spec 902 17 1640
spec 7435 5 7436
spec 7406 1 7437
mp 860 7438 1640
mp 899 7378 7439
intro 7440
mp 7377 1640 7441
intro 7442
gen 7443
mp 905 1640 7444
intro 7445
dne 7446
intro 7447
gen 7448
mp 7365 7374 7449
gen 7450
mp 908 7360 7451
intro 7452
* 127 584
s 7454
+ 7455 1
= 7456 5423
imp 7457 89
all 7458
imp 7459 89
+ 5428 7454
= 17 7461
imp 7462 89
all 7463
imp 7464 89
imp 7465 89
imp 7460 7466
imp 7467 89
imp 7468 89
imp 6161 7469
imp 7470 89
imp 7471 89
imp 247 7472
imp 7473 89
imp 7474 89
all 7475
imp 7476 89
imp 7477 89
all 7478
imp 7479 89
* 267 591
s 7481
+ 7482 1
= 7483 4148
imp 7484 89
all 7485
imp 7486 89
+ 4153 7481
= 17 7488
imp 7489 89
all 7490
imp 7491 89
imp 7492 89
imp 7487 7493
imp 7494 89
imp 7495 89
imp 6278 7496
imp 7497 89
imp 7498 89
imp 247 7499
imp 7500 89
imp 7501 89
all 7502
imp 7503 89
imp 7504 89
all 7505
imp 7506 89
= 7 453
imp 7508 89
all 7509
imp 7510 89
* 1 453
+ 7512 5
= 584 7513
imp 7514 89
all 7515
imp 7516 89
imp 7517 89
imp 7511 7518
imp 7519 89
imp 7520 266
imp 4140 7521
all 7522
all 7523
imp 7524 89
imp 7495 7525
imp 7526 89
imp 7527 89
all 7528
imp 7529 89
imp 7530 89
all 7531
imp 600 266
imp 4185 7533
all 7534
all 7535
imp 7536 89
imp 6378 7537
imp 7538 89
imp 7539 89
all 7540
imp 7541 89
imp 7542 89
all 7543
imp 7544 89
= 795 764
imp 7546 89
all 7547
imp 7548 89
imp 7549 89
imp 761 7550
imp 7551 89
imp 7552 266
imp 755 7553
all 7554
all 7555
imp 7556 89
imp 751 7557
imp 7558 89
imp 7559 89
all 7560
imp 7561 89
imp 7562 89
all 7563
imp 7564 89
all 7565
all 7566
spec 787 5 1640
spec 7567 1 7568
spec 785 371 7569
spec 7545 4716 7570
* 584 762
s 7572
+ 7573 1
= 7574 4194
imp 7575 89
all 7576
imp 7577 89
+ 4199 7572
= 17 7579
imp 7580 89
all 7581
imp 7582 89
imp 7583 89
imp 7578 7584
imp 7585 89
imp 7586 89
imp 6366 7587
imp 7588 89
imp 7589 89
imp 247 7590
imp 7591 89
imp 7592 89
all 7593
imp 7594 89
imp 7595 89
all 7596
imp 7597 89
imp 4244 1524
all 7599
all 7600
* 591 795
s 7602
+ 7603 1
= 7604 4250
imp 7605 89
all 7606
imp 7607 89
+ 4255 7602
= 17 7609
imp 7610 89
all 7611
imp 7612 89
imp 7613 89
imp 7608 7614
imp 7615 89
imp 7616 89
imp 7601 7617
imp 7618 89
imp 7619 89
imp 247 7620
imp 7621 89
imp 7622 89
all 7623
imp 7624 89
imp 7625 89
all 7626
imp 7627 89
= 112 240
imp 7629 89
all 7630
imp 7631 89
imp 7632 89
imp 238 7633
imp 7634 89
= 267 1139
imp 7636 89
all 7637
imp 7638 89
imp 7639 89
imp 1138 7640
imp 7641 89
imp 6785 7642
imp 4185 7643
all 7644
all 7645
= 112 7579
imp 7647 89
all 7648
imp 7649 89
imp 7650 89
imp 7578 7651
imp 7652 89
imp 7653 89
imp 7646 7654
imp 7655 89
imp 7656 89
imp 7635 7657
imp 7658 89
imp 7659 89
all 7660
imp 7661 89
spec 7626 5 1640
spec 7660 1 1640
= 232 7258
imp 7665 89
all 7666
imp 7667 89
+ 7263 51
= 127 7669
imp 7670 89
all 7671
imp 7672 89
imp 7673 89
imp 7668 7674
imp 7675 89
= 304 861
imp 7677 89
all 7678
imp 7679 89
= 304 1399
imp 7681 89
all 7682
imp 7683 89
* 51 127
s 7685
= 7 7686
imp 7687 89
all 7688
imp 7689 89
* 1 7686
+ 7691 5
= 267 7692
imp 7693 89
all 7694
imp 7695 89
imp 7696 89
imp 7690 7697
imp 7698 89
imp 7699 7254
imp 7684 7700
spec 7523 0 1640
spec 7701 51 7702
spec 308 267 1640
mp 7680 7703 7704
mp 7676 7705 1640
mp 247 1640 7706
= 5 591
imp 7708 89
* 271 267
s 7710
= 1057 7711
imp 7712 89
all 7713
imp 7714 89
* 1 7711
+ 7716 1055
= 584 7717
imp 7718 89
all 7719
imp 7720 89
imp 7721 89
imp 7715 7722
imp 7723 89
+ 271 1
= 7725 1749
imp 7726 89
all 7727
imp 7728 89
+ 6906 1
= 7730 1832
imp 7731 89
all 7732
imp 7733 89
* 6906 584
s 7735
= 7 7736
imp 7737 89
all 7738
imp 7739 89
* 1 7736
+ 7741 5
= 591 7742
imp 7743 89
all 7744
imp 7745 89
imp 7746 89
imp 7740 7747
imp 7748 89
* 6906 127
s 7750
= 7 7751
imp 7752 89
all 7753
imp 7754 89
* 1 7751
+ 7756 5
= 267 7757
imp 7758 89
all 7759
imp 7760 89
imp 7761 89
imp 7755 7762
imp 7763 89
imp 7749 7764
imp 7734 7765
* 1 762
imp 771 7520
imp 4244 7768
all 7769
spec 7770 6 1640
spec 7766 7767 7771
= 7730 6
imp 7773 89
all 7774
imp 7775 89
imp 6959 7776
spec 175 6 1640
spec 7777 591 7778
mp 1130 7779 1640
mp 7729 7772 7780
= 737 795
imp 7782 89
all 7783
imp 7784 89
* 371 584
s 7786
= 7 7787
imp 7788 89
all 7789
imp 7790 89
* 1 7787
+ 7792 5
= 591 7793
imp 7794 89
all 7795
imp 7796 89
imp 7797 89
imp 7791 7798
imp 7799 89
= 1134 7736
imp 7801 89
all 7802
imp 7803 89
+ 7741 1132
= 591 7805
imp 7806 89
all 7807
imp 7808 89
imp 7809 89
imp 7804 7810
imp 7811 89
imp 7800 7812
imp 7785 7813
* 271 591
s 7815
= 1511 7816
imp 7817 89
all 7818
imp 7819 89
* 1 7816
+ 7821 1509
= 762 7822
imp 7823 89
all 7824
imp 7825 89
imp 7826 89
imp 7820 7827
imp 7828 89
imp 771 7829
imp 1745 7830
all 7831
spec 7832 5 1640
spec 7814 1 7833
mp 1130 7834 1640
all 7770
imp 4302 805
all 7837
all 7838
= 737 1832
imp 7840 89
all 7841
imp 7842 89
imp 696 7800
imp 7843 7844
imp 7839 7845
= 169 2975
imp 7847 89
all 7848
imp 7849 89
* 168 795
s 7851
= 7 7852
imp 7853 89
all 7854
imp 7855 89
* 1 7852
+ 7857 5
= 1131 7858
imp 7859 89
all 7860
imp 7861 89
imp 7862 89
imp 7856 7863
imp 7864 89
imp 7865 771
imp 7850 7866
all 7867
all 7868
imp 7520 771
imp 4244 7870
imp 7869 7871
all 7872
* 168 1131
s 7874
= 7 7875
imp 7876 89
all 7877
imp 7878 89
* 1 7875
+ 7880 5
= 1508 7881
imp 7882 89
all 7883
imp 7884 89
imp 7885 89
imp 7879 7886
imp 7887 89
imp 7888 804
imp 583 7889
all 7890
all 7891
imp 600 804
imp 812 7893
imp 7892 7894
all 7895
all 7896
* 168 1508
s 7898
= 7 7899
imp 7900 89
all 7901
imp 7902 89
* 1 7899
+ 7904 5
= 1650 7905
imp 7906 89
all 7907
imp 7908 89
imp 7909 89
imp 7903 7910
imp 7911 89
= 1131 593
imp 7913 89
all 7914
imp 7915 89
imp 7916 89
imp 590 7917
imp 7918 89
imp 7912 7919
imp 583 7920
all 7921
all 7922
= 762 715
imp 7924 89
all 7925
imp 7926 89
imp 7927 89
imp 713 7928
imp 7929 89
imp 7930 7865
imp 812 7931
imp 7923 7932
all 7933
all 7934
all 7935
* 168 1650
s 7937
= 7 7938
imp 7939 89
all 7940
imp 7941 89
* 1 7938
+ 7943 5
= 1812 7944
imp 7945 89
all 7946
imp 7947 89
imp 7948 89
imp 7942 7949
imp 7950 89
imp 7951 600
imp 583 7952
all 7953
all 7954
imp 819 7888
imp 812 7956
imp 7955 7957
all 7958
all 7959
all 7960
all 7961
= 1903 797
imp 7963 89
all 7964
imp 7965 89
imp 7966 89
imp 794 7967
imp 7968 89
imp 7969 600
imp 583 7970
all 7971
all 7972
= 1650 593
imp 7974 89
all 7975
imp 7976 89
imp 7977 89
imp 590 7978
imp 7979 89
imp 819 7980
imp 812 7981
imp 7973 7982
all 7983
all 7984
all 7985
all 7986
all 7987
spec 828 267 1640
spec 7988 127 7989
spec 7962 112 7990
spec 7936 17 7991
spec 7897 1399 7992
spec 7873 5 7993
spec 7846 1 7994
mp 7836 7995 1640
mp 4140 7996 1640
mp 266 7997 1640
mp 7520 7835 7998
mp 7724 7781 7999
intro 8000
= 25 762
imp 8002 89
all 8003
imp 8004 89
imp 1616 89
imp 8006 6959
imp 121 8007
spec 210 5 1640
spec 8008 591 8009
= 737 6
imp 8011 89
all 8012
imp 8013 89
imp 8014 121
spec 340 5 1640
spec 8015 591 8016
mp 4140 8017 1640
mp 8005 8010 8018
mp 7709 8019 1640
mp 1130 8001 8020
mp 1069 1640 8021
intro 8022
* 17 1131
s 8024
+ 8025 1
s 6
* 8027 127
s 8028
= 8026 8029
imp 8030 89
all 8031
imp 8032 89
* 1 8029
+ 8034 8024
= 267 8035
imp 8036 89
all 8037
imp 8038 89
imp 8039 89
imp 8033 8040
imp 8041 89
subst 2161 5 591 1640 2542
* 4306 127
s 8044
= 1134 8045
imp 8046 89
all 8047
imp 8048 89
* 1 8045
+ 8050 1132
= 267 8051
imp 8052 89
all 8053
imp 8054 89
imp 8055 89
imp 8049 8056
imp 8057 89
* 1749 112
s 8059
= 7 8060
imp 8061 89
all 8062
imp 8063 89
* 1 8060
+ 8065 5
= 127 8066
imp 8067 89
all 8068
imp 8069 89
imp 8070 89
imp 8064 8071
imp 8072 89
= 4294 8060
imp 8074 89
all 8075
imp 8076 89
+ 8065 591
= 127 8078
imp 8079 89
all 8080
imp 8081 89
imp 8082 89
imp 8077 8083
imp 8084 89
+ 1749 1
* 1832 127
s 8087
= 8086 8088
imp 8089 89
all 8090
imp 8091 89
* 1 8088
+ 8093 762
= 267 8094
imp 8095 89
all 8096
imp 8097 89
imp 8098 89
imp 8092 8099
imp 8100 89
= 7 8088
imp 8102 89
all 8103
imp 8104 89
+ 8093 5
= 267 8106
imp 8107 89
all 8108
imp 8109 89
imp 8110 89
imp 8105 8111
imp 8112 89
imp 8113 2680
imp 8101 8114
* 1923 267
s 8116
= 169 8117
imp 8118 89
all 8119
imp 8120 89
* 1 8117
+ 8122 17
= 584 8123
imp 8124 89
all 8125
imp 8126 89
imp 8127 89
imp 8121 8128
imp 8129 89
= 7 8117
imp 8131 89
all 8132
imp 8133 89
+ 8122 5
= 584 8135
imp 8136 89
all 8137
imp 8138 89
imp 8139 89
imp 8134 8140
imp 8141 89
imp 8142 104
imp 8130 8143
all 8144
= 169 7787
imp 8146 89
all 8147
imp 8148 89
+ 7792 17
= 591 8150
imp 8151 89
all 8152
imp 8153 89
imp 8154 89
imp 8149 8155
imp 8156 89
imp 7800 104
imp 8157 8158
all 8159
all 8160
= 762 534
imp 8162 89
all 8163
imp 8164 89
imp 8165 89
imp 532 8166
imp 8167 89
= 762 689
imp 8169 89
all 8170
imp 8171 89
imp 8172 89
imp 688 8173
imp 8174 89
imp 8175 104
imp 8168 8176
all 8177
all 8178
all 8179
spec 702 112 1640
spec 8180 17 8181
spec 8161 591 8182
spec 8145 584 8183
spec 8115 1 8184
* 1749 267
s 8186
= 4294 8187
imp 8188 89
all 8189
imp 8190 89
* 1 8187
+ 8192 591
= 584 8193
imp 8194 89
all 8195
imp 8196 89
imp 8197 89
imp 8191 8198
imp 8199 89
= 8086 1749
imp 8201 89
all 8202
imp 8203 89
+ 1832 1
= 8205 1832
imp 8206 89
all 8207
imp 8208 89
* 1832 584
s 8210
= 7 8211
imp 8212 89
all 8213
imp 8214 89
* 1 8211
+ 8216 5
= 591 8217
imp 8218 89
all 8219
imp 8220 89
imp 8221 89
imp 8215 8222
imp 8223 89
imp 8224 8113
imp 8209 8225
spec 7770 591 1640
spec 8226 584 8227
spec 92 1399 1640
mp 8204 8228 8229
mp 8200 8230 1640
mp 8085 8185 8231
= 169 497
imp 8233 89
all 8234
imp 8235 89
* 1 497
+ 8237 17
= 267 8238
imp 8239 89
all 8240
imp 8241 89
imp 8242 89
imp 8236 8243
imp 8244 89
subst 8245 5 591 1640 1640
mp 8073 8232 8246
subst 8058 584 1 8247 1640
subst 8042 591 5 8043 8248
mp 1069 1640 8249
intro 8250
mp 7709 8023 8251
intro 8252
dne 8253
intro 8254
intro 8255
gen 8256
gen 8257
mp 6278 1640 8258
mp 7495 8259 1640
intro 8260
mp 7498 7707 8261
intro 8262
mp 7501 7664 8263
intro 8264
mp 7662 7663 8265
intro 8266
intro 8267
mp 7524 1640 1640
intro 8269
intro 8270
mp 7526 1640 8271
intro 8272
dne 8273
mp 7524 8268 8274
intro 8275
mp 7495 1640 1640
intro 8277
intro 8278
mp 7526 1640 8279
intro 8280
dne 8281
mp 7495 8276 8282
intro 8283
mp 7527 8284 1640
mp 7628 1640 8285
intro 8286
gen 8287
mp 7529 1640 8288
intro 8289
dne 8290
mp 7598 1640 8291
intro 8292
gen 8293
mp 7532 7571 8294
intro 8295
dne 8296
intro 8297
mp 751 1640 1640
intro 8299
intro 8300
mp 850 1640 8301
intro 8302
dne 8303
mp 751 8298 8304
intro 8305
mp 848 1640 1640
intro 8307
intro 8308
mp 850 1640 8309
intro 8310
dne 8311
mp 848 8306 8312
intro 8313
mp 851 1640 1640
intro 8315
intro 8316
mp 853 1640 8317
intro 8318
dne 8319
mp 851 8314 8320
intro 8321
mp 853 1640 7204
intro 8323
dne 8324
mp 247 8322 8325
intro 8326
mp 854 8327 1640
mp 7507 1640 8328
intro 8329
gen 8330
mp 856 1640 8331
intro 8332
dne 8333
mp 7480 1640 8334
intro 8335
gen 8336
mp 859 1640 8337
intro 8338
dne 8339
intro 8340
gen 8341
gen 8342
gen 8343
mp 903 7453 8344
intro 8345
* 371 591
s 8347
= 7 8348
imp 8349 89
all 8350
imp 8351 89
* 1 8348
+ 8353 5
= 762 8354
imp 8355 89
all 8356
imp 8357 89
imp 8358 89
imp 8352 8359
imp 8360 89
imp 8361 89
all 8362
imp 804 89
all 8364
imp 8365 89
= 1131 259
imp 8367 89
all 8368
imp 8369 89
imp 8370 89
imp 257 8371
imp 8372 89
imp 8373 89
all 8374
imp 8375 89
all 8376
spec 408 584 1640
spec 8377 267 8378
spec 8366 5 8379
= 169 8348
imp 8381 89
all 8382
imp 8383 89
+ 8353 17
= 762 8385
imp 8386 89
all 8387
imp 8388 89
imp 8389 89
imp 8384 8390
imp 8391 89
* 633 762
s 8393
= 7 8394
imp 8395 89
all 8396
imp 8397 89
* 1 8394
+ 8399 5
= 795 8400
imp 8401 89
all 8402
imp 8403 89
imp 8404 89
imp 8398 8405
imp 8406 89
* 633 584
s 8408
= 169 8409
imp 8410 89
all 8411
imp 8412 89
* 1 8409
+ 8414 17
= 591 8415
imp 8416 89
all 8417
imp 8418 89
imp 8419 89
imp 8413 8420
imp 8421 89
= 7 8409
imp 8423 89
all 8424
imp 8425 89
+ 8414 5
= 591 8427
imp 8428 89
all 8429
imp 8430 89
imp 8431 89
imp 8426 8432
imp 8433 89
imp 8434 104
imp 8422 8435
* 635 591
s 8437
= 169 8438
imp 8439 89
all 8440
imp 8441 89
* 1 8438
+ 8443 17
= 762 8444
imp 8445 89
all 8446
imp 8447 89
imp 8448 89
imp 8442 8449
imp 8450 89
= 7 8438
imp 8452 89
all 8453
imp 8454 89
+ 8443 5
= 762 8456
imp 8457 89
all 8458
imp 8459 89
imp 8460 89
imp 8455 8461
imp 8462 89
imp 8463 104
imp 8451 8464
all 8465
* 371 762
s 8467
= 169 8468
imp 8469 89
all 8470
imp 8471 89
* 1 8468
+ 8473 17
= 795 8474
imp 8475 89
all 8476
imp 8477 89
imp 8478 89
imp 8472 8479
imp 8480 89
= 7 8468
imp 8482 89
all 8483
imp 8484 89
+ 8473 5
= 795 8486
imp 8487 89
all 8488
imp 8489 89
imp 8490 89
imp 8485 8491
imp 8492 89
imp 8493 104
imp 8481 8494
all 8495
all 8496
= 1131 534
imp 8498 89
all 8499
imp 8500 89
imp 8501 89
imp 532 8502
imp 8503 89
= 1131 689
imp 8505 89
all 8506
imp 8507 89
imp 8508 89
imp 688 8509
imp 8510 89
imp 8511 104
imp 8504 8512
all 8513
all 8514
all 8515
spec 702 267 1640
spec 8516 127 8517
spec 8497 17 8518
spec 8466 1 8519
spec 8436 5 8520
= 737 127
imp 8522 89
all 8523
imp 8524 89
= 634 267
imp 8526 89
all 8527
imp 8528 89
imp 8407 8434
imp 8529 8530
imp 755 7866
all 8532
spec 8533 17 1640
spec 8531 1 8534
mp 8525 8535 1640
mp 8361 8536 1640
mp 6905 8521 8537
mp 7092 8538 1640
subst 8407 1 5 8539 1640
mp 8392 1640 8540
intro 8541
gen 8542
mp 8363 8380 8543
intro 8544
dne 8545
intro 8546
intro 8547
intro 8548
gen 8549
gen 8550
gen 8551
gen 8552
gen 8553
gen 8554
gen 8555
mp 829 8346 8556
intro 8557
imp 436 356
imp 317 8559
all 8560
+ 267 17
+ 8562 1
= 8563 5
imp 8564 89
all 8565
imp 8566 89
imp 8567 89
imp 8561 8568
imp 8569 89
imp 8570 89
imp 317 8571
imp 8572 89
imp 8573 89
all 8574
+ 584 112
+ 8576 1
= 8577 5
imp 8578 89
all 8579
imp 8580 89
imp 8581 89
imp 359 8582
imp 8583 89
imp 8584 89
imp 317 8585
imp 8586 89
imp 8587 89
all 8588
imp 8589 89
spec 369 113 1640
spec 8590 5 8591
imp 804 266
imp 983 8593
all 8594
all 8595
imp 8596 89
imp 1226 8597
imp 8598 89
imp 8599 89
all 8600
imp 8601 89
imp 8602 89
all 8603
imp 8604 89
imp 771 722
imp 755 8606
all 8607
all 8608
imp 8609 89
all 8610
imp 3273 356
imp 317 8612
all 8613
= 1500 5
imp 8615 89
all 8616
imp 8617 89
imp 804 722
imp 983 8619
all 8620
all 8621
imp 8622 89
all 8623
imp 8624 89
imp 8618 8625
imp 8614 8626
imp 317 8627
imp 7865 722
imp 583 8629
all 8630
all 8631
imp 8632 89
all 8633
imp 8634 89
imp 3407 8635
imp 359 8636
imp 317 8637
all 8638
= 1508 593
imp 8640 89
all 8641
imp 8642 89
imp 8643 89
imp 590 8644
imp 8645 89
imp 8646 722
imp 583 8647
all 8648
all 8649
imp 8650 89
all 8651
imp 8652 89
imp 6955 8653
imp 359 8654
imp 317 8655
all 8656
all 8657
spec 735 127 1640
spec 8658 112 8659
spec 8639 17 8660
spec 8628 1 8661
mp 317 8662 1640
mp 8561 8663 1640
= 1119 8562
imp 8665 89
all 8666
imp 8667 89
= 1500 8576
imp 8669 89
all 8670
imp 8671 89
imp 8581 8618
imp 8672 8673
imp 108 3407
imp 3358 8675
all 8676
spec 125 127 1640
spec 8677 5720 8678
spec 8674 1 8679
= 5720 5720
spec 8666 5 1640
refl 5720
law 8683
mp 8681 8682 8684
intro 8685
mp 8668 8680 8686
mp 8567 8687 1640
mp 3269 8664 8688
= 2870 1152
imp 8690 89
all 8691
imp 8692 89
+ 1157 267
= 17 8694
imp 8695 89
all 8696
imp 8697 89
imp 8698 89
imp 8693 8699
imp 8700 89
imp 7865 266
imp 1130 8702
all 8703
all 8704
imp 8705 89
imp 8701 8706
imp 8707 89
imp 8708 89
all 8709
imp 8710 89
imp 8711 89
all 8712
imp 8713 89
* 635 112
s 8715
= 634 8716
imp 8717 89
all 8718
imp 8719 89
* 1 8716
+ 8721 127
= 5 8722
imp 8723 89
all 8724
imp 8725 89
imp 8726 89
imp 8720 8727
imp 8728 89
= 127 7513
imp 8730 89
all 8731
imp 8732 89
imp 8733 89
imp 7511 8734
imp 8735 89
= 112 7513
imp 8737 89
all 8738
imp 8739 89
imp 8740 89
imp 7511 8741
imp 8742 89
imp 8736 8743
imp 983 8744
all 8745
all 8746
imp 8747 89
imp 8729 8748
imp 8749 89
imp 8750 89
all 8751
imp 3273 488
imp 317 8753
all 8754
= 8 584
imp 8756 89
all 8757
imp 8758 89
imp 8759 569
imp 317 8760
all 8761
* 861 127
s 8763
= 169 8764
imp 8765 89
all 8766
imp 8767 89
* 1 8764
+ 8769 17
= 5 8770
imp 8771 89
all 8772
imp 8773 89
imp 8774 89
imp 8768 8775
imp 8776 89
= 267 593
imp 8778 89
all 8779
imp 8780 89
imp 8781 89
imp 590 8782
imp 8783 89
imp 8784 607
imp 1130 8785
all 8786
all 8787
imp 8788 89
imp 8777 8789
imp 8790 89
imp 8791 89
all 8792
imp 8793 89
imp 352 8794
imp 8762 8795
imp 565 8796
imp 352 440
imp 317 8798
all 8799
= 5 7085
imp 8801 89
all 8802
imp 8803 89
imp 8804 89
imp 7084 8805
imp 8806 89
= 584 764
imp 8808 89
all 8809
imp 8810 89
imp 8811 89
imp 761 8812
imp 8813 89
= 112 764
imp 8815 89
all 8816
imp 8817 89
imp 8818 89
imp 761 8819
imp 8820 89
imp 8814 8821
imp 583 8822
all 8823
all 8824
imp 8825 89
imp 8807 8826
imp 8827 89
imp 8828 89
all 8829
imp 8830 89
imp 436 8831
imp 8800 8832
imp 432 8833
all 8834
spec 623 1 1640
spec 622 5 8836
spec 8835 112 8837
spec 8797 17 8838
mp 313 8839 1640
mp 8755 8840 1640
= 8577 17
imp 8842 89
all 8843
imp 8844 89
= 113 8576
imp 8846 89
all 8847
imp 8848 89
+ 591 127
= 128 8850
imp 8851 89
all 8852
imp 8853 89
+ 8850 1
= 8855 5
imp 8856 89
all 8857
imp 8858 89
imp 8859 707
imp 8854 8860
imp 108 3269
imp 3558 8862
all 8863
spec 125 17 1640
spec 8864 8562 8865
spec 8861 5 8866
+ 17 267
= 8868 8562
spec 8847 267 1640
spec 5668 267 5669
mp 8869 8870 8871
intro 8872
mp 8849 8867 8873
mp 8845 8874 1640
mp 117 8841 8875
imp 7888 266
imp 1395 8877
all 8878
all 8879
imp 8880 89
imp 1727 8881
imp 8882 89
imp 8883 89
all 8884
imp 8885 89
imp 8886 89
all 8887
imp 8888 89
spec 8887 1 1640
imp 804 8743
imp 983 8891
all 8892
all 8893
imp 8894 89
imp 8729 8895
imp 8896 89
spec 8709 17 1640
mp 8729 1640 1640
= 267 7793
imp 8900 89
all 8901
imp 8902 89
imp 8903 89
imp 7791 8904
imp 8905 89
= 127 7793
imp 8907 89
all 8908
imp 8909 89
imp 8910 89
imp 7791 8911
imp 8912 89
imp 8906 8913
imp 6951 8914
= 267 764
imp 8916 89
all 8917
imp 8918 89
imp 8919 89
imp 761 8920
imp 8921 89
imp 8814 8922
imp 1395 8923
all 8924
spec 8925 5 1640
spec 8915 1 8926
mp 983 8927 1640
* 371 795
s 8929
= 7 8930
imp 8931 89
all 8932
imp 8933 89
* 1 8930
+ 8935 5
= 1131 8936
imp 8937 89
all 8938
imp 8939 89
imp 8940 89
imp 8934 8941
imp 8942 89
imp 8943 8906
imp 6951 8944
imp 7888 8814
imp 1395 8946
all 8947
spec 8948 5 1640
spec 8945 1 8949
mp 983 8950 1640
mp 804 8951 1640
mp 8736 8928 8952
intro 8953
intro 8954
gen 8955
gen 8956
mp 8894 8899 8957
intro 8958
mp 8897 8898 8959
intro 8960
mp 8711 8890 8961
intro 8962
intro 8963
mp 8747 1640 1640
intro 8965
intro 8966
mp 8749 1640 8967
intro 8968
dne 8969
mp 8747 8964 8970
intro 8971
intro 8899
intro 8973
mp 8749 1640 8974
intro 8975
dne 8976
mp 8729 8972 8977
intro 8978
mp 8750 8979 1640
mp 8889 1640 8980
intro 8981
gen 8982
mp 8752 8876 8983
intro 8984
dne 8985
mp 8714 1640 8986
intro 8987
gen 8988
mp 8611 8689 8989
intro 8990
dne 8991
intro 8992
mp 8567 1640 1640
intro 8994
intro 8995
mp 8569 1640 8996
intro 8997
dne 8998
mp 8567 8993 8999
intro 9000
mp 8561 1640 1640
intro 9002
intro 9003
mp 8569 1640 9004
intro 9005
dne 9006
mp 8561 9001 9007
intro 9008
mp 8570 1640 1640
intro 9010
intro 9011
mp 8572 1640 9012
intro 9013
dne 9014
mp 8570 9009 9015
intro 9016
mp 317 1640 1640
intro 9018
intro 9019
mp 8572 1640 9020
intro 9021
dne 9022
mp 317 9017 9023
intro 9024
mp 8573 9025 1640
mp 8605 1640 9026
intro 9027
gen 9028
mp 8575 8592 9029
intro 9030
dne 9031
gen 9032
gen 9033
gen 9034
gen 9035
mp 788 8558 9036
intro 9037
= 169 127
imp 9039 89
all 9040
imp 9041 89
imp 771 8743
imp 9042 9043
all 9044
all 9045
imp 9046 89
all 9047
imp 9048 89
imp 352 9049
all 9050
= 25 17
imp 9052 89
all 9053
imp 9054 89
spec 9050 5 1640
spec 92 5 1640
mp 9055 9056 9057
intro 9058
= 169 633
imp 9060 89
all 9061
imp 9062 89
imp 9063 9043
all 9064
all 9065
imp 9066 89
all 9067
imp 9068 89
imp 495 9069
imp 9050 9070
all 9071
= 2 17
imp 9073 89
all 9074
imp 9075 89
imp 251 723
all 9077
all 9078
imp 9079 89
all 9080
imp 9081 89
imp 9076 9082
ind 9050
= 0 259
imp 9085 89
all 9086
imp 9087 89
imp 9088 89
imp 257 9089
imp 9090 89
imp 7520 9091
imp 251 9092
all 9093
all 9094
spec 9080 0 1640
= 169 17
imp 9097 89
all 9098
imp 9099 89
spec 181 5 1640
= 737 0
imp 9102 89
all 9103
imp 9104 89
imp 97 6959
imp 9105 9106
spec 6972 0 6973
spec 9107 5 9108
mp 251 9109 1640
spec 97 5 1640
mp 9076 9110 9111
mp 9100 9101 9112
intro 9113
dne 9114
intro 9115
intro 9116
gen 9117
gen 9118
mp 9095 9096 9119
intro 9120
intro 9121
mp 9083 9084 9122
mp 352 1640 1640
= 169 635
imp 9125 89
all 9126
imp 9127 89
imp 804 607
imp 9128 9129
all 9130
all 9131
imp 9132 89
all 9133
imp 9134 89
imp 7800 89
all 9136
imp 771 89
all 9138
imp 9139 89
= 795 259
imp 9141 89
all 9142
imp 9143 89
imp 9144 89
imp 257 9145
imp 9146 89
imp 9147 89
all 9148
imp 9149 89
all 9150
spec 408 267 1640
spec 9151 127 9152
spec 9140 5 9153
imp 7865 8821
imp 865 9155
all 9156
all 9157
imp 9158 89
all 9159
imp 9160 89
* 633 267
s 9162
= 169 9163
imp 9164 89
all 9165
imp 9166 89
* 1 9163
+ 9168 17
= 5 9169
imp 9170 89
all 9171
imp 9172 89
imp 9173 89
imp 9167 9174
imp 9175 89
imp 8922 8821
imp 755 9177
all 9178
all 9179
imp 9180 89
imp 9176 9181
imp 9182 89
imp 9183 89
all 9184
imp 3273 3282
imp 317 9186
all 9187
* 635 584
s 9189
= 169 9190
imp 9191 89
all 9192
imp 9193 89
* 1 9190
+ 9195 17
= 5 9196
imp 9197 89
all 9198
imp 9199 89
imp 9200 89
imp 9194 9201
imp 9202 89
= 584 797
imp 9204 89
all 9205
imp 9206 89
imp 9207 89
imp 794 9208
imp 9209 89
= 112 797
imp 9211 89
all 9212
imp 9213 89
imp 9214 89
imp 794 9215
imp 9216 89
imp 9210 9217
imp 983 9218
all 9219
all 9220
imp 9221 89
imp 9203 9222
imp 9223 89
imp 9224 89
all 9225
imp 9226 89
imp 3273 9227
imp 9188 9228
imp 6523 9229
= 304 584
imp 9231 89
all 9232
imp 9233 89
imp 352 3313
imp 317 9235
all 9236
= 5 8385
imp 9238 89
all 9239
imp 9240 89
imp 9241 89
imp 8384 9242
imp 9243 89
= 591 7858
imp 9245 89
all 9246
imp 9247 89
imp 9248 89
imp 7856 9249
imp 9250 89
= 112 7858
imp 9252 89
all 9253
imp 9254 89
imp 9255 89
imp 7856 9256
imp 9257 89
imp 9251 9258
imp 583 9259
all 9260
all 9261
imp 9262 89
imp 9244 9263
imp 9264 89
imp 9265 89
all 9266
imp 9267 89
imp 8759 9268
imp 9237 9269
imp 9234 9270
all 9271
= 762 593
imp 9273 89
all 9274
imp 9275 89
imp 9276 89
imp 590 9277
imp 9278 89
imp 9279 607
imp 583 9280
all 9281
all 9282
imp 9283 89
imp 579 9284
imp 9285 89
imp 9286 89
all 9287
imp 9288 89
imp 352 9289
imp 572 9290
imp 565 9291
all 9292
all 9293
spec 623 5 1640
spec 9294 112 9295
spec 9272 17 9296
spec 9230 1 9297
mp 432 9298 1640
= 8 591
imp 9300 89
all 9301
imp 9302 89
imp 9303 3282
imp 317 9304
spec 9305 1 1640
mp 317 9306 1640
= 128 584
imp 9308 89
all 9309
imp 9310 89
= 25 267
imp 9312 89
all 9313
imp 9314 89
imp 3269 108
imp 9315 9316
spec 125 1 1640
spec 124 112 9318
spec 9317 267 9319
mp 436 9320 1640
mp 9311 9321 1640
mp 8759 9307 9322
intro 9323
intro 9324
gen 9325
mp 443 9299 9326
= 1642 127
imp 9328 89
all 9329
imp 9330 89
imp 6955 108
imp 8005 9332
spec 124 584 9318
spec 9333 112 9334
* 633 591
s 9336
= 7 9337
imp 9338 89
all 9339
imp 9340 89
* 1 9337
+ 9342 5
= 762 9343
imp 9344 89
all 9345
imp 9346 89
imp 9347 89
imp 9341 9348
imp 9349 89
= 8 762
imp 9351 89
all 9352
imp 9353 89
imp 9350 9354
= 8 795
imp 9356 89
all 9357
imp 9358 89
imp 804 9359
all 9360
= 8 1131
imp 9362 89
all 9363
imp 9364 89
imp 8373 9365
all 9366
all 9367
spec 628 584 1640
spec 9368 267 9369
spec 9361 17 9370
spec 9355 1 9371
mp 7800 9372 1640
mp 9303 9335 9373
mp 9331 9374 1640
mp 436 9327 9375
imp 7888 9217
imp 5417 9377
all 9378
all 9379
imp 9380 89
all 9381
imp 9382 89
spec 9381 1 1640
= 5 267
imp 9385 89
= 737 591
imp 9387 89
all 9388
imp 9389 89
= 584 8486
imp 9391 89
all 9392
imp 9393 89
imp 9394 89
imp 8485 9395
imp 9396 89
= 127 8486
imp 9398 89
all 9399
imp 9400 89
imp 9401 89
imp 8485 9402
imp 9403 89
imp 9397 9404
imp 9390 9405
= 267 7858
imp 9407 89
all 9408
imp 9409 89
imp 9410 89
imp 7856 9411
imp 9412 89
imp 9251 9413
imp 1130 9414
all 9415
spec 9416 5 1640
spec 9406 1 9417
mp 755 9418 1640
* 371 1131
s 9420
= 7 9421
imp 9422 89
all 9423
imp 9424 89
* 1 9421
+ 9426 5
= 1508 9427
imp 9428 89
all 9429
imp 9430 89
imp 9431 89
imp 9425 9432
imp 9433 89
imp 9434 9397
imp 9390 9435
imp 7912 9251
imp 1130 9437
all 9438
spec 9439 5 1640
spec 9436 1 9440
mp 755 9441 1640
mp 7865 9442 1640
mp 8922 9419 9443
intro 9444
= 25 584
imp 9446 89
all 9447
imp 9448 89
spec 8008 267 8009
spec 8015 267 8016
mp 865 9451 1640
mp 9449 9450 9452
mp 9386 9453 1640
mp 755 9445 9454
mp 8821 1640 9455
intro 9456
* 6 762
s 9458
= 169 9459
imp 9460 89
all 9461
imp 9462 89
* 1 9459
+ 9464 17
= 127 9465
imp 9466 89
all 9467
imp 9468 89
imp 9469 89
imp 9463 9470
imp 9471 89
subst 2161 5 267 1640 2542
* 861 795
s 9474
= 7 9475
imp 9476 89
all 9477
imp 9478 89
* 1 9475
+ 9480 5
= 1131 9481
imp 9482 89
all 9483
imp 9484 89
imp 9485 89
imp 9479 9486
imp 9487 89
* 1399 762
s 9489
= 7 9490
imp 9491 89
all 9492
imp 9493 89
* 1 9490
+ 9495 5
= 127 9496
imp 9497 89
all 9498
imp 9499 89
imp 9500 89
imp 9494 9501
imp 9502 89
= 634 9475
imp 9504 89
all 9505
imp 9506 89
+ 9480 127
= 1131 9508
imp 9509 89
all 9510
imp 9511 89
imp 9512 89
imp 9507 9513
imp 9514 89
* 1399 1131
s 9516
= 2870 9517
imp 9518 89
all 9519
imp 9520 89
* 1 9517
+ 9522 267
= 1508 9523
imp 9524 89
all 9525
imp 9526 89
imp 9527 89
imp 9521 9528
imp 9529 89
= 7 9517
imp 9531 89
all 9532
imp 9533 89
+ 9522 5
= 1508 9535
imp 9536 89
all 9537
imp 9538 89
imp 9539 89
imp 9534 9540
imp 9541 89
imp 9542 3274
imp 9530 9543
* 1749 1508
s 9545
= 169 9546
imp 9547 89
all 9548
imp 9549 89
* 1 9546
+ 9551 17
= 1650 9552
imp 9553 89
all 9554
imp 9555 89
imp 9556 89
imp 9550 9557
imp 9558 89
= 7 9546
imp 9560 89
all 9561
imp 9562 89
+ 9551 5
= 1650 9564
imp 9565 89
all 9566
imp 9567 89
imp 9568 89
imp 9563 9569
imp 9570 89
imp 9571 104
imp 9559 9572
all 9573
* 371 1650
s 9575
= 169 9576
imp 9577 89
all 9578
imp 9579 89
* 1 9576
+ 9581 17
= 1812 9582
imp 9583 89
all 9584
imp 9585 89
imp 9586 89
imp 9580 9587
imp 9588 89
= 7 9576
imp 9590 89
all 9591
imp 9592 89
+ 9581 5
= 1812 9594
imp 9595 89
all 9596
imp 9597 89
imp 9598 89
imp 9593 9599
imp 9600 89
imp 9601 104
imp 9589 9602
all 9603
all 9604
= 1903 534
imp 9606 89
all 9607
imp 9608 89
imp 9609 89
imp 532 9610
imp 9611 89
= 1903 689
imp 9613 89
all 9614
imp 9615 89
imp 9616 89
imp 688 9617
imp 9618 89
imp 9619 104
imp 9612 9620
all 9621
all 9622
all 9623
spec 702 795 1640
spec 9624 762 9625
spec 9605 267 9626
spec 9574 112 9627
spec 9544 1 9628
mp 9515 9629 1640
mp 9488 9630 1640
subst 9503 112 1 9631 1640
intro 9632
* 6 1131
s 9634
= 169 9635
imp 9636 89
all 9637
imp 9638 89
* 1 9635
+ 9640 17
= 1508 9641
imp 9642 89
all 9643
imp 9644 89
imp 9645 89
imp 9639 9646
imp 9647 89
= 1 584
refl 267
law 9650
subst 9649 267 5 9473 9651
subst 9648 5 267 9652 1640
mp 9488 9633 9653
subst 9472 267 5 9473 9654
mp 8821 1640 9655
intro 9656
mp 9386 9457 9657
intro 9658
dne 9659
intro 9660
intro 9661
gen 9662
gen 9663
mp 9158 9384 9664
intro 9665
intro 9666
mp 9180 1640 1640
intro 9668
intro 9669
mp 9182 1640 9670
intro 9671
dne 9672
mp 9180 9667 9673
intro 9674
mp 9176 1640 1640
intro 9676
intro 9677
mp 9182 1640 9678
intro 9679
dne 9680
mp 9176 9675 9681
intro 9682
mp 9183 9683 1640
mp 9383 1640 9684
intro 9685
gen 9686
mp 9185 9376 9687
intro 9688
dne 9689
mp 9161 1640 9690
intro 9691
gen 9692
mp 9137 9154 9693
intro 9694
dne 9695
mp 9135 1640 9696
intro 9697
gen 9698
mp 9048 9124 9699
intro 9700
dne 9701
intro 9702
= 25 168
imp 9704 89
all 9705
imp 9706 89
imp 186 108
imp 9707 9708
spec 124 193 9318
spec 9709 17 9710
spec 102 1 1640
mp 102 9711 9712
mp 495 9713 1640
mp 352 9703 9714
intro 9715
intro 9716
gen 9717
mp 9072 9123 9718
mp 9051 9059 9719
intro 9720
intro 9721
intro 9722
gen 9723
gen 9724
gen 9725
gen 9726
mp 736 9038 9727
intro 9728
+ 542 5
= 9730 267
imp 9731 89
all 9732
imp 9733 89
imp 9734 89
imp 688 9735
imp 9736 89
+ 542 17
= 9738 267
imp 9739 89
all 9740
imp 9741 89
imp 9742 89
imp 532 9743
imp 9744 89
= 737 9163
imp 9746 89
all 9747
imp 9748 89
* 9163 1
+ 9750 112
= 9751 584
imp 9752 89
all 9753
imp 9754 89
imp 9755 89
imp 9749 9756
imp 9757 89
= 7 9163
imp 9759 89
all 9760
imp 9761 89
+ 9750 5
= 9763 584
imp 9764 89
all 9765
imp 9766 89
imp 9767 89
imp 9762 9768
imp 9769 89
imp 9770 1616
imp 9758 9771
* 9190 1
+ 9773 17
= 9774 591
imp 9775 89
all 9776
imp 9777 89
imp 9778 89
imp 9194 9779
imp 9780 89
= 7 9190
imp 9782 89
all 9783
imp 9784 89
+ 9773 5
= 9786 591
imp 9787 89
all 9788
imp 9789 89
imp 9790 89
imp 9785 9791
imp 9792 89
imp 9793 104
imp 9781 9794
all 9795
= 659 762
imp 9797 89
all 9798
imp 9799 89
imp 9800 89
imp 658 9801
imp 9802 89
= 377 762
imp 9804 89
all 9805
imp 9806 89
imp 9807 89
imp 375 9808
imp 9809 89
imp 9810 104
imp 9803 9811
all 9812
all 9813
spec 678 127 1640
spec 9814 252 9815
spec 9796 5 9816
spec 9772 1 9817
+ 9168 5
= 584 9819
imp 9820 89
all 9821
imp 9822 89
imp 9823 89
imp 9762 9824
imp 9825 89
imp 9826 9770
* 586 1
+ 9828 5
= 9829 591
imp 9830 89
all 9831
imp 9832 89
imp 9833 89
imp 590 9834
imp 9835 89
imp 600 9836
all 9837
= 762 259
imp 9839 89
all 9840
imp 9841 89
imp 9842 89
imp 257 9843
imp 9844 89
= 391 762
imp 9846 89
all 9847
imp 9848 89
imp 9849 89
imp 257 9850
imp 9851 89
imp 9845 9852
all 9853
all 9854
spec 683 127 1640
spec 9855 112 9856
spec 9838 17 9857
spec 9827 5 9858
mp 541 9859 1640
mp 9745 9818 9860
spec 9827 1 9858
mp 696 9862 1640
mp 9737 9861 9863
intro 9864
intro 9865
gen 9866
gen 9867
gen 9868
gen 9869
gen 9870
mp 703 9729 9871
intro 9872
mp 257 1640 1640
intro 9874
intro 9875
mp 265 1640 9876
intro 9877
dne 9878
mp 257 1640 9879
mp 263 1640 1640
intro 9881
intro 9882
mp 265 1640 9883
intro 9884
dne 9885
spec 9740 1 1640
* 500 5
+ 9888 17
= 9889 1
subst 6637 127 259 1640 6639
= 9889 42
= 542 533
spec 66 253 1640
spec 9893 1 9894
refl 391
law 9896
subst 9892 390 258 9895 9897
subst 9890 259 127 9891 9898
mp 392 9887 9899
intro 9900
mp 9742 1640 9901
intro 9902
gen 9903
mp 262 9886 9904
intro 9905
dne 9906
mp 395 9880 9907
intro 9908
intro 9909
gen 9910
gen 9911
gen 9912
gen 9913
mp 684 9873 9914
intro 9915
imp 645 89
all 9917
+ 640 17
= 641 9919
+ 1 127
= 9921 5667
= 127 112
imp 9922 9923
= 5646 13
= 267 5
imp 9925 9926
all 9927
spec 46 112 1640
spec 9928 17 9929
spec 9924 640 9930
+ 6762 127
= 9932 1
= 584 1
* 635 1
+ 9935 112
+ 6762 112
= 9936 9937
imp 352 1616
imp 121 9939
spec 214 5 1640
spec 9940 1 9941
= 737 635
imp 9943 89
all 9944
imp 9945 89
= 634 861
imp 9947 89
all 9948
imp 9949 89
+ 1003 112
= 9951 584
+ 9935 127
= 9953 584
imp 9954 204
imp 9952 9955
imp 9950 9956
= 2870 1399
imp 9958 89
all 9959
imp 9960 89
+ 1151 127
= 9962 591
* 861 1
+ 9964 267
= 9965 591
imp 9966 204
imp 9963 9967
imp 9961 9968
all 9969
= 1715 1749
imp 9971 89
all 9972
imp 9973 89
+ 1400 267
= 9975 762
* 1399 1
+ 9977 17
= 9978 762
imp 9979 204
imp 9976 9980
imp 9974 9981
all 9982
all 9983
= 634 1832
imp 9985 89
all 9986
imp 9987 89
+ 1750 112
= 9989 795
* 1749 1
+ 9991 17
= 9992 795
imp 9993 204
imp 9990 9994
imp 9988 9995
all 9996
all 9997
all 9998
= 641 1131
= 644 1131
imp 10001 204
imp 10000 10002
imp 639 10003
all 10004
all 10005
all 10006
all 10007
spec 653 267 1640
spec 10008 127 10009
spec 9999 17 10010
spec 9984 112 10011
spec 9970 1 10012
spec 9957 5 10013
mp 9946 10014 1640
mp 645 10015 1640
mp 642 10016 1640
mp 108 9942 10017
= 2870 861
imp 10019 89
all 10020
imp 10021 89
= 9932 584
= 9936 584
imp 10024 352
imp 10023 10025
imp 10022 10026
= 1715 1399
imp 10028 89
all 10029
imp 10030 89
+ 1151 267
= 10032 591
+ 9964 127
= 10034 591
imp 10035 204
imp 10033 10036
imp 10031 10037
all 10038
= 4294 1749
imp 10040 89
all 10041
imp 10042 89
+ 1400 584
= 10044 762
imp 10045 9980
imp 10043 10046
all 10047
all 10048
spec 9999 112 10010
spec 10049 17 10050
spec 10039 5 10051
spec 10027 1 10052
mp 639 10053 1640
mp 642 10054 1640
mp 645 10055 1640
mp 204 10018 10056
subst 2161 5 1 10057 2542
subst 2651 1 5 10058 2653
refl 9919
law 10060
subst 9938 5 1 10059 10061
= 1 9951
refl 644
law 10064
subst 10063 644 267 1640 10065
subst 9934 644 9919 10062 10066
subst 9933 267 9919 10067 1640
mp 9920 9931 10068
mp 6400 1640 10069
intro 10070
gen 10071
mp 9918 1640 10072
intro 10073
dne 10074
mp 37 1640 10075
intro 10076
gen 10077
mp 662 1640 10078
intro 10079
dne 10080
intro 10081
mp 670 1640 1640
intro 10083
intro 10084
mp 672 1640 10085
intro 10086
dne 10087
mp 670 10082 10088
intro 10089
mp 375 1640 1640
intro 10091
intro 10092
mp 672 1640 10093
intro 10094
dne 10095
mp 375 10090 10096
intro 10097
mp 673 10098 1640
intro 10099
mp 663 1640 1640
intro 10101
intro 10102
mp 665 1640 10103
intro 10104
dne 10105
mp 663 10100 10106
intro 10107
mp 658 1640 1640
intro 10109
intro 10110
mp 665 1640 10111
intro 10112
dne 10113
mp 658 10108 10114
intro 10115
mp 666 10116 1640
intro 10117
intro 10118
gen 10119
gen 10120
gen 10121
gen 10122
mp 679 9916 10123
intro 10124
s 9932
+ 10126 1
= 10127 9932
imp 10128 89
all 10129
imp 10130 89
spec 181 641 1640
+ 9951 1
= 10133 9932
imp 10134 89
all 10135
imp 10136 89
= 10127 9951
imp 10138 89
all 10139
imp 10140 89
+ 7130 267
s 10142
+ 10143 1
* 861 17
+ 10145 127
= 10144 10146
imp 10147 89
all 10148
imp 10149 89
+ 10146 1
= 10151 5
imp 10152 89
all 10153
imp 10154 89
= 10144 5
imp 10156 89
all 10157
imp 10158 89
imp 10155 10159
imp 10150 10160
* 1399 127
+ 10162 584
s 10163
+ 10164 1
= 10165 17
imp 10166 89
all 10167
imp 10168 89
= 10165 5
imp 10170 89
all 10171
imp 10172 89
imp 108 10173
imp 10169 10174
all 10175
s 641
spec 125 10177 1640
spec 10176 644 10178
spec 10161 641 10179
+ 6762 635
+ 10181 1
= 10182 9951
imp 10183 89
all 10184
imp 10185 89
= 10127 10181
imp 10187 89
all 10188
imp 10189 89
+ 7130 861
= 10144 10191
imp 10192 89
all 10193
imp 10194 89
+ 10191 1
= 10196 5
imp 10197 89
all 10198
imp 10199 89
imp 10200 10159
imp 10195 10201
+ 640 633
spec 10176 10203 10178
spec 10202 644 10204
+ 6762 633
+ 10206 1
= 10207 10181
imp 10208 89
all 10209
imp 10210 89
= 10127 10206
imp 10212 89
all 10213
imp 10214 89
+ 7130 635
= 10144 10216
imp 10217 89
all 10218
imp 10219 89
+ 10216 1
= 10221 5
imp 10222 89
all 10223
imp 10224 89
imp 10225 10159
imp 10220 10226
+ 640 371
spec 10176 10228 10178
spec 10227 10203 10229
= 10177 10228
= 10126 1
imp 10232 10159
spec 110 10177 1640
spec 10233 10228 10234
= 1 10206
addS 640 112
law 10237
refl 10228
law 10239
subst 10236 10228 10177 10238 10240
mp 10231 10235 10241
mp 10215 10230 10242
+ 6762 1
= 10244 6762
imp 10245 89
all 10246
imp 10247 89
+ 7130 1
= 10249 7130
imp 10250 89
all 10251
imp 10252 89
= 2870 5
imp 10254 89
all 10255
imp 10256 89
+ 7130 5
= 10221 10258
imp 10259 89
all 10260
imp 10261 89
imp 10257 10262
imp 10253 10263
+ 10162 1
= 10265 10162
imp 10266 89
all 10267
imp 10268 89
+ 10162 17
+ 10270 1
+ 10162 5
= 10271 10272
imp 10273 89
all 10274
imp 10275 89
imp 108 10276
imp 10269 10277
all 10278
+ 8186 1
= 10280 112
imp 10281 89
all 10282
imp 10283 89
+ 8186 17
+ 10285 1
= 10286 135
imp 10287 89
all 10288
imp 10289 89
imp 108 10290
imp 10284 10291
all 10292
all 10293
spec 144 640 1640
spec 10294 640 10295
spec 10279 371 10296
spec 10264 633 10297
spec 92 640 1640
mp 10248 10298 10299
mp 639 10300 1640
mp 10211 10243 10301
mp 10190 10205 10302
+ 1003 1
= 10304 9951
imp 10305 89
all 10306
imp 10307 89
= 10182 1003
imp 10309 89
all 10310
imp 10311 89
= 10196 10145
imp 10313 89
all 10314
imp 10315 89
+ 10145 1
= 10317 5
imp 10318 89
all 10319
imp 10320 89
imp 10321 10200
imp 10316 10322
+ 10162 1399
+ 10324 1
= 10325 17
imp 10326 89
all 10327
imp 10328 89
= 10325 5
imp 10330 89
all 10331
imp 10332 89
imp 108 10333
imp 10329 10334
all 10335
spec 125 10203 1640
spec 10336 643 10337
spec 10323 644 10338
* 635 168
+ 10340 1
= 10341 1003
imp 10342 89
all 10343
imp 10344 89
= 10182 10340
imp 10346 89
all 10347
imp 10348 89
* 861 371
= 10196 10350
imp 10351 89
all 10352
imp 10353 89
+ 10350 1
= 10355 5
imp 10356 89
all 10357
imp 10358 89
imp 10359 10200
imp 10354 10360
* 633 6
spec 10336 10362 10337
spec 10361 643 10363
= 10203 10362
= 10181 1
imp 10366 10200
spec 110 10203 1640
spec 10367 10362 10368
= 1 10340
mulS 633 5
law 10371
refl 10362
law 10373
subst 10370 10362 10203 10372 10374
mp 10365 10369 10375
mp 10349 10364 10376
= 10355 1151
imp 10378 89
all 10379
imp 10380 89
imp 6959 10381
imp 7129 10382
= 4294 1399
imp 10384 89
all 10385
imp 10386 89
* 1399 17
+ 10388 1
= 10389 1400
imp 10390 89
all 10391
imp 10392 89
imp 108 10393
imp 10387 10394
all 10395
= 8086 112
imp 10397 89
all 10398
imp 10399 89
* 1749 17
+ 10401 1
= 10402 148
imp 10403 89
all 10404
imp 10405 89
imp 108 10406
imp 10400 10407
all 10408
all 10409
spec 157 633 1640
spec 10410 633 10411
spec 10396 6 10412
spec 10383 1 10413
mp 7125 10414 7163
mp 186 10415 1640
mp 10345 10377 10416
mp 10312 10339 10417
= 644 644
spec 10306 17 1640
mp 10419 10420 10065
intro 10421
mp 10308 10418 10422
mp 10186 10303 10423
mp 10141 10180 10424
= 644 641
= 9951 1
imp 10427 10155
spec 110 644 1640
spec 10428 641 10429
= 1 9932
refl 641
law 10432
subst 10431 641 267 1640 10433
subst 10427 267 641 10434 1640
mp 10426 10430 10435
mp 10137 10425 10436
mp 10131 10132 10437
intro 10438
imp 204 89
spec 631 1 1640
spec 630 5 10441
mp 10440 10442 1640
mp 186 10439 10443
intro 10444
dne 10445
intro 10446
intro 10447
intro 10448
gen 10449
gen 10450
gen 10451
gen 10452
gen 10453
gen 10454
mp 654 10125 10455
intro 10456
imp 2651 89
spec 210 1 1640
spec 209 5 10459
imp 360 352
spec 206 5 1640
spec 10461 1 10462
mp 200 10463 1640
mp 204 10460 10464
imp 1616 121
spec 110 5 1640
spec 10466 1 10467
subst 2651 1 5 1640 2653
mp 104 10468 10469
mp 108 1640 10470
intro 10471
mp 10458 10465 10472
intro 10473
gen 10474
gen 10475
mp 632 10457 10476
intro 10477
+ 5 258
= 10479 127
spec 9313 258 1640
* 5 500
+ 17 10482
= 10483 1
= 25 42
spec 15 5 1640
spec 10485 258 10486
subst 10484 259 127 9891 10487
mp 10480 10481 10488
intro 10489
mp 9315 1640 10490
intro 10491
gen 10492
mp 262 9886 10493
intro 10494
dne 10495
intro 10496
gen 10497
gen 10498
gen 10499
gen 10500
mp 629 10478 10501
intro 10502
= 7 127
imp 10504 89
all 10505
imp 10506 89
* 6 267
s 10508
* 10509 1
* 9163 17
s 10511
= 10510 10512
imp 10513 89
all 10514
imp 10515 89
imp 10507 10516
all 10517
imp 10518 89
all 10519
imp 204 440
imp 317 10521
all 10522
* 6 584
s 10524
* 10525 1
* 7787 17
s 10527
= 10526 10528
imp 10529 89
all 10530
imp 10531 89
imp 495 10532
all 10533
imp 10534 89
all 10535
imp 10536 89
imp 10523 10537
imp 432 10538
spec 514 17 1640
spec 10539 5 10540
mp 565 10541 1640
mp 572 10542 1640
+ 9168 112
= 5 10544
imp 10545 89
all 10546
imp 10547 89
imp 10548 89
imp 9749 10549
imp 10550 89
imp 771 8821
imp 755 10552
all 10553
all 10554
imp 10555 89
imp 10551 10556
imp 10557 89
imp 10558 89
all 10559
imp 10560 89
s 9888
* 499 267
+ 10563 17
* 10562 10564
+ 267 10565
= 10566 534
imp 10567 89
all 10568
imp 10569 89
imp 10570 89
imp 532 10571
imp 10572 89
* 9190 112
s 10574
* 9189 591
+ 10576 127
* 10575 10577
+ 591 10578
= 10579 593
imp 10580 89
all 10581
imp 10582 89
imp 10583 89
imp 590 10584
imp 10585 89
imp 600 10586
imp 583 10587
all 10588
all 10589
imp 10590 89
imp 10573 10591
imp 10592 89
s 390
* 252 127
+ 10595 5
* 10594 10596
+ 127 10597
spec 10559 10598 1640
= 25 499
imp 10600 89
all 10601
imp 10602 89
imp 121 8014
spec 175 5 1640
spec 10604 252 10605
= 128 499
imp 10607 89
all 10608
imp 10609 89
imp 3269 121
imp 3531 10611
imp 108 707
imp 1432 10613
all 10614
spec 125 5 1640
spec 10615 112 10616
spec 10612 252 10617
mp 3265 10618 1640
+ 7685 1
= 10620 499
imp 10621 89
all 10622
imp 10623 89
= 128 7685
imp 10625 89
all 10626
imp 10627 89
* 51 267
= 1119 10629
imp 10630 89
all 10631
imp 10632 89
+ 10629 1
= 10634 5
imp 10635 89
all 10636
imp 10637 89
imp 10638 3269
imp 10633 10639
imp 108 8618
imp 3340 10641
all 10642
spec 125 112 1640
spec 10643 7257 10644
spec 10640 252 10645
= 112 7257
imp 3274 3269
spec 110 112 1640
spec 10648 7257 10649
= 1 7685
spec 56 112 1640
refl 7257
law 10653
subst 10651 7257 112 10652 10654
mp 10647 10650 10655
mp 10628 10646 10656
= 128 127
imp 10658 89
all 10659
imp 10660 89
= 304 371
imp 10662 89
all 10663
imp 10664 89
= 304 633
imp 10666 89
all 10667
imp 10668 89
= 10634 640
imp 10670 89
all 10671
imp 10672 89
imp 3269 10673
imp 10669 10674
= 304 635
imp 10676 89
all 10677
imp 10678 89
+ 6848 1
= 10680 1003
imp 10681 89
all 10682
imp 10683 89
imp 108 10684
imp 10679 10685
all 10686
= 10680 148
imp 10688 89
all 10689
imp 10690 89
imp 108 10691
imp 565 10692
all 10693
all 10694
spec 157 51 1640
spec 10695 168 10696
spec 10687 112 10697
spec 10675 112 10698
spec 308 17 1640
mp 10665 10699 10700
spec 92 112 1640
mp 10661 10701 10702
mp 10624 10657 10703
mp 10610 10619 10704
mp 10603 10606 10705
mp 532 1640 10706
* 1 10596
+ 10708 127
* 10709 253
+ 10710 5
= 10598 10711
spec 10568 10709 1640
s 542
* 10714 10564
+ 267 10715
* 1 10564
+ 10717 267
* 10718 500
+ 10719 17
= 10716 10720
s 9750
* 9162 584
+ 10723 5
* 10722 10724
+ 584 10725
* 1 10724
+ 10727 584
* 10728 9163
+ 10729 5
= 10726 10730
all 10731
s 9773
* 9189 17
+ 10734 5
* 10733 10735
+ 17 10736
* 1 10735
+ 10738 17
* 10739 9190
+ 10740 5
= 10737 10741
all 10742
all 10743
spec 527 252 1640
spec 10744 127 10745
spec 10732 5 10746
spec 10721 1 10747
mp 10712 10713 10748
intro 10749
mp 10570 10707 10750
intro 10751
mp 10573 1640 10752
= 9828 10578
imp 10754 89
all 10755
imp 10756 89
* 8348 1
= 10758 5
imp 10759 89
all 10760
imp 10761 89
+ 762 5
= 10763 8385
imp 10764 89
all 10765
imp 10766 89
imp 10767 89
imp 8384 10768
imp 10769 89
imp 10762 10770
imp 8392 10771
+ 10723 112
* 10512 10773
= 169 8394
imp 10775 89
all 10776
imp 10777 89
+ 8399 17
= 795 10779
imp 10780 89
all 10781
imp 10782 89
imp 10783 89
imp 10778 10784
imp 10785 89
* 8394 1
= 10787 5
imp 10788 89
all 10789
imp 10790 89
+ 795 5
= 10792 10779
imp 10793 89
all 10794
imp 10795 89
imp 10796 89
imp 10778 10797
imp 10798 89
imp 10791 10799
imp 10786 10800
all 10801
= 169 8930
imp 10803 89
all 10804
imp 10805 89
+ 8935 17
= 1131 10807
imp 10808 89
all 10809
imp 10810 89
imp 10811 89
imp 10806 10812
imp 10813 89
* 8930 1
= 10815 5
imp 10816 89
all 10817
imp 10818 89
+ 1131 5
= 10820 10807
imp 10821 89
all 10822
imp 10823 89
imp 10824 89
imp 10806 10825
imp 10826 89
imp 10819 10827
imp 10814 10828
all 10829
all 10830
= 1508 534
imp 10832 89
all 10833
imp 10834 89
imp 10835 89
imp 532 10836
imp 10837 89
+ 1508 5
= 10839 534
imp 10840 89
all 10841
imp 10842 89
imp 10843 89
imp 532 10844
imp 10845 89
imp 546 10846
imp 10838 10847
all 10848
all 10849
all 10850
spec 560 584 1640
spec 10851 267 10852
spec 10831 5 10853
spec 10802 1 10854
spec 10772 10774 10855
mp 600 10856 1640
= 9828 10575
imp 10858 89
all 10859
imp 10860 89
* 861 591
s 10862
* 10863 127
s 10864
= 10758 10865
imp 10866 89
all 10867
imp 10868 89
* 10865 5
= 10758 10870
imp 10871 89
all 10872
imp 10873 89
imp 10869 10874
= 10787 17
imp 10876 89
all 10877
imp 10878 89
= 10787 69
imp 10880 89
all 10881
imp 10882 89
imp 10879 10883
all 10884
spec 337 10509 1640
spec 10885 10512 10886
spec 10875 10773 10887
= 7 584
imp 10889 89
all 10890
imp 10891 89
* 6 591
s 10893
* 10894 1
= 10895 10865
imp 10896 89
all 10897
imp 10898 89
imp 10892 10899
spec 10900 5 1640
mp 583 10901 1640
mp 10861 10888 10902
mp 10757 10857 10903
intro 10904
intro 10905
gen 10906
gen 10907
mp 10590 10753 10908
intro 10909
mp 10593 10599 10910
intro 10911
mp 10561 1640 10912
intro 10913
gen 10914
mp 10520 10543 10915
intro 10916
dne 10917
intro 10918
intro 10919
intro 10920
gen 10921
gen 10922
gen 10923
gen 10924
mp 624 10503 10925
intro 10926
mp 532 1640 1640
intro 10928
intro 10929
mp 540 1640 10930
intro 10931
dne 10932
mp 532 1640 10933
mp 538 1640 1640
intro 10935
intro 10936
mp 540 1640 10937
intro 10938
dne 10939
+ 584 17
= 10941 10544
imp 10942 89
all 10943
imp 10944 89
= 9750 17
imp 10946 89
all 10947
+ 591 112
+ 9195 127
= 10949 10950
imp 10951 89
all 10952
imp 10953 89
* 8 9163
+ 10955 112
= 10941 10956
spec 10952 8 1640
* 18 9190
+ 10959 127
= 5667 10960
* 5 9163
+ 10962 112
= 1 591
refl 584
law 10965
subst 10964 584 10963 1640 10966
* 17 9190
+ 10968 127
+ 10969 1
= 10970 10960
* 9190 5
= 1 10972
refl 9750
law 10974
subst 10973 9750 17 1640 10975
subst 6403 17 9750 10976 6411
+ 10969 10972
= 10978 1
* 1 4726
* 5 4726
+ 268 112
+ 10981 10982
+ 5 10983
+ 2605 10984
+ 10980 10985
+ 1 10986
= 1 10960
= 10960 1
+ 10981 268
+ 5 10990
+ 2605 10991
+ 10980 10992
+ 1 10993
+ 10994 112
* 267 584
* 5 10996
* 17 10996
+ 10998 6401
+ 17 10999
+ 909 11000
+ 10997 11001
+ 5 11002
+ 11003 127
= 11004 1
+ 10993 112
+ 1 11006
+ 11002 127
+ 5 11008
= 11009 8
= 11008 1
+ 10992 112
+ 10980 11012
+ 11001 127
+ 10997 11014
+ 10997 1
= 11015 11016
= 11014 1
+ 10991 112
+ 2605 11019
+ 11000 127
+ 909 11021
+ 909 1
= 11022 11023
= 11021 1
+ 10990 112
+ 5 11026
+ 10999 127
+ 17 11028
= 11029 25
+ 10999 1
+ 6401 1
+ 10998 11032
= 11031 11033
* 584 591
* 112 11035
+ 11036 5
+ 11037 1
+ 11036 8
= 11038 11039
all 11040
spec 23 10981 1640
spec 11041 268 11042
spec 11034 112 11043
refl 11027
law 11045
subst 11030 11026 10983 11044 11046
+ 11000 1
+ 17 11031
= 11048 11049
+ 112 8
= 159 11051
all 11052
spec 23 5 1640
spec 11053 10990 11054
spec 11050 112 11055
subst 11025 11027 10984 11047 11056
refl 11020
law 11058
subst 11024 11019 10984 11057 11059
+ 11001 1
+ 909 11048
= 11061 11062
+ 4063 5
+ 11064 1
+ 4063 8
= 11065 11066
all 11067
spec 23 2605 1640
spec 11068 10991 11069
spec 11063 112 11070
subst 11018 11020 10985 11060 11071
refl 11013
law 11073
subst 11017 11012 10985 11072 11074
+ 11002 1
+ 10997 11061
= 11076 11077
* 17 11035
+ 11079 5
+ 11080 1
+ 11079 8
= 11081 11082
all 11083
spec 23 10980 1640
spec 11084 10992 11085
spec 11078 112 11086
subst 11011 11013 10986 11075 11087
refl 11007
law 11089
subst 11010 11006 10986 11088 11090
+ 11003 1
+ 5 11076
= 11092 11093
spec 23 1 1640
spec 22 10993 11095
spec 11094 112 11096
subst 11005 11007 10987 11091 11097
= 10960 9921
= 10959 1
+ 4726 267
+ 51 11101
* 13 11102
+ 5 17
+ 10996 584
+ 51 11105
* 11104 11106
= 11107 1
+ 10980 2605
+ 1 11109
+ 11110 10991
+ 10997 909
+ 5 11112
+ 11113 11000
= 11114 1
+ 11109 10991
+ 1 11116
+ 11112 11000
+ 5 11118
= 11119 8
+ 11112 1
+ 10997 11023
= 11121 11122
spec 11084 2605 11085
spec 11123 10991 11124
refl 11117
law 11126
subst 11120 11116 10993 11125 11127
+ 11113 1
+ 5 11121
= 11129 11130
spec 22 11109 11095
spec 11131 10991 11132
subst 11115 11117 10994 11128 11133
* 1 11102
* 5 11102
+ 11135 11136
* 5 11106
* 17 11106
+ 11138 11139
= 11140 1
+ 11110 11136
+ 11113 11139
= 11143 11129
= 11139 1
* 5 51
* 5 11101
+ 11146 11147
* 17 51
* 17 11105
+ 11149 11150
= 11151 1
+ 5 11147
+ 17 11150
= 11154 25
+ 10996 1
* 17 11156
+ 10998 70
= 11157 11158
* 112 8
+ 148 326
= 11160 11161
all 11162
spec 74 5 1640
spec 11163 4726 11164
spec 11159 267 11165
refl 11153
law 11167
subst 11155 11147 10990 11166 11168
+ 1 11150
= 11151 11170
refl 11148
law 11172
subst 11171 11146 5 5376 11173
subst 11152 11153 10991 11169 11174
* 17 304
+ 11149 70
= 11176 11177
spec 11163 51 11164
spec 11178 11101 11179
subst 11145 11148 10991 11175 11180
refl 11142
law 11182
subst 11144 11136 10991 11181 11183
+ 1 11139
= 11140 11185
= 11138 1
* 1 11101
+ 52 11188
* 5 11105
+ 11146 11190
= 11191 1
+ 1 11188
+ 5 11190
= 11194 8
* 5 11156
+ 10997 59
= 11196 11197
spec 74 1 1640
spec 73 4726 11199
spec 11198 267 11200
refl 11193
law 11202
subst 11195 11188 11109 11201 11203
+ 1 11190
= 11191 11205
spec 53 1 1640
refl 11189
law 11208
subst 11206 52 1 11207 11209
subst 11192 11193 11110 11204 11210
* 5 304
+ 11146 59
= 11212 11213
spec 73 51 11199
spec 11214 11101 11215
subst 11187 11189 11110 11211 11216
refl 11137
law 11218
subst 11186 11135 11110 11217 11219
subst 11141 11142 11111 11184 11220
* 11104 1
+ 59 70
= 11222 11223
spec 80 1 1640
spec 79 5 11225
spec 11224 11102 11226
subst 11108 11137 11111 11221 11227
subst 11108 11111 10994 11134 11228
* 13 9163
* 11104 9190
= 11231 11222
= 9190 1
+ 11101 51
+ 11105 51
= 11235 1
+ 51 267
+ 4726 11237
+ 10996 304
+ 51 11156
= 11239 11240
+ 11035 8
+ 11035 1
+ 5 11243
= 11242 11244
all 11245
spec 34 4726 1640
spec 11246 51 11247
spec 11241 267 11248
+ 4726 5710
+ 584 51
+ 10996 11251
= 11252 11156
+ 1 584
= 1500 11254
spec 15 267 1640
spec 11255 51 11256
refl 11250
law 11258
subst 11253 5710 11237 11257 11259
+ 11105 1
+ 10996 1500
= 11261 11262
+ 11035 5
+ 11264 1
= 11265 11242
all 11266
spec 23 4726 1640
spec 11267 267 11268
spec 11263 51 11269
subst 11236 11250 11238 11260 11270
subst 11236 11238 11102 11249 11271
s 11101
= 1 11235
+ 11101 0
s 11275
+ 11105 0
s 11277
= 11278 193
add0 11101
law 11280
refl 11276
law 11282
subst 11279 11275 11101 11281 11283
addS 11101 0
law 11285
subst 11236 11276 11273 11284 11286
refl 11234
law 11288
subst 11274 11234 11273 11287 11289
= 9190 193
= 9189 1
* 5696 267
* 11237 584
= 11294 1
+ 267 4726
spec 11255 4726 11256
+ 10629 4726
* 51 584
+ 11299 10996
+ 1 10996
= 11300 11301
spec 56 267 1640
refl 11298
law 11304
subst 11302 10629 267 11303 11305
* 11237 1
+ 55 1191
= 11307 11308
+ 51 5
* 11310 1
+ 55 59
= 11311 11312
all 11313
spec 80 51 1640
spec 11314 127 11315
spec 11309 267 11316
subst 11295 11298 11296 11306 11317
subst 11295 11296 11101 11297 11318
= 9189 2898
= 635 1
= 1 5710
= 5710 1
+ 127 0
s 11324
= 5287 193
add0 127
law 11327
refl 11325
law 11329
subst 11326 11324 127 11328 11330
addS 127 0
law 11332
subst 11323 11325 633 11331 11333
refl 5708
law 11335
subst 11322 5708 633 11334 11336
subst 11321 5708 5696 5713 11337
refl 9162
law 11339
subst 11320 633 5696 11338 11340
subst 11292 11293 11101 11319 11341
refl 9163
law 11343
subst 11291 9162 11101 11342 11344
subst 11233 11273 11234 11290 11345
subst 11233 11234 11102 11272 11346
refl 11230
law 11348
subst 11232 9163 11102 11347 11349
= 10959 9195
spec 10485 1 10486
refl 10955
law 11353
subst 11351 8 13 11352 11354
subst 11100 11230 11103 11350 11355
subst 11100 11103 10994 11229 11356
refl 10956
law 11358
subst 11099 10955 10994 11357 11359
subst 10989 10995 10987 11098 11360
subst 10988 10956 10987 11361 11359
+ 10984 11110
+ 6401 127
+ 10998 11364
+ 17 11365
+ 11366 11113
= 11367 1
+ 2605 10983
+ 10980 11369
+ 1 11370
+ 5 11371
+ 909 11365
+ 10997 11373
+ 5 11374
+ 17 11375
= 11376 1
+ 5 11370
+ 1 11378
+ 17 11374
+ 5 11380
= 11381 8
= 11380 1
+ 5 11369
+ 10980 11384
+ 17 11373
+ 10997 11386
= 11387 11016
+ 17 11023
+ 909 25
= 11389 11390
+ 5 113
= 11051 11392
all 11393
spec 34 5 1640
spec 11394 2605 11395
spec 11391 10983 11396
refl 11385
law 11398
subst 11388 11384 10985 11397 11399
+ 17 11016
+ 10997 25
= 11401 11402
spec 11394 10980 11395
spec 11403 11369 11404
subst 11383 11385 10986 11400 11405
refl 11379
law 11407
subst 11382 11378 10986 11406 11408
spec 11394 1 11395
spec 32 11370 11410
subst 11377 11379 10987 11409 11411
+ 10983 11110
+ 5 11413
+ 11365 11113
+ 17 11415
= 11416 25
= 11415 1
+ 2605 10982
+ 10980 11419
+ 1 11420
+ 10981 11421
+ 909 11364
+ 10997 11423
+ 5 11424
+ 10998 11425
= 11426 1
+ 10981 11420
+ 1 11428
+ 10998 11424
+ 5 11430
= 11431 8
= 11430 1
+ 10981 11419
+ 10980 11434
+ 10998 11423
+ 10997 11436
= 11437 11016
+ 10998 11023
+ 10998 1
+ 909 11440
= 11439 11441
+ 11036 1
+ 5 11443
= 11039 11444
all 11445
spec 34 10981 1640
spec 11446 2605 11447
spec 11442 10982 11448
refl 11435
law 11450
subst 11438 11434 11369 11449 11451
+ 10998 11016
+ 10997 11440
= 11453 11454
spec 11446 10980 11447
spec 11455 11419 11456
subst 11433 11435 11370 11452 11457
refl 11429
law 11459
subst 11432 11428 11370 11458 11460
+ 10998 8
+ 5 11440
= 11462 11463
spec 11446 1 11447
spec 11464 11420 11465
subst 11427 11429 11371 11461 11466
+ 10982 11110
+ 10981 11468
+ 11364 11113
+ 10998 11470
= 11471 11440
= 11470 1
+ 2605 112
+ 10980 11474
+ 1 11475
+ 268 11476
+ 909 127
+ 10997 11478
+ 5 11479
+ 6401 11480
= 11481 1
+ 268 11475
+ 1 11483
+ 6401 11479
+ 5 11485
= 11486 8
= 11485 1
+ 268 11474
+ 10980 11489
+ 6401 11478
+ 10997 11491
= 11492 11016
+ 6401 11023
+ 909 11032
= 11494 11495
+ 7407 8
+ 7407 1
+ 5 11498
= 11497 11499
all 11500
spec 34 268 1640
spec 11501 2605 11502
spec 11496 112 11503
refl 11490
law 11505
subst 11493 11489 11419 11504 11506
+ 6401 11016
+ 10997 11032
= 11508 11509
spec 11501 10980 11502
spec 11510 11474 11511
subst 11488 11490 11420 11507 11512
refl 11484
law 11514
subst 11487 11483 11420 11513 11515
+ 6401 8
+ 5 11032
= 11517 11518
spec 11501 1 11502
spec 11519 11475 11520
subst 11482 11484 11421 11516 11521
+ 112 11110
+ 268 11523
+ 127 11113
+ 6401 11525
= 11526 11032
= 11525 1
+ 112 11109
+ 1 11529
+ 127 11112
+ 5 11531
= 11532 8
= 11531 1
+ 112 2605
+ 10980 11535
+ 127 909
+ 10997 11537
= 11538 11016
= 128 9921
spec 15 112 1640
spec 11540 2605 11541
refl 11536
law 11543
subst 11539 11535 11474 11542 11544
+ 127 11016
+ 10997 128
= 11546 11547
+ 267 8
+ 5 1119
= 11549 11550
all 11551
spec 34 112 1640
spec 11552 10980 11553
spec 11548 2605 11554
subst 11534 11536 11475 11545 11555
refl 11530
law 11557
subst 11533 11529 11475 11556 11558
spec 11552 1 11553
spec 5703 11109 11560
subst 11528 11530 11476 11559 11561
refl 11524
law 11563
subst 11527 11523 11476 11562 11564
+ 11364 1
+ 6401 128
= 11566 11567
+ 7407 5
+ 11569 1
= 11570 11497
all 11571
spec 23 268 1640
spec 11572 112 11573
spec 11568 11110 11574
subst 11473 11524 11477 11565 11575
subst 11473 11477 11421 11522 11576
refl 11469
law 11578
subst 11472 11468 11421 11577 11579
+ 11365 1
+ 10998 11566
= 11581 11582
spec 11041 10982 11042
spec 11583 11110 11584
subst 11418 11469 11422 11580 11585
subst 11418 11422 11371 11467 11586
refl 11414
law 11588
subst 11417 11413 11371 11587 11589
+ 11366 1
+ 17 11581
= 11591 11592
spec 11053 10983 11054
spec 11593 11110 11594
subst 11368 11414 11372 11590 11595
subst 11368 11372 10987 11412 11596
+ 10984 9750
+ 11366 10972
= 11599 11591
= 10972 1
* 11102 1
* 11106 5
= 11603 1
* 11101 1
+ 55 11605
* 11105 5
+ 233 11607
= 11608 1
+ 1 11605
+ 5 11607
= 11611 8
= 11607 1
+ 4772 1191
* 10996 5
+ 11615 5983
= 11616 1
+ 10980 1191
+ 10997 5983
= 11619 11016
= 1551 2898
spec 66 267 1640
spec 11621 1 11622
refl 11618
law 11624
subst 11620 1191 2605 11623 11625
+ 1 5983
= 11616 11627
= 11615 1
* 127 2605
* 267 909
= 11631 1
* 2202 267
* 268 1
* 5 1191
= 11634 11635
spec 85 127 5577
spec 11636 267 11637
* 1097 267
* 4755 584
= 11640 2898
spec 3233 1 3234
refl 11639
law 11643
subst 11641 1097 2202 11642 11644
= 1 11640
spec 5987 1 5988
spec 4758 267 11647
subst 11646 11639 11630 11648 11644
subst 11632 11639 11633 11645 11649
subst 11632 11633 10980 11638 11650
* 267 5983
= 11652 1191
refl 4773
law 11654
subst 11653 1191 2605 11623 11655
* 10996 1
* 267 1551
= 11657 11658
spec 5987 267 5988
spec 11659 1 11660
subst 11629 4773 11630 11656 11661
subst 11629 11630 10980 11651 11662
refl 11614
law 11664
subst 11628 4772 10980 11663 11665
subst 11617 11618 11109 11626 11666
* 11105 1
+ 11657 1551
= 11668 11669
* 11264 1
* 11035 1
+ 11672 59
= 11671 11673
all 11674
spec 80 4726 1640
spec 11675 267 11676
spec 11670 1 11677
subst 11613 11614 11109 11667 11678
refl 11610
law 11680
subst 11612 11605 11109 11679 11681
+ 1 11607
= 11608 11683
spec 56 1 1640
refl 11606
law 11686
subst 11684 55 1 11685 11687
subst 11609 11610 11110 11682 11688
* 11106 1
+ 55 11668
= 11690 11691
spec 11314 11101 11315
spec 11692 1 11693
subst 11604 11606 11110 11689 11694
= 10972 64
subst 11696 9163 11102 11347 10975
subst 11601 11602 11110 11695 11697
refl 11598
law 11699
subst 11600 9750 11110 11698 11700
+ 1 10972
= 10978 11702
= 10969 1
= 10969 9921
= 10968 1
= 10968 70
refl 10962
law 11708
subst 11707 9163 11102 11347 11709
subst 11706 11136 10991 11181 11710
refl 10963
law 11712
subst 11705 10962 10991 11711 11713
subst 11704 11019 10984 11057 11714
+ 10963 9750
refl 11716
law 11717
subst 11703 10963 10984 11715 11718
subst 10979 11598 11363 11701 11719
subst 10979 11363 10987 11597 11720
subst 10979 10987 10956 11362 11721
subst 10971 9750 17 10977 11722
subst 10961 10963 584 10967 11723
mp 10957 10958 11724
intro 11725
mp 10954 1640 11726
intro 11727
gen 11728
mp 10948 1640 11729
intro 11730
dne 11731
mp 10945 1640 11732
intro 11733
gen 11734
mp 537 10940 11735
intro 11736
dne 11737
mp 551 10934 11738
intro 11739
intro 11740
intro 11741
gen 11742
gen 11743
gen 11744
gen 11745
gen 11746
mp 561 10927 11747
intro 11748
+ 1713 17
* 738 11750
+ 112 11751
= 11752 1
* 1 4732
* 1 2689
* 112 112
* 17 11756
* 1 11757
+ 17 2689
+ 5 11759
+ 11758 11760
+ 11755 11761
+ 11754 11762
+ 64 11763
* 5 11750
+ 11765 112
* 11766 633
+ 11767 17
= 1 11768
= 11768 1
+ 11758 11759
+ 11755 11771
+ 11754 11772
+ 64 11773
+ 11774 5
* 5 4716
* 127 127
* 112 11777
* 5 11778
+ 112 4722
+ 11779 11780
+ 4723 11781
+ 11776 11782
+ 2681 11783
+ 11784 17
= 11785 1
+ 11773 5
+ 64 11787
+ 11783 17
+ 2681 11789
+ 2681 1
= 11790 11791
= 11789 1
+ 11772 5
+ 11754 11794
+ 11782 17
+ 11776 11796
+ 11776 1
= 11797 11798
= 11796 1
+ 11771 5
+ 11755 11801
+ 11781 17
+ 4723 11803
+ 4723 1
= 11804 11805
= 11803 1
+ 11759 5
+ 11758 11808
+ 11780 17
+ 11779 11810
+ 11779 1
= 11811 11812
= 11810 1
+ 5 2689
+ 17 11815
+ 112 25
+ 17 113
= 11817 11818
spec 5704 5 5705
spec 11819 2689 11820
+ 2689 5
+ 17 11822
+ 4722 17
+ 112 11824
= 11825 113
+ 4722 1
+ 1 4722
= 11827 11828
spec 15 2689 1640
spec 11829 5 11830
refl 11823
law 11832
subst 11826 11822 11815 11831 11833
+ 11780 1
+ 112 11827
= 11835 11836
spec 5723 2689 5724
spec 11837 5 11838
subst 11814 11823 11816 11834 11839
subst 11814 11816 11760 11821 11840
refl 11809
law 11842
subst 11813 11808 11760 11841 11843
+ 11781 1
+ 11779 11835
= 11845 11846
* 267 267
* 127 11848
* 17 11849
+ 11850 5
+ 11851 1
+ 11850 8
= 11852 11853
all 11854
spec 23 11758 1640
spec 11855 11759 11856
spec 11847 5 11857
subst 11807 11809 11761 11844 11858
refl 11802
law 11860
subst 11806 11801 11761 11859 11861
+ 11782 1
+ 4723 11845
= 11863 11864
* 17 4726
+ 11866 5
+ 11867 1
+ 11866 8
= 11868 11869
all 11870
spec 23 11755 1640
spec 11871 11771 11872
spec 11865 5 11873
subst 11800 11802 11762 11862 11874
refl 11795
law 11876
subst 11799 11794 11762 11875 11877
+ 11783 1
+ 11776 11863
= 11879 11880
* 17 869
+ 11882 5
+ 11883 1
+ 11882 8
= 11884 11885
all 11886
spec 23 11754 1640
spec 11887 11772 11888
spec 11881 5 11889
subst 11793 11795 11763 11878 11890
refl 11788
law 11892
subst 11792 11787 11763 11891 11893
+ 11784 1
+ 2681 11879
= 11895 11896
+ 11822 1
+ 2689 8
= 11898 11899
all 11900
spec 23 64 1640
spec 11901 11773 11902
spec 11897 5 11903
subst 11786 11788 11764 11894 11904
= 11768 42
= 11767 1
+ 11755 17
+ 64 11908
* 11909 5640
+ 4723 112
+ 2681 11911
* 11912 5696
= 11913 1
+ 64 11754
+ 11915 11772
+ 2681 11776
+ 11917 1
+ 2681 11798
= 11918 11919
spec 11901 11754 11902
spec 11920 11772 11921
* 64 5640
* 11908 5640
+ 11923 11924
* 2681 5696
* 11911 5696
+ 11926 11927
= 11928 1
+ 11915 11924
+ 11917 11927
= 11931 11918
= 11927 1
+ 11755 11758
+ 11934 11759
+ 4723 11779
+ 11936 1
+ 4723 11812
= 11937 11938
spec 11871 11758 11872
spec 11939 11759 11940
* 11755 5640
* 17 5640
+ 11942 11943
* 4723 5696
* 112 5696
+ 11945 11946
= 11947 1
+ 11934 11943
+ 11936 11946
= 11950 11937
= 11946 1
+ 11149 2689
* 112 51
+ 11954 4722
= 11955 11828
spec 53 17 1640
refl 11953
law 11958
subst 11956 11149 17 11957 11959
* 112 304
+ 11954 326
= 11961 11962
* 127 8
+ 4083 1097
= 11964 11965
all 11966
spec 74 17 1640
spec 11967 51 11968
spec 11963 112 11969
subst 11952 11953 11759 11960 11970
refl 11949
law 11972
subst 11951 11943 11759 11971 11973
+ 1 11946
= 11947 11975
= 11945 1
* 11755 51
* 11755 112
+ 11978 11979
* 4723 51
* 4723 127
+ 11981 11982
= 11983 1
+ 11755 11979
+ 4723 11982
= 11986 11805
= 11982 1
* 2689 112
* 1 11989
* 4722 127
* 5 11991
= 11992 59
* 4722 1
* 112 1097
= 11994 11995
all 5588
spec 86 17 1640
spec 11997 112 11998
spec 11996 112 11999
refl 11990
law 12001
subst 11993 11989 11757 12000 12002
* 4723 1
* 5 11994
= 12004 12005
spec 85 2689 5577
spec 12006 112 12007
subst 11988 11990 11758 12003 12008
refl 11985
law 12010
subst 11987 11979 11758 12009 12011
+ 1 11982
= 11983 12013
spec 53 11755 1640
refl 11980
law 12016
subst 12014 11978 11755 12015 12017
subst 11984 11985 11934 12012 12018
* 4723 304
+ 11981 12004
= 12020 12021
* 11866 8
* 11866 5
* 11866 1
+ 12024 12025
= 12023 12026
all 12027
spec 74 11755 1640
spec 12028 51 12029
spec 12022 112 12030
subst 11977 11980 11934 12019 12031
refl 11944
law 12033
subst 11976 11942 11934 12032 12034
subst 11948 11949 11935 11974 12035
* 11911 1
+ 12004 326
= 12037 12038
* 11867 1
+ 12025 59
= 12040 12041
all 12042
spec 80 11755 1640
spec 12043 17 12044
spec 12039 5640 12045
subst 11933 11944 11935 12036 12046
subst 11933 11935 11772 11941 12047
refl 11930
law 12049
subst 11932 11924 11772 12048 12050
+ 1 11927
= 11928 12052
= 11926 1
* 64 51
* 64 112
+ 12055 12056
* 2681 51
* 2681 127
+ 12058 12059
= 12060 1
+ 64 12056
+ 2681 12059
= 12063 11791
* 2681 1
* 5 70
= 12065 12066
spec 85 5 5577
spec 12067 112 12068
refl 12062
law 12070
subst 12064 12056 11754 12069 12071
+ 1 12059
= 12060 12073
spec 53 64 1640
refl 12057
law 12076
subst 12074 12055 64 12075 12077
subst 12061 12062 11915 12072 12078
* 2681 304
+ 12058 12065
= 12080 12081
* 2689 8
* 2689 5
* 2689 1
+ 12084 12085
= 12083 12086
all 12087
spec 74 64 1640
spec 12088 51 12089
spec 12082 112 12090
subst 12054 12057 11915 12079 12091
refl 11925
law 12093
subst 12053 11923 11915 12092 12094
subst 11929 11930 11916 12051 12095
* 11912 1
+ 12065 12037
= 12097 12098
* 11822 1
+ 12085 59
= 12100 12101
all 12102
spec 80 64 1640
spec 12103 11908 12104
spec 12099 5640 12105
subst 11914 11925 11916 12096 12106
subst 11914 11916 11774 11922 12107
* 11909 371
* 11912 633
= 12110 12097
= 633 1
spec 11540 51 11541
= 1 5708
= 5708 1
= 11325 193
add0 112
law 12117
refl 5675
law 12119
subst 12116 5396 112 12118 12120
addS 112 0
law 12122
subst 12115 5675 371 12121 12123
refl 5671
law 12125
subst 12114 5671 371 12124 12126
subst 12112 5671 5640 12113 12127
refl 12109
law 12129
subst 12111 371 5640 12128 12130
* 1 633
= 11767 12132
= 11766 1
+ 64 11755
+ 12135 17
+ 2681 4723
+ 12137 1
+ 2681 11805
= 12138 12139
spec 11901 11755 11902
spec 12140 17 12141
= 11766 5667
= 11765 1
* 1 11815
* 5 25
+ 2681 59
= 12146 12147
spec 73 5 11199
spec 12148 2689 12149
= 11765 59
= 11750 1
= 11750 42
spec 4746 17 4747
refl 517
law 12155
subst 12153 421 2689 12154 12156
subst 12152 11822 11815 11831 12157
refl 520
law 12159
subst 12151 517 11815 12158 12160
subst 12144 12145 12135 12150 12161
refl 521
law 12163
subst 12143 520 12135 12162 12164
subst 12134 12136 11909 12142 12165
refl 522
law 12167
subst 12133 521 11909 12166 12168
subst 11907 12109 11910 12131 12169
subst 11907 11910 11774 12108 12170
refl 523
law 12172
subst 11906 522 11774 12171 12173
subst 11770 11775 11764 11905 12174
subst 11769 523 11764 12175 12173
+ 11758 11815
+ 11755 12177
+ 11754 12178
+ 64 12179
+ 17 12180
+ 17 4722
+ 11779 12182
+ 4723 12183
+ 11776 12184
+ 2681 12185
+ 112 12186
= 12187 1
+ 17 12179
+ 64 12189
+ 112 12185
+ 2681 12191
= 12192 11791
= 12191 1
+ 17 12178
+ 11754 12195
+ 112 12184
+ 11776 12197
= 12198 11798
= 12197 1
+ 17 12177
+ 11755 12201
+ 112 12183
+ 4723 12203
= 12204 11805
= 12203 1
+ 11758 11816
+ 112 12182
+ 11779 12208
= 12209 11812
refl 12207
law 12211
subst 12210 11816 11760 11821 12212
+ 112 11812
+ 11779 113
= 12214 12215
spec 5704 11758 5705
spec 12216 11815 12217
subst 12206 12207 11761 12213 12218
refl 12202
law 12220
subst 12205 12201 11761 12219 12221
+ 112 11805
+ 4723 113
= 12223 12224
spec 5704 11755 5705
spec 12225 12177 12226
subst 12200 12202 11762 12222 12227
refl 12196
law 12229
subst 12199 12195 11762 12228 12230
+ 112 11798
+ 11776 113
= 12232 12233
spec 5704 11754 5705
spec 12234 12178 12235
subst 12194 12196 11763 12231 12236
refl 12190
law 12238
subst 12193 12189 11763 12237 12239
+ 112 11791
+ 2681 113
= 12241 12242
spec 5704 64 5705
spec 12243 12179 12244
subst 12188 12190 11764 12240 12245
= 11752 113
= 11751 1
+ 1 1030
+ 51 12249
* 12250 11815
+ 5 2677
+ 51 12252
* 12253 12182
= 12254 1
+ 11754 11934
+ 64 12256
+ 11815 12257
+ 11776 11936
+ 2681 12259
+ 12182 12260
= 12261 1
+ 11758 2689
+ 11755 12263
+ 11754 12264
+ 64 12265
+ 5 12266
+ 11779 4722
+ 4723 12268
+ 11776 12269
+ 2681 12270
+ 17 12271
= 12272 1
+ 5 12265
+ 64 12274
+ 17 12270
+ 2681 12276
= 12277 11791
= 12276 1
+ 5 12264
+ 11754 12280
+ 17 12269
+ 11776 12282
= 12283 11798
= 12282 1
+ 5 12263
+ 11755 12286
+ 17 12268
+ 4723 12288
= 12289 11805
+ 17 11812
+ 11779 25
= 12291 12292
spec 11394 11758 11395
spec 12293 2689 12294
refl 12287
law 12296
subst 12290 12286 12177 12295 12297
+ 17 11805
+ 4723 25
= 12299 12300
spec 11394 11755 11395
spec 12301 12263 12302
subst 12285 12287 12178 12298 12303
refl 12281
law 12305
subst 12284 12280 12178 12304 12306
+ 17 11798
+ 11776 25
= 12308 12309
spec 11394 11754 11395
spec 12310 12264 12311
subst 12279 12281 12179 12307 12312
refl 12275
law 12314
subst 12278 12274 12179 12313 12315
+ 17 11791
+ 2681 25
= 12317 12318
spec 11394 64 11395
spec 12319 12265 12320
subst 12273 12275 12180 12316 12321
+ 2689 12257
+ 5 12323
+ 4722 12260
+ 17 12325
= 12326 25
= 12325 1
+ 2689 12256
+ 64 12329
+ 4722 12259
+ 2681 12331
= 12332 11791
= 12331 1
+ 2689 11934
+ 11754 12335
+ 4722 11936
+ 11776 12337
= 12338 11798
= 12337 1
+ 2689 11758
+ 11755 12341
+ 4722 11779
+ 4723 12343
= 12344 11805
spec 11829 11758 11830
refl 12342
law 12347
subst 12345 12341 12263 12346 12348
+ 4722 11805
+ 4723 11827
= 12350 12351
+ 4726 8
+ 4726 1
+ 5 12354
= 12353 12355
all 12356
spec 34 2689 1640
spec 12357 11755 12358
spec 12352 11758 12359
subst 12340 12342 12264 12349 12360
refl 12336
law 12362
subst 12339 12335 12264 12361 12363
+ 4722 11798
+ 11776 11827
= 12365 12366
spec 12357 11754 12358
spec 12367 11934 12368
subst 12334 12336 12265 12364 12369
refl 12330
law 12371
subst 12333 12329 12265 12370 12372
+ 4722 11791
+ 2681 11827
= 12374 12375
spec 12357 64 12358
spec 12376 12256 12377
subst 12328 12330 12266 12373 12378
refl 12324
law 12380
subst 12327 12323 12266 12379 12381
+ 12182 1
+ 17 11827
= 12383 12384
spec 11053 2689 11054
spec 12385 12257 12386
subst 12262 12324 12267 12382 12387
subst 12262 12267 12180 12322 12388
* 51 11815
* 12249 11815
+ 12390 12391
* 51 12182
* 12252 12182
+ 12393 12394
= 12395 1
+ 11815 12391
+ 12182 12394
= 12398 12383
= 12394 1
+ 11754 11758
+ 12135 12401
+ 11776 11779
+ 12137 12403
= 12404 1
+ 11755 12401
+ 64 12406
+ 4723 12403
+ 2681 12408
= 12409 11791
+ 4723 11798
+ 11776 11805
= 12411 12412
+ 11866 1
+ 5 12414
= 11869 12415
all 12416
spec 34 11755 1640
spec 12417 11754 12418
spec 12413 11758 12419
refl 12407
law 12421
subst 12410 12406 12256 12420 12422
spec 12140 12401 12141
subst 12405 12407 12257 12423 12424
* 1030 11815
+ 12145 12426
* 5 12182
* 2677 12182
+ 12428 12429
= 12430 1
+ 12135 12426
+ 12137 12429
= 12433 12138
= 12429 1
* 1030 5
* 1030 2689
+ 12436 12437
* 2677 17
* 2677 4722
+ 12439 12440
= 12441 1
+ 11754 12437
+ 11776 12440
= 12444 11798
= 12440 1
* 112 2689
* 1 12447
* 127 4722
* 5 12449
= 12450 59
= 12449 1
* 421 112
* 1713 127
= 12454 2202
refl 12453
law 12456
subst 12455 421 2689 12154 12457
= 1 12454
* 1713 1
* 127 326
= 12460 12461
spec 4759 17 4760
spec 12462 112 12463
subst 12459 12453 12447 12464 12457
subst 12452 12453 11989 12458 12465
subst 12452 11989 11757 12000 12466
refl 12448
law 12468
subst 12451 12447 11757 12467 12469
spec 5576 2689 5578
subst 12446 12448 11758 12470 12471
refl 12443
law 12473
subst 12445 12437 11758 12472 12474
+ 1 12440
= 12441 12476
= 12439 1
* 1 148
* 5 146
= 12480 59
refl 12479
law 12482
subst 12481 148 4732 4748 12483
spec 5576 5 5578
subst 12478 12479 11754 12484 12485
refl 12438
law 12487
subst 12477 12436 11754 12486 12488
subst 12442 12443 12401 12475 12489
* 2677 25
+ 12439 5574
= 12491 12492
* 2678 8
* 2678 5
* 2678 1
+ 12495 12496
= 12494 12497
all 12498
spec 74 1030 1640
spec 12499 5 12500
spec 12493 2689 12501
subst 12435 12438 12401 12490 12502
refl 12432
law 12504
subst 12434 12426 12401 12503 12505
+ 1 12429
= 12430 12507
refl 12427
law 12509
subst 12508 12145 12135 12150 12510
subst 12431 12432 12402 12506 12511
* 12252 1
+ 59 5574
= 12513 12514
spec 79 1030 11225
spec 12515 11815 12516
subst 12400 12427 12402 12512 12517
subst 12400 12402 12257 12425 12518
refl 12397
law 12520
subst 12399 12391 12257 12519 12521
+ 1 12394
= 12395 12523
= 12393 1
* 51 2689
+ 233 12526
* 51 4722
+ 6848 12528
= 12529 1
+ 5 12526
+ 17 12528
= 12532 25
spec 56 2689 1640
refl 12531
law 12535
subst 12533 12526 2689 12534 12536
+ 1 12528
= 12529 12538
spec 56 5 1640
refl 12527
law 12541
subst 12539 233 5 12540 12542
subst 12530 12531 11815 12537 12543
* 51 25
+ 6848 55
= 12545 12546
* 51 8
+ 233 55
= 12548 12549
all 12550
spec 74 51 1640
spec 12551 5 12552
spec 12547 2689 12553
subst 12525 12527 11815 12544 12554
refl 12392
law 12556
subst 12524 12390 11815 12555 12557
subst 12396 12397 12258 12522 12558
* 12253 1
+ 55 12513
= 12560 12561
spec 11314 12249 11315
spec 12562 11815 12563
subst 12255 12392 12258 12559 12564
subst 12255 12258 12180 12389 12565
* 12250 517
* 12253 11750
= 12568 12560
refl 12567
law 12570
subst 12569 517 11815 12158 12571
* 1 11750
= 11751 12573
= 738 1
+ 12249 51
+ 12252 51
= 12577 1
+ 51 1030
+ 1 12579
+ 5 304
+ 51 8
= 12581 12582
spec 34 1 1640
spec 33 51 12584
spec 12583 1030 12585
+ 1030 51
+ 1 12587
+ 2677 51
+ 5 12589
= 12590 8
+ 2677 1
+ 1 2677
= 12592 12593
spec 15 1030 1640
spec 12594 51 12595
refl 12588
law 12597
subst 12591 12587 12579 12596 12598
+ 12252 1
+ 5 12592
= 12600 12601
spec 22 1030 11095
spec 12602 51 12603
subst 12578 12588 12580 12599 12604
subst 12578 12580 12250 12586 12605
s 12249
= 1 12577
+ 12249 0
s 12609
+ 12252 0
s 12611
= 12612 193
add0 12249
law 12614
refl 12610
law 12616
subst 12613 12609 12249 12615 12617
addS 12249 0
law 12619
subst 12578 12610 12607 12618 12620
refl 12576
law 12622
subst 12608 12576 12607 12621 12623
= 738 193
= 640 1
* 5640 1
* 5696 5
= 12628 1
+ 55 326
+ 233 4083
= 12631 1
+ 1 326
+ 5 4083
= 12634 8
refl 12633
law 12636
subst 12635 326 1030 5581 12637
+ 1 4083
= 12631 12639
refl 12630
law 12641
subst 12640 55 1 11685 12642
subst 12632 12633 12249 12638 12643
* 5696 1
+ 55 1097
= 12645 12646
spec 11314 112 11315
spec 12647 1 12648
subst 12629 12630 12249 12644 12649
= 640 64
refl 376
law 12652
subst 12651 371 5640 12128 12653
subst 12626 12627 12249 12650 12654
refl 516
law 12656
subst 12625 376 12249 12655 12657
subst 12575 12607 12576 12624 12658
subst 12575 12576 12250 12606 12659
refl 518
law 12661
subst 12574 516 12250 12660 12662
subst 12248 12567 12251 12572 12663
subst 12248 12251 12180 12566 12664
refl 519
law 12666
subst 12247 518 12180 12665 12667
subst 11753 12181 11764 12246 12668
subst 11753 11764 523 12176 12669
gen 12670
gen 12671
gen 12672
gen 12673
mp 528 11749 12674
intro 12675
imp 495 10516
all 12677
imp 12678 89
all 12679
imp 12680 89
imp 204 12681
all 12682
spec 12682 1 1640
spec 92 1 1640
mp 92 12684 12685
intro 12686
imp 375 10516
all 12688
imp 12689 89
all 12690
imp 12691 89
imp 451 12692
imp 12682 12693
all 12694
= 7 0
imp 12696 89
all 12697
imp 12698 89
imp 12699 506
all 12700
imp 12701 89
all 12702
imp 12703 89
imp 97 12704
ind 12682
* 6 112
s 12707
* 12708 1
* 253 0
s 12710
= 12709 12711
imp 12712 89
all 12713
imp 12714 89
imp 12699 12715
all 12716
spec 12702 0 1640
spec 181 1 1640
imp 97 186
imp 251 12720
= 737 17
imp 12722 89
all 12723
imp 12724 89
imp 108 6959
imp 12725 12726
all 12727
spec 125 193 1640
spec 12728 0 12729
spec 12721 1 12730
mp 12699 12731 1640
spec 97 1 1640
mp 97 12732 12733
mp 180 12719 12734
intro 12735
dne 12736
intro 12737
gen 12738
mp 12717 12718 12739
intro 12740
intro 12741
mp 12705 12706 12742
spec 9709 5 9710
mp 102 12744 9712
mp 451 12745 1640
mp 204 1640 12746
= 7 633
imp 12748 89
all 12749
imp 12750 89
* 9190 17
s 12752
= 10526 12753
imp 12754 89
all 12755
imp 12756 89
imp 12751 12757
all 12758
imp 12759 89
all 12760
imp 12761 89
* 456 5
= 12763 10722
imp 12764 89
all 12765
imp 12766 89
imp 12767 89
all 12768
= 113 112
imp 12770 89
all 12771
imp 12772 89
* 586 5
= 12774 10733
imp 12775 89
all 12776
imp 12777 89
imp 12778 89
all 12779
imp 12780 89
imp 10507 12781
imp 10661 12782
imp 9188 12783
imp 6523 12784
imp 8759 3313
imp 317 12786
all 12787
* 757 5
s 10758
= 12789 12790
imp 12791 89
all 12792
imp 12793 89
imp 12794 89
all 12795
imp 12796 89
imp 451 12797
imp 9315 12798
imp 12788 12799
imp 9234 12800
all 12801
= 304 591
imp 12803 89
all 12804
imp 12805 89
imp 436 3334
imp 317 12807
all 12808
* 790 5
* 8468 1
s 12811
= 12810 12812
imp 12813 89
all 12814
imp 12815 89
imp 12816 89
all 12817
imp 12818 89
imp 451 12819
imp 447 12820
imp 12809 12821
imp 12806 12822
all 12823
all 12824
spec 472 112 1640
spec 12825 17 12826
spec 12802 17 12827
spec 12785 5 12828
mp 432 12829 1640
mp 443 12830 1640
spec 92 17 1640
mp 12773 12831 12832
mp 812 12833 1640
= 7 635
imp 12835 89
all 12836
imp 12837 89
* 10863 17
s 12839
= 10895 12840
imp 12841 89
all 12842
imp 12843 89
imp 12838 12844
all 12845
imp 12846 89
all 12847
imp 12848 89
= 7 861
imp 12850 89
all 12851
imp 12852 89
* 9459 1
* 9490 17
s 12855
= 12854 12856
imp 12857 89
all 12858
imp 12859 89
imp 12853 12860
all 12861
imp 12862 89
all 12863
imp 12864 89
* 127 12840
+ 12866 17
* 10863 12867
s 12868
= 10895 12869
imp 12870 89
all 12871
imp 12872 89
imp 12838 12873
all 12874
* 17 10722
+ 12876 1
spec 12863 12877 1640
* 790 1
= 12879 5
imp 12880 89
all 12881
imp 12882 89
s 10972
* 10575 12884
* 112 12884
+ 12886 5
* 9190 12887
s 12888
= 1 12869
* 10863 1
s 12891
* 127 12892
+ 12893 1
* 10863 12894
s 12895
* 10865 12892
= 12896 12897
* 9490 1
s 12899
* 5 12900
+ 12901 1
* 9490 12902
s 12903
* 9490 5
s 12905
* 12906 12900
= 12904 12907
all 12908
spec 483 9190 1640
spec 12909 112 12910
spec 12898 5 12911
refl 12889
law 12913
subst 12890 12889 12885 12912 12914
= 1 127
imp 12916 89
* 10865 12840
= 10895 12918
imp 12919 89
all 12920
imp 12921 89
* 9490 267
s 12923
= 12879 12924
imp 12925 89
all 12926
imp 12927 89
* 12924 5
= 12879 12929
imp 12930 89
all 12931
imp 12932 89
imp 12928 12933
= 10815 17
imp 12935 89
all 12936
imp 12937 89
= 10815 69
imp 12939 89
all 12940
imp 12941 89
imp 12938 12942
all 12943
* 193 584
s 12945
spec 337 12946 1640
spec 12944 10575 12947
spec 12934 12884 12948
= 7 267
imp 12950 89
all 12951
imp 12952 89
= 12854 12924
imp 12954 89
all 12955
imp 12956 89
imp 10892 12957
spec 12958 1 1640
spec 209 127 10459
spec 340 1 1640
spec 339 127 12961
mp 12838 12962 1640
mp 3273 12960 12963
mp 12917 12964 1640
mp 12953 12959 12965
mp 10899 12949 12966
mp 12922 1640 12967
intro 12968
* 9490 112
s 12970
* 12924 12971
= 12854 12972
imp 12973 89
all 12974
imp 12975 89
subst 2651 1 127 1640 2653
* 861 762
s 12978
* 12979 1
= 12980 5
imp 12981 89
all 12982
imp 12983 89
* 12884 10575
= 1 12918
* 10865 1
* 1 10865
= 12987 12988
spec 66 10575 1640
spec 12989 12884 12990
refl 12885
law 12992
subst 12986 12885 12985 12991 12993
* 8438 1
= 12995 12840
imp 12996 89
all 12997
imp 12998 89
= 12980 12971
imp 13000 89
all 13001
imp 13002 89
* 12971 5
= 12980 13004
imp 13005 89
all 13006
imp 13007 89
imp 13003 13008
* 1399 795
s 13010
* 13011 1
= 13012 17
imp 13013 89
all 13014
imp 13015 89
= 13012 69
imp 13017 89
all 13018
imp 13019 89
imp 13016 13020
all 13021
spec 337 8409 1640
spec 13022 12884 13023
spec 13009 10575 13024
* 8409 17
= 13026 12884
spec 12997 17 1640
mp 13027 13028 1640
intro 13029
mp 12999 13025 13030
subst 12984 12985 12885 12994 13031
subst 12976 127 1 12977 13032
mp 12922 1640 13033
intro 13034
mp 12917 12969 13035
intro 13036
dne 13037
subst 12883 12885 12889 12915 13038
intro 13039
gen 13040
mp 12875 12878 13041
intro 13042
mp 12865 1640 13043
intro 13044
gen 13045
mp 12766 1640 13046
intro 13047
dne 13048
mp 12849 1640 13049
intro 13050
gen 13051
mp 12769 12834 13052
intro 13053
dne 13054
mp 12762 1640 13055
intro 13056
gen 13057
mp 12680 12747 13058
intro 13059
dne 13060
intro 13061
intro 13062
gen 13063
mp 12695 12743 13064
mp 12683 12687 13065
intro 13066
intro 13067
gen 13068
gen 13069
mp 515 12676 13070
intro 13071
s 148
* 17 13073
+ 13074 5
* 112 13075
s 13076
= 13077 1
* 17 17
* 5 13079
* 1 13080
+ 1178 2681
+ 13081 13082
+ 51 13083
s 421
* 13085 13073
= 1 13086
= 13086 1
+ 51 2681
+ 51 1178
* 13089 13090
+ 51 2689
+ 51 4732
* 13092 13093
= 13094 1
+ 13081 2681
+ 13090 13096
* 5 11757
+ 13098 2689
+ 13093 13099
= 13100 1
+ 1178 13096
+ 51 13102
+ 4732 13099
+ 51 13104
= 13105 304
+ 13098 1
+ 4732 13107
+ 4732 1
+ 13098 13109
= 13108 13110
+ 4716 8
+ 4716 1
+ 5 13113
= 13112 13114
all 13115
spec 34 1178 1640
spec 13116 13081 13117
spec 13111 2681 13118
refl 13103
law 13120
subst 13106 13102 13083 13119 13121
+ 13093 1
+ 51 13109
= 13123 13124
+ 11310 1
= 13126 12582
all 13127
spec 23 51 1640
spec 13128 1178 13129
spec 13125 13096 13130
subst 13101 13103 13084 13122 13131
* 51 13090
* 2681 13090
+ 13133 13134
* 51 13093
* 2689 13093
+ 13136 13137
= 13138 1
+ 13090 13134
+ 13093 13137
= 13141 13123
= 13137 1
+ 2681 13081
+ 2689 1
+ 1 2689
= 13145 13146
spec 15 2681 1640
spec 13147 13081 13148
* 2681 1178
+ 12058 13150
* 2689 51
* 2689 4732
+ 13152 13153
= 13154 1
+ 2681 13150
+ 2689 13153
= 13157 13145
= 13153 1
* 1 13079
* 5 13160
* 5 11756
* 17 13162
= 13163 1
* 64 13079
spec 12067 13079 12068
* 59 13079
* 69 11756
* 1 11756
= 13168 13169
= 70 1178
spec 66 5 1640
spec 13171 1 13172
refl 13167
law 13174
subst 13170 59 64 13173 13175
= 1 13168
spec 4740 1 4741
spec 84 13079 13178
subst 13177 13167 13161 13179 13175
subst 13164 13167 13165 13176 13180
subst 13164 13165 13081 13166 13181
* 17 1178
* 5 13183
* 112 4732
* 17 13185
= 13186 70
= 13185 1
* 1178 17
* 4732 1
* 5 326
= 13190 13191
spec 85 17 5577
spec 13192 17 13193
* 70 17
* 148 112
= 13196 1030
spec 2683 1 2684
refl 13195
law 13199
subst 13197 70 1178 13198 13200
= 1 13196
spec 11997 1 11998
spec 4739 17 13203
subst 13202 13195 13183 13204 13200
subst 13188 13195 13189 13201 13205
subst 13188 13189 13160 13194 13206
refl 13184
law 13208
subst 13187 13183 13160 13207 13209
* 17 326
= 12085 13211
spec 4740 17 4741
spec 13212 1178 13213
subst 13159 13184 13161 13210 13214
subst 13159 13161 13081 13182 13215
refl 13156
law 13217
subst 13158 13150 13081 13216 13218
+ 1 13153
= 13154 13220
spec 53 2681 1640
refl 13151
law 13223
subst 13221 12058 2681 13222 13224
subst 13155 13156 13144 13219 13225
* 2689 304
+ 13152 12085
= 13227 13228
* 4722 8
+ 4725 11994
= 13230 13231
all 13232
spec 74 2681 1640
spec 13233 51 13234
spec 13229 1178 13235
subst 13143 13151 13144 13226 13236
subst 13143 13144 13096 13149 13237
refl 13140
law 13239
subst 13142 13134 13096 13238 13240
+ 1 13137
= 13138 13242
= 13136 1
* 51 51
* 51 1178
+ 13245 13246
* 51 4732
+ 13245 13248
= 13249 1
+ 51 13246
+ 51 13248
= 13252 304
spec 56 1178 1640
refl 13251
law 13255
subst 13253 13246 1178 13254 13256
+ 1 13248
= 13249 13258
spec 56 51 1640
refl 13247
law 13261
subst 13259 13245 51 13260 13262
subst 13250 13251 13090 13257 13263
* 51 304
+ 13245 55
= 13265 13266
spec 12551 51 12552
spec 13267 1178 13268
subst 13244 13247 13090 13264 13269
refl 13135
law 13271
subst 13243 13133 13090 13270 13272
subst 13139 13140 13097 13241 13273
* 13092 1
+ 55 12085
= 13275 13276
spec 11314 2681 11315
spec 13277 13090 13278
subst 13095 13135 13097 13274 13279
subst 13095 13097 13084 13132 13280
* 13089 474
* 13092 13073
= 13283 13275
= 13073 1
+ 1178 51
+ 1 4732
= 13109 13287
spec 15 1178 1640
spec 13288 51 13289
s 1178
+ 4732 51
= 1 13292
= 13292 1
+ 1178 0
s 13295
+ 4732 0
s 13297
= 13298 193
add0 1178
law 13300
refl 13296
law 13302
subst 13299 13295 1178 13301 13303
addS 1178 0
law 13305
subst 13294 13296 13291 13304 13306
refl 13286
law 13308
subst 13293 13286 13291 13307 13309
= 13073 193
refl 474
law 13312
subst 13311 70 1178 13198 13313
subst 13285 13291 13286 13310 13314
subst 13285 13286 13090 13290 13315
refl 13282
law 13317
subst 13284 474 13090 13316 13318
* 1 13073
= 13086 13320
= 13085 1
+ 2681 51
spec 13147 51 13148
s 2681
+ 2689 51
= 1 13326
= 13326 1
+ 2681 0
s 13329
+ 2689 0
s 13331
= 13332 193
add0 2681
law 13334
refl 13330
law 13336
subst 13333 13329 2681 13335 13337
addS 2681 0
law 13339
subst 13328 13330 13325 13338 13340
refl 13323
law 13342
subst 13327 13323 13325 13341 13343
= 13085 193
refl 479
law 13346
subst 13345 69 2681 2685 13347
subst 13322 13325 13323 13344 13348
subst 13322 13323 13089 13324 13349
refl 480
law 13351
subst 13321 479 13089 13350 13352
subst 13088 13282 13091 13319 13353
subst 13088 13091 13084 13281 13354
subst 13087 480 13084 13355 13352
+ 13083 51
+ 4732 2689
+ 13098 13358
+ 13359 51
= 13360 1
+ 51 13082
+ 13081 13362
+ 13098 304
+ 51 13107
= 13364 13365
* 17 11778
+ 13367 8
+ 13367 1
+ 5 13369
= 13368 13370
all 13371
spec 34 13081 1640
spec 13372 51 13373
spec 13366 13082 13374
+ 13082 51
+ 13081 13376
+ 13358 51
+ 13098 13378
= 13379 13107
= 13378 1
+ 1178 13089
+ 4732 304
= 13383 13124
spec 13116 51 13117
spec 13384 2681 13385
+ 1178 13323
+ 4732 13326
= 13388 13109
refl 13387
law 13390
subst 13389 13323 13089 13324 13391
+ 13358 1
+ 4732 13145
= 13393 13394
+ 4716 5
+ 13396 1
= 13397 13112
all 13398
spec 23 1178 1640
spec 13399 2681 13400
spec 13395 51 13401
subst 13381 13387 13382 13392 13402
subst 13381 13382 13362 13386 13403
refl 13377
law 13405
subst 13380 13376 13362 13404 13406
+ 13359 1
+ 13098 13393
= 13408 13409
+ 13367 5
+ 13411 1
= 13412 13368
all 13413
spec 23 13081 1640
spec 13414 13082 13415
spec 13410 51 13416
subst 13361 13377 13363 13407 13417
subst 13361 13363 13084 13375 13418
s 13083
= 1 13360
+ 13083 0
s 13422
+ 13359 0
s 13424
= 13425 193
add0 13083
law 13427
refl 13423
law 13429
subst 13426 13422 13083 13428 13430
addS 13083 0
law 13432
subst 13361 13423 13420 13431 13433
refl 13357
law 13435
subst 13421 13357 13420 13434 13436
= 13077 193
= 13076 1
* 1 2681
+ 13440 5
+ 1 13441
* 17 13442
* 5 2689
+ 13444 17
+ 5 13445
* 112 13446
= 13447 1
* 17 13441
+ 70 13449
* 112 13445
+ 148 13451
= 13452 1
+ 1178 13449
+ 4732 13451
= 13455 13109
= 13451 1
* 17 13440
+ 13458 69
* 112 13444
+ 13460 421
= 13461 1
+ 13081 69
+ 13098 421
= 13464 13107
refl 13463
law 13466
subst 13465 69 2681 2685 13467
+ 1 421
= 13461 13469
= 13460 1
* 17 2681
* 1 13472
* 5 12447
= 13474 59
= 12447 1
* 2681 17
spec 13212 17 13213
* 69 17
= 12453 1030
refl 13479
law 13481
subst 13480 69 2681 2685 13482
= 1 12453
* 112 70
= 1361 13485
spec 11997 5 11998
spec 13486 17 13487
subst 13484 13479 13472 13488 13482
subst 13476 13479 13477 13483 13489
subst 13476 13477 13080 13478 13490
refl 13473
law 13492
subst 13475 13472 13080 13491 13493
* 1178 2681
spec 13192 2681 13193
* 70 2681
* 148 2689
= 13498 11755
refl 13497
law 13500
subst 13499 70 1178 13198 13501
= 1 13498
spec 4739 2681 13203
subst 13503 13497 13458 13504 13501
subst 13471 13497 13495 13502 13505
subst 13471 13495 13473 13496 13506
subst 13471 13473 13081 13494 13507
refl 13459
law 13509
subst 13470 13458 13081 13508 13510
subst 13462 13463 13096 13468 13511
+ 13444 1
* 112 13513
+ 13460 326
= 13514 13515
spec 11967 13440 11968
spec 13516 5 13517
subst 13457 13459 13096 13512 13518
refl 13454
law 13520
subst 13456 13449 13096 13519 13521
+ 1 13451
= 13452 13523
refl 13450
law 13525
subst 13524 70 1178 13198 13526
subst 13453 13454 13102 13522 13527
spec 11967 1 11968
spec 11162 13441 13529
subst 13448 13450 13102 13528 13530
subst 13448 13102 13083 13119 13531
= 13076 326
= 13075 1
+ 13441 1
+ 13445 5
= 13536 1
+ 13440 13
+ 13444 8
+ 5 13513
= 13539 13540
* 17 4722
+ 13542 8
+ 13542 1
+ 5 13544
= 13543 13545
all 13546
spec 34 13440 1640
spec 13547 1 13548
spec 13541 5 13549
+ 13440 8
+ 13444 18
= 13552 13513
refl 13551
law 13554
subst 13553 8 13 11352 13555
+ 13445 1
+ 13444 25
= 13557 13558
+ 13542 5
+ 13560 1
= 13561 13543
all 13562
spec 23 13440 1640
spec 13563 5 13564
spec 13559 1 13565
subst 13537 13551 13538 13556 13566
subst 13537 13538 13442 13550 13567
= 13075 13
= 13074 1
* 5 13090
* 17 13093
= 13572 1
+ 5 13440
spec 10485 13440 10486
* 5 1178
+ 11146 13576
* 17 4732
+ 11149 13578
= 13579 1
+ 5 13576
+ 17 13578
= 13582 25
= 13578 1
* 64 17
spec 12067 17 12068
* 59 17
* 69 112
= 13588 1030
refl 13587
law 13590
subst 13589 59 64 13173 13591
= 1 13588
spec 84 17 13178
subst 13593 13587 13576 13594 13591
subst 13584 13587 13585 13592 13595
subst 13584 13585 13440 13586 13596
refl 13581
law 13598
subst 13583 13576 13440 13597 13599
+ 1 13578
= 13579 13601
refl 13577
law 13603
subst 13602 11146 5 5376 13604
subst 13580 13581 13574 13600 13605
spec 11178 1178 11179
subst 13573 13577 13574 13606 13607
subst 13573 13574 13441 13575 13608
= 13074 70
refl 475
law 13611
subst 13610 474 13090 13316 13612
subst 13570 13571 13441 13609 13613
refl 476
law 13615
subst 13569 475 13441 13614 13616
subst 13534 13535 13442 13568 13617
refl 477
law 13619
subst 13533 476 13442 13618 13620
subst 13439 13443 13083 13532 13621
refl 478
law 13623
subst 13438 477 13083 13622 13624
subst 13078 13420 13357 13437 13625
subst 13078 13357 13084 13419 13626
subst 13078 13084 480 13356 13627
gen 13628
gen 13629
gen 13630
mp 484 13072 13631
intro 13632
* 7787 5
* 8409 1
s 13635
= 13634 13636
imp 13637 89
all 13638
imp 13639 89
imp 13640 89
all 13641
imp 13642 89
= 58 267
imp 13644 89
all 13645
spec 9187 193 1640
spec 308 1 1640
mp 308 13647 13648
= 113 127
imp 13650 89
all 13651
imp 13652 89
imp 707 186
imp 9042 13654
spec 12728 17 12729
spec 13655 112 13656
+ 193 5
= 13658 17
spec 493 5 1640
+ 6 17
= 13661 1
+ 51 13
+ 168 5
= 1 13664
= 13664 1
+ 5638 5
= 13667 1
+ 51 18
= 13669 304
refl 12582
law 13671
subst 13670 8 13 11352 13672
+ 5638 1
+ 51 25
= 13674 13675
spec 13128 5 13129
spec 13676 1 13677
subst 13668 12582 13663 13673 13678
= 13664 13
= 168 1
+ 5 51
spec 10485 51 10486
= 1 5666
= 5666 1
+ 5 0
s 13686
= 5674 193
add0 5
law 13689
refl 13687
law 13691
subst 13688 13686 5 13690 13692
addS 5 0
law 13694
subst 13685 13687 6 13693 13695
refl 13682
law 13697
subst 13684 13682 6 13696 13698
subst 13681 13682 11310 13683 13699
refl 7
law 13701
subst 13680 6 11310 13700 13702
subst 13666 13126 13663 13679 13703
subst 13665 7 13663 13704 13702
+ 304 5
spec 13128 1 13129
spec 13127 5 13707
= 13661 42
= 6 1
+ 1 51
spec 15 1 1640
spec 14 51 13712
= 1 13682
= 13682 1
+ 1 0
s 13716
= 13687 193
add0 1
law 13719
refl 13717
law 13721
subst 13718 13716 1 13720 13722
addS 1 0
law 13724
subst 13715 13717 193 13723 13725
refl 13711
law 13727
subst 13714 13711 193 13726 13728
subst 13710 13711 304 13713 13729
refl 13658
law 13731
subst 13709 193 304 13730 13732
subst 13662 13706 13663 13708 13733
subst 13662 13663 7 13705 13734
subst 13662 7 17 1640 13735
mp 13659 13660 13736
intro 13737
mp 495 13657 13738
mp 13653 13739 1640
mp 10507 13649 13740
* 9337 5
s 12995
= 13742 13743
imp 13744 89
all 13745
imp 13746 89
imp 13747 89
all 13748
imp 13749 89
* 7787 1
* 7786 7786
* 7786 13752
s 13753
= 13751 13754
imp 13755 89
all 13756
= 304 7786
imp 13758 89
all 13759
imp 13760 89
spec 419 452 1640
= 304 640
imp 13763 89
all 13764
imp 13765 89
imp 317 13766
imp 10669 13767
spec 324 168 1640
spec 13768 267 13769
mp 10665 13770 10700
mp 9234 13771 1640
mp 13761 13762 13772
* 635 762
s 13774
* 13775 5
s 12980
= 13776 13777
imp 13778 89
all 13779
imp 13780 89
imp 13781 89
all 13782
imp 13783 89
* 633 17
* 633 9336
* 13785 13786
+ 13787 5
* 9337 13788
= 13789 13743
imp 13790 89
all 13791
imp 13792 89
* 371 7786
* 2871 13794
+ 13795 1
spec 13782 13796 1640
* 7787 13796
* 8409 13795
s 13799
= 13798 13800
spec 13791 13795 1640
= 13789 1
* 7787 13795
+ 13804 13751
* 9337 13787
+ 13806 13742
= 13807 1
+ 13804 13754
* 9336 9336
* 9336 13810
s 13811
+ 13806 13812
= 13813 1
* 585 13795
s 13815
+ 13804 13816
* 8347 13787
s 13818
+ 13806 13819
= 13820 1
+ 7787 585
* 13822 13795
s 13823
+ 9337 8347
* 13825 13787
s 13826
* 1 13787
s 13828
= 13827 13829
= 1 8438
= 8438 1
+ 371 168
* 13833 584
s 13834
+ 633 371
* 13836 591
s 13837
= 13838 1
+ 7786 585
s 13840
= 1 13825
+ 9337 1
+ 9336 1
s 13844
= 13843 13845
spec 11 7786 1640
spec 13846 585 13847
refl 13822
law 13849
subst 13842 13822 13841 13848 13850
= 13838 193
* 13836 1
+ 643 376
= 13853 13854
+ 635 5
* 13856 1
+ 9935 59
= 13857 13858
all 13859
spec 80 371 1640
spec 13860 168 13861
spec 13855 584 13862
refl 13835
law 13864
subst 13852 13834 13840 13863 13865
subst 13839 13841 13822 13851 13866
s 2938
= 8438 13868
+ 371 17
s 13870
= 1 13836
addS 371 17
law 13873
refl 13833
law 13875
subst 13872 13833 13871 13874 13876
= 635 193
+ 633 112
= 1 13879
refl 13870
law 13881
subst 13880 13870 127 1640 13882
refl 633
law 13884
subst 13878 127 13870 13883 13885
subst 11321 13871 13833 13877 13886
refl 8409
law 13888
subst 13869 633 13833 13887 13889
subst 13832 13835 13822 13867 13890
subst 13831 8409 13822 13891 13889
refl 13824
law 13893
subst 13830 13822 8409 13892 13894
+ 13804 13815
s 13896
+ 13806 13818
s 13898
= 13899 193
= 1 13826
* 13825 1
* 9337 1
* 8347 1
+ 13903 13904
= 13902 13905
+ 13775 5
* 13907 1
* 13775 1
+ 13909 59
= 13908 13910
all 13911
spec 80 7787 1640
spec 13912 585 13913
spec 13906 13795 13914
refl 13823
law 13916
subst 13901 13823 13896 13915 13917
refl 13897
law 13919
subst 13900 13896 13823 13918 13920
addS 13804 13815
law 13922
subst 13821 13897 13824 13921 13923
subst 13821 13824 13800 13895 13924
+ 13806 193
= 13813 13926
= 1 13818
= 13818 1
* 168 2871
* 584 13794
* 13930 13931
* 591 13786
* 1 13933
= 13934 13811
* 371 13785
= 1 13936
= 13936 1
* 168 5
* 371 13939
* 371 17
* 633 13941
= 13942 643
refl 13940
law 13944
subst 13943 13939 584 1640 13945
+ 13444 4732
+ 2681 13947
+ 5 13948
= 1 13942
= 13942 1
+ 5 2681
* 5640 13952
* 5696 11759
= 13954 1
+ 13952 13947
+ 11759 1
+ 17 13145
= 13957 13958
spec 11053 2681 11054
spec 13959 13947 13960
* 51 13952
* 112 13952
+ 13962 13963
* 51 11759
* 127 11759
+ 13965 13966
= 13967 1
+ 13952 13963
+ 11759 13966
= 13970 13957
= 13966 1
+ 4732 13444
+ 1 4716
= 13113 13974
spec 15 4732 1640
spec 13975 13444 13976
* 112 2681
+ 148 13978
* 127 2689
+ 146 13980
= 13981 1
+ 4732 13978
+ 4716 13980
= 13984 13113
= 13980 1
* 5 421
* 17 1713
= 13988 70
refl 13987
law 13990
subst 13989 421 2689 12154 13991
* 4732 17
spec 4736 17 4742
* 148 17
* 146 112
= 13996 1030
refl 13995
law 13998
subst 13997 148 4732 4748 13999
= 1 13996
spec 4754 17 4761
subst 14001 13995 13978 14002 13999
subst 13986 13995 13993 14000 14003
subst 13986 13993 13987 13994 14004
subst 13986 13987 13444 13992 14005
refl 13983
law 14007
subst 13985 13978 13444 14006 14008
+ 1 13980
= 13981 14010
refl 13979
law 14012
subst 14011 148 4732 4748 14013
subst 13982 13983 13973 14009 14014
* 127 25
+ 146 1097
= 14016 14017
* 267 8
+ 4755 1191
= 14019 14020
all 14021
spec 74 112 1640
spec 14022 5 14023
spec 14018 2681 14024
subst 13972 13979 13973 14015 14025
subst 13972 13973 13947 13977 14026
refl 13969
law 14028
subst 13971 13963 13947 14027 14029
+ 1 13966
= 13967 14031
= 13965 1
* 51 2681
+ 233 14034
+ 6848 12526
= 14036 1
+ 5 14034
+ 17 12526
= 14039 25
spec 56 2681 1640
refl 14038
law 14042
subst 14040 14034 2681 14041 14043
+ 1 12526
= 14036 14045
refl 14035
law 14047
subst 14046 233 5 12540 14048
subst 14037 14038 13952 14044 14049
spec 12547 2681 12553
subst 14033 14035 13952 14050 14051
refl 13964
law 14053
subst 14032 13962 13952 14052 14054
subst 13968 13969 13956 14030 14055
spec 12647 13952 12648
subst 13955 13964 13956 14056 14057
subst 13955 13956 13949 13961 14058
* 5640 13939
* 5696 13941
= 14061 12645
= 13941 1
* 5638 5
* 5640 17
= 14065 1
+ 233 69
+ 6848 421
= 14068 1
+ 5 69
+ 17 421
= 14071 25
refl 14070
law 14073
subst 14072 69 2681 2685 14074
= 14068 13469
refl 14067
law 14077
subst 14076 233 5 12540 14078
subst 14069 14070 13952 14075 14079
= 12627 12630
spec 11314 17 11315
spec 14081 5 14082
subst 14066 14067 13952 14080 14083
= 13941 1178
refl 13939
law 14086
subst 14085 168 5638 5686 14087
subst 14063 14064 13952 14084 14088
refl 14060
law 14090
subst 14062 13939 13952 14089 14091
* 1 13941
= 13942 14093
subst 14094 371 5640 12128 13945
subst 13951 14060 13953 14092 14095
subst 13951 13953 13949 14059 14096
subst 13950 13940 13949 14097 13945
+ 5 4732
* 5638 14099
+ 17 4716
* 5640 14101
= 14102 1
+ 2681 13444
+ 14099 14104
+ 2689 13542
+ 14101 14106
= 14107 1
+ 4732 14104
+ 5 14109
+ 4716 14106
+ 17 14111
= 14112 25
= 14111 1
+ 2681 13973
+ 4716 13542
+ 2689 14116
= 14117 13145
refl 14115
law 14119
subst 14118 13973 13947 13977 14120
+ 4716 13145
+ 2689 13113
= 14122 14123
+ 869 8
+ 869 1
+ 5 14126
= 14125 14127
all 14128
spec 34 4732 1640
spec 14129 2681 14130
spec 14124 13444 14131
subst 14114 14115 13948 14121 14132
refl 14110
law 14134
subst 14113 14109 13948 14133 14135
+ 14101 1
+ 17 13113
= 14137 14138
spec 11053 4732 11054
spec 14139 14104 14140
subst 14108 14110 13949 14136 14141
* 51 14099
* 17 14099
+ 14143 14144
* 51 14101
* 112 14101
+ 14146 14147
= 14148 1
+ 14099 14144
+ 14101 14147
= 14151 14137
= 14147 1
+ 69 13578
* 112 4716
+ 421 14155
= 14156 1
+ 2681 13578
+ 2689 14155
= 14159 13145
= 14155 1
* 2681 112
spec 13212 112 13213
* 421 127
= 14164 2202
refl 13588
law 14166
subst 14165 69 2681 2685 14167
= 1 14164
spec 13486 112 13487
subst 14169 13588 13578 14170 14167
subst 14161 13588 14162 14168 14171
subst 14161 14162 13444 14163 14172
refl 14158
law 14174
subst 14160 13578 13444 14173 14175
+ 1 14155
= 14156 14177
refl 14154
law 14179
subst 14178 69 2681 2685 14180
subst 14157 14158 14104 14176 14181
* 112 25
+ 421 326
= 14183 14184
spec 11967 5 11968
spec 14185 4732 14186
subst 14153 14154 14104 14182 14187
refl 14150
law 14189
subst 14152 14144 14104 14188 14190
+ 1 14147
= 14148 14192
= 14146 1
+ 233 13248
* 51 4716
+ 6848 14196
= 14197 1
+ 5 13248
+ 17 14196
= 14200 25
spec 56 4732 1640
refl 14199
law 14203
subst 14201 13248 4732 14202 14204
+ 1 14196
= 14197 14206
refl 14195
law 14208
subst 14207 233 5 12540 14209
subst 14198 14199 14099 14205 14210
spec 12547 4732 12553
subst 14194 14195 14099 14211 14212
refl 14145
law 14214
subst 14193 14143 14099 14213 14215
subst 14149 14150 14105 14191 14216
spec 14081 14099 14082
subst 14103 14145 14105 14217 14218
subst 14103 14105 13949 14142 14219
* 5638 2871
* 5640 13785
= 14222 12627
= 13785 1
* 5640 5
* 5696 17
= 14226 1
+ 233 148
+ 6848 146
= 14229 1
+ 5 148
+ 17 146
= 14232 25
refl 14231
law 14234
subst 14233 148 4732 4748 14235
+ 1 146
= 14229 14237
refl 14228
law 14239
subst 14238 233 5 12540 14240
subst 14230 14231 14099 14236 14241
spec 12647 5 12648
subst 14227 14228 14099 14242 14243
= 13785 1178
refl 2871
law 14246
subst 14245 371 5640 12128 14247
subst 14224 14225 14099 14244 14248
refl 14221
law 14250
subst 14223 2871 14099 14249 14251
* 1 13785
= 13936 14253
refl 13930
law 14255
subst 14254 168 5638 5686 14256
subst 13938 14221 14100 14252 14257
subst 13938 14100 13949 14220 14258
subst 13938 13949 13940 14098 14259
subst 13938 13940 7786 13946 14260
subst 13937 13930 7786 14261 14256
* 9336 1
= 14263 13811
= 1 13933
= 13933 1
* 584 371
* 14267 7786
* 591 633
* 14269 9336
* 1 9336
= 14270 14271
= 1693 2938
spec 66 584 1640
spec 14273 371 14274
refl 14268
law 14276
subst 14272 14267 7786 14275 14277
= 1 14270
* 14269 1
* 591 643
= 14280 14281
* 762 5
* 14283 1
* 762 59
= 14284 14285
all 14286
spec 86 584 1640
spec 14287 371 14288
spec 14282 7786 14289
subst 14279 14268 13931 14290 14277
subst 14266 14268 13752 14278 14291
refl 13931
law 14293
subst 14265 13931 13752 14292 14294
refl 13753
law 14296
subst 14264 13752 13931 14295 14297
subst 13935 7786 13930 14262 14298
* 13785 1
* 8347 14300
* 13936 1693
= 14301 14302
* 8393 59
* 640 1872
= 14304 14305
all 14306
* 6762 59
* 1003 70
= 14308 14309
all 14310
all 14311
spec 427 168 1640
spec 14312 584 14313
spec 14307 2871 14314
spec 14303 13794 14315
subst 13929 13932 13753 14299 14316
refl 13815
law 14318
subst 13928 13815 13753 14317 14319
refl 13809
law 14321
subst 13927 13753 13815 14320 14322
subst 13814 13817 13800 13925 14323
+ 13806 1
= 13807 14325
refl 13805
law 14327
subst 14326 13751 13754 1640 14328
subst 13808 13809 13800 14324 14329
+ 13787 1
* 9337 14331
+ 13806 13903
= 14332 14333
* 13775 8
+ 13776 13909
= 14335 14336
all 14337
spec 74 7787 1640
spec 14338 13795 14339
spec 14334 1 14340
subst 13803 13805 13800 14330 14341
mp 13801 13802 14342
intro 14343
mp 13793 13797 14344
intro 14345
mp 13784 1640 14346
intro 14347
gen 14348
mp 13757 13773 14349
intro 14350
dne 14351
mp 13750 1640 14352
intro 14353
gen 14354
mp 13646 13741 14355
intro 14356
dne 14357
mp 13643 1640 14358
intro 14359
gen 14360
mp 450 1640 14361
intro 14362
dne 14363
intro 14364
intro 14365
intro 14366
intro 14367
gen 14368
gen 14369
gen 14370
gen 14371
mp 473 13633 14372
intro 14373
* 1713 69
= 14375 1
* 112 83
* 112 69
* 127 14378
= 14379 1
* 112 12066
* 146 148
= 1 14382
spec 4754 70 4761
refl 423
law 14385
subst 14383 423 14381 14384 14386
= 14379 1097
= 14378 1
* 17 148
= 1 14390
= 14390 1
= 14390 70
refl 12066
law 14394
subst 14393 70 1178 13198 14395
subst 14392 13576 13440 13597 14396
subst 14391 12066 13440 14397 14395
* 17 64
= 13978 1
* 1 69
= 13987 59
refl 14401
law 14403
subst 14402 69 2681 2685 14404
* 1178 5
spec 13192 5 13193
* 70 5
= 13995 1178
refl 14408
law 14410
subst 14409 70 1178 13198 14411
= 1 13995
spec 4739 5 13203
subst 14413 14408 14399 14414 14411
subst 14400 14408 14406 14412 14415
subst 14400 14406 14401 14407 14416
subst 14400 14401 13440 14405 14417
= 14378 326
refl 83
law 14420
subst 14419 59 64 13173 14421
subst 14389 14399 13440 14418 14422
subst 14389 13440 12066 14398 14423
refl 14377
law 14425
subst 14388 83 12066 14424 14426
subst 14380 14381 423 14387 14427
spec 12462 59 12463
subst 14376 14377 423 14428 14429
gen 14430
gen 14431
gen 14432
gen 14433
mp 428 14374 14434
intro 14435
spec 410 1 1640
mp 317 14437 1640
* 168 1
* 17 13079
s 14440
= 14439 14441
imp 14442 89
all 14443
imp 14444 89
s 59
* 6 14446
= 14447 414
spec 14443 14446 1640
s 64
* 193 14450
* 1 1
* 1 14452
s 14453
= 14451 14454
subst 2161 5 193 1640 2542
* 6 5
s 14457
* 8027 14458
= 14459 1
+ 14452 14453
+ 14452 14461
+ 14452 14462
+ 1 14463
+ 1 14464
+ 1 14465
+ 51 14466
+ 51 14467
* 193 193
* 193 14469
s 14470
* 6 6
* 6 14472
s 14473
= 1 14474
= 14474 1
+ 14467 51
+ 412 413
+ 412 14478
+ 412 14479
+ 5 14480
+ 5 14481
+ 5 14482
+ 51 14483
+ 14484 51
= 14485 1
+ 14466 51
+ 51 14487
+ 14483 51
+ 51 14489
= 14490 304
= 14489 1
+ 51 14465
+ 1 14493
spec 12583 14465 12585
+ 14465 51
+ 1 14496
+ 14482 51
+ 5 14498
= 14499 8
= 14498 1
+ 51 14464
+ 1 14502
spec 12583 14464 12585
+ 14464 51
+ 1 14505
+ 14481 51
+ 5 14507
= 14508 8
= 14507 1
+ 51 14463
+ 1 14511
spec 12583 14463 12585
+ 14463 51
+ 1 14514
+ 14480 51
+ 5 14516
= 14517 8
= 14516 1
+ 51 14462
+ 14452 14520
+ 412 304
+ 412 1
+ 51 14523
= 14522 14524
+ 13079 8
+ 13079 1
+ 5 14527
= 14526 14528
all 14529
spec 34 14452 1640
spec 14530 51 14531
spec 14525 14462 14532
+ 14462 51
+ 14452 14534
+ 14479 51
+ 412 14536
= 14537 14523
= 14536 1
+ 51 14461
+ 14452 14540
spec 14525 14461 14532
+ 14461 51
+ 14452 14543
+ 14478 51
+ 412 14545
= 14546 14523
= 14545 1
+ 51 14453
+ 14452 14549
spec 14525 14453 14532
+ 14453 51
+ 14452 14552
+ 413 51
+ 412 14554
= 14555 14523
+ 413 1
+ 1 413
= 14557 14558
spec 15 14453 1640
spec 14559 51 14560
refl 14553
law 14562
subst 14556 14552 14549 14561 14563
+ 14478 1
+ 412 14557
= 14565 14566
+ 13079 5
+ 14568 1
= 14569 14526
all 14570
spec 23 14452 1640
spec 14571 14453 14572
spec 14567 51 14573
subst 14548 14553 14550 14564 14574
subst 14548 14550 14540 14551 14575
refl 14544
law 14577
subst 14547 14543 14540 14576 14578
+ 14479 1
+ 412 14565
= 14580 14581
spec 14571 14461 14572
spec 14582 51 14583
subst 14539 14544 14541 14579 14584
subst 14539 14541 14520 14542 14585
refl 14535
law 14587
subst 14538 14534 14520 14586 14588
+ 14480 1
+ 412 14580
= 14590 14591
spec 14571 14462 14572
spec 14592 51 14593
subst 14519 14535 14521 14589 14594
subst 14519 14521 14511 14533 14595
refl 14515
law 14597
subst 14518 14514 14511 14596 14598
+ 14481 1
+ 5 14590
= 14600 14601
spec 22 14463 11095
spec 14602 51 14603
subst 14510 14515 14512 14599 14604
subst 14510 14512 14502 14513 14605
refl 14506
law 14607
subst 14509 14505 14502 14606 14608
+ 14482 1
+ 5 14600
= 14610 14611
spec 22 14464 11095
spec 14612 51 14613
subst 14501 14506 14503 14609 14614
subst 14501 14503 14493 14504 14615
refl 14497
law 14617
subst 14500 14496 14493 14616 14618
+ 14483 1
+ 5 14610
= 14620 14621
spec 22 14465 11095
spec 14622 51 14623
subst 14492 14497 14494 14619 14624
subst 14492 14494 14467 14495 14625
refl 14488
law 14627
subst 14491 14487 14467 14626 14628
+ 14484 1
+ 51 14620
= 14630 14631
spec 13128 14466 13129
spec 14632 51 14633
subst 14486 14488 14468 14629 14634
s 14467
= 1 14485
+ 14467 0
s 14638
+ 14484 0
s 14640
= 14641 193
add0 14467
law 14643
refl 14639
law 14645
subst 14642 14638 14467 14644 14646
addS 14467 0
law 14648
subst 14486 14639 14636 14647 14649
refl 14477
law 14651
subst 14637 14477 14636 14650 14652
= 14474 193
= 14473 1
+ 1 14452
+ 1 14656
+ 51 14657
* 304 14658
+ 5 412
+ 5 14660
+ 51 14661
* 11310 14662
= 14663 1
+ 1 14462
+ 14658 14665
+ 5 14479
+ 14662 14667
= 14668 1
+ 14657 14665
+ 51 14670
+ 14661 14667
+ 51 14672
= 14673 304
= 14672 1
+ 14656 14665
+ 1 14676
+ 14660 14667
+ 5 14678
= 14679 8
= 14678 1
+ 14452 14665
+ 1 14682
+ 412 14667
+ 5 14684
= 14685 8
+ 412 8
+ 5 14523
= 14687 14688
spec 14530 1 14531
spec 14689 14462 14690
refl 14683
law 14692
subst 14686 14682 14464 14691 14693
+ 14660 1
= 14695 14688
spec 22 14452 11095
spec 14696 14665 14697
subst 14681 14683 14465 14694 14698
refl 14677
law 14700
subst 14680 14676 14465 14699 14701
+ 14661 1
+ 5 14695
= 14703 14704
spec 22 14656 11095
spec 14705 14665 14706
subst 14675 14677 14466 14702 14707
refl 14671
law 14709
subst 14674 14670 14466 14708 14710
+ 14662 1
+ 51 14703
= 14712 14713
spec 13128 14657 13129
spec 14714 14665 14715
subst 14669 14671 14467 14711 14716
* 51 14658
* 1 14658
+ 14718 14719
* 51 14662
* 5 14662
+ 14721 14722
= 14723 1
+ 14658 14719
+ 14662 14722
= 14726 14712
= 14722 1
* 1 14657
+ 52 14729
* 5 14661
+ 11146 14731
= 14732 1
+ 1 14729
+ 5 14731
= 14735 8
= 14731 1
* 1 14656
+ 14452 14738
* 5 14660
+ 412 14740
= 14741 14523
* 5 8
+ 412 59
= 14743 14744
spec 73 1 11199
spec 14745 14452 14746
refl 14739
law 14748
subst 14742 14738 14461 14747 14749
spec 14745 14656 14746
subst 14737 14739 14462 14750 14751
refl 14734
law 14753
subst 14736 14729 14462 14752 14754
+ 1 14731
= 14732 14756
refl 14730
law 14758
subst 14757 52 1 11207 14759
subst 14733 14734 14665 14755 14760
spec 11214 14657 11215
subst 14728 14730 14665 14761 14762
refl 14725
law 14764
subst 14727 14719 14665 14763 14765
+ 1 14722
= 14723 14767
= 14721 1
* 51 14657
+ 13245 14770
* 51 14661
+ 13245 14772
= 14773 1
+ 51 14770
+ 51 14772
= 14776 304
= 14772 1
* 51 14656
+ 55 14779
* 51 14660
+ 233 14781
= 14782 1
+ 1 14779
+ 5 14781
= 14785 8
= 14781 1
* 51 14452
+ 55 14788
* 51 412
+ 233 14790
= 14791 1
+ 1 14788
+ 5 14790
= 14794 8
spec 56 14452 1640
refl 14793
law 14797
subst 14795 14788 14452 14796 14798
+ 1 14790
= 14791 14800
refl 14789
law 14802
subst 14801 55 1 11685 14803
subst 14792 14793 14656 14799 14804
spec 12551 1 12552
spec 12550 14452 14806
subst 14787 14789 14656 14805 14807
refl 14784
law 14809
subst 14786 14779 14656 14808 14810
+ 1 14781
= 14782 14812
refl 14780
law 14814
subst 14813 55 1 11685 14815
subst 14783 14784 14657 14811 14816
spec 12550 14656 14806
subst 14778 14780 14657 14817 14818
refl 14775
law 14820
subst 14777 14770 14657 14819 14821
+ 1 14772
= 14773 14823
refl 14771
law 14825
subst 14824 13245 51 13260 14826
subst 14774 14775 14658 14822 14827
spec 13267 14657 13268
subst 14769 14771 14658 14828 14829
refl 14720
law 14831
subst 14768 14718 14658 14830 14832
subst 14724 14725 14666 14766 14833
spec 11314 1 11315
spec 11313 14658 14835
subst 14664 14720 14666 14834 14836
subst 14664 14666 14467 14717 14837
* 304 14469
* 11310 14472
= 14840 11311
= 14472 1
* 304 304
* 11310 11310
= 14844 1
+ 304 14656
spec 13127 14656 13707
* 1 304
+ 13265 14848
* 51 11310
* 5 11310
+ 14850 14851
= 14852 1
+ 304 14848
+ 11310 14851
= 14855 13126
= 14851 1
+ 52 14452
+ 11146 412
+ 1 412
= 14859 14860
refl 14858
law 14862
subst 14861 52 1 11207 14863
spec 11214 1 11215
subst 14857 14858 14656 14864 14865
refl 14854
law 14867
subst 14856 14848 14656 14866 14868
+ 1 14851
= 14852 14870
= 14850 1
+ 13245 233
= 14873 1
+ 51 55
+ 51 233
= 14876 304
refl 14875
law 14878
subst 14877 55 1 11685 14879
+ 1 233
= 14873 14881
refl 13266
law 14883
subst 14882 13245 51 13260 14884
subst 14874 14875 304 14880 14885
spec 13267 1 13268
subst 14872 13266 304 14886 14887
refl 14849
law 14889
subst 14871 13265 304 14888 14890
subst 14853 14854 14846 14869 14891
spec 11313 304 14835
subst 14845 14849 14846 14892 14893
subst 14845 14846 14658 14847 14894
* 304 193
* 11310 6
= 14897 11311
refl 14896
law 14899
subst 14898 193 304 13730 14900
* 1 6
= 14472 14902
refl 14469
law 14904
subst 14903 193 304 13730 14905
subst 14842 14896 14843 14901 14906
subst 14842 14843 14658 14895 14907
refl 14839
law 14909
subst 14841 14469 14658 14908 14910
* 1 14472
= 14473 14912
refl 14470
law 14914
subst 14913 193 304 13730 14915
subst 14655 14839 14659 14911 14916
subst 14655 14659 14467 14838 14917
refl 14471
law 14919
subst 14654 14470 14467 14918 14920
subst 14476 14636 14477 14653 14921
subst 14476 14477 14468 14635 14922
subst 14475 14471 14468 14923 14920
+ 51 304
+ 51 14656
* 14925 14926
+ 51 11310
+ 51 14660
* 14928 14929
= 14930 1
+ 1 14665
+ 51 14932
+ 14926 14933
+ 5 14667
+ 51 14935
+ 14929 14936
= 14937 1
+ 14656 14933
+ 51 14939
+ 14660 14936
+ 51 14941
= 14942 304
= 14941 1
+ 14452 14933
+ 1 14945
+ 412 14936
+ 5 14947
= 14948 8
= 14947 1
+ 14452 14932
+ 51 14951
+ 412 14935
+ 51 14953
= 14954 304
= 14953 1
spec 14689 14665 14690
subst 14956 14683 14465 14694 14957
refl 14952
law 14959
subst 14955 14951 14465 14958 14960
spec 14525 14932 14532
subst 14950 14952 14493 14961 14962
refl 14946
law 14964
subst 14949 14945 14493 14963 14965
spec 14696 14933 14697
subst 14944 14946 14494 14966 14967
subst 14944 14494 14467 14495 14968
refl 14940
law 14970
subst 14943 14939 14467 14969 14971
+ 14929 1
+ 51 14695
= 14973 14974
spec 13128 14656 13129
spec 14975 14933 14976
subst 14938 14940 14468 14972 14977
* 51 14926
* 304 14926
+ 14979 14980
* 51 14929
* 11310 14929
+ 14982 14983
= 14984 1
+ 14926 14980
+ 14929 14983
= 14987 14973
= 14983 1
+ 1 14461
+ 14926 14990
+ 5 14478
+ 14929 14992
= 14993 1
+ 14656 14990
+ 51 14995
+ 14660 14992
+ 51 14997
= 14998 304
= 14997 1
+ 14452 14990
+ 1 15001
+ 412 14992
+ 5 15003
= 15004 8
spec 14689 14461 14690
refl 15002
law 15007
subst 15005 15001 14665 15006 15008
spec 14696 14990 14697
subst 15000 15002 14932 15009 15010
refl 14996
law 15012
subst 14999 14995 14932 15011 15013
spec 14975 14990 14976
subst 14994 14996 14933 15014 15015
* 1 14926
+ 14979 15017
* 5 14929
+ 14982 15019
= 15020 1
+ 14926 15017
+ 14929 15019
= 15023 14973
= 15019 1
+ 52 14738
+ 11146 14740
= 15027 1
+ 1 14738
+ 5 14740
= 15030 8
refl 15029
law 15032
subst 15031 14738 14461 14747 15033
+ 1 14740
= 15027 15035
refl 15026
law 15037
subst 15036 52 1 11207 15038
subst 15028 15029 14990 15034 15039
spec 11214 14656 11215
subst 15025 15026 14990 15040 15041
refl 15022
law 15043
subst 15024 15017 14990 15042 15044
+ 1 15019
= 15020 15046
= 14982 1
+ 13245 14779
+ 13245 14781
= 15050 1
+ 51 14779
+ 51 14781
= 15053 304
refl 15052
law 15055
subst 15054 14779 14656 14808 15056
= 15050 14812
refl 15049
law 15059
subst 15058 13245 51 13260 15060
subst 15051 15052 14926 15057 15061
spec 13267 14656 13268
subst 15048 15049 14926 15062 15063
refl 15018
law 15065
subst 15047 14979 14926 15064 15066
subst 15021 15022 14991 15045 15067
spec 11313 14926 14835
subst 14989 15018 14991 15068 15069
subst 14989 14991 14933 15016 15070
refl 14986
law 15072
subst 14988 14980 14933 15071 15073
+ 1 14983
= 14984 15075
refl 14981
law 15077
subst 15076 14979 14926 15064 15078
subst 14985 14986 14934 15074 15079
* 14928 1
+ 55 11311
= 15081 15082
spec 11314 304 11315
spec 15083 14926 15084
subst 14931 14981 14934 15080 15085
subst 14931 14934 14468 14978 15086
* 193 1
s 15088
* 14925 15089
* 14928 14458
= 15091 15081
= 14458 1
+ 14656 51
+ 14660 51
= 15095 1
+ 51 14452
+ 1 15097
spec 12583 14452 12585
+ 14452 51
+ 1 15100
+ 412 51
+ 5 15102
= 15103 8
= 14523 14860
spec 15 14452 1640
spec 15105 51 15106
refl 15101
law 15108
subst 15104 15100 15097 15107 15109
spec 14696 51 14697
subst 15096 15101 15098 15110 15111
subst 15096 15098 14926 15099 15112
s 14656
= 1 15095
+ 14656 0
s 15116
+ 14660 0
s 15118
= 15119 193
add0 14656
law 15121
refl 15117
law 15123
subst 15120 15116 14656 15122 15124
addS 14656 0
law 15126
subst 15096 15117 15114 15125 15127
refl 15094
law 15129
subst 15115 15094 15114 15128 15130
= 14458 193
= 14457 1
* 304 1
* 11310 5
= 15135 1
+ 55 14452
+ 233 412
= 15138 14860
refl 15137
law 15140
subst 15139 55 1 11685 15141
spec 11313 1 14835
subst 15136 15137 14656 15142 15143
= 14457 64
refl 15088
law 15146
subst 15145 193 304 13730 15147
subst 15133 15134 14656 15144 15148
refl 15089
law 15150
subst 15132 15088 14656 15149 15151
subst 15093 15114 15094 15131 15152
subst 15093 15094 14926 15113 15153
refl 15090
law 15155
subst 15092 15089 14926 15154 15156
* 1 14458
= 14459 15158
s 193
= 8027 1
+ 304 51
+ 11310 51
= 15163 1
+ 51 13711
+ 51 13682
= 15166 304
refl 15165
law 15168
subst 15167 13711 304 13713 15169
spec 13127 51 13707
subst 15164 15165 14925 15170 15171
s 304
= 1 15163
+ 304 0
s 15175
+ 11310 0
s 15177
= 15178 193
add0 304
law 15180
refl 15176
law 15182
subst 15179 15175 304 15181 15183
addS 304 0
law 15185
subst 15164 15176 15173 15184 15186
refl 15162
law 15188
subst 15174 15162 15173 15187 15189
= 8027 193
refl 15160
law 15192
subst 15191 193 304 13730 15193
subst 15161 15173 15162 15190 15194
subst 15161 15162 14925 15172 15195
* 15160 15089
refl 15197
law 15198
subst 15159 15160 14925 15196 15199
subst 14460 15090 14927 15157 15200
subst 14460 14927 14468 15087 15201
subst 14460 14468 14471 14924 15202
subst 14455 193 5 14456 15203
mp 14448 14449 15204
intro 15205
mp 14445 1640 15206
intro 15207
gen 15208
mp 196 14438 15209
intro 15210
dne 15211
intro 15212
gen 15213
mp 420 14436 15214
intro 15215
mp 317 2581 1640
mp 2577 15217 2654
intro 15218
mp 192 2576 15219
intro 15220
gen 15221
mp 411 15216 15222
intro 15223
imp 398 89
all 15225
= 9730 17
imp 15227 89
all 15228
imp 15229 89
imp 15230 89
imp 688 15231
imp 15232 89
imp 15233 89
all 15234
imp 15235 89
* 193 5
spec 388 15237 1640
spec 15236 17 15238
imp 696 89
all 15240
imp 15241 89
spec 15240 1 1640
imp 9737 696
* 453 1
+ 15245 5
= 15246 584
imp 15247 89
all 15248
imp 15249 89
imp 15250 89
imp 7511 15251
imp 15252 89
imp 15253 7520
all 15254
= 391 591
imp 15256 89
all 15257
imp 15258 89
imp 15259 89
imp 257 15260
imp 15261 89
= 591 259
imp 15263 89
all 15264
imp 15265 89
imp 15266 89
imp 257 15267
imp 15268 89
imp 15262 15269
all 15270
all 15271
spec 402 112 1640
spec 15272 17 15273
spec 15255 5 15274
spec 15244 1 15275
mp 398 15276 1640
mp 266 15243 15277
intro 15278
mp 15242 1640 15279
intro 15280
gen 15281
mp 15226 15239 15282
intro 15283
dne 15284
gen 15285
gen 15286
gen 15287
mp 409 15224 15288
intro 15289
mp 397 1640 9876
intro 15291
dne 15292
mp 257 1640 15293
mp 395 1640 1640
intro 15295
intro 15296
mp 397 1640 15297
intro 15298
dne 15299
spec 536 1 1640
= 1 9889
subst 15302 391 127 1640 9897
subst 4094 391 259 9898 15303
mp 260 15301 15304
intro 15305
mp 538 1640 15306
intro 15307
gen 15308
mp 394 15300 15309
intro 15310
dne 15311
mp 263 15294 15312
intro 15313
intro 15314
gen 15315
gen 15316
gen 15317
gen 15318
mp 403 15290 15319
intro 15320
= 377 168
imp 15322 89
all 15323
imp 15324 89
imp 15325 89
imp 375 15326
imp 15327 89
imp 15328 89
all 15329
imp 15330 89
imp 387 15331
all 15332
= 7 168
imp 15334 89
all 15335
imp 15336 89
+ 14439 5
= 15338 0
imp 15339 89
all 15340
imp 15341 89
imp 15342 89
imp 15337 15343
imp 15344 89
imp 15345 89
all 15346
imp 15347 89
ind 387
+ 58 0
= 15350 0
imp 15351 89
all 15352
imp 15353 89
imp 15354 89
imp 308 15355
imp 15356 89
spec 15346 0 1640
mp 308 1640 13648
* 193 0
+ 15360 0
= 15361 0
spec 15352 0 1640
* 6 0
+ 15364 0
= 15365 1
mul0 193
law 15367
add0 15360
law 15369
subst 15366 15360 0 15368 15370
mp 15362 15363 15371
intro 15372
mp 15354 15359 15373
intro 15374
mp 15357 15358 15375
intro 15376
mp 15348 15349 15377
+ 643 5
= 15379 371
imp 15380 89
all 15381
imp 15382 89
imp 15383 89
imp 12751 15384
imp 15385 89
imp 15386 89
all 15387
imp 15388 89
mp 381 1640 1640
intro 15390
intro 15391
mp 383 1640 15392
intro 15393
dne 15394
+ 9935 5
= 15396 633
imp 15397 89
all 15398
imp 15399 89
imp 15400 89
imp 12838 15401
imp 15402 89
imp 15403 89
all 15404
imp 15405 89
= 6 371
imp 15407 89
= 7725 633
imp 15409 89
all 15410
imp 15411 89
+ 643 168
= 15413 371
imp 15414 89
all 15415
imp 15416 89
imp 15417 89
imp 15412 15418
imp 15419 89
spec 15404 6 1640
imp 13681 89
= 7730 5
imp 15423 89
all 15424
imp 15425 89
imp 15422 15426
imp 6959 15427
spec 210 6 1640
spec 15428 371 15429
mp 9063 15430 1640
mp 15408 15431 1640
mp 15412 1640 15432
+ 376 6
= 15434 168
spec 15415 1 1640
+ 640 168
= 15437 1
s 377
s 9919
= 15440 193
refl 15439
law 15442
subst 15441 377 17 1640 15443
addS 376 5
law 15445
subst 15438 15439 168 15444 15446
mp 15435 15436 15447
intro 15448
mp 15417 15433 15449
intro 15450
mp 15420 15421 15451
intro 15452
mp 15406 1640 15453
intro 15454
+ 643 0
= 15456 371
imp 15457 89
all 15458
imp 15459 89
imp 15460 89
imp 10669 15461
imp 15462 89
spec 15404 0 1640
spec 308 112 1640
mp 10669 1640 15465
* 371 193
+ 15467 0
= 15468 168
spec 15458 193 1640
+ 10362 0
= 15471 1
+ 376 371
= 10203 1
+ 64 1
+ 64 168
= 15475 15476
= 1 633
= 1 168
refl 6
law 15480
subst 15479 6 371 1640 15481
refl 371
law 15483
subst 15478 371 6 15482 15484
+ 58 6
refl 15486
law 15487
subst 15477 6 371 15485 15488
subst 15474 15434 168 15447 15489
mulS 371 1
law 15491
add0 15467
law 15493
subst 15472 15467 15473 15492 15494
subst 15472 15473 168 15490 15495
mp 15469 15470 15496
intro 15497
mp 15460 15466 15498
intro 15499
mp 15463 15464 15500
intro 15501
mp 15406 1640 15502
intro 15503
mp 15408 15455 15504
intro 15505
dne 15506
mp 15406 1640 15507
intro 15508
gen 15509
mp 380 15395 15510
intro 15511
dne 15512
intro 15513
mp 383 1640 10093
intro 15515
dne 15516
mp 375 15514 15517
mp 15389 1640 15518
intro 15519
gen 15520
mp 386 1640 15521
intro 15522
dne 15523
intro 15524
gen 15525
mp 15333 15378 15526
gen 15527
mp 389 15321 15528
intro 15529
= 8 371
imp 15531 89
all 15532
imp 15533 89
imp 15534 356
imp 317 15535
all 15536
imp 15537 360
imp 15538 89
imp 15539 89
imp 317 15540
imp 15541 89
imp 15542 89
all 15543
imp 15544 89
imp 368 15545
all 15546
imp 216 89
all 15548
imp 15549 89
imp 15550 356
imp 317 15551
all 15552
imp 15553 200
imp 15554 89
imp 15555 89
imp 317 15556
imp 15557 89
imp 15558 89
all 15559
imp 15560 89
ind 368
= 59 168
imp 15563 89
all 15564
imp 15565 89
imp 15550 15566
imp 317 15567
all 15568
imp 102 89
imp 15569 15570
imp 15571 89
imp 15572 89
imp 308 15573
imp 15574 89
spec 15559 193 1640
= 304 0
imp 15577 89
all 15578
imp 15579 89
spec 181 0 1640
imp 108 317
imp 313 15582
all 15583
spec 125 51 1640
spec 15584 1 15585
spec 15583 0 15586
mp 317 15587 1640
mp 15550 15588 1640
mp 15580 15581 15589
intro 15590
dne 15591
intro 15592
intro 15593
gen 15594
mp 15569 1640 15595
mp 102 15596 9712
intro 15597
mp 15572 15359 15598
intro 15599
mp 15575 15576 15600
intro 15601
mp 15561 15562 15602
= 8 633
imp 15604 89
all 15605
imp 15606 89
imp 15607 356
imp 317 15608
all 15609
imp 707 89
imp 15610 15611
imp 15612 89
imp 15613 89
imp 317 15614
imp 15615 89
imp 15616 89
all 15617
imp 15618 89
* 5 168
= 304 15620
imp 15621 89
all 15622
imp 15623 89
* 17 371
= 59 15625
imp 15626 89
all 15627
imp 15628 89
imp 15534 15629
imp 317 15630
all 15631
= 113 15620
imp 15633 89
all 15634
imp 15635 89
imp 15636 89
imp 15632 15637
imp 15638 89
imp 15639 89
imp 15624 15640
imp 15641 89
spec 15617 14902 1640
= 304 168
imp 15644 89
all 15645
imp 15646 89
spec 323 6 6725
mp 317 15648 1640
spec 308 5 1640
mp 15647 15649 15650
mp 15624 1640 15651
imp 15479 89
= 70 112
imp 15654 89
all 15655
imp 15656 89
= 70 148
imp 15658 89
all 15659
imp 15660 89
imp 15657 15661
spec 337 1 1640
spec 336 5 15663
spec 15662 168 15664
imp 436 488
imp 317 15666
spec 15667 1 1640
mp 317 15668 1640
spec 339 17 12961
spec 209 168 10459
mp 15534 15671 1640
mp 15653 15672 1640
mp 375 15670 15673
mp 352 15669 15674
mp 356 15665 15675
mp 15629 1640 15676
intro 15677
= 64 15620
spec 15627 5 1640
= 1178 15625
subst 2651 1 168 1640 2653
* 1 371
= 376 15683
spec 66 168 1640
spec 15684 5 15685
subst 15681 168 1 15682 15686
mp 15679 15680 15687
intro 15688
mp 15629 1640 15689
intro 15690
mp 15653 15678 15691
intro 15692
dne 15693
intro 15694
intro 15695
gen 15696
mp 15632 1640 15697
= 8 15620
imp 15699 89
all 15700
imp 15701 89
spec 8864 1 8865
spec 10614 14902 15703
mp 121 15704 1640
spec 347 1 1640
spec 346 6 15706
mp 15647 15707 15650
mp 15702 15705 15708
mp 15636 15698 15709
intro 15710
mp 15639 15652 15711
intro 15712
mp 15642 15643 15713
intro 15714
intro 15715
mp 121 1640 1640
intro 15717
intro 15718
mp 361 1640 15719
intro 15720
dne 15721
mp 121 15716 15722
intro 15723
mp 359 1640 1640
intro 15725
intro 15726
mp 361 1640 15727
intro 15728
dne 15729
mp 359 15724 15730
intro 15731
mp 362 1640 1640
intro 15733
intro 15734
mp 364 1640 15735
intro 15736
dne 15737
mp 362 15732 15738
intro 15739
mp 364 1640 9020
intro 15741
dne 15742
mp 317 15740 15743
intro 15744
mp 365 15745 1640
mp 15619 1640 15746
intro 15747
gen 15748
mp 367 1640 15749
intro 15750
dne 15751
intro 15752
gen 15753
mp 15547 15603 15754
gen 15755
mp 370 15530 15756
intro 15757
+ 11149 1
= 15759 69
imp 15760 89
all 15761
imp 15762 89
= 25 11149
imp 15764 89
all 15765
imp 15766 89
= 113 11954
imp 15768 89
all 15769
imp 15770 89
+ 11954 1
= 15772 5
imp 15773 89
all 15774
imp 15775 89
imp 15776 121
imp 15771 15777
spec 10615 11146 10616
spec 15778 59 15779
= 5 11146
spec 10466 11146 10467
= 1 11149
refl 11146
law 15784
subst 15783 11146 5 5376 15785
mp 15781 15782 15786
mp 15767 15780 15787
= 15772 148
imp 15789 89
all 15790
imp 15791 89
imp 317 15792
imp 12773 15793
= 147 4083
imp 15795 89
all 15796
imp 15797 89
imp 108 15798
imp 10661 15799
all 15800
+ 2675 1
= 15802 148
imp 15803 89
all 15804
imp 15805 89
imp 108 15806
imp 3319 15807
all 15808
all 15809
spec 157 5 1640
spec 15810 5 15811
spec 15801 51 15812
spec 15794 1 15813
mp 9055 15814 9057
mp 317 15815 1640
mp 15763 15788 15816
intro 15817
gen 15818
gen 15819
mp 348 15758 15820
intro 15821
+ 5666 1
= 15823 13682
imp 15824 89
all 15825
imp 15826 89
= 5721 18
imp 15828 89
all 15829
imp 15830 89
imp 15831 1432
all 15832
spec 166 5 1640
spec 15833 1 15834
spec 164 51 15835
= 169 13682
imp 15837 89
all 15838
imp 15839 89
= 15823 168
imp 15841 89
all 15842
imp 15843 89
+ 5671 1
= 15845 371
imp 15846 89
all 15847
imp 15848 89
= 15845 5
imp 15850 89
all 15851
imp 15852 89
imp 6959 15853
imp 15849 15854
+ 5708 1
= 15856 17
imp 15857 89
all 15858
imp 15859 89
= 15856 5
imp 15861 89
all 15862
imp 15863 89
imp 108 15864
imp 15860 15865
all 15866
spec 125 13682 1640
spec 15867 6 15868
spec 15855 13711 15869
= 13682 6
imp 13685 15853
spec 110 13682 1640
spec 15872 6 15873
subst 15479 6 11310 13700 15481
subst 13685 11310 6 15875 13683
mp 15871 15874 15876
mp 15844 15870 15877
= 7 13682
imp 15879 89
all 15880
imp 15881 89
= 737 168
imp 15883 89
all 15884
imp 15885 89
imp 186 6959
imp 15886 15887
spec 6972 193 6973
spec 15888 13711 15889
mp 173 15890 1640
= 193 13711
imp 13710 186
spec 110 193 1640
spec 15893 13711 15894
subst 13714 13711 304 13713 13728
subst 13710 304 13711 15896 13730
mp 15892 15895 15897
mp 15882 15891 15898
mp 15840 15878 15899
mp 15827 15836 15900
intro 15901
gen 15902
gen 15903
mp 341 15822 15904
intro 15905
= 1097 421
imp 15907 89
all 15908
imp 15909 89
* 112 64
= 15911 69
spec 15908 64 1640
* 127 2681
= 15914 1
* 326 5
* 4083 17
= 15917 1178
refl 15916
law 15919
subst 15918 326 17 1640 15920
= 1 15917
spec 5588 5 5589
subst 15922 15916 15911 15923 15920
subst 15915 15916 69 15921 15924
mp 15912 15913 15925
intro 15926
mp 15910 1640 15927
intro 15928
gen 15929
mp 329 1640 15930
intro 15931
dne 15932
intro 15933
gen 15934
gen 15935
gen 15936
mp 338 15906 15937
intro 15938
+ 13245 1
= 15940 69
imp 15941 89
all 15942
imp 15943 89
= 304 13245
imp 15945 89
all 15946
imp 15947 89
= 15940 5
imp 15949 89
all 15950
imp 15951 89
imp 15952 317
imp 15948 15953
spec 15584 13245 15585
spec 15954 59 15955
= 51 13245
= 51 1
imp 15958 317
spec 110 51 1640
spec 15959 13245 15960
= 1 13245
refl 13245
law 15963
subst 15962 13245 51 13260 15964
mp 15957 15961 15965
mp 15948 15956 15966
= 15940 148
imp 15968 89
all 15969
imp 15970 89
imp 317 15971
imp 565 15972
= 10680 4083
imp 15974 89
all 15975
imp 15976 89
imp 108 15977
imp 432 15978
all 15979
spec 10695 5 10696
spec 15980 51 15981
spec 15973 1 15982
mp 313 15983 1640
mp 317 15984 1640
mp 15944 15967 15985
intro 15986
intro 15987
gen 15988
gen 15989
mp 325 15939 15990
intro 15991
imp 97 308
spec 175 0 1640
spec 15993 1 15994
mp 97 15995 12733
gen 15996
mp 309 15992 15997
intro 15998
= 51 240
imp 16000 89
all 16001
imp 16002 89
imp 16003 89
imp 238 16004
imp 16005 89
= 51 259
imp 16007 89
all 16008
imp 16009 89
imp 16010 89
imp 257 16011
imp 16012 89
s 2677
+ 16014 1
= 16015 273
imp 16016 89
all 16017
imp 16018 89
+ 278 2677
= 51 16020
imp 16021 89
all 16022
imp 16023 89
imp 16024 89
imp 16019 16025
imp 16026 89
imp 16013 16027
imp 251 16028
all 16029
all 16030
imp 16006 89
imp 16031 16032
imp 16033 89
imp 16034 89
imp 16006 16035
imp 16036 89
imp 16037 89
all 16038
imp 16039 89
spec 300 51 1640
s 13245
= 232 16042
imp 16043 89
all 16044
imp 16045 89
* 1 16042
+ 16047 51
= 51 16048
imp 16049 89
all 16050
imp 16051 89
imp 16052 89
imp 16046 16053
imp 16054 89
* 168 51
s 16056
= 7 16057
imp 16058 89
all 16059
imp 16060 89
* 1 16057
+ 16062 5
= 51 16063
imp 16064 89
all 16065
imp 16066 89
imp 16067 89
imp 16061 16068
imp 16069 89
s 4732
+ 16071 1
* 271 51
s 16073
= 16072 16074
imp 16075 89
all 16076
imp 16077 89
* 1 16074
+ 16079 4732
= 51 16080
imp 16081 89
all 16082
imp 16083 89
imp 16084 89
imp 16078 16085
imp 16086 89
imp 16070 16087
imp 251 16088
all 16089
all 16090
imp 16055 89
imp 16091 16092
imp 16093 89
imp 16094 89
imp 16055 16095
imp 16096 89
spec 16038 51 1640
+ 231 0
= 16099 16042
spec 16044 0 1640
= 16099 1
+ 51 51
= 1 16042
= 16042 1
= 1 16103
= 16103 1
+ 51 0
s 16108
= 16109 193
add0 51
law 16111
refl 16109
law 16113
subst 16110 16108 51 16112 16114
addS 51 0
law 16116
subst 16107 16109 231 16115 16117
refl 16103
law 16119
subst 16106 16103 231 16118 16120
= 16042 193
refl 16042
law 16123
subst 16122 13245 51 13260 16124
subst 16105 231 16103 16121 16125
subst 16104 16042 16103 16126 16124
+ 16103 0
add0 16103
law 16129
= 16099 13716
refl 16099
law 16132
subst 16131 231 16103 16121 16133
subst 16102 16128 16103 16130 16134
subst 16102 16103 16042 16127 16135
mp 16100 16101 16136
intro 16137
mp 16046 1640 16138
* 0 16042
+ 16140 51
= 51 16141
spec 16050 0 1640
= 1 16141
= 16141 1
+ 0 51
spec 3 51 1640
= 16141 13711
= 16140 1
* 0 16103
spec 49 16103 1640
= 16140 48
refl 16140
law 16153
subst 16152 16042 16103 16126 16154
subst 16149 16150 0 16151 16155
refl 16141
law 16157
subst 16148 16140 0 16156 16158
subst 16145 16146 51 16147 16159
subst 16144 16141 51 16160 16158
mp 16142 16143 16161
intro 16162
mp 16052 16139 16163
intro 16164
mp 16055 1640 16165
mp 16091 1640 9119
mp 16055 16167 16165
intro 16168
mp 16094 16166 16169
intro 16170
mp 16097 16098 16171
intro 16172
mp 16040 16041 16173
intro 16174
gen 16175
mp 303 15999 16176
intro 16177
imp 117 89
= 221 220
= 220 2662
= 17 112
imp 16181 16182
imp 13653 16183
= 2662 221
imp 16185 1607
imp 1432 16186
all 16187
spec 226 5 1640
spec 16188 17 16189
spec 16184 1 16190
imp 15611 436
spec 206 17 1640
spec 16192 5 16193
mp 16179 16194 1640
mp 447 16191 16195
* 112 6
= 1 16197
refl 220
law 16199
subst 16198 220 221 1640 16200
mp 16180 16196 16201
subst 2161 5 17 16202 2542
mp 37 1640 16203
intro 16204
= 2662 220
imp 16206 6400
imp 132 16207
= 2659 221
= 127 5
imp 16209 16210
imp 3558 16211
all 16212
spec 226 17 1640
spec 16213 5 16214
spec 16208 1 16215
mp 117 16216 1640
mp 222 16217 1640
mp 37 1640 16218
intro 16219
mp 16179 16205 16220
intro 16221
dne 16222
intro 16223
gen 16224
gen 16225
gen 16226
mp 230 16178 16227
intro 16228
= 14902 0
= 127 128
= 1 11324
refl 5396
law 16233
subst 16232 5396 112 12118 16234
subst 16231 0 1 2654 16235
subst 3274 113 17 1640 16236
intro 16237
= 15475 0
= 11791 0
imp 16240 191
spec 218 64 1640
spec 16241 1 16242
+ 2681 5
= 16244 1
= 1 15620
mulS 1 5
law 16247
refl 14902
law 16249
subst 16246 14902 15475 16248 16250
subst 16245 14902 0 1640 16251
mp 16239 16243 16252
mp 191 16238 16253
intro 16254
+ 16197 14902
+ 16197 0
= 16256 16257
+ 1 15620
= 16259 13716
= 15620 0
imp 16260 16261
+ 1 15625
= 16263 13
= 15625 5
imp 16264 16265
all 16266
spec 46 14902 1640
spec 16267 0 16268
spec 16262 16197 16269
* 127 168
+ 16271 15620
= 16272 1
* 113 6
* 5720 168
= 16275 1
* 17 6
* 112 168
= 16278 1
+ 16271 0
= 1 16280
add0 16197
law 16282
refl 16257
law 16284
subst 16281 16257 16197 16283 16285
= 1 16271
refl 16197
law 16288
subst 16287 16197 16277 1640 16289
subst 16279 16197 16257 16286 16290
* 1 168
= 16275 16292
refl 16274
law 16294
subst 16293 113 17 1640 16295
subst 16276 16277 16257 16291 16296
+ 4732 112
+ 64 16298
+ 1 16299
= 1 16275
* 5667 11310
+ 5 127
* 16303 5638
= 16304 1
+ 1 64
+ 16306 16298
+ 13952 1
+ 5 11791
= 16308 16309
spec 22 64 11095
spec 16310 16298 16311
* 1 11310
* 112 11310
+ 16313 16314
* 5 5638
* 127 5638
+ 16316 16317
= 16318 1
+ 16306 16314
+ 13952 16317
= 16321 16308
= 16317 1
+ 112 4732
spec 11540 4732 11541
+ 11954 148
* 127 51
+ 16327 146
= 16328 1
+ 112 148
+ 127 146
= 16331 128
refl 16330
law 16333
subst 16332 148 4732 4748 16334
= 16328 14237
spec 53 112 1640
refl 16326
law 16338
subst 16336 11954 112 16337 16339
subst 16329 16330 16324 16335 16340
* 127 304
+ 16327 1097
= 16342 16343
spec 14022 51 14023
spec 16344 5 16345
subst 16323 16326 16324 16341 16346
subst 16323 16324 16298 16325 16347
refl 16320
law 16349
subst 16322 16314 16298 16348 16350
+ 1 16317
= 16318 16352
= 16316 1
+ 52 64
+ 11146 2681
+ 1 2681
= 16356 16357
refl 16355
law 16359
subst 16358 52 1 11207 16360
spec 11214 5 11215
subst 16354 16355 16306 16361 16362
refl 16315
law 16364
subst 16353 16313 16306 16363 16365
subst 16319 16320 16307 16351 16366
* 16303 1
+ 59 1097
= 16368 16369
spec 79 112 11225
spec 16370 11310 16371
subst 16305 16315 16307 16367 16372
subst 16305 16307 16300 16312 16373
* 5667 6
* 16303 168
= 16376 16368
refl 16375
law 16378
subst 16377 6 11310 13700 16379
spec 11540 1 11541
subst 16293 113 5667 16381 16295
subst 16276 16375 16302 16380 16382
subst 16276 16302 16300 16374 16383
subst 16301 16274 16300 16384 16295
+ 16298 16306
+ 4716 127
+ 16387 13952
= 16388 1
+ 64 112
+ 1 16390
+ 4732 16391
+ 2681 127
+ 5 16393
+ 4716 16394
= 16395 1
+ 4732 16390
+ 1 16397
+ 4716 16393
+ 5 16399
= 16400 8
+ 4716 11791
+ 2681 13113
= 16402 16403
spec 14129 64 14130
spec 16404 112 16405
refl 16398
law 16407
subst 16401 16397 16299 16406 16408
spec 14129 1 14130
spec 13115 16390 16410
subst 16396 16398 16300 16409 16411
+ 112 16306
+ 4732 16413
+ 127 13952
+ 4716 16415
= 16416 13113
= 16415 1
+ 112 64
+ 1 16419
+ 127 2681
+ 5 16421
= 16422 8
spec 11540 64 11541
refl 16420
law 16425
subst 16423 16419 16390 16424 16426
spec 5703 64 11560
subst 16418 16420 16391 16427 16428
refl 16414
law 16430
subst 16417 16413 16391 16429 16431
+ 16387 1
+ 4716 128
= 16433 16434
+ 869 5
+ 16436 1
= 16437 14125
all 16438
spec 23 4732 1640
spec 16439 112 16440
spec 16435 16306 16441
subst 16389 16414 16392 16432 16442
subst 16389 16392 16300 16412 16443
+ 16298 14902
+ 16387 15620
= 16446 16433
= 15620 1
= 15620 59
subst 16449 6 11310 13700 16250
subst 16448 16313 16306 16363 16450
refl 16445
law 16452
subst 16447 14902 16306 16451 16453
= 16272 16259
= 16271 1
= 16271 1097
subst 16457 6 11310 13700 16289
subst 16456 16314 16298 16348 16458
refl 16256
law 16460
subst 16455 16197 16298 16459 16461
subst 16273 16445 16386 16454 16462
subst 16273 16386 16300 16444 16463
subst 16273 16300 16274 16385 16464
subst 16273 16274 16257 16297 16465
mp 16258 16270 16466
mp 16230 16255 16467
mp 6400 1640 16468
intro 16469
gen 16470
mp 116 1640 16471
intro 16472
dne 16473
intro 16474
intro 16475
gen 16476
gen 16477
gen 16478
mp 227 16229 16479
intro 16480
+ 5 193
= 16482 0
= 193 0
imp 16483 16484
imp 217 16485
all 16486
= 13716 0
imp 16488 1470
ind 217
intro 3779
mp 16489 16490 16491
= 9 0
nz 8
law 16494
s 18
= 16496 1
+ 17 6
= 1 16498
addS 5 1
law 16500
refl 16482
law 16502
subst 16499 16482 9 16501 16503
subst 16497 16482 0 1640 16504
mp 16493 16495 16505
intro 16506
dne 16507
intro 16508
intro 16509
gen 16510
mp 16487 16492 16511
gen 16512
mp 219 16481 16513
intro 16514
spec 6972 1 6973
spec 12727 5 16516
spec 8008 1 8009
mp 108 16518 1640
mp 187 16519 1640
mp 186 16517 16520
mp 204 16521 1640
mp 9100 9101 16522
intro 16523
dne 16524
intro 16525
intro 16526
gen 16527
gen 16528
mp 215 16515 16529
intro 16530
mp 192 2576 1640
= 634 112
imp 16533 89
all 16534
imp 16535 89
spec 16534 1 1640
+ 633 5
= 16538 1
= 1 133
refl 135
law 16541
subst 16540 135 17 1640 16542
subst 6403 17 135 16543 6411
= 16538 128
+ 51 5667
+ 112 193
+ 127 6
= 1 16548
= 16548 1
+ 127 11310
= 16551 1
+ 51 5720
= 16553 304
refl 5699
law 16555
subst 16554 113 5667 16381 16556
+ 127 304
+ 51 128
= 16558 16559
spec 11552 51 11553
spec 16560 1 16561
subst 16552 5699 16546 16557 16562
= 16548 128
refl 16547
law 16565
subst 16564 193 304 13730 16566
subst 16550 5698 16546 16563 16567
subst 16549 16547 16546 16568 16566
+ 5640 1
+ 5696 5
= 16571 1
+ 5696 1
= 16573 16559
spec 13128 112 13129
spec 16574 1 16575
subst 16572 5699 16546 16557 16576
= 16538 13
refl 737
law 16579
subst 16578 371 5640 12128 16580
subst 16539 16570 16546 16577 16581
subst 16539 16546 16547 16569 16582
subst 16545 193 5 14456 16583
subst 16539 135 17 16544 16584
mp 12722 16537 16585
intro 16586
mp 16536 1640 16587
intro 16588
gen 16589
mp 196 16532 16590
intro 16591
dne 16592
mp 12725 1640 16593
intro 16594
= 112 113
subst 16596 0 1 2654 5402
subst 2250 25 5 1640 16597
mp 37 1640 16598
intro 16599
dne 16600
mp 12725 1640 16601
intro 16602
mp 192 16595 16603
intro 16604
dne 16605
mp 12725 1640 16606
intro 16607
gen 16608
mp 107 1640 16609
intro 16610
dne 16611
intro 16612
intro 16613
gen 16614
gen 16615
mp 211 16531 16616
intro 16617
imp 186 89
= 8 168
imp 16620 89
all 16621
imp 16622 89
imp 16619 16623
all 16624
imp 206 16625
all 16626
imp 97 89
imp 16628 15550
all 16629
ind 206
mp 97 1640 12733
intro 16632
dne 16633
intro 16634
gen 16635
mp 16630 16631 16636
= 25 371
imp 16638 89
all 16639
imp 16640 89
spec 175 1 1640
spec 174 17 16642
spec 16192 1 1640
= 634 6
imp 16645 89
all 16646
imp 16647 89
imp 707 16648
spec 175 17 1640
spec 16649 1 16650
mp 121 16651 1640
subst 6969 193 5 14456 16652
mp 12725 1640 16653
intro 16654
mp 360 16644 16655
mp 352 16643 16656
subst 15607 193 5 14456 16657
mp 16641 1640 16658
intro 16659
gen 16660
mp 196 16532 16661
intro 16662
dne 16663
mp 16623 1640 16664
intro 16665
spec 97 6 1640
subst 15534 0 1 2654 16667
mp 16623 1640 16668
intro 16669
mp 192 16666 16670
intro 16671
dne 16672
intro 16673
gen 16674
intro 16675
gen 16676
mp 16627 16637 16677
mp 207 16618 16678
intro 16679
imp 16484 89
= 6 193
imp 16682 89
all 16683
imp 16684 89
imp 16681 16685
imp 198 16686
all 16687
= 0 193
imp 16689 89
all 16690
imp 16691 89
imp 1483 16692
ind 198
dne 3781
intro 16695
mp 16693 16694 16696
= 193 193
spec 16683 1 1640
refl 193
law 16700
mp 16698 16699 16701
intro 16702
intro 16703
intro 16704
gen 16705
mp 16688 16697 16706
mp 199 16680 16707
intro 16708
mp 186 16517 1640
spec 110 1 1640
spec 109 5 16711
subst 2161 5 1 1640 2542
mp 2651 16712 16713
mp 204 16710 16714
mp 9100 9101 16715
intro 16716
intro 16717
gen 16718
gen 16719
mp 190 16709 16720
intro 16721
nz 1
law 16723
= 16482 13686
+ 1 6
= 16726 13716
= 6 0
imp 16727 16728
+ 1 168
= 16730 13
= 168 5
imp 16731 16732
all 16733
spec 46 193 1640
spec 16734 0 16735
spec 16729 5 16736
= 16498 1
= 1 5395
refl 13686
law 16740
subst 16739 13686 5 13690 16741
subst 13666 5 13686 16742 1640
+ 17 11310
= 16744 1
+ 17 304
= 16746 13675
spec 11394 51 11395
spec 16747 1 16748
subst 16745 12582 13663 13673 16749
= 16498 25
subst 16751 193 304 13730 16503
subst 16738 12581 13663 16750 16752
subst 16738 13663 7 13705 16753
subst 16738 7 13686 16743 16754
mp 16725 16737 16755
mp 16484 16724 16756
mp 89 1640 16757
intro 16758
gen 16759
mp 179 1640 16760
intro 16761
dne 16762
intro 16763
gen 16764
mp 182 16722 16765
intro 16766
spec 15884 1 1640
+ 371 5
= 16769 193
= 1 135
refl 25
law 16772
subst 16771 25 5 1640 16773
subst 2161 5 25 16774 2542
= 16769 1
+ 51 42
s 25
s 135
= 1 16779
= 16779 1
+ 42 51
+ 5 112
+ 16783 51
= 16784 1
+ 1 5638
spec 12583 17 12585
+ 1 5666
+ 5 5671
= 16789 8
refl 16788
law 16791
subst 16790 5666 5638 5670 16792
+ 16783 1
= 16794 11392
spec 22 17 11095
spec 16795 51 16796
subst 16785 16788 16786 16793 16797
subst 16785 16786 16777 16787 16798
s 42
= 1 16784
+ 42 0
s 16802
+ 16783 0
s 16804
= 16805 193
add0 42
law 16807
refl 16803
law 16809
subst 16806 16802 42 16808 16810
addS 42 0
law 16812
subst 16785 16803 16800 16811 16813
refl 16782
law 16815
subst 16801 16782 16800 16814 16816
= 16779 193
spec 5668 1 5669
refl 16778
law 16820
subst 16818 25 42 16819 16821
subst 16781 16800 16782 16817 16822
subst 16781 16782 16777 16799 16823
subst 16780 16778 16777 16824 16821
+ 5640 5
= 16826 1
+ 51 135
= 16828 304
refl 13675
law 16830
subst 16829 25 42 16819 16831
= 16570 5699
spec 13128 17 13129
spec 16833 1 16834
subst 16827 13675 16777 16832 16835
= 16769 13
refl 169
law 16838
subst 16837 168 5638 5686 16839
subst 16776 13674 16777 16836 16840
subst 16776 16777 16778 16825 16841
subst 16770 25 5 16775 16842
mp 170 16768 16843
intro 16844
mp 15886 1640 16845
intro 16846
gen 16847
mp 107 1640 16848
intro 16849
dne 16850
intro 16851
gen 16852
gen 16853
mp 176 16767 16854
intro 16855
spec 130 1 1640
+ 113 5
= 16858 18
= 5721 113
= 5720 112
imp 16860 16861
= 8563 8
= 8562 5
imp 16863 16864
all 16865
spec 40 113 1640
spec 16866 17 16867
spec 16862 5 16868
+ 5720 17
= 16870 1
+ 1 16783
+ 133 5
= 1 16873
= 16873 1
+ 5633 5
= 16876 1
+ 5 5667
spec 32 112 11410
+ 17 5720
= 16880 25
refl 11392
law 16882
subst 16881 113 5667 16381 16883
+ 5633 1
+ 17 128
= 16885 16886
spec 11053 112 11054
spec 16887 1 16888
subst 16877 11392 16878 16884 16889
subst 16877 16878 16872 16879 16890
= 16873 13
spec 11540 5 11541
refl 159
law 16894
subst 16892 135 16783 16893 16895
subst 16875 16794 16872 16891 16896
subst 16874 159 16872 16897 16895
+ 5667 5
+ 16303 17
= 16900 1
+ 1 135
+ 5 133
= 16903 8
refl 16902
law 16905
subst 16904 135 16783 16893 16906
+ 16303 1
= 16908 5702
spec 22 112 11095
spec 16909 5 16910
subst 16901 16902 16872 16907 16911
= 16870 42
refl 16858
law 16914
subst 16913 113 5667 16381 16915
subst 16871 16899 16872 16912 16916
subst 16871 16872 159 16898 16917
subst 16871 159 18 1640 16918
mp 16859 16869 16919
mp 114 16857 16920
intro 16921
mp 132 1640 16922
intro 16923
gen 16924
mp 162 1640 16925
intro 16926
dne 16927
intro 16928
gen 16929
gen 16930
gen 16931
mp 167 16856 16932
intro 16933
+ 1287 1
= 16935 146
imp 16936 89
all 16937
imp 16938 89
+ 5492 1
= 16940 1287
imp 16941 89
all 16942
imp 16943 89
+ 4732 1097
+ 1287 16945
= 16946 146
spec 16942 16945 1640
+ 4716 64
+ 5492 16949
= 16950 1030
= 1 10941
refl 547
law 16953
subst 16952 547 127 1640 16954
subst 6637 127 547 16955 6639
* 10941 5
+ 4716 16957
+ 5492 16958
* 10941 1
= 16959 16960
= 1 5720
refl 113
law 16963
subst 16962 113 17 1640 16964
subst 6403 17 113 16965 6411
= 16959 1
+ 4732 869
+ 2605 16968
+ 64 16969
* 547 113
* 10941 5720
= 1 16972
= 16972 1
+ 5 267
* 16975 5667
+ 17 584
* 16977 16303
= 16978 1
+ 64 4732
+ 2605 869
+ 16980 16981
+ 2681 4716
+ 909 7454
+ 16983 16984
= 16985 1
+ 4732 16981
+ 64 16987
+ 4716 16984
+ 2681 16989
= 16990 11791
+ 4716 11023
+ 909 13113
= 16992 16993
spec 14129 2605 14130
spec 16994 869 16995
refl 16988
law 16997
subst 16991 16987 16969 16996 16998
+ 16983 1
= 17000 16403
spec 11901 4732 11902
spec 17001 16981 17002
subst 16986 16988 16970 16999 17003
* 5 5667
* 267 5667
+ 17005 17006
* 17 16303
* 584 16303
+ 17008 17009
= 17010 1
+ 16980 17006
+ 16983 17009
= 17013 17000
= 17009 1
+ 1191 1287
+ 5983 5492
= 17017 1
+ 2605 1287
+ 909 5492
= 17020 11023
spec 11621 112 11622
refl 17019
law 17023
subst 17021 1287 869 17022 17024
+ 1 5492
= 17017 17026
refl 17016
law 17028
subst 17027 1191 2605 11623 17029
subst 17018 17019 16981 17025 17030
* 584 8
+ 5983 1551
= 17032 17033
* 591 8
* 591 5
+ 17036 1693
= 17035 17037
all 17038
spec 74 267 1640
spec 17039 1 17040
spec 17034 112 17041
subst 17015 17016 16981 17031 17042
refl 17012
law 17044
subst 17014 17006 16981 17043 17045
+ 1 17009
= 17010 17047
= 17008 1
+ 59 4732
+ 69 4716
= 17051 13974
refl 17050
law 17053
subst 17052 59 64 13173 17054
spec 11163 1 11164
spec 72 112 17056
subst 17049 17050 16980 17055 17057
refl 17007
law 17059
subst 17048 17005 16980 17058 17060
subst 17011 17012 16982 17046 17061
* 16977 1
+ 70 1551
= 17063 17064
* 135 1
+ 326 59
= 17066 17067
all 17068
spec 80 5 1640
spec 17069 267 17070
spec 17065 5667 17071
subst 16979 17007 16982 17062 17072
subst 16979 16982 16970 17004 17073
* 16975 113
* 16977 5720
= 17076 17063
refl 17075
law 17078
subst 17077 113 5667 16381 17079
* 1 5720
= 16972 17081
spec 11255 5 11256
refl 16971
law 17084
subst 17082 547 16975 17083 17085
subst 16974 17075 16976 17080 17086
subst 16974 16976 16970 17074 17087
subst 16973 16971 16970 17088 17085
+ 2605 4732
+ 64 17090
+ 869 17091
+ 909 4716
+ 2681 17093
+ 7454 17094
= 17095 1
+ 869 17090
+ 64 17097
+ 7454 17093
+ 2681 17099
= 17100 11791
= 17099 1
+ 869 4732
+ 2605 17103
+ 7454 4716
+ 909 17105
= 17106 11023
+ 7454 1
+ 1 7454
= 17108 17109
spec 15 869 1640
spec 17110 4732 17111
refl 17104
law 17113
subst 17107 17103 16968 17112 17114
+ 7454 11023
+ 909 17108
= 17116 17117
+ 7481 8
+ 7481 1
+ 5 17120
= 17119 17121
all 17122
spec 34 869 1640
spec 17123 2605 17124
spec 17118 4732 17125
subst 17102 17104 16969 17115 17126
refl 17098
law 17128
subst 17101 17097 16969 17127 17129
+ 7454 11791
+ 2681 17108
= 17131 17132
spec 17123 64 17124
spec 17133 17090 17134
subst 17096 17098 16970 17130 17135
* 547 1
+ 4732 17137
+ 869 17138
+ 7454 16958
= 17140 17108
= 16958 1
+ 64 2605
+ 4732 17143
+ 2681 909
+ 4716 17145
= 17146 1
+ 4732 2605
+ 64 17148
+ 4716 909
+ 2681 17150
= 17151 11791
spec 13975 2605 13976
refl 17149
law 17154
subst 17152 17148 17090 17153 17155
spec 16404 2605 16405
subst 17147 17149 17091 17156 17157
= 16958 13113
= 16957 1
* 16975 1
* 16977 5
= 17162 1
+ 59 1191
+ 69 5983
= 17165 1
+ 64 1191
+ 2681 5983
= 17168 11791
refl 17167
law 17170
subst 17169 1191 2605 11623 17171
= 17165 11627
refl 17164
law 17174
subst 17173 59 64 13173 17175
subst 17166 17167 17143 17172 17176
spec 17065 1 17071
subst 17163 17164 17143 17177 17178
= 16957 64
refl 17137
law 17181
subst 17180 547 16975 17083 17182
subst 17160 17161 17143 17179 17183
refl 17138
law 17185
subst 17159 17137 17143 17184 17186
subst 17142 17144 17091 17158 17187
refl 17139
law 17189
subst 17141 17138 17091 17188 17190
+ 1 16958
= 16959 17192
+ 1287 17138
refl 17194
law 17195
subst 17193 1287 869 17022 17196
subst 16967 17139 17092 17191 17197
subst 16967 17092 16970 17136 17198
subst 16967 16970 16971 17089 17199
subst 16961 113 17 16966 17200
subst 16951 547 127 16956 17201
mp 16947 16948 17202
intro 17203
mp 16944 1640 17204
intro 17205
gen 17206
mp 116 1640 17207
intro 17208
dne 17209
mp 16939 1640 17210
intro 17211
gen 17212
mp 131 1640 17213
intro 17214
dne 17215
intro 17216
intro 17217
gen 17218
gen 17219
gen 17220
gen 17221
mp 158 16934 17222
intro 17223
+ 5630 1
= 17225 133
imp 17226 89
all 17227
imp 17228 89
+ 1290 1
= 17230 5630
imp 17231 89
all 17232
imp 17233 89
+ 5630 8
= 17235 133
spec 17232 8 1640
+ 1290 18
= 17238 5667
+ 10941 1
= 17238 17240
= 17238 1
+ 5 5693
+ 1 17243
+ 547 113
+ 10941 5720
= 1 17246
= 17246 1
+ 16975 5667
+ 16977 16303
= 17250 1
+ 1 5693
+ 5 17252
spec 32 5693 11410
+ 267 5667
+ 5 17255
+ 584 16303
+ 17 17257
= 17258 25
= 17257 1
+ 1 5630
+ 5 1290
= 17262 8
spec 11255 112 11256
refl 17261
law 17265
subst 17263 5630 5693 17264 17266
+ 591 8
+ 5 1642
= 17268 17269
all 17270
spec 34 267 1640
spec 17271 1 17272
spec 5658 112 17273
subst 17260 17261 17252 17267 17274
refl 17256
law 17276
subst 17259 17255 17252 17275 17277
+ 16977 1
+ 17 1500
= 17279 17280
spec 11053 267 11054
spec 17281 5667 17282
subst 17251 17256 17253 17278 17283
subst 17251 17253 17244 17254 17284
+ 16975 113
+ 16977 5720
= 17287 17279
refl 17286
law 17289
subst 17288 113 5667 16381 17290
+ 1 5720
= 17246 17292
refl 17245
law 17294
subst 17293 547 16975 17083 17295
subst 17248 17286 17249 17291 17296
subst 17248 17249 17244 17285 17297
subst 17247 17245 17244 17298 17295
+ 5693 13
+ 127 584
+ 17301 11104
= 17302 1
+ 1 16975
+ 112 17304
+ 5 16977
+ 127 17306
= 17307 1
+ 112 16975
+ 1 17309
+ 127 16977
+ 5 17311
= 17312 8
+ 127 25
= 17314 16886
spec 11552 5 11553
spec 17315 267 17316
refl 17310
law 17318
subst 17313 17309 17243 17317 17319
spec 5703 16975 11560
subst 17308 17310 17244 17320 17321
+ 267 13
+ 112 17323
+ 584 11104
+ 127 17325
= 17326 128
= 17325 1
+ 1 547
+ 5 10941
= 17330 8
refl 17329
law 17332
subst 17331 547 16975 17083 17333
spec 5658 5 17273
subst 17328 17329 17304 17334 17335
refl 17324
law 17337
subst 17327 17323 17304 17336 17338
+ 17301 1
+ 127 1500
= 17340 17341
+ 547 1
= 17343 11549
all 17344
spec 23 112 1640
spec 17345 267 17346
spec 17342 13 17347
subst 17303 17324 17305 17339 17348
subst 17303 17305 17244 17322 17349
+ 5693 8
+ 17301 18
= 17352 17340
refl 17351
law 17354
subst 17353 8 13 11352 17355
+ 1 18
= 17238 17357
refl 17235
law 17359
subst 17358 5630 5693 17264 17360
subst 17242 17351 17300 17356 17361
subst 17242 17300 17244 17350 17362
subst 17242 17244 17245 17299 17363
subst 17241 113 17 16966 17364
subst 17239 547 127 16956 17365
mp 17236 17237 17366
intro 17367
mp 17234 1640 17368
intro 17369
gen 17370
mp 116 1640 17371
intro 17372
dne 17373
mp 17229 1640 17374
intro 17375
gen 17376
mp 131 1640 17377
intro 17378
dne 17379
intro 17380
intro 17381
gen 17382
gen 17383
gen 17384
gen 17385
mp 145 17224 17386
intro 17387
= 5701 17
spec 3317 8 1640
+ 267 18
= 17391 1
= 17391 13
= 1 8562
subst 17394 5720 112 1640 8684
refl 112
law 17396
subst 12916 112 5720 17395 17397
+ 1 16303
+ 8562 5
= 1 17400
= 17400 1
+ 8868 5
= 17403 1
+ 5 9921
spec 32 127 11410
+ 17 547
= 17407 25
spec 5647 1 5648
refl 5702
law 17410
subst 17408 128 9921 17409 17411
+ 8868 1
+ 17 1119
= 17413 17414
spec 11053 127 11054
spec 17415 1 17416
subst 17404 5702 17405 17412 17417
subst 17404 17405 17399 17406 17418
= 17400 13
spec 5647 5 5648
refl 5721
law 17422
subst 17420 5720 16303 17421 17423
subst 17402 16908 17399 17419 17424
subst 17401 5721 17399 17425 17423
+ 127 13
+ 267 11104
= 17428 1
+ 5 8562
= 17430 8
refl 17292
law 17432
subst 17431 5720 16303 17421 17433
spec 5659 1 5660
spec 11551 5 17435
subst 17429 17292 17399 17434 17436
= 17391 1119
refl 5701
law 17439
subst 17438 8 13 11352 17440
subst 17392 17427 17399 17437 17441
subst 17392 17399 5721 17426 17442
subst 17393 5720 112 17398 17443
subst 17392 113 17 16966 17444
mp 17389 17390 17445
intro 17446
mp 3319 1640 17447
intro 17448
gen 17449
mp 116 1640 17450
intro 17451
dne 17452
mp 1432 1640 17453
intro 17454
gen 17455
mp 116 1640 17456
intro 17457
dne 17458
intro 17459
intro 17460
gen 17461
gen 17462
gen 17463
mp 126 17388 17464
intro 17465
= 13686 1
spec 106 0 1640
= 5395 1
subst 17469 5 1 1640 13690
mp 17467 17468 17470
intro 17471
intro 17472
gen 17473
gen 17474
mp 111 17466 17475
intro 17476
= 13711 193
spec 100 51 1640
= 1 6
subst 17480 193 304 13730 16701
subst 13715 304 193 17481 13713
mp 17478 17479 17482
intro 17483
gen 17484
mp 103 17477 17485
intro 17486
spec 95 1 1640
spec 3 1 1640
mp 3 17488 17489
intro 17490
gen 17491
mp 98 17487 17492
intro 17493
= 13716 1
spec 90 0 1640
mp 17495 17496 13720
intro 17497
gen 17498
mp 93 17494 17499
intro 17500
* 69 193
* 17 221
= 17502 17503
imp 84 17504
all 17505
* 59 0
* 1 0
* 5 17508
= 17507 17509
ind 84
* 69 0
= 17512 1
* 5 0
* 17 0
= 17515 70
= 1 17514
mul0 1
law 17518
refl 17508
law 17520
subst 17517 17508 0 17519 17521
refl 17514
law 17523
subst 17516 0 17508 17522 17524
= 1 17515
mul0 5
law 17527
subst 17526 17514 0 17528 17524
subst 2577 17514 17509 17525 17529
mul0 59
law 17531
subst 17513 0 17509 17530 17532
mp 17510 17511 17533
* 421 6
= 17535 1
+ 82 69
* 421 5
+ 17538 421
= 17539 1
+ 83 69
+ 14378 421
= 17542 1
+ 59 5
* 17 17544
+ 69 17
* 112 17546
= 17547 326
= 1 16277
mulS 5 1
law 17550
refl 221
law 17552
subst 17549 221 17544 17551 17553
refl 17545
law 17555
subst 17548 17544 221 17554 17556
= 1 17547
+ 69 1
* 112 17559
+ 14378 326
= 17560 17561
spec 11967 59 11968
spec 17562 5 17563
subst 17558 17545 17541 17564 17556
subst 17543 17545 17503 17557 17565
= 17539 13469
refl 17537
law 17568
subst 17567 82 83 1640 17569
subst 17540 17541 17503 17566 17570
mulS 69 1
law 17572
subst 17536 17537 17503 17571 17573
intro 17574
gen 17575
mp 17506 17534 17576
gen 17577
gen 17578
mp 87 17501 17579
intro 17580
+ 112 17
* 17582 5
= 17583 1
* 1 18
* 5 17582
= 17586 1
+ 1178 64
+ 4732 2681
= 17589 1
+ 70 64
+ 148 2681
+ 148 1
= 17592 17593
spec 66 1 1640
spec 65 5 17595
refl 17591
law 17597
subst 17594 64 59 17596 17598
= 17589 16357
spec 65 17 17595
refl 17588
law 17602
subst 17600 1178 70 17601 17603
subst 17590 17591 77 17599 17604
* 5 113
+ 4732 59
= 17606 17607
spec 73 17 11199
spec 17608 5 17609
subst 17587 17588 77 17605 17610
* 17582 1
* 1 17582
= 17612 17613
spec 66 18 1640
spec 17614 1 17615
subst 17584 17585 77 17611 17616
gen 17617
gen 17618
gen 17619
mp 81 17581 17620
intro 17621
* 17 16482
+ 69 220
= 17623 17624
imp 72 17625
all 17626
* 5 13716
+ 59 17514
= 17628 17629
ind 72
* 17 13686
= 17632 1
= 69 1
+ 59 0
+ 69 0
= 17636 17559
refl 17635
law 17638
subst 17637 0 17514 17529 17639
= 1 17636
add0 59
law 17642
subst 17641 17635 59 17643 17639
subst 17634 17635 17629 17640 17644
= 17632 70
refl 17628
law 17647
subst 17646 13716 1 13720 17648
subst 17633 59 17629 17645 17649
mp 17630 17631 17650
* 112 16498
= 17652 1
* 17 9
* 112 16496
= 17655 1
+ 68 17
* 112 18
+ 17658 112
= 17659 1
+ 71 17
+ 421 148
+ 17662 112
= 17663 1
+ 70 17
+ 69 17665
+ 148 112
+ 421 17667
+ 421 1
= 17668 17669
mulS 17 1
law 17671
subst 16198 220 17665 17672 16200
refl 17666
law 17674
subst 17670 17665 220 17673 17675
+ 17662 1
+ 421 17593
= 17677 17678
+ 1713 5
+ 17680 1
+ 1713 8
= 17681 17682
all 17683
spec 23 69 1640
spec 17684 70 17685
spec 17679 17 17686
subst 17664 17666 17624 17676 17687
= 17659 5667
refl 17657
law 17690
subst 17689 68 71 1640 17691
subst 17660 17661 17624 17688 17692
mulS 17 8
law 17694
subst 17656 17657 17624 17693 17695
= 17652 326
refl 17623
law 17698
subst 17697 16482 9 16501 17699
subst 17653 17654 17624 17696 17700
intro 17701
gen 17702
mp 17627 17651 17703
gen 17704
gen 17705
mp 75 17622 17706
intro 17707
= 221 15237
imp 65 17709
all 17710
= 17508 48
ind 65
= 17514 1
* 0 5
= 1 17715
spec 49 1 1640
refl 48
law 17718
subst 17716 48 0 17717 17719
subst 17714 0 48 17720 17519
mp 17712 17713 17721
= 16277 1
= 17546 1
+ 64 5
* 6 17
= 1 17726
spec 62 1 1640
spec 61 5 17728
refl 15237
law 17730
subst 17727 15237 17725 17729 17731
= 17546 42
refl 17544
law 17734
subst 17733 59 64 1640 17735
subst 17724 17725 15237 17732 17736
subst 17723 17544 15237 17737 17551
intro 17738
gen 17739
mp 17711 17722 17740
gen 17741
mp 67 17708 17742
intro 17743
* 6 193
+ 221 193
= 17745 17746
imp 61 17747
all 17748
+ 17508 0
= 15360 17750
ind 61
= 15364 1
+ 17514 0
= 1 17754
add0 17508
law 17756
refl 17750
law 17758
subst 17755 17750 17508 17757 17759
subst 2577 17508 17750 17760 17522
subst 17753 0 17750 17761 15368
mp 17751 17752 17762
* 168 6
= 17764 1
+ 13939 168
= 17766 1
+ 60 6
+ 69 5
+ 17769 168
= 17770 1
+ 60 5
s 17772
+ 17769 17
s 17774
= 17775 1
+ 17544 1
s 17777
+ 17546 5
s 17779
= 17780 1
+ 17544 193
+ 17546 6
= 17783 16726
refl 17782
law 17785
subst 17784 17544 221 17554 17786
= 1 17783
addS 17544 1
law 17789
subst 17788 17782 17778 17790 17786
subst 17781 17782 17746 17787 17791
= 17775 193
+ 17769 1
+ 17559 5
= 17794 17795
+ 517 1
+ 17669 5
= 17797 17798
all 17799
spec 29 59 1640
spec 17800 1 17801
spec 17796 5 17802
refl 17773
law 17804
subst 17793 17772 17777 17803 17805
subst 17776 17778 17746 17792 17806
addS 60 5
law 17808
subst 17771 17773 17746 17807 17809
= 17766 16730
subst 17811 58 60 1640 15488
subst 17767 17768 17746 17810 17812
mulS 6 1
law 17814
subst 17765 15486 17746 17813 17815
intro 17816
gen 17817
mp 17749 17763 17818
gen 17819
mp 63 17744 17820
intro 17821
* 51 193
= 17823 193
imp 56 17824
all 17825
* 51 0
= 17827 0
ind 56
mul0 51
law 17830
mp 17828 17829 17831
* 51 6
= 17833 1
+ 55 51
+ 233 51
= 17836 1
+ 55 0
s 17838
+ 233 0
s 17840
= 17841 1
s 55
= 234 193
refl 17843
law 17845
subst 17844 55 1 1640 17846
= 17841 193
add0 55
law 17849
refl 17839
law 17851
subst 17848 17838 55 17850 17852
subst 17842 17843 193 17847 17853
addS 55 0
law 17855
subst 17837 17839 193 17854 17856
mulS 51 1
law 17858
subst 17834 17835 193 17857 17859
intro 17860
gen 17861
mp 17826 17832 17862
mp 57 17822 17863
intro 17864
= 11146 1
+ 17508 1
+ 17514 5
= 17868 1
= 17868 13
refl 17867
law 17871
subst 17870 17508 0 17519 17872
subst 17869 2 1 17489 17873
mulS 1 0
law 17875
subst 17866 17867 1 17874 17876
gen 17877
mp 54 17865 17878
intro 17879
* 0 193
= 17881 0
imp 49 17882
all 17883
* 0 0
= 17885 0
ind 49
mul0 0
law 17888
mp 17886 17887 17889
* 0 6
= 17891 1
+ 48 0
+ 17715 0
= 17894 1
add0 48
law 17896
subst 17895 48 0 1640 17897
mulS 0 1
law 17899
subst 17892 17893 0 17898 17900
intro 17901
gen 17902
mp 17884 17890 17903
mp 50 17880 17904
intro 17905
= 113 25
imp 17907 6400
= 128 8
imp 17909 16210
all 17910
spec 40 17 1640
spec 17911 5 17912
spec 17908 1 17913
= 135 1
= 16783 1
spec 14 5 13712
subst 17916 13 8 17917 1640
subst 17915 42 8 17918 16819
mp 36 17914 17919
intro 17920
gen 17921
gen 17922
gen 17923
mp 47 17906 17924
intro 17925
+ 17 193
= 17927 16482
imp 17928 37
imp 38 17929
all 17930
= 13686 13716
imp 17932 104
ind 38
subst 17469 13716 1 13720 1640
subst 1616 13686 1 17935 16742
intro 17936
mp 17933 17934 17937
= 16778 9
inj 25 8
law 17940
+ 112 6
= 17942 1
subst 17943 16482 9 16501 1640
= 1 17942
addS 17 1
law 17946
refl 17927
law 17948
subst 17945 17927 16778 17947 17949
subst 16781 17927 9 17944 17950
mp 17939 17941 17951
mp 36 1640 17952
intro 17953
intro 17954
gen 17955
mp 17931 17938 17956
gen 17957
gen 17958
mp 41 17926 17959
intro 17960
+ 112 18
= 17962 1
+ 17582 5
= 17964 1
+ 11104 1
+ 17 112
+ 17967 1
= 17968 11818
spec 11053 17 11054
spec 17969 1 17970
= 17964 13
spec 5668 5 5669
refl 19
law 17974
subst 17972 18 11104 17973 17975
subst 17965 17966 31 17971 17976
= 1 17964
+ 17582 1
= 17979 11817
spec 5723 5 5724
spec 17980 1 17981
subst 17978 19 20 17982 17975
subst 17963 19 31 17977 17983
gen 17984
gen 17985
gen 17986
mp 35 17961 17987
intro 17988
+ 17 13
+ 135 17
= 1 17991
spec 5723 1 5724
spec 11052 5 17993
refl 26
law 17995
subst 17992 26 17990 17994 17996
= 17962 113
refl 20
law 17999
subst 17998 8 13 11352 18000
subst 17963 17990 26 17997 18001
subst 17965 20 26 18002 17982
gen 18003
gen 18004
gen 18005
mp 30 17989 18006
intro 18007
+ 18 193
+ 17 16482
= 18009 18010
imp 21 18011
all 18012
+ 8 0
+ 5 13716
= 18014 18015
ind 21
+ 18 0
= 18018 1
= 18 25
= 1 13686
refl 13716
law 18022
subst 18021 13716 1 13720 18023
refl 8
law 18025
subst 18020 1 13716 18024 18026
add0 8
law 18028
subst 18019 8 18015 18027 18029
mp 18016 18017 18030
+ 17582 6
= 18032 1
s 19
s 17964
= 18035 1
s 20
s 17962
= 18038 1
+ 17 9
+ 112 16496
= 18041 113
refl 18040
law 18043
subst 18042 9 16482 16504 18044
= 1 18041
addS 17 8
law 18047
subst 18046 18040 18037 18048 18044
subst 18039 18040 18010 18045 18049
= 18035 193
refl 18034
law 18052
subst 18051 19 20 1640 18053
subst 18036 18037 18010 18050 18054
addS 18 1
law 18056
subst 18033 18034 18010 18055 18057
intro 18058
gen 18059
mp 18013 18031 18060
gen 18061
gen 18062
mp 24 18008 18063
intro 18064
= 16482 13658
imp 14 18066
all 18067
= 13716 2
ind 14
+ 0 5
= 1 18071
refl 2
law 18073
subst 18072 2 1 17489 18074
subst 17467 1 2 18075 13720
mp 18069 18070 18076
s 13
= 1 13661
spec 11 1 1640
spec 10 5 18080
subst 18079 13658 18078 18081 13732
= 16496 193
refl 9
law 18084
subst 18083 8 13 1640 18085
subst 16497 18078 13658 18082 18086
subst 16738 9 13658 18087 16501
intro 18088
gen 18089
mp 18068 18077 18090
gen 18091
mp 16 18065 18092
intro 18093
+ 6 193
s 16482
= 18095 18096
imp 10 18097
all 18098
+ 193 0
= 18100 13717
ind 10
+ 6 0
= 18103 1
subst 16682 1 13716 18024 16701
add0 193
law 18106
subst 18104 193 13717 18105 18107
mp 18101 18102 18108
+ 168 6
= 18110 1
s 7
s 13664
= 18113 1
s 9
s 16496
= 18116 193
refl 18115
law 18118
subst 18117 9 16482 16504 18119
= 18113 193
refl 18112
law 18122
subst 18121 7 9 1640 18123
subst 18114 18115 18096 18120 18124
addS 6 1
law 18126
subst 18111 18112 18096 18125 18127
intro 18128
gen 18129
mp 18099 18109 18130
gen 18131
mp 12 18094 18132
intro 18133
+ 0 193
= 18135 193
imp 3 18136
all 18137
+ 0 0
= 18139 0
ind 3
add0 0
law 18142
mp 18140 18141 18143
+ 0 6
= 18145 1
s 2
s 18071
= 18148 193
refl 18147
law 18150
subst 18149 2 1 1640 18151
addS 0 1
law 18153
subst 18146 18147 193 18152 18154
intro 18155
gen 18156
mp 18138 18144 18157
mp 4 18134 18158"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 8
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 9
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 3
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 9 result9
    (link Peanis.Theory.pa target part9.rest 3 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n1) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n6 : Nat, (((n0 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, ((((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → (((((n1 = 0) → (n5 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n4) = n1) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n6 : Nat, (((n0 * n6) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n3 * n4) = n1))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)))))))) ∧ ((n6 * n5) = n1))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → (((n1 = 0) → False) → ((∃ n6 : Nat, ((n0 * n6) = n5)) → False))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))))))) → ((∃ n5 : Nat, (((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n5 = 0)) ∧ (((n1 = 0) → (n5 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ ((n6 * n4) = n1))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → (((n1 = 0) → False) → ((∃ n6 : Nat, ((n0 * n6) = n4)) → False))))))) → ((n3 * n4) = n1))))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace Replay
open Peanis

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

end Replay
