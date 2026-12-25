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
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n2
= 4 5
bot
imp 6 7
all 8
imp 9 7
= 3 0
imp 11 7
v n5
+ 13 3
= 14 1
imp 15 7
all 16
imp 17 7
= 5 0
imp 18 19
v n4
v n3
* 21 22
= 23 0
imp 24 19
v n1
* 1 26
s 27
= 4 28
imp 29 7
all 30
imp 31 7
* 3 28
+ 33 1
= 5 34
imp 35 7
all 36
imp 37 7
imp 38 7
imp 32 39
imp 40 7
s 5
+ 42 3
v n8
= 43 44
imp 45 7
all 46
imp 47 7
s 26
+ 49 3
* 42 22
s 51
= 50 52
imp 53 7
all 54
imp 55 7
* 3 52
+ 57 26
= 21 58
imp 59 7
all 60
imp 61 7
imp 62 7
imp 56 63
imp 64 7
v n10
* 26 66
s 67
+ 68 3
s 42
* 70 22
s 71
= 69 72
imp 73 7
all 74
imp 75 7
* 3 72
+ 77 67
= 21 78
imp 79 7
all 80
imp 81 7
imp 82 7
imp 76 83
imp 84 7
imp 65 85
imp 48 86
all 87
all 88
s 22
+ 90 3
v n6
s 92
* 93 26
s 94
= 91 95
imp 96 7
all 97
imp 98 7
* 3 95
+ 100 22
= 5 101
imp 102 7
all 103
imp 104 7
imp 105 7
imp 99 106
imp 107 7
imp 108 7
imp 89 109
imp 110 7
imp 111 7
imp 41 112
imp 113 7
imp 114 7
all 115
imp 116 7
imp 117 7
all 118
imp 119 7
* 3 26
* 13 21
= 121 122
imp 123 7
imp 120 124
imp 125 7
imp 126 7
all 127
imp 128 7
= 4 13
imp 130 7
all 131
imp 132 7
imp 24 7
* 13 3
= 135 26
imp 136 7
all 137
imp 138 7
imp 139 7
imp 134 140
imp 133 141
imp 142 7
imp 129 143
imp 144 7
imp 145 7
imp 25 146
imp 147 7
imp 148 7
imp 20 149
imp 150 7
imp 151 7
all 152
imp 153 7
= 26 0
imp 18 155
= 22 0
imp 157 155
v n7
= 43 159
imp 160 7
all 161
imp 162 7
imp 163 86
all 164
all 165
s 13
* 167 26
s 168
= 91 169
imp 170 7
all 171
imp 172 7
* 3 169
+ 174 22
= 5 175
imp 176 7
all 177
imp 178 7
imp 179 7
imp 173 180
imp 181 7
imp 182 7
imp 166 183
imp 184 7
imp 185 7
imp 41 186
imp 187 7
imp 188 7
all 189
imp 190 7
imp 191 7
all 192
imp 193 7
= 121 21
imp 195 7
imp 194 196
imp 197 7
imp 198 7
all 199
imp 200 7
imp 157 7
imp 202 140
imp 133 203
imp 204 7
imp 201 205
imp 206 7
imp 207 7
imp 158 208
imp 209 7
imp 210 7
imp 156 211
imp 212 7
imp 213 7
all 214
imp 215 7
+ 3 1
= 26 217
imp 216 218
imp 154 219
all 220
all 221
imp 12 222
imp 10 223
all 224
all 225"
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
= 70 5
imp 909 89
all 910
imp 911 89
= 326 5
imp 913 89
all 914
imp 915 89
imp 912 916
imp 330 917
all 918
all 919
all 920
* 5 584
s 922
+ 923 1
= 924 273
imp 925 89
all 926
imp 927 89
+ 278 922
= 127 929
imp 930 89
all 931
imp 932 89
imp 933 89
imp 928 934
imp 935 89
imp 266 936
imp 251 937
all 938
all 939
= 737 234
imp 941 89
all 942
imp 943 89
+ 239 112
= 17 945
imp 946 89
all 947
imp 948 89
imp 949 89
imp 944 950
imp 951 89
imp 952 89
imp 940 953
imp 954 89
imp 955 89
imp 247 956
imp 957 89
imp 958 89
all 959
imp 960 89
imp 961 89
all 962
imp 963 89
= 1 51
imp 964 965
all 966
all 967
= 737 874
imp 969 89
all 970
imp 971 89
+ 879 112
= 17 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 972 978
imp 979 89
imp 980 89
imp 868 981
imp 982 89
imp 983 89
imp 247 984
imp 985 89
imp 986 89
all 987
imp 988 89
imp 989 89
all 990
imp 991 89
= 169 591
imp 993 89
all 994
imp 995 89
* 5 762
s 997
+ 998 1
= 999 273
imp 1000 89
all 1001
imp 1002 89
+ 278 997
= 127 1004
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
imp 1003 1009
imp 1010 89
imp 266 1011
imp 996 1012
all 1013
all 1014
* 635 5
s 1016
= 737 1017
imp 1018 89
all 1019
imp 1020 89
* 1 1017
+ 1022 112
= 17 1023
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
imp 1021 1028
imp 1029 89
imp 1030 89
imp 1015 1031
imp 1032 89
imp 1033 89
imp 247 1034
imp 1035 89
imp 1036 89
all 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
* 1 112
= 5 1043
imp 1044 89
imp 1042 1045
imp 1046 89
imp 1047 89
all 1048
imp 1049 89
imp 992 1050
all 1051
all 1052
all 1053
= 634 1017
imp 1055 89
all 1056
imp 1057 89
+ 1022 127
= 17 1059
imp 1060 89
all 1061
imp 1062 89
imp 1063 89
imp 1058 1064
imp 1065 89
imp 1066 89
imp 1015 1067
imp 1068 89
imp 1069 89
imp 247 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
all 1076
imp 1077 89
imp 1042 104
imp 1078 1079
all 1080
all 1081
all 1082
all 1083
* 5 795
s 1085
+ 1086 1
= 1087 273
imp 1088 89
all 1089
imp 1090 89
+ 278 1085
= 127 1092
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
imp 1091 1097
imp 1098 89
imp 266 1099
imp 755 1100
all 1101
all 1102
imp 1103 849
imp 1104 89
imp 1105 89
imp 247 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
all 1112
imp 1113 89
+ 762 584
= 169 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 1100
all 1120
all 1121
* 267 112
s 1123
+ 1124 1
+ 584 127
s 1126
* 1127 5
s 1128
= 1125 1129
imp 1130 89
all 1131
imp 1132 89
* 1 1129
+ 1134 1123
= 17 1135
imp 1136 89
all 1137
imp 1138 89
imp 1139 89
imp 1133 1140
imp 1141 89
imp 1142 89
imp 1122 1143
imp 1144 89
imp 1145 89
imp 247 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
imp 1151 89
all 1152
imp 1153 89
imp 1114 1154
all 1155
all 1156
imp 860 1157
all 1158
all 1159
all 1160
= 169 762
imp 1162 89
all 1163
imp 1164 89
imp 1165 1100
all 1166
all 1167
* 861 5
s 1169
= 634 1170
imp 1171 89
all 1172
imp 1173 89
* 1 1170
+ 1175 127
= 17 1176
imp 1177 89
all 1178
imp 1179 89
imp 1180 89
imp 1174 1181
imp 1182 89
imp 1183 89
imp 1168 1184
imp 1185 89
imp 1186 89
imp 247 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
all 1193
imp 1194 89
imp 996 1100
all 1196
all 1197
imp 1198 1031
imp 1199 89
imp 1200 89
imp 247 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
imp 1209 912
imp 1195 1210
imp 132 1211
all 1212
all 1213
all 1214
all 1215
all 1216
= 17 0
imp 1218 89
* 421 1
= 1220 148
imp 1221 89
all 1222
imp 1223 89
imp 1224 912
imp 1219 1225
all 1226
all 1227
all 1228
= 232 267
imp 1230 89
all 1231
imp 1232 89
v n10
* 5 1234
s 1235
+ 1236 1
= 1237 273
imp 1238 89
all 1239
imp 1240 89
+ 278 1235
= 127 1242
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
imp 1241 1247
imp 1248 89
imp 266 1249
imp 996 1250
all 1251
all 1252
imp 1253 1031
imp 1254 89
imp 1255 89
imp 247 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
all 1262
imp 1263 89
= 64 112
imp 1264 1265
all 1266
* 267 1
= 1268 5
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
= 169 795
imp 1274 89
all 1275
imp 1276 89
imp 1277 1250
all 1278
all 1279
s 591
* 1281 5
s 1282
= 737 1283
imp 1284 89
all 1285
imp 1286 89
* 1 1283
+ 1288 112
= 17 1289
imp 1290 89
all 1291
imp 1292 89
imp 1293 89
imp 1287 1294
imp 1295 89
imp 1296 89
imp 1280 1297
imp 1298 89
imp 1299 89
imp 247 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
imp 1308 569
all 1309
= 128 17
imp 1311 89
all 1312
imp 1313 89
imp 1310 1314
imp 1314 1310
imp 1316 89
imp 1315 1317
imp 1318 89
imp 1273 1319
imp 1267 1320
imp 1219 1321
imp 1233 1322
all 1323
all 1324
all 1325
all 1326
all 1327
+ 267 1
= 1329 51
imp 1330 89
all 1331
imp 1332 89
imp 1333 1218
= 112 0
imp 1335 1218
imp 1165 1250
all 1337
all 1338
= 737 1170
imp 1340 89
all 1341
imp 1342 89
+ 1175 112
= 17 1344
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
imp 1343 1349
imp 1350 89
imp 1351 89
imp 1339 1352
imp 1353 89
imp 1354 89
imp 247 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
* 1 17
= 1364 127
imp 1365 89
imp 1363 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
imp 1335 89
= 1268 17
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
imp 1372 1377
imp 1233 1378
imp 1379 89
imp 1371 1380
imp 1381 89
imp 1382 89
imp 1336 1383
imp 1384 89
imp 1385 89
imp 1334 1386
imp 1387 89
imp 1209 1265
imp 1388 1389
all 1390
all 1391
all 1392
all 1393
all 1394
= 128 51
imp 1396 89
all 1397
imp 1398 89
= 5 0
imp 1399 1400
imp 1218 1400
imp 1265 89
imp 1209 1403
imp 1404 89
imp 1405 89
all 1406
imp 1407 89
= 232 127
imp 1409 89
all 1410
imp 1411 89
* 127 1
= 1413 5
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
imp 1219 1418
imp 1412 1419
imp 1420 89
imp 1408 1421
imp 1422 89
imp 1423 89
imp 1402 1424
imp 1425 89
imp 1426 89
imp 1401 1427
imp 1428 89
all 1389
imp 1429 1430
all 1431
all 1432
all 1433
all 1434
imp 1429 1420
all 1436
all 1437
all 1438
all 1439
imp 1209 569
all 1441
imp 1429 1442
all 1443
all 1444
all 1445
all 1446
= 113 51
imp 1448 89
all 1449
imp 1450 89
imp 1451 1400
= 0 0
imp 1453 1400
= 64 0
imp 1455 89
imp 1042 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
= 232 112
imp 1462 89
all 1463
imp 1464 89
imp 1453 89
imp 916 89
imp 1466 1467
imp 1465 1468
imp 1469 89
imp 1461 1470
imp 1471 89
imp 1472 89
imp 1454 1473
imp 1474 89
imp 1475 89
imp 1452 1476
imp 1477 89
imp 1478 1400
all 1479
all 1480
all 1481
imp 1429 1401
all 1483
all 1484
all 1485
all 1486
+ 584 1
= 1488 51
imp 1489 89
all 1490
imp 1491 89
imp 1492 1335
= 127 0
imp 1494 1335
v n11
* 5 1496
s 1497
+ 1498 1
= 1499 273
imp 1500 89
all 1501
imp 1502 89
+ 278 1497
= 127 1504
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
imp 1503 1509
imp 1510 89
imp 266 1511
imp 1277 1512
all 1513
all 1514
imp 1515 1297
imp 1516 89
imp 1517 89
imp 247 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
all 1524
imp 1525 89
= 1043 267
imp 1527 89
imp 1526 1528
imp 1529 89
imp 1530 89
all 1531
imp 1532 89
= 232 584
imp 1534 89
all 1535
imp 1536 89
imp 1494 89
* 584 1
= 1539 112
imp 1540 89
all 1541
imp 1542 89
imp 1543 89
imp 1538 1544
imp 1537 1545
imp 1546 89
imp 1533 1547
imp 1548 89
imp 1549 89
imp 1495 1550
imp 1551 89
imp 1552 89
imp 1493 1553
imp 1554 89
imp 1492 1400
imp 1494 1400
imp 996 1512
all 1558
all 1559
imp 1560 1031
imp 1561 89
imp 1562 89
imp 247 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
= 64 267
imp 1572 89
imp 1571 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
= 1539 5
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
imp 1538 1583
imp 1537 1584
imp 1585 89
imp 1578 1586
imp 1587 89
imp 1588 89
imp 1557 1589
imp 1590 89
imp 1591 89
imp 1556 1592
imp 1593 89
= 112 5
imp 1594 1595
imp 1555 1596
all 1597
all 1598
all 1599
all 1600
all 1601
all 1602
imp 1594 89
all 1604
imp 1605 89
= 1 17
imp 1606 1607
all 1608
imp 1429 1609
all 1610
all 1611
all 1612
all 1613
imp 860 317
all 1615
all 1616
imp 317 1617
all 1618
imp 755 1250
all 1620
all 1621
imp 1622 849
imp 1623 89
imp 1624 89
imp 247 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
all 1631
imp 1632 89
= 135 0
imp 1492 1634
* 1 127
= 1636 0
imp 1637 1634
+ 795 591
= 169 1639
imp 1640 89
all 1641
imp 1642 89
imp 1643 1512
all 1644
all 1645
+ 591 267
s 1647
* 1648 5
s 1649
= 737 1650
imp 1651 89
all 1652
imp 1653 89
* 1 1650
+ 1655 112
= 17 1656
imp 1657 89
all 1658
imp 1659 89
imp 1660 89
imp 1654 1661
imp 1662 89
imp 1663 89
imp 1646 1664
imp 1665 89
imp 1666 89
imp 247 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
= 1043 268
imp 1676 89
imp 1675 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1637 89
imp 1683 1544
imp 1537 1684
imp 1685 89
imp 1682 1686
imp 1687 89
imp 1688 89
imp 1638 1689
imp 1690 89
imp 1691 89
imp 1635 1692
imp 1693 89
imp 1633 1694
imp 1555 1695
imp 1538 1696
imp 1537 1697
all 1698
all 1699
all 1700
all 1701
all 1702
all 1703
imp 1400 89
+ 635 1
= 1706 1170
imp 1707 89
all 1708
imp 1709 89
+ 1175 267
= 17 1711
imp 1712 89
all 1713
imp 1714 89
imp 1715 89
imp 1710 1716
imp 1717 89
imp 1718 89
imp 1339 1719
imp 1720 89
imp 1721 89
imp 247 1722
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
+ 591 1
= 1731 51
imp 1732 89
all 1733
imp 1734 89
imp 1735 1218
= 869 0
imp 1737 1218
v n12
* 5 1739
s 1740
+ 1741 1
= 1742 273
imp 1743 89
all 1744
imp 1745 89
+ 278 1740
= 127 1747
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
imp 1746 1752
imp 1753 89
imp 266 1754
imp 1165 1755
all 1756
all 1757
imp 1758 1352
imp 1759 89
imp 1760 89
imp 247 1761
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
imp 1766 89
all 1767
imp 1768 89
* 127 584
= 64 1770
imp 1771 89
imp 1769 1772
imp 1773 89
imp 1774 89
all 1775
imp 1776 89
= 232 591
imp 1778 89
all 1779
imp 1780 89
imp 1737 89
* 591 1
= 1783 5
imp 1784 89
all 1785
imp 1786 89
imp 1787 89
imp 1782 1788
imp 1781 1789
imp 1790 89
imp 1777 1791
imp 1792 89
imp 1793 89
imp 1738 1794
imp 1795 89
imp 1796 89
imp 1736 1797
imp 1798 89
imp 1799 89
all 1800
imp 1801 89
imp 1735 1400
= 267 0
imp 1804 1400
imp 996 1755
all 1806
all 1807
imp 1808 1031
imp 1809 89
imp 1810 89
imp 247 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
= 64 584
imp 1820 89
imp 1819 1821
imp 1822 89
imp 1823 89
all 1824
imp 1825 89
imp 1804 89
imp 1827 1788
imp 1781 1828
imp 1829 89
imp 1826 1830
imp 1831 89
imp 1832 89
imp 1805 1833
imp 1834 89
imp 1835 89
imp 1803 1836
imp 1837 89
imp 1838 89
all 1839
imp 1840 89
+ 1 112
= 5 1842
imp 1841 1843
imp 1802 1844
imp 1730 1845
all 1846
all 1847
all 1848
imp 1705 1849
imp 1465 1850
all 1851
all 1852
all 1853
= 169 51
imp 1855 89
all 1856
imp 1857 89
imp 1858 287
all 1859
all 1860
* 231 5
s 1862
= 737 1863
imp 1864 89
all 1865
imp 1866 89
* 1 1863
+ 1868 112
= 17 1869
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
imp 1867 1874
imp 1875 89
imp 1876 89
imp 1861 1877
imp 1878 89
imp 1879 89
imp 247 1880
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
all 1888
imp 1333 1400
imp 1335 1400
= 64 127
imp 1892 89
imp 1264 1893
imp 1894 89
imp 1895 89
all 1896
imp 1897 89
imp 1372 1273
imp 1233 1899
imp 1900 89
imp 1898 1901
imp 1902 89
imp 1903 89
imp 1891 1904
imp 1905 89
imp 1906 89
imp 1890 1907
imp 1908 89
imp 1909 89
all 1910
imp 1911 89
* 127 112
= 1913 0
imp 1914 1218
* 267 127
= 64 1916
imp 1917 89
imp 1363 1918
imp 1919 89
imp 1920 89
all 1921
imp 1922 89
imp 1914 89
imp 1924 1273
imp 1233 1925
imp 1926 89
imp 1923 1927
imp 1928 89
imp 1929 89
imp 1915 1930
imp 1931 89
imp 1932 89
imp 1334 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
imp 1858 1012
all 1939
all 1940
+ 861 1
= 1942 1863
imp 1943 89
all 1944
imp 1945 89
+ 1868 584
= 17 1947
imp 1948 89
all 1949
imp 1950 89
imp 1951 89
imp 1946 1952
imp 1953 89
imp 1954 89
imp 1941 1955
imp 1956 89
imp 1957 89
imp 247 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
imp 1858 1100
all 1967
all 1968
+ 1281 1
= 1970 1863
imp 1971 89
all 1972
imp 1973 89
+ 1868 591
= 17 1975
imp 1976 89
all 1977
imp 1978 89
imp 1979 89
imp 1974 1980
imp 1981 89
imp 1982 89
imp 1969 1983
imp 1984 89
imp 1985 89
imp 247 1986
imp 1987 89
imp 1988 89
all 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
= 1916 0
imp 1995 1335
* 584 267
= 64 1997
imp 1998 89
imp 1526 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 1995 89
imp 2005 1583
imp 1537 2006
imp 2007 89
imp 2004 2008
imp 2009 89
imp 2010 89
imp 1996 2011
imp 2012 89
imp 2013 89
imp 1493 2014
imp 2015 89
imp 2016 89
all 2017
imp 2018 89
+ 1 51
= 17 2020
imp 1606 2021
imp 2019 2022
imp 1994 2023
imp 1858 1250
all 2025
all 2026
s 762
+ 2028 1
= 2029 1863
imp 2030 89
all 2031
imp 2032 89
+ 1868 762
= 17 2034
imp 2035 89
all 2036
imp 2037 89
imp 2038 89
imp 2033 2039
imp 2040 89
imp 2041 89
imp 2027 2042
imp 2043 89
imp 2044 89
imp 247 2045
imp 2046 89
imp 2047 89
all 2048
imp 2049 89
imp 2050 89
all 2051
imp 2052 89
= 1997 0
imp 2054 1218
* 591 584
= 64 2056
imp 2057 89
imp 1769 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 2054 89
imp 2064 1788
imp 1781 2065
imp 2066 89
imp 2063 2067
imp 2068 89
imp 2069 89
imp 2055 2070
imp 2071 89
imp 2072 89
imp 1736 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
= 5 2020
imp 1841 2079
imp 2078 2080
imp 2053 2081
all 2082
imp 1858 1512
all 2084
all 2085
= 1706 1863
imp 2087 89
all 2088
imp 2089 89
+ 1868 267
= 17 2091
imp 2092 89
all 2093
imp 2094 89
imp 2095 89
imp 2090 2096
imp 2097 89
imp 2098 89
imp 2086 2099
imp 2100 89
imp 2101 89
imp 247 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
+ 762 1
= 2111 51
imp 2112 89
all 2113
imp 2114 89
imp 2115 1218
* 112 584
= 2117 0
imp 2118 1218
v n13
* 5 2120
s 2121
+ 2122 1
= 2123 273
imp 2124 89
all 2125
imp 2126 89
+ 278 2121
= 127 2128
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
imp 2127 2133
imp 2134 89
imp 266 2135
imp 1165 2136
all 2137
all 2138
imp 2139 1352
imp 2140 89
imp 2141 89
imp 247 2142
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
all 2148
imp 2149 89
* 127 591
= 64 2151
imp 2152 89
imp 2150 2153
imp 2154 89
imp 2155 89
all 2156
imp 2157 89
= 232 762
imp 2159 89
all 2160
imp 2161 89
imp 2118 89
* 762 1
= 2164 5
imp 2165 89
all 2166
imp 2167 89
imp 2168 89
imp 2163 2169
imp 2162 2170
imp 2171 89
imp 2158 2172
imp 2173 89
imp 2174 89
imp 2119 2175
imp 2176 89
imp 2177 89
imp 2116 2178
imp 2179 89
imp 2180 89
all 2181
imp 2182 89
imp 2115 1400
= 584 0
imp 2185 1400
imp 996 2136
all 2187
all 2188
imp 2189 1031
imp 2190 89
imp 2191 89
imp 247 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
= 64 591
imp 2201 89
imp 2200 2202
imp 2203 89
imp 2204 89
all 2205
imp 2206 89
imp 2185 89
imp 2208 2169
imp 2162 2209
imp 2210 89
imp 2207 2211
imp 2212 89
imp 2213 89
imp 2186 2214
imp 2215 89
imp 2216 89
imp 2184 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
imp 2222 2079
imp 2183 2223
imp 2110 2224
all 2225
all 2226
imp 1758 1719
imp 2228 89
imp 2229 89
imp 247 2230
imp 2231 89
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
all 2236
imp 2237 89
+ 795 1
= 2239 51
imp 2240 89
all 2241
imp 2242 89
imp 2243 1218
* 112 591
= 2245 0
imp 2246 1218
v n14
* 5 2248
s 2249
+ 2250 1
= 2251 273
imp 2252 89
all 2253
imp 2254 89
+ 278 2249
= 127 2256
imp 2257 89
all 2258
imp 2259 89
imp 2260 89
imp 2255 2261
imp 2262 89
imp 266 2263
imp 1165 2264
all 2265
all 2266
imp 2267 1352
imp 2268 89
imp 2269 89
imp 247 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
* 127 762
= 64 2279
imp 2280 89
imp 2278 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
= 232 795
imp 2287 89
all 2288
imp 2289 89
imp 2246 89
* 795 1
= 2292 5
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
imp 2291 2297
imp 2290 2298
imp 2299 89
imp 2286 2300
imp 2301 89
imp 2302 89
imp 2247 2303
imp 2304 89
imp 2305 89
imp 2244 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
imp 2243 1400
= 591 0
imp 2313 1400
imp 996 2264
all 2315
all 2316
imp 2317 1031
imp 2318 89
imp 2319 89
imp 247 2320
imp 2321 89
imp 2322 89
all 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
= 64 762
imp 2329 89
imp 2328 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 2313 89
imp 2336 2297
imp 2290 2337
imp 2338 89
imp 2335 2339
imp 2340 89
imp 2341 89
imp 2314 2342
imp 2343 89
imp 2344 89
imp 2312 2345
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
imp 2350 1843
imp 2311 2351
imp 2238 2352
all 2353
all 2354
all 2355
imp 1372 2356
imp 1233 2357
imp 2139 1719
imp 2359 89
imp 2360 89
imp 247 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
imp 2366 89
all 2367
imp 2368 89
+ 1234 1
= 2370 51
imp 2371 89
all 2372
imp 2373 89
imp 2374 1218
v n15
* 5 2376
s 2377
+ 2378 1
= 2379 273
imp 2380 89
all 2381
imp 2382 89
+ 278 2377
= 127 2384
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
imp 2383 2389
imp 2390 89
imp 266 2391
imp 1165 2392
all 2393
all 2394
imp 2395 1352
imp 2396 89
imp 2397 89
imp 247 2398
imp 2399 89
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
imp 2406 1772
imp 2407 89
imp 2408 89
all 2409
imp 2410 89
= 232 1234
imp 2412 89
all 2413
imp 2414 89
* 1234 1
= 2416 5
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
imp 1782 2421
imp 2415 2422
imp 2423 89
imp 2411 2424
imp 2425 89
imp 2426 89
imp 1738 2427
imp 2428 89
imp 2429 89
imp 2375 2430
imp 2431 89
imp 2432 89
all 2433
imp 2434 89
imp 2374 1400
imp 996 2392
all 2437
all 2438
imp 2439 1031
imp 2440 89
imp 2441 89
imp 247 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
imp 2450 1821
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
imp 1827 2421
imp 2415 2456
imp 2457 89
imp 2455 2458
imp 2459 89
imp 2460 89
imp 1805 2461
imp 2462 89
imp 2463 89
imp 2436 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
imp 2469 1843
imp 2435 2470
imp 2369 2471
all 2472
all 2473
all 2474
imp 1705 2475
imp 1537 2476
all 2477
hyp
spec 1853 112 2479
spec 2478 17 2480
spec 2358 51 2481
mp 1412 2482 2479
mp 1219 2483 2479
spec 2227 112 2484
spec 2083 5 2485
spec 2024 1 2486
spec 1888 112 2479
mp 1966 2487 2488
mp 1938 2489 2479
mp 1912 2490 2479
intro 2491
intro 2492
gen 2493
gen 2494
intro 2495
intro 2496
gen 2497
gen 2498
intro 2499
imp 1858 937
all 2501
all 2502
imp 2503 1877
imp 2504 89
imp 2505 89
imp 247 2506
imp 2507 89
imp 2508 89
all 2509
imp 2510 89
imp 2511 89
all 2512
imp 2513 89
spec 56 1 2479
* 112 127
s 2516
+ 2517 1
= 2518 1863
imp 2519 89
all 2520
imp 2521 89
+ 1868 2516
= 17 2523
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
imp 2522 2528
imp 2529 89
imp 2530 89
imp 2503 2531
imp 2532 89
imp 2533 89
imp 247 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
imp 964 2542
spec 902 1 2479
spec 901 0 2544
spec 2543 51 2545
spec 302 1 2479
mp 302 2546 2547
subst 2514 55 1 2515 2548
gen 2549
mp 1889 2500 2550
intro 2551
+ 5 127
= 17 2553
imp 2115 1335
= 1770 0
imp 2556 1335
imp 1277 2136
all 2558
all 2559
imp 2560 1297
imp 2561 89
imp 2562 89
imp 247 2563
imp 2564 89
imp 2565 89
all 2566
imp 2567 89
imp 2568 89
all 2569
imp 2570 89
* 267 591
= 64 2572
imp 2573 89
imp 2571 2574
imp 2575 89
imp 2576 89
all 2577
imp 2578 89
imp 2556 89
imp 2580 2169
imp 2162 2581
imp 2582 89
imp 2579 2583
imp 2584 89
imp 2585 89
imp 2557 2586
imp 2587 89
imp 2588 89
imp 2555 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
= 2572 0
imp 2595 1400
* 584 762
= 64 2597
imp 2598 89
imp 2328 2599
imp 2600 89
imp 2601 89
all 2602
imp 2603 89
imp 2595 89
imp 2605 2297
imp 2290 2606
imp 2607 89
imp 2604 2608
imp 2609 89
imp 2610 89
imp 2596 2611
imp 2612 89
imp 2613 89
imp 2312 2614
imp 2615 89
imp 2616 89
all 2617
imp 2618 89
+ 17 267
= 1 2620
imp 2619 2621
= 2553 0
imp 1735 2623
imp 1737 2623
+ 591 1234
= 169 2626
imp 2627 89
all 2628
imp 2629 89
imp 2630 1755
all 2631
all 2632
+ 267 762
s 2634
* 2635 5
s 2636
= 737 2637
imp 2638 89
all 2639
imp 2640 89
* 1 2637
+ 2642 112
= 17 2643
imp 2644 89
all 2645
imp 2646 89
imp 2647 89
imp 2641 2648
imp 2649 89
imp 2650 89
imp 2633 2651
imp 2652 89
imp 2653 89
imp 247 2654
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
all 2660
imp 2661 89
imp 2662 1772
imp 2663 89
imp 2664 89
all 2665
imp 2666 89
imp 2667 1791
imp 2668 89
imp 2669 89
imp 2625 2670
imp 2671 89
imp 2672 89
imp 2624 2673
imp 2674 89
= 2620 0
imp 2115 2676
imp 2556 2676
+ 762 1496
= 169 2679
imp 2680 89
all 2681
imp 2682 89
imp 2683 2136
all 2684
all 2685
+ 584 795
s 2687
* 2688 5
s 2689
= 737 2690
imp 2691 89
all 2692
imp 2693 89
* 1 2690
+ 2695 112
= 17 2696
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
imp 2694 2701
imp 2702 89
imp 2703 89
imp 2686 2704
imp 2705 89
imp 2706 89
imp 247 2707
imp 2708 89
imp 2709 89
all 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
imp 2715 2574
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
imp 2720 2583
imp 2721 89
imp 2722 89
imp 2678 2723
imp 2724 89
imp 2725 89
imp 2677 2726
imp 2727 89
= 2597 0
imp 2729 1400
* 591 795
= 64 2731
imp 2732 89
imp 2450 2733
imp 2734 89
imp 2735 89
all 2736
imp 2737 89
imp 2729 89
imp 2739 2421
imp 2415 2740
imp 2741 89
imp 2738 2742
imp 2743 89
imp 2744 89
imp 2730 2745
imp 2746 89
imp 2747 89
imp 2436 2748
imp 2749 89
imp 2750 89
all 2751
imp 2752 89
+ 112 584
= 1 2754
imp 2753 2755
all 2756
imp 2728 2757
+ 1496 1
= 2759 51
imp 2760 89
all 2761
imp 2762 89
imp 2763 1400
= 2731 0
imp 2765 1400
v n16
* 5 2767
s 2768
+ 2769 1
= 2770 273
imp 2771 89
all 2772
imp 2773 89
+ 278 2768
= 127 2775
imp 2776 89
all 2777
imp 2778 89
imp 2779 89
imp 2774 2780
imp 2781 89
imp 266 2782
imp 996 2783
all 2784
all 2785
imp 2786 1031
imp 2787 89
imp 2788 89
imp 247 2789
imp 2790 89
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
* 762 1234
= 64 2798
imp 2799 89
imp 2797 2800
imp 2801 89
imp 2802 89
all 2803
imp 2804 89
= 232 1496
imp 2806 89
all 2807
imp 2808 89
imp 2765 89
* 1496 1
= 2811 5
imp 2812 89
all 2813
imp 2814 89
imp 2815 89
imp 2810 2816
imp 2809 2817
imp 2818 89
imp 2805 2819
imp 2820 89
imp 2821 89
imp 2766 2822
imp 2823 89
imp 2824 89
imp 2764 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
imp 2830 1607
all 2831
imp 2616 2832
all 2833
imp 2450 1403
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 1219 2421
imp 2415 2840
imp 2841 89
imp 2839 2842
imp 2843 89
imp 2844 89
imp 1402 2845
imp 2846 89
imp 2847 89
imp 2436 2848
imp 2849 89
+ 1739 1
= 2851 51
imp 2852 89
all 2853
imp 2854 89
imp 2855 1400
v n17
* 5 2857
s 2858
+ 2859 1
= 2860 273
imp 2861 89
all 2862
imp 2863 89
+ 278 2858
= 127 2865
imp 2866 89
all 2867
imp 2868 89
imp 2869 89
imp 2864 2870
imp 2871 89
imp 266 2872
imp 996 2873
all 2874
all 2875
imp 2876 1031
imp 2877 89
imp 2878 89
imp 247 2879
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
imp 2887 1573
imp 2888 89
imp 2889 89
all 2890
imp 2891 89
= 232 1739
imp 2893 89
all 2894
imp 2895 89
* 1739 1
= 2897 5
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
imp 1538 2902
imp 2896 2903
imp 2904 89
imp 2892 2905
imp 2906 89
imp 2907 89
imp 1557 2908
imp 2909 89
imp 2910 89
imp 2856 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
imp 2916 1607
all 2917
imp 2850 2918
all 2919
all 2920
spec 1613 584 2479
spec 2921 869 2922
spec 2834 2553 2923
spec 2758 1 2924
= 1942 1283
imp 2926 89
all 2927
imp 2928 89
+ 1288 584
= 17 2930
imp 2931 89
all 2932
imp 2933 89
imp 2934 89
imp 2929 2935
imp 2936 89
imp 2937 89
imp 1515 2938
imp 2939 89
imp 2940 89
imp 247 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
imp 2185 1218
= 1364 591
imp 2951 89
imp 2150 2952
imp 2953 89
imp 2954 89
all 2955
imp 2956 89
= 2164 17
imp 2958 89
all 2959
imp 2960 89
imp 2961 89
imp 2208 2962
imp 2162 2963
imp 2964 89
imp 2957 2965
imp 2966 89
imp 2967 89
imp 2950 2968
imp 2969 89
imp 2970 89
imp 2116 2971
imp 2972 89
= 169 1234
imp 2974 89
all 2975
imp 2976 89
imp 2977 1755
all 2978
all 2979
* 2028 5
s 2981
= 737 2982
imp 2983 89
all 2984
imp 2985 89
* 1 2982
+ 2987 112
= 17 2988
imp 2989 89
all 2990
imp 2991 89
imp 2992 89
imp 2986 2993
imp 2994 89
imp 2995 89
imp 2980 2996
imp 2997 89
imp 2998 89
imp 247 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
* 1 584
= 3008 0
imp 3009 2676
= 1364 830
imp 3011 89
imp 2715 3012
imp 3013 89
imp 3014 89
all 3015
imp 3016 89
imp 3009 89
imp 3018 2962
imp 2162 3019
imp 3020 89
imp 3017 3021
imp 3022 89
imp 3023 89
imp 3010 3024
imp 3025 89
imp 3026 89
imp 2677 3027
imp 3028 89
imp 3007 3029
imp 2973 3030
imp 2208 3031
imp 2162 3032
imp 2243 1335
imp 2313 1335
imp 1277 2264
all 3036
all 3037
imp 3038 1297
imp 3039 89
imp 3040 89
imp 247 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
all 3047
imp 3048 89
= 1043 762
imp 3050 89
imp 3049 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
= 2292 112
imp 3057 89
all 3058
imp 3059 89
imp 3060 89
imp 2336 3061
imp 2290 3062
imp 3063 89
imp 3056 3064
imp 3065 89
imp 3066 89
imp 3035 3067
imp 3068 89
imp 3069 89
imp 3034 3070
imp 3071 89
imp 755 2136
all 3073
all 3074
imp 3075 849
imp 3076 89
imp 3077 89
imp 247 3078
imp 3079 89
imp 3080 89
all 3081
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
imp 2243 1634
* 1 591
= 3088 0
imp 3089 1634
imp 1643 2264
all 3091
all 3092
imp 3093 1664
imp 3094 89
imp 3095 89
imp 247 3096
imp 3097 89
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
all 3102
imp 3103 89
= 1043 997
imp 3105 89
imp 3104 3106
imp 3107 89
imp 3108 89
all 3109
imp 3110 89
imp 3089 89
imp 3112 3061
imp 2290 3113
imp 3114 89
imp 3111 3115
imp 3116 89
imp 3117 89
imp 3090 3118
imp 3119 89
imp 3120 89
imp 3087 3121
imp 3122 89
imp 3086 3123
imp 3072 3124
imp 2336 3125
imp 2290 3126
all 3127
= 762 0
imp 3129 89
imp 2374 1494
imp 3129 1494
imp 2977 2392
all 3133
all 3134
imp 3135 2996
imp 3136 89
imp 3137 89
imp 247 3138
imp 3139 89
imp 3140 89
all 3141
imp 3142 89
imp 3143 89
all 3144
imp 3145 89
= 1043 795
imp 3147 89
imp 3146 3148
imp 3149 89
imp 3150 89
all 3151
imp 3152 89
= 2416 112
imp 3154 89
all 3155
imp 3156 89
imp 3157 89
imp 3130 3158
imp 2415 3159
imp 3160 89
imp 3153 3161
imp 3162 89
imp 3163 89
imp 3132 3164
imp 3165 89
imp 3166 89
imp 3131 3167
imp 3168 89
imp 755 2264
all 3170
all 3171
imp 3172 849
imp 3173 89
imp 3174 89
imp 247 3175
imp 3176 89
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
+ 127 5
= 3184 0
imp 2374 3185
* 1 762
= 3187 0
imp 3188 3185
+ 1234 591
= 169 3190
imp 3191 89
all 3192
imp 3193 89
imp 3194 2392
all 3195
all 3196
+ 762 267
s 3198
* 3199 5
s 3200
= 737 3201
imp 3202 89
all 3203
imp 3204 89
* 1 3201
+ 3206 112
= 17 3207
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
imp 3205 3212
imp 3213 89
imp 3214 89
imp 3197 3215
imp 3216 89
imp 3217 89
imp 247 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
= 1043 1085
imp 3227 89
imp 3226 3228
imp 3229 89
imp 3230 89
all 3231
imp 3232 89
imp 3188 89
imp 3234 3158
imp 2415 3235
imp 3236 89
imp 3233 3237
imp 3238 89
imp 3239 89
imp 3189 3240
imp 3241 89
imp 3242 89
imp 3186 3243
imp 3244 89
imp 3183 3245
imp 3169 3246
imp 3130 3247
imp 2415 3248
all 3249
all 3250
= 795 0
imp 3252 89
imp 2763 1335
imp 3252 1335
imp 1277 2783
all 3256
all 3257
imp 3258 1297
imp 3259 89
imp 3260 89
imp 247 3261
imp 3262 89
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
all 3267
imp 3268 89
= 1043 1234
imp 3270 89
imp 3269 3271
imp 3272 89
imp 3273 89
all 3274
imp 3275 89
= 2811 112
imp 3277 89
all 3278
imp 3279 89
imp 3280 89
imp 3253 3281
imp 2809 3282
imp 3283 89
imp 3276 3284
imp 3285 89
imp 3286 89
imp 3255 3287
imp 3288 89
imp 3289 89
imp 3254 3290
imp 3291 89
imp 755 2392
all 3293
all 3294
imp 3295 849
imp 3296 89
imp 3297 89
imp 247 3298
imp 3299 89
imp 3300 89
all 3301
imp 3302 89
imp 3303 89
all 3304
imp 3305 89
imp 2763 1634
* 1 795
= 3308 0
imp 3309 1634
imp 1643 2783
all 3311
all 3312
imp 3313 1664
imp 3314 89
imp 3315 89
imp 247 3316
imp 3317 89
imp 3318 89
all 3319
imp 3320 89
imp 3321 89
all 3322
imp 3323 89
= 1043 1235
imp 3325 89
imp 3324 3326
imp 3327 89
imp 3328 89
all 3329
imp 3330 89
imp 3309 89
imp 3332 3281
imp 2809 3333
imp 3334 89
imp 3331 3335
imp 3336 89
imp 3337 89
imp 3310 3338
imp 3339 89
imp 3340 89
imp 3307 3341
imp 3342 89
imp 3306 3343
imp 3292 3344
imp 3253 3345
imp 2809 3346
all 3347
all 3348
all 3349
imp 2855 1335
imp 1277 2873
all 3352
all 3353
imp 3354 1297
imp 3355 89
imp 3356 89
imp 247 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
imp 3365 1528
imp 3366 89
imp 3367 89
all 3368
imp 3369 89
= 2897 112
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
imp 1538 3375
imp 2896 3376
imp 3377 89
imp 3370 3378
imp 3379 89
imp 3380 89
imp 1495 3381
imp 3382 89
imp 3383 89
imp 3351 3384
imp 3385 89
imp 755 2783
all 3387
all 3388
imp 3389 849
imp 3390 89
imp 3391 89
imp 247 3392
imp 3393 89
imp 3394 89
all 3395
imp 3396 89
imp 3397 89
all 3398
imp 3399 89
imp 2855 1634
imp 1643 2873
all 3402
all 3403
imp 3404 1664
imp 3405 89
imp 3406 89
imp 247 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
imp 3415 1677
imp 3416 89
imp 3417 89
all 3418
imp 3419 89
imp 1683 3375
imp 2896 3421
imp 3422 89
imp 3420 3423
imp 3424 89
imp 3425 89
imp 1638 3426
imp 3427 89
imp 3428 89
imp 3401 3429
imp 3430 89
imp 3400 3431
imp 3386 3432
imp 1538 3433
imp 2896 3434
all 3435
all 3436
all 3437
all 3438
spec 1703 584 2479
spec 3439 267 3440
spec 3350 5 3441
spec 3251 1 3442
spec 3128 127 3443
spec 3033 112 3444
mp 1781 3445 2479
mp 1827 3446 2479
mp 1838 3447 2479
mp 2949 3448 2479
mp 2675 2925 3449
spec 2622 17 3450
mp 2594 3451 2479
mp 2554 2479 3452
intro 3453
gen 3454
mp 1840 2479 3455
intro 3456
dne 3457
intro 3458
intro 3459
intro 3460
gen 3461
gen 3462
gen 3463
intro 3464
intro 3465
gen 3466
gen 3467
gen 3468
mp 1854 2552 3469
intro 3470
= 133 0
imp 1735 3472
= 268 0
imp 3474 3472
+ 1234 762
= 169 3476
imp 3477 89
all 3478
imp 3479 89
imp 3480 1755
all 3481
all 3482
s 1115
* 3484 5
s 3485
= 737 3486
imp 3487 89
all 3488
imp 3489 89
* 1 3486
+ 3491 112
= 17 3492
imp 3493 89
all 3494
imp 3495 89
imp 3496 89
imp 3490 3497
imp 3498 89
imp 3499 89
imp 3483 3500
imp 3501 89
imp 3502 89
imp 247 3503
imp 3504 89
imp 3505 89
all 3506
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
* 17 584
= 1636 3512
imp 3513 89
imp 3511 3514
imp 3515 89
imp 3516 89
all 3517
imp 3518 89
imp 3474 89
= 1783 127
imp 3521 89
all 3522
imp 3523 89
imp 3524 89
imp 3520 3525
imp 1781 3526
imp 3527 89
imp 3519 3528
imp 3529 89
imp 3530 89
imp 3475 3531
imp 3532 89
imp 3533 89
imp 3473 3534
imp 3535 89
= 232 51
imp 3537 89
all 3538
imp 3539 89
spec 181 51 2479
= 2111 5
imp 3542 89
all 3543
imp 3544 89
= 232 5
imp 3546 89
all 3547
imp 3548 89
imp 3545 3549
imp 2162 3550
= 232 17
imp 3552 89
all 3553
imp 3554 89
imp 108 3549
imp 3555 3556
all 3557
spec 125 231 2479
spec 3558 584 3559
spec 3551 51 3560
mp 1781 3561 2479
mp 1735 3562 2479
mp 3540 3541 3563
intro 3564
dne 3565
intro 3566
mp 3473 2479 3567
= 0 268
= 304 3512
imp 3570 89
all 3571
imp 3572 89
= 0 1
imp 3574 89
imp 317 3575
spec 189 0 2479
spec 3576 268 3577
= 304 584
imp 3579 89
all 3580
imp 3581 89
= 304 148
imp 3583 89
all 3584
imp 3585 89
imp 317 3586
imp 565 3587
spec 324 5 2479
spec 3588 267 3589
imp 1560 1067
imp 3591 89
imp 3592 89
imp 247 3593
imp 3594 89
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
all 3599
imp 3600 89
imp 1769 317
imp 3086 317
all 3603
= 304 591
imp 3605 89
all 3606
imp 3607 89
spec 1618 584 2479
= 304 231
imp 3610 89
all 3611
imp 3612 89
imp 3549 317
imp 3613 3614
imp 108 317
imp 313 3616
all 3617
spec 125 51 2479
spec 3618 231 3619
spec 3615 584 3620
spec 102 51 2479
mp 3613 3621 3622
mp 1781 3623 2479
mp 3608 3609 3624
spec 3604 17 3625
spec 3602 5 3626
mp 3601 3627 2479
mp 313 3590 3628
= 0 267
imp 3630 89
= 2 584
imp 3632 89
all 3633
imp 3634 89
imp 3575 317
imp 97 3636
spec 210 0 2479
spec 3637 267 3638
spec 97 267 2479
mp 3635 3639 3640
refl 0
law 3642
subst 191 0 267 2479 3643
mp 1804 2479 3644
intro 3645
mp 3631 3641 3646
mp 3582 3629 3647
mp 3573 3578 3648
= 1 3512
refl 268
law 3651
subst 3650 268 0 2479 3652
mp 3569 3649 3653
intro 3654
mp 3474 3655 2479
intro 3656
dne 3657
intro 3658
mp 3475 2479 3659
= 2518 1650
imp 3661 89
all 3662
imp 3663 89
+ 1655 2516
= 17 3665
imp 3666 89
all 3667
imp 3668 89
imp 3669 89
imp 3664 3670
imp 3671 89
imp 3672 89
imp 1646 3673
imp 3674 89
imp 3675 89
imp 247 3676
imp 3677 89
imp 3678 89
all 3679
imp 3680 89
imp 3681 89
all 3682
imp 3683 89
* 64 112
= 3685 268
imp 3686 89
imp 3684 3687
imp 3688 89
spec 3517 64 2479
s 1913
+ 3691 1
= 3692 3486
imp 3693 89
all 3694
imp 3695 89
+ 3491 1913
= 17 3697
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
imp 3696 3702
imp 3703 89
imp 3704 89
imp 3483 3705
imp 3706 89
imp 3707 89
imp 247 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
imp 1769 3716
+ 1496 584
= 169 3718
imp 3719 89
all 3720
imp 3721 89
imp 3722 2136
all 3723
all 3724
+ 795 127
s 3726
* 3727 5
s 3728
= 1125 3729
imp 3730 89
all 3731
imp 3732 89
* 1 3729
+ 3734 1123
= 17 3735
imp 3736 89
all 3737
imp 3738 89
imp 3739 89
imp 3733 3740
imp 3741 89
imp 3742 89
imp 3725 3743
imp 3744 89
imp 3745 89
imp 247 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
all 3752
imp 3753 89
imp 3086 3754
all 3755
+ 1739 584
= 169 3757
imp 3758 89
all 3759
imp 3760 89
imp 3761 2264
all 3762
all 3763
+ 1234 127
s 3765
* 3766 5
s 3767
= 1125 3768
imp 3769 89
all 3770
imp 3771 89
* 1 3768
+ 3773 1123
= 17 3774
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
imp 3772 3779
imp 3780 89
imp 3781 89
imp 3764 3782
imp 3783 89
imp 3784 89
imp 247 3785
imp 3786 89
imp 3787 89
all 3788
imp 3789 89
imp 3790 89
all 3791
imp 3792 89
imp 3183 3793
all 3794
all 3795
imp 3007 3796
imp 1119 2392
all 3798
all 3799
imp 3800 1143
imp 3801 89
imp 3802 89
imp 247 3803
imp 3804 89
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
imp 3306 3811
all 3812
all 3813
imp 3086 3814
all 3815
spec 1160 584 2479
spec 3816 127 3817
spec 3797 1 3818
mp 1526 3819 2479
spec 3756 17 3820
spec 3717 5 3821
mp 3601 3822 2479
mp 3684 2479 3823
* 5 17
* 3825 127
= 3826 1
* 5 1043
* 5 127
* 17 3829
= 3830 70
refl 3828
law 3832
subst 3831 1043 267 2479 3833
* 5 112
* 1 3835
= 1 3830
= 3830 1
* 3825 1
* 5 70
= 3839 3840
spec 86 1 2479
spec 85 5 3842
spec 3841 112 3843
* 59 112
* 69 127
= 3846 1636
= 70 1364
spec 66 5 2479
spec 3848 1 3849
refl 3845
law 3851
subst 3847 59 64 3850 3852
= 1 3846
* 148 1
* 112 59
= 3855 3856
all 3857
spec 86 5 2479
spec 3858 1 3859
spec 84 112 3860
subst 3854 3845 3828 3861 3852
subst 3838 3845 3685 3853 3862
subst 3838 3685 3836 3844 3863
subst 3837 3828 3836 3864 3833
subst 3827 3836 3828 3865 3844
subst 3827 3828 268 3834 3866
mp 3686 3824 3867
intro 3868
mp 3689 3690 3869
intro 3870
mp 3519 2479 3871
imp 1735 1494
imp 1804 1494
= 1636 584
imp 3875 89
imp 3007 3876
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
imp 1827 3525
imp 1781 3882
imp 3883 89
imp 3881 3884
imp 3885 89
imp 3886 89
imp 3874 3887
imp 3888 89
imp 3889 89
imp 3873 3890
imp 3891 89
imp 2115 1804
imp 2185 1804
= 169 1496
imp 3895 89
all 3896
imp 3897 89
imp 3898 2136
all 3899
all 3900
s 795
* 3902 5
s 3903
= 737 3904
imp 3905 89
all 3906
imp 3907 89
* 1 3904
+ 3909 112
= 17 3910
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
imp 3908 3915
imp 3916 89
imp 3917 89
imp 3901 3918
imp 3919 89
imp 3920 89
imp 247 3921
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
imp 3929 2202
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
imp 3934 2211
imp 3935 89
imp 3936 89
imp 3894 3937
imp 3938 89
imp 3939 89
imp 3893 3940
imp 3941 89
imp 3942 2210
imp 2347 2338
all 3944
imp 2850 2841
all 3946
all 3947
spec 1439 584 2479
spec 3948 267 3949
spec 3945 127 3950
spec 3943 112 3951
mp 3892 3952 2479
mp 1781 3953 2479
mp 1827 3954 2479
intro 3955
intro 3956
mp 3527 3872 3957
intro 3958
mp 3530 3660 3959
intro 3960
mp 3533 3568 3961
intro 3962
intro 3963
mp 1527 2479 2479
intro 3965
intro 3966
mp 1529 2479 3967
intro 3968
dne 3969
mp 1527 3964 3970
intro 3971
mp 1526 2479 2479
intro 3973
intro 3974
mp 1529 2479 3975
intro 3976
dne 3977
mp 1526 3972 3978
intro 3979
mp 1530 3980 2479
mp 3536 2479 3981
intro 3982
gen 3983
mp 1532 2479 3984
intro 3985
dne 3986
intro 3987
mp 1546 2479 2479
intro 3989
intro 3990
mp 1548 2479 3991
intro 3992
dne 3993
mp 1546 3988 3994
intro 3995
mp 1533 2479 2479
intro 3997
intro 3998
mp 1548 2479 3999
intro 4000
dne 4001
mp 1533 3996 4002
intro 4003
mp 1549 2479 2479
intro 4005
intro 4006
mp 1551 2479 4007
intro 4008
dne 4009
mp 1549 4004 4010
intro 4011
mp 1495 2479 2479
intro 4013
intro 4014
mp 1551 2479 4015
intro 4016
dne 4017
mp 1495 4012 4018
intro 4019
mp 1552 2479 2479
intro 4021
intro 4022
mp 1554 2479 4023
intro 4024
dne 4025
mp 1552 4020 4026
intro 4027
mp 1493 2479 2479
intro 4029
intro 4030
mp 1554 2479 4031
intro 4032
dne 4033
mp 1493 4028 4034
intro 4035
mp 1555 4036 2479
intro 4037
intro 4038
intro 4039
intro 4040
gen 4041
gen 4042
gen 4043
gen 4044
gen 4045
gen 4046
mp 1704 3471 4047
intro 4048
imp 992 317
all 4050
imp 1616 4051
all 4052
imp 964 317
all 4054
ind 1616
= 1 5
imp 251 845
all 4058
all 4059
imp 4060 953
imp 4061 89
imp 4062 89
imp 247 4063
imp 4064 89
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
imp 4071 965
spec 967 5 2479
spec 4072 1 4073
mp 964 4074 2479
refl 1
law 4076
subst 4057 1 51 4075 4077
spec 92 51 2479
subst 317 51 1 4078 4079
intro 4080
gen 4081
mp 4055 4056 4082
= 169 1281
imp 4084 89
all 4085
imp 4086 89
imp 4087 1012
all 4088
all 4089
s 635
* 4091 5
s 4092
= 737 4093
imp 4094 89
all 4095
imp 4096 89
* 1 4093
+ 4098 112
= 17 4099
imp 4100 89
all 4101
imp 4102 89
imp 4103 89
imp 4097 4104
imp 4105 89
imp 4106 89
imp 4090 4107
imp 4108 89
imp 4109 89
imp 247 4110
imp 4111 89
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
imp 1168 1352
imp 4119 89
imp 4120 89
imp 247 4121
imp 4122 89
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
= 5 1636
imp 4130 89
imp 4129 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
imp 4118 4136
imp 865 1100
all 4138
all 4139
imp 4140 981
imp 4141 89
imp 4142 89
imp 247 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
* 1 267
= 5 4152
imp 4153 89
imp 1264 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
imp 4151 4159
all 4160
spec 1053 17 2479
spec 4161 5 4162
spec 4137 1 4163
mp 992 4164 2479
mp 1044 2479 2479
intro 4166
intro 4167
mp 1046 2479 4168
intro 4169
dne 4170
refl 5
law 4172
subst 1607 5 1043 4171 4173
spec 324 1 2479
spec 323 112 4175
imp 4129 317
spec 4177 1 2479
mp 1042 2479 2479
intro 4179
intro 4180
mp 1046 2479 4181
intro 4182
dne 4183
mp 1042 4178 4184
mp 317 4176 4185
mp 432 4186 2479
subst 317 1043 5 4174 4187
mp 313 2479 4188
intro 4189
gen 4190
mp 1049 4165 4191
intro 4192
dne 4193
intro 4194
gen 4195
intro 4196
gen 4197
mp 4053 4083 4198
intro 4199
gen 4200
mp 1619 4049 4201
intro 4202
= 5 112
imp 1804 1218
= 1364 584
imp 4206 89
imp 1769 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
= 1783 17
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
imp 1827 4217
imp 1781 4218
imp 4219 89
imp 4212 4220
imp 4221 89
imp 4222 89
imp 4205 4223
imp 4224 89
imp 4225 89
imp 1736 4226
imp 4227 89
imp 3007 1821
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
imp 4233 1830
imp 4234 89
imp 4235 89
imp 3874 4236
imp 4237 89
imp 4238 89
imp 3873 4239
imp 4240 89
= 17 127
imp 4241 4242
imp 4228 4243
imp 2185 1335
= 1043 591
imp 4246 89
imp 2571 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
= 2164 112
imp 4253 89
all 4254
imp 4255 89
imp 4256 89
imp 2208 4257
imp 2162 4258
imp 4259 89
imp 4252 4260
imp 4261 89
imp 4262 89
imp 4245 4263
imp 4264 89
imp 4265 89
imp 2555 4266
imp 4267 89
imp 2219 1595
imp 4268 4269
all 4270
imp 2243 1494
imp 2313 1494
imp 2977 2264
all 4274
all 4275
imp 4276 2996
imp 4277 89
imp 4278 89
imp 247 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
imp 4287 3051
imp 4288 89
imp 4289 89
all 4290
imp 4291 89
imp 4292 3064
imp 4293 89
imp 4294 89
imp 4273 4295
imp 4296 89
imp 4297 89
imp 4272 4298
imp 4299 89
= 127 5
imp 2347 4301
imp 4300 4302
all 4303
all 4304
imp 2374 1335
imp 3129 1335
imp 1277 2392
all 4308
all 4309
imp 4310 1297
imp 4311 89
imp 4312 89
imp 247 4313
imp 4314 89
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
imp 4321 3148
imp 4322 89
imp 4323 89
all 4324
imp 4325 89
imp 4326 3161
imp 4327 89
imp 4328 89
imp 4307 4329
imp 4330 89
imp 4331 89
imp 4306 4332
imp 4333 89
imp 3129 1400
= 64 795
imp 4336 89
imp 2450 4337
imp 4338 89
imp 4339 89
all 4340
imp 4341 89
imp 3130 2421
imp 2415 4343
imp 4344 89
imp 4342 4345
imp 4346 89
imp 4347 89
imp 4335 4348
imp 4349 89
imp 4350 89
imp 2436 4351
imp 4352 89
imp 4353 1595
imp 4334 4354
all 4355
all 4356
all 4357
imp 3269 1528
imp 4359 89
imp 4360 89
all 4361
imp 4362 89
imp 1538 3281
imp 2809 4364
imp 4365 89
imp 4363 4366
imp 4367 89
imp 4368 89
imp 1495 4369
imp 4370 89
imp 4371 89
imp 3254 4372
imp 4373 89
imp 2797 1573
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
imp 1538 2816
imp 2809 4380
imp 4381 89
imp 4379 4382
imp 4383 89
imp 4384 89
imp 1557 4385
imp 4386 89
imp 4387 89
imp 2764 4388
imp 4389 89
imp 4390 1595
imp 4374 4391
all 4392
all 4393
all 4394
all 4395
spec 1602 267 2479
spec 4396 127 4397
spec 4358 5 4398
spec 4305 1 4399
spec 4271 112 4400
spec 4244 17 4401
mp 1594 4402 2479
mp 1555 4403 2479
mp 4204 2479 4404
intro 4405
gen 4406
mp 1605 2479 4407
intro 4408
dne 4409
intro 4410
gen 4411
intro 4412
gen 4413
gen 4414
gen 4415
gen 4416
mp 1614 4203 4417
intro 4418
imp 1492 89
= 25 127
imp 4421 89
all 4422
imp 4423 89
= 1329 5
imp 4425 89
all 4426
imp 4427 89
= 8 267
imp 4429 89
all 4430
imp 4431 89
= 127 1
imp 4432 4433
imp 4428 4434
spec 214 112 2479
spec 4435 5 4436
= 59 584
imp 4438 89
all 4439
imp 4440 89
imp 1526 4441
all 4442
imp 4443 1314
imp 1314 4443
imp 4445 89
imp 4444 4446
imp 1571 1572
all 4448
imp 1769 1820
all 4450
= 59 591
imp 4452 89
all 4453
imp 4454 89
imp 3007 4455
all 4456
= 1329 112
imp 4458 89
all 4459
imp 4460 89
imp 4457 4461
imp 4461 4457
imp 4463 89
imp 4462 4464
imp 4465 89
imp 1788 4466
imp 4451 4467
imp 1827 4468
imp 1781 4469
imp 2200 2201
all 4471
= 59 762
imp 4473 89
all 4474
imp 4475 89
imp 3929 4476
all 4477
= 1488 17
imp 4479 89
all 4480
imp 4481 89
imp 4478 4482
imp 4482 4478
imp 4484 89
imp 4483 4485
imp 4486 89
imp 2169 4487
imp 4472 4488
imp 2208 4489
imp 2162 4490
all 4491
imp 2328 1265
all 4493
= 169 1739
imp 4495 89
all 4496
imp 4497 89
imp 4498 2264
all 4499
all 4500
s 1234
* 4502 5
s 4503
= 737 4504
imp 4505 89
all 4506
imp 4507 89
* 1 4504
+ 4509 112
= 17 4510
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
imp 4508 4515
imp 4516 89
imp 4517 89
imp 4501 4518
imp 4519 89
imp 4520 89
imp 247 4521
imp 4522 89
imp 4523 89
all 4524
imp 4525 89
imp 4526 89
all 4527
imp 4528 89
imp 4529 569
all 4530
= 1731 17
imp 4532 89
all 4533
imp 4534 89
imp 4531 4535
imp 4535 4531
imp 4537 89
imp 4536 4538
imp 4539 89
imp 2297 4540
imp 4494 4541
imp 1219 4542
imp 2290 4543
all 4544
all 4545
imp 2450 1265
all 4547
imp 4321 569
all 4549
imp 4550 1314
imp 1314 4550
imp 4552 89
imp 4551 4553
imp 4554 89
imp 2421 4555
imp 4548 4556
imp 1219 4557
imp 2415 4558
all 4559
all 4560
all 4561
spec 1327 267 2479
spec 4562 112 4563
spec 4546 127 4564
spec 4492 5 4565
spec 4470 1 4566
= 1731 5
imp 4568 89
all 4569
imp 4570 89
imp 4571 89
= 7 591
imp 4573 89
all 4574
imp 4575 89
imp 4572 4576
spec 631 267 2479
spec 4577 51 4578
mp 4420 4579 2479
mp 1537 4567 4580
mp 1538 4581 2479
imp 1769 1821
imp 4583 89
imp 4584 89
all 4585
imp 4586 89
imp 4587 1830
imp 4588 89
imp 4589 89
imp 4205 4590
imp 4591 89
imp 4592 89
imp 1736 4593
imp 4594 89
imp 4595 4451
imp 2219 4472
all 4597
imp 2328 1403
imp 4599 89
imp 4600 89
all 4601
imp 4602 89
imp 1219 2297
imp 2290 4604
imp 4605 89
imp 4603 4606
imp 4607 89
imp 4608 89
imp 1402 4609
imp 4610 89
imp 4611 89
imp 2312 4612
imp 4613 89
imp 4614 4494
all 4615
all 4616
spec 1434 267 2479
spec 4617 127 4618
spec 4598 5 4619
spec 4596 1 4620
mp 1594 4621 2479
mp 4449 4582 4622
imp 4595 1829
imp 2219 2210
all 4625
imp 4614 4605
all 4627
all 4628
spec 1439 267 2479
spec 4629 127 4630
spec 4626 5 4631
spec 4624 1 4632
mp 1594 4633 2479
mp 1537 4634 4580
mp 1538 4635 2479
mp 1583 4623 4636
mp 4444 2479 2479
intro 4638
intro 4639
mp 4447 4637 4640
intro 4641
dne 4642
imp 4241 4457
imp 2200 4476
all 4645
imp 2219 4646
all 4647
imp 2328 569
all 4649
imp 4614 4650
all 4651
all 4652
spec 1446 267 2479
spec 4653 127 4654
spec 4648 112 4655
spec 4644 17 4656
mp 1555 4657 2479
mp 4443 4643 4658
mp 1314 4437 4659
imp 1571 4441
all 4661
imp 4662 4424
imp 4424 4662
imp 4664 89
imp 4663 4665
imp 1526 1527
all 4667
imp 3007 1820
all 4669
imp 1769 4455
all 4671
= 113 267
imp 4673 89
all 4674
imp 4675 89
imp 4672 4676
imp 4676 4672
imp 4678 89
imp 4677 4679
imp 4680 89
imp 1788 4681
imp 4670 4682
imp 1827 4683
imp 1781 4684
imp 2571 4476
all 4686
imp 4687 1314
imp 1314 4687
imp 4689 89
imp 4688 4690
imp 4691 89
imp 2169 4692
imp 4472 4693
imp 2208 4694
imp 2162 4695
all 4696
imp 4287 569
all 4698
= 1329 17
imp 4700 89
all 4701
imp 4702 89
imp 4699 4703
imp 4703 4699
imp 4705 89
imp 4704 4706
imp 4707 89
imp 2297 4708
imp 4494 4709
imp 1219 4710
imp 2290 4711
all 4712
all 4713
spec 4562 5 4563
spec 4714 127 4715
spec 4697 112 4716
spec 4685 17 4717
mp 1537 4718 4580
mp 1538 4719 2479
imp 4241 4670
spec 4598 112 4619
spec 4721 17 4722
mp 1555 4723 2479
mp 4668 4720 4724
imp 4241 1829
spec 4626 112 4631
spec 4726 17 4727
mp 1555 4728 2479
mp 1537 4729 4580
mp 1538 4730 2479
mp 1544 4725 4731
mp 4663 2479 2479
intro 4733
intro 4734
mp 4666 4732 4735
intro 4736
dne 4737
imp 4595 4672
spec 4648 5 4655
spec 4739 1 4740
mp 1594 4741 2479
mp 4662 4738 4742
mp 4424 4660 4743
mp 1595 2479 4744
intro 4745
imp 1571 1456
imp 4747 89
imp 4748 89
all 4749
imp 4750 89
imp 1466 1583
imp 1537 4752
imp 4753 89
imp 4751 4754
imp 4755 89
imp 4756 89
imp 1454 4757
imp 4758 89
imp 4759 89
imp 1556 4760
imp 4761 89
imp 1453 1218
imp 1769 1456
imp 4764 89
imp 4765 89
all 4766
imp 4767 89
imp 1466 1788
imp 1781 4769
imp 4770 89
imp 4768 4771
imp 4772 89
imp 4773 89
imp 4763 4774
imp 4775 89
imp 4776 89
imp 1736 4777
imp 4778 89
imp 4779 1218
imp 2200 1456
imp 4781 89
imp 4782 89
all 4783
imp 4784 89
imp 1466 2169
imp 2162 4786
imp 4787 89
imp 4785 4788
imp 4789 89
imp 4790 89
imp 1454 4791
imp 4792 89
imp 4793 89
imp 2184 4794
imp 4795 89
imp 4796 1400
all 4797
spec 1481 267 2479
spec 4798 5 4799
spec 4780 1 4800
imp 191 1218
= 1364 5
imp 4803 89
imp 1769 4804
imp 4805 89
imp 4806 89
all 4807
imp 4808 89
imp 192 4217
imp 1781 4810
imp 4811 89
imp 4809 4812
imp 4813 89
imp 4814 89
imp 4802 4815
imp 4816 89
imp 4817 89
imp 1736 4818
imp 4819 89
subst 4820 127 0 2479 2479
mp 4762 4801 4821
subst 1607 5 0 4822 4173
imp 1453 1335
= 1043 0
imp 4825 89
imp 1526 4826
imp 4827 89
imp 4828 89
all 4829
imp 4830 89
imp 1466 1544
imp 1537 4832
imp 4833 89
imp 4831 4834
imp 4835 89
imp 4836 89
imp 4824 4837
imp 4838 89
imp 4839 89
imp 1493 4840
imp 4841 89
imp 1453 1494
imp 3007 1456
imp 4844 89
imp 4845 89
all 4846
imp 4847 89
imp 4848 4771
imp 4849 89
imp 4850 89
imp 4843 4851
imp 4852 89
imp 4853 89
imp 3873 4854
imp 4855 89
imp 4856 1494
spec 4798 112 4799
spec 4857 17 4858
imp 191 1494
= 1636 5
imp 4861 89
imp 3007 4862
imp 4863 89
imp 4864 89
all 4865
imp 4866 89
imp 192 3525
imp 1781 4868
imp 4869 89
imp 4867 4870
imp 4871 89
imp 4872 89
imp 4860 4873
imp 4874 89
imp 4875 89
imp 3873 4876
imp 4877 89
subst 4878 127 0 2479 2479
mp 4842 4859 4879
subst 4433 0 5 4823 4880
mp 1595 2479 4881
intro 4882
mp 1538 4746 4883
intro 4884
dne 4885
mp 1595 2479 4886
intro 4887
imp 4595 1736
imp 2219 2184
all 4890
imp 4614 2312
all 4892
all 4893
spec 1486 267 2479
spec 4894 127 4895
spec 4891 5 4896
spec 4889 1 4897
mp 1594 4898 2479
mp 1492 4899 2479
subst 1607 5 0 4900 4173
imp 4241 3873
spec 4891 112 4896
spec 4902 17 4903
mp 1555 4904 2479
mp 1492 4905 2479
subst 4433 0 5 4901 4906
mp 1595 2479 4907
intro 4908
mp 4420 4888 4909
intro 4910
dne 4911
intro 4912
intro 4913
gen 4914
gen 4915
gen 4916
gen 4917
gen 4918
gen 4919
mp 1603 4419 4920
intro 4921
mp 1399 2479 2479
intro 4923
mp 1420 2479 2479
intro 4925
intro 4926
mp 1422 2479 4927
intro 4928
dne 4929
mp 1420 4924 4930
intro 4931
mp 1408 2479 2479
intro 4933
intro 4934
mp 1422 2479 4935
intro 4936
dne 4937
mp 1408 4932 4938
intro 4939
mp 1423 2479 2479
intro 4941
intro 4942
mp 1425 2479 4943
intro 4944
dne 4945
mp 1423 4940 4946
intro 4947
mp 1402 2479 2479
intro 4949
intro 4950
mp 1425 2479 4951
intro 4952
dne 4953
mp 1402 4948 4954
intro 4955
mp 1426 2479 2479
intro 4957
intro 4958
mp 1428 2479 4959
intro 4960
dne 4961
mp 1426 4956 4962
intro 4963
mp 1401 2479 2479
intro 4965
intro 4966
mp 1428 2479 4967
intro 4968
dne 4969
mp 1401 4964 4970
intro 4971
mp 1429 4972 2479
intro 4973
intro 4974
gen 4975
gen 4976
gen 4977
gen 4978
mp 1487 4922 4979
intro 4980
mp 1453 2479 3643
intro 4982
mp 1469 2479 2479
intro 4984
intro 4985
mp 1471 2479 4986
intro 4987
dne 4988
mp 1469 4983 4989
intro 4990
mp 1461 2479 2479
intro 4992
intro 4993
mp 1471 2479 4994
intro 4995
dne 4996
mp 1461 4991 4997
intro 4998
mp 1472 2479 2479
intro 5000
intro 5001
mp 1474 2479 5002
intro 5003
dne 5004
mp 1472 4999 5005
intro 5006
mp 1454 2479 2479
intro 5008
intro 5009
mp 1474 2479 5010
intro 5011
dne 5012
mp 1454 5007 5013
intro 5014
mp 1475 2479 2479
intro 5016
intro 5017
mp 1477 2479 5018
intro 5019
dne 5020
mp 1475 5015 5021
intro 5022
mp 1452 2479 2479
intro 5024
intro 5025
mp 1477 2479 5026
intro 5027
dne 5028
mp 1452 5023 5029
intro 5030
mp 1478 5031 2479
intro 5032
gen 5033
gen 5034
gen 5035
mp 1482 4981 5036
intro 5037
spec 567 5 2479
imp 1363 1365
imp 1555 5040
imp 3007 4207
imp 5042 89
imp 5043 89
all 5044
imp 5045 89
imp 5046 4220
imp 5047 89
imp 5048 89
imp 3874 5049
imp 5050 89
imp 5051 89
imp 3873 5052
imp 5053 89
imp 1526 1572
imp 5054 5055
all 5056
imp 1819 1820
imp 2973 5058
all 5059
all 5060
imp 2278 1366
imp 5062 89
imp 5063 89
all 5064
imp 5065 89
= 2292 17
imp 5067 89
all 5068
imp 5069 89
imp 5070 89
imp 1372 5071
imp 2290 5072
imp 5073 89
imp 5066 5074
imp 5075 89
imp 5076 89
imp 1336 5077
imp 5078 89
imp 5079 89
imp 2244 5080
imp 5081 89
imp 2200 1265
imp 5082 5083
all 5084
all 5085
all 5086
spec 1394 127 2479
spec 5087 112 5088
spec 5061 17 5089
spec 5057 5 5090
spec 5041 1 5091
mp 1388 5092 2479
mp 1209 5093 2479
mp 1265 5039 5094
intro 5095
intro 5096
gen 5097
intro 5098
gen 5099
gen 5100
gen 5101
gen 5102
mp 1447 5038 5103
intro 5104
mp 1412 2479 2479
mp 1219 5106 2479
intro 5107
mp 1420 5108 4930
intro 5109
mp 1408 5110 4938
intro 5111
mp 1423 5112 4946
intro 5113
mp 1402 5114 4954
intro 5115
mp 1426 5116 4962
intro 5117
mp 1401 5118 4970
intro 5119
mp 1429 5120 2479
intro 5121
intro 5122
intro 5123
gen 5124
gen 5125
gen 5126
gen 5127
mp 1440 5105 5128
intro 5129
intro 5094
gen 5131
intro 5132
gen 5133
gen 5134
gen 5135
gen 5136
mp 1435 5130 5137
intro 5138
= 3825 127
imp 1339 1184
imp 5141 89
imp 5142 89
imp 247 5143
imp 5144 89
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
all 5149
imp 5150 89
= 634 1283
imp 5152 89
all 5153
imp 5154 89
+ 1288 127
= 17 5156
imp 5157 89
all 5158
imp 5159 89
imp 5160 89
imp 5155 5161
imp 5162 89
imp 5163 89
imp 1515 5164
imp 5165 89
imp 5166 89
imp 247 5167
imp 5168 89
imp 5169 89
all 5170
imp 5171 89
imp 5172 89
all 5173
imp 5174 89
imp 1526 104
imp 5175 5176
= 634 2982
imp 5178 89
all 5179
imp 5180 89
+ 2987 127
= 17 5182
imp 5183 89
all 5184
imp 5185 89
imp 5186 89
imp 5181 5187
imp 5188 89
imp 5189 89
imp 2980 5190
imp 5191 89
imp 5192 89
imp 247 5193
imp 5194 89
imp 5195 89
all 5196
imp 5197 89
imp 5198 89
all 5199
imp 5200 89
imp 3007 104
imp 5201 5202
all 5203
imp 2189 1067
imp 5205 89
imp 5206 89
imp 247 5207
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
all 5213
imp 5214 89
imp 2200 104
imp 5215 5216
all 5217
all 5218
spec 1083 267 2479
spec 5219 112 5220
spec 5204 1 5221
spec 5177 5 5222
mp 1363 5223 2479
mp 5151 5224 2479
subst 1527 1 5 5225 2479
intro 5226
mp 1365 2479 2479
intro 5228
intro 5229
mp 1367 2479 5230
intro 5231
dne 5232
mp 1365 5227 5233
intro 5234
mp 1363 2479 2479
intro 5236
intro 5237
mp 1367 2479 5238
intro 5239
dne 5240
mp 1363 5235 5241
intro 5242
mp 1368 5243 2479
mp 5140 2479 5244
intro 5245
gen 5246
mp 1370 2479 5247
intro 5248
dne 5249
intro 5250
mp 1379 2479 2479
intro 5252
intro 5253
mp 1381 2479 5254
intro 5255
dne 5256
mp 1379 5251 5257
intro 5258
mp 1371 2479 2479
intro 5260
intro 5261
mp 1381 2479 5262
intro 5263
dne 5264
mp 1371 5259 5265
intro 5266
mp 1382 2479 2479
intro 5268
intro 5269
mp 1384 2479 5270
intro 5271
dne 5272
mp 1382 5267 5273
intro 5274
mp 1336 2479 2479
intro 5276
intro 5277
mp 1384 2479 5278
intro 5279
dne 5280
mp 1336 5275 5281
intro 5282
mp 1385 2479 2479
intro 5284
intro 5285
mp 1387 2479 5286
intro 5287
dne 5288
mp 1385 5283 5289
intro 5290
mp 1334 2479 2479
intro 5292
intro 5293
mp 1387 2479 5294
intro 5295
dne 5296
mp 1334 5291 5297
intro 5298
mp 1388 5299 2479
intro 5300
intro 5301
gen 5302
gen 5303
gen 5304
gen 5305
gen 5306
mp 1395 5139 5307
intro 5308
imp 1264 89
all 5310
imp 755 1512
all 5312
all 5313
imp 5314 849
imp 5315 89
imp 5316 89
imp 247 5317
imp 5318 89
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
all 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
spec 907 127 2479
spec 5328 5 5329
imp 2977 1512
all 5331
all 5332
imp 5333 2996
imp 5334 89
imp 5335 89
imp 247 5336
imp 5337 89
imp 5338 89
all 5339
imp 5340 89
imp 5341 89
all 5342
imp 5343 89
imp 5344 89
all 5345
imp 755 1755
all 5347
all 5348
imp 5349 849
imp 5350 89
imp 5351 89
imp 247 5352
imp 5353 89
imp 5354 89
all 5355
imp 5356 89
imp 5357 89
all 5358
imp 5359 89
imp 5360 89
all 5361
imp 5362 89
spec 907 267 2479
spec 5363 127 5364
* 17 591
* 5366 1
= 5367 267
imp 5368 89
all 5369
imp 5370 89
= 1783 112
imp 5372 89
all 5373
imp 5374 89
* 17 112
= 5367 5376
imp 5377 89
all 5378
imp 5379 89
* 112 762
* 5381 1
= 5382 148
imp 5383 89
all 5384
imp 5385 89
imp 5386 2168
imp 1219 5387
* 146 1
* 127 5
= 5389 5390
imp 5391 89
all 5392
imp 5393 89
imp 5394 912
imp 1372 5395
all 5396
spec 1228 5 2479
spec 5397 584 5398
spec 5388 17 5399
= 267 1
subst 1607 5 0 2479 4173
spec 49 17 2479
subst 4825 0 5 5402 5403
= 1 5376
refl 3825
law 5406
subst 5405 3825 127 2479 5407
subst 5401 3825 0 5404 5408
mp 1494 2479 5409
intro 5410
mp 1705 5400 5411
= 5382 5
imp 5413 89
all 5414
imp 5415 89
subst 5416 127 3825 5408 2479
mp 5380 5412 5417
mp 5375 2479 5418
intro 5419
= 5367 5
imp 5421 89
all 5422
imp 5423 89
= 5382 17
imp 5425 89
all 5426
imp 5427 89
imp 912 5416
imp 5428 5429
* 127 795
* 5431 1
= 5432 17
imp 5433 89
all 5434
imp 5435 89
= 5432 5
imp 5437 89
all 5438
imp 5439 89
imp 912 5440
imp 5436 5441
all 5442
spec 920 922 2479
spec 5443 1 5444
spec 5430 127 5445
= 169 2028
imp 5447 89
all 5448
imp 5449 89
imp 5450 1512
all 5451
all 5452
s 5431
+ 5454 1
s 861
* 5456 5
s 5457
= 5455 5458
imp 5459 89
all 5460
imp 5461 89
* 1 5458
+ 5463 5431
= 17 5464
imp 5465 89
all 5466
imp 5467 89
imp 5468 89
imp 5462 5469
imp 5470 89
imp 5471 89
imp 5453 5472
imp 5473 89
imp 5474 89
imp 247 5475
imp 5476 89
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
all 5481
imp 5482 89
= 634 584
imp 5484 89
all 5485
imp 5486 89
= 1706 591
imp 5488 89
all 5489
imp 5490 89
= 169 3902
imp 5492 89
all 5493
imp 5494 89
imp 5495 1755
all 5496
all 5497
* 267 1234
s 5499
+ 5500 1
s 1281
* 5502 5
s 5503
= 5501 5504
imp 5505 89
all 5506
imp 5507 89
* 1 5504
+ 5509 5499
= 17 5510
imp 5511 89
all 5512
imp 5513 89
imp 5514 89
imp 5508 5515
imp 5516 89
imp 5517 89
imp 5498 5518
imp 5519 89
imp 5520 89
imp 247 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
imp 5526 89
all 5527
imp 5528 89
imp 3898 1755
all 5530
all 5531
imp 5532 3918
imp 5533 89
imp 5534 89
imp 247 5535
imp 5536 89
imp 5537 89
all 5538
imp 5539 89
imp 5540 89
all 5541
imp 5542 89
imp 5543 5416
imp 5529 5544
imp 5491 5545
= 1942 762
imp 5547 89
all 5548
imp 5549 89
= 169 4502
imp 5551 89
all 5552
imp 5553 89
imp 5554 2136
all 5555
all 5556
s 2028
* 5558 5
s 5559
= 634 5560
imp 5561 89
all 5562
imp 5563 89
* 1 5560
+ 5565 127
= 17 5566
imp 5567 89
all 5568
imp 5569 89
imp 5570 89
imp 5564 5571
imp 5572 89
imp 5573 89
imp 5557 5574
imp 5575 89
imp 5576 89
imp 247 5577
imp 5578 89
imp 5579 89
all 5580
imp 5581 89
imp 5582 89
all 5583
imp 5584 89
imp 4498 2136
all 5586
all 5587
imp 5588 4518
imp 5589 89
imp 5590 89
imp 247 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
imp 5596 89
all 5597
imp 5598 89
imp 5599 912
imp 5585 5600
imp 5550 5601
all 5602
= 1970 112
imp 5604 89
all 5605
imp 5606 89
s 1496
= 169 5608
imp 5609 89
all 5610
imp 5611 89
imp 5612 2264
all 5613
all 5614
s 3902
* 5616 5
s 5617
= 634 5618
imp 5619 89
all 5620
imp 5621 89
* 1 5618
+ 5623 127
= 17 5624
imp 5625 89
all 5626
imp 5627 89
imp 5628 89
imp 5622 5629
imp 5630 89
imp 5631 89
imp 5615 5632
imp 5633 89
imp 5634 89
imp 247 5635
imp 5636 89
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
all 5641
imp 5642 89
imp 2328 912
imp 5643 5644
imp 5607 5645
all 5646
all 5647
imp 2395 1184
imp 5649 89
imp 5650 89
imp 247 5651
imp 5652 89
imp 5653 89
all 5654
imp 5655 89
imp 5656 89
all 5657
imp 5658 89
imp 2450 912
imp 5659 5660
imp 132 5661
all 5662
all 5663
all 5664
spec 1216 584 2479
spec 5665 371 5666
spec 5648 267 5667
spec 5603 922 5668
spec 5546 1 5669
= 1488 127
imp 5671 89
all 5672
imp 5673 89
imp 5674 89
spec 4577 112 4578
mp 5675 5676 2479
mp 5487 5670 5677
imp 1165 1512
all 5679
all 5680
imp 5681 1184
imp 5682 89
imp 5683 89
imp 247 5684
imp 5685 89
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
all 5690
imp 5691 89
imp 1277 1755
all 5693
all 5694
imp 5695 1297
imp 5696 89
imp 5697 89
imp 247 5698
imp 5699 89
imp 5700 89
all 5701
imp 5702 89
imp 5703 89
all 5704
imp 5705 89
* 112 1234
s 5707
+ 5708 1
= 5709 5504
imp 5710 89
all 5711
imp 5712 89
+ 5509 5707
= 17 5714
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
imp 5713 5719
imp 5720 89
imp 5721 89
imp 5498 5722
imp 5723 89
imp 5724 89
imp 247 5725
imp 5726 89
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
all 5731
imp 5732 89
imp 5706 5733
imp 865 2136
all 5735
all 5736
* 112 1496
s 5738
+ 5739 1
= 5740 874
imp 5741 89
all 5742
imp 5743 89
+ 879 5738
= 17 5745
imp 5746 89
all 5747
imp 5748 89
imp 5749 89
imp 5744 5750
imp 5751 89
imp 5752 89
imp 5737 5753
imp 5754 89
imp 5755 89
imp 247 5756
imp 5757 89
imp 5758 89
all 5759
imp 5760 89
imp 5761 89
all 5762
imp 5763 89
imp 3086 5764
all 5765
spec 902 584 2479
spec 5766 112 5767
spec 5734 5 5768
mp 5692 5769 2479
mp 5483 5678 5770
mp 5344 5771 2479
mp 5424 5446 5772
imp 5543 4441
spec 5774 1 2479
mp 5344 5775 2479
mp 440 5773 5776
mp 5371 5420 5777
intro 5778
imp 5706 1527
spec 5780 5 2479
mp 5692 5781 2479
mp 5140 5779 5782
mp 89 2479 5783
intro 5784
gen 5785
mp 5346 5365 5786
intro 5787
dne 5788
mp 89 2479 5789
intro 5790
gen 5791
mp 5311 5330 5792
intro 5793
dne 5794
intro 5795
dne 5796
intro 5797
mp 1315 2479 5798
imp 5681 1352
imp 5800 89
imp 5801 89
imp 247 5802
imp 5803 89
imp 5804 89
all 5805
imp 5806 89
imp 5807 89
all 5808
imp 5809 89
imp 5810 89
all 5811
spec 5363 17 5364
= 70 267
imp 5814 89
all 5815
imp 5816 89
= 1413 17
imp 5818 89
all 5819
imp 5820 89
imp 912 1417
imp 5821 5822
all 5823
spec 920 5 2479
spec 5824 1 5825
spec 918 127 5826
imp 5333 5190
imp 5828 89
imp 5829 89
imp 247 5830
imp 5831 89
imp 5832 89
all 5833
imp 5834 89
imp 5835 89
all 5836
imp 5837 89
= 1731 267
imp 5839 89
all 5840
imp 5841 89
= 1706 3904
imp 5843 89
all 5844
imp 5845 89
+ 3909 267
= 17 5847
imp 5848 89
all 5849
imp 5850 89
imp 5851 89
imp 5846 5852
imp 5853 89
imp 5854 89
imp 5532 5855
imp 5856 89
imp 5857 89
imp 247 5858
imp 5859 89
imp 5860 89
all 5861
imp 5862 89
imp 5863 89
all 5864
imp 5865 89
imp 5706 916
imp 5866 5867
imp 5842 5868
= 2111 584
imp 5870 89
all 5871
imp 5872 89
= 634 4504
imp 5874 89
all 5875
imp 5876 89
+ 4509 127
= 17 5878
imp 5879 89
all 5880
imp 5881 89
imp 5882 89
imp 5877 5883
imp 5884 89
imp 5885 89
imp 5588 5886
imp 5887 89
imp 5888 89
imp 247 5889
imp 5890 89
imp 5891 89
all 5892
imp 5893 89
imp 5894 89
all 5895
imp 5896 89
imp 2977 2136
all 5898
all 5899
imp 5900 2996
imp 5901 89
imp 5902 89
imp 247 5903
imp 5904 89
imp 5905 89
all 5906
imp 5907 89
imp 5908 89
all 5909
imp 5910 89
imp 5911 912
imp 5897 5912
imp 5873 5913
all 5914
= 2239 112
imp 5916 89
all 5917
imp 5918 89
= 169 2120
imp 5920 89
all 5921
imp 5922 89
imp 5923 2264
all 5924
all 5925
* 5608 5
s 5927
= 634 5928
imp 5929 89
all 5930
imp 5931 89
* 1 5928
+ 5933 127
= 17 5934
imp 5935 89
all 5936
imp 5937 89
imp 5938 89
imp 5932 5939
imp 5940 89
imp 5941 89
imp 5926 5942
imp 5943 89
imp 5944 89
imp 247 5945
imp 5946 89
imp 5947 89
all 5948
imp 5949 89
imp 5950 89
all 5951
imp 5952 89
imp 5953 5644
imp 5919 5954
all 5955
all 5956
spec 5665 267 5666
spec 5957 112 5958
spec 5915 5 5959
spec 5869 1 5960
mp 5674 5961 2479
mp 5838 5962 2479
mp 5810 5963 2479
mp 912 5827 5964
spec 438 17 2479
spec 5780 1 2479
mp 5810 5967 2479
mp 1365 5966 5968
intro 5969
mp 440 5965 5970
mp 5817 2479 5971
intro 5972
gen 5973
mp 5812 5813 5974
intro 5975
dne 5976
intro 5977
gen 5978
intro 5979
mp 1316 5799 5980
intro 5981
intro 5982
intro 5983
intro 5984
intro 5985
gen 5986
gen 5987
gen 5988
gen 5989
gen 5990
mp 1328 5309 5991
intro 5992
spec 328 1 2479
= 127 193
imp 5995 89
all 5996
spec 198 112 2479
mp 1372 5998 2479
= 148 17
* 148 193
= 6001 220
* 146 193
* 112 193
= 6003 6004
= 146 112
imp 6005 6006
* 1123 193
= 6008 221
= 1123 5
imp 6009 6010
all 6011
spec 229 148 2479
spec 6012 17 6013
spec 6007 1 6014
= 5389 326
* 146 267
= 6017 1
* 1913 5
* 17 127
* 1916 17
= 6021 1
= 1268 4152
spec 66 127 2479
spec 6023 17 6024
subst 6022 146 6020 6025 2479
* 5 2516
= 1 6021
* 2516 5
* 127 267
* 6030 17
= 6031 1
* 112 3829
* 17 267
* 127 6034
= 6035 1
* 3835 127
* 6020 1
* 17 1413
= 6038 6039
spec 3858 112 3859
spec 6040 127 6041
* 148 127
= 6017 4152
= 1413 1636
spec 66 112 2479
spec 6045 5 6046
refl 6043
law 6048
subst 6044 148 3835 6047 6049
= 1 6017
* 127 70
= 5389 6052
* 267 5
* 6054 1
* 267 59
= 6055 6056
all 6057
spec 86 112 2479
spec 6058 5 6059
spec 6053 127 6060
subst 6051 6043 6033 6061 6049
subst 6036 6043 6037 6050 6062
subst 6036 6037 6027 6042 6063
* 112 5390
* 267 17
* 127 6066
= 6067 1413
spec 6023 5 6024
refl 6065
law 6070
subst 6068 5390 3829 6069 6071
* 6030 1
* 127 1268
= 6073 6074
spec 6058 127 6059
spec 6075 5 6076
subst 6032 6065 6033 6072 6077
subst 6032 6033 6027 6064 6078
= 6021 1364
spec 6023 112 6024
refl 6019
law 6082
subst 6080 1913 2516 6081 6083
subst 6022 6029 6027 6079 6084
subst 6028 6019 6027 6085 6083
subst 6018 6037 6027 6042 6050
subst 6018 6027 6019 6086 6087
subst 6018 6019 6020 6026 6088
subst 6016 127 193 2479 6089
mp 6002 6015 6090
mp 6000 2479 6091
intro 6092
gen 6093
mp 5997 5999 6094
intro 6095
dne 6096
mp 909 5994 6097
intro 6098
mp 330 2479 6099
intro 6100
gen 6101
mp 1223 2479 6102
intro 6103
dne 6104
intro 6105
intro 6106
gen 6107
gen 6108
gen 6109
mp 1229 5993 6110
intro 6111
spec 5363 1 5364
= 1413 112
imp 6114 89
all 6115
imp 6116 89
= 1706 1283
imp 6118 89
all 6119
imp 6120 89
+ 1288 267
= 17 6122
imp 6123 89
all 6124
imp 6125 89
imp 6126 89
imp 6121 6127
imp 6128 89
imp 6129 89
imp 1515 6130
imp 6131 89
imp 6132 89
imp 247 6133
imp 6134 89
imp 6135 89
all 6136
imp 6137 89
imp 6138 89
all 6139
imp 6140 89
* 584 112
s 6142
+ 6143 1
= 6144 1283
imp 6145 89
all 6146
imp 6147 89
+ 1288 6142
= 17 6149
imp 6150 89
all 6151
imp 6152 89
imp 6153 89
imp 6148 6154
imp 6155 89
imp 6156 89
imp 1515 6157
imp 6158 89
imp 6159 89
imp 247 6160
imp 6161 89
imp 6162 89
all 6163
imp 6164 89
imp 6165 89
all 6166
imp 6167 89
* 591 127
s 6169
+ 6170 1
= 6171 2982
imp 6172 89
all 6173
imp 6174 89
+ 2987 6169
= 17 6176
imp 6177 89
all 6178
imp 6179 89
imp 6180 89
imp 6175 6181
imp 6182 89
imp 6183 89
imp 2980 6184
imp 6185 89
imp 6186 89
imp 247 6187
imp 6188 89
imp 6189 89
all 6190
imp 6191 89
imp 6192 89
all 6193
imp 6194 89
= 5390 1
imp 3007 6196
imp 6195 6197
= 634 3904
imp 6199 89
all 6200
imp 6201 89
+ 3909 127
= 17 6203
imp 6204 89
all 6205
imp 6206 89
imp 6207 89
imp 6202 6208
imp 6209 89
imp 6210 89
imp 3901 6211
imp 6212 89
imp 6213 89
imp 247 6214
imp 6215 89
imp 6216 89
all 6217
imp 6218 89
imp 6219 89
all 6220
imp 6221 89
imp 3929 104
imp 6222 6223
all 6224
imp 2317 1067
imp 6226 89
imp 6227 89
imp 247 6228
imp 6229 89
imp 6230 89
all 6231
imp 6232 89
imp 6233 89
all 6234
imp 6235 89
imp 2328 104
imp 6236 6237
all 6238
all 6239
spec 1083 584 2479
spec 6240 127 6241
spec 6225 326 6242
spec 6198 17 6243
imp 583 1755
all 6245
all 6246
* 371 5
s 6248
= 6171 6249
imp 6250 89
all 6251
imp 6252 89
* 1 6249
+ 6254 6169
= 17 6255
imp 6256 89
all 6257
imp 6258 89
imp 6259 89
imp 6253 6260
imp 6261 89
imp 6262 89
imp 6247 6263
imp 6264 89
imp 6265 89
imp 247 6266
imp 6267 89
imp 6268 89
all 6269
imp 6270 89
imp 6271 89
all 6272
imp 6273 89
+ 1496 591
= 169 6275
imp 6276 89
all 6277
imp 6278 89
imp 6279 1755
all 6280
all 6281
* 591 112
s 6283
+ 6284 1
+ 795 267
s 6286
* 6287 5
s 6288
= 6285 6289
imp 6290 89
all 6291
imp 6292 89
* 1 6289
+ 6294 6283
= 17 6295
imp 6296 89
all 6297
imp 6298 89
imp 6299 89
imp 6293 6300
imp 6301 89
imp 6302 89
imp 6282 6303
imp 6304 89
imp 6305 89
imp 247 6306
imp 6307 89
imp 6308 89
all 6309
imp 6310 89
imp 6311 89
all 6312
imp 6313 89
imp 1819 6314
imp 3761 2136
all 6316
all 6317
* 762 112
s 6319
+ 6320 1
= 6321 3768
imp 6322 89
all 6323
imp 6324 89
+ 3773 6319
= 17 6326
imp 6327 89
all 6328
imp 6329 89
imp 6330 89
imp 6325 6331
imp 6332 89
imp 6333 89
imp 6318 6334
imp 6335 89
imp 6336 89
imp 247 6337
imp 6338 89
imp 6339 89
all 6340
imp 6341 89
imp 6342 89
all 6343
imp 6344 89
imp 3086 6345
all 6346
= 1942 2982
imp 6348 89
all 6349
imp 6350 89
+ 2987 584
= 17 6352
imp 6353 89
all 6354
imp 6355 89
imp 6356 89
imp 6351 6357
imp 6358 89
imp 6359 89
imp 5333 6360
imp 6361 89
imp 6362 89
imp 247 6363
imp 6364 89
imp 6365 89
all 6366
imp 6367 89
imp 6368 89
all 6369
imp 6370 89
+ 2120 584
= 169 6372
imp 6373 89
all 6374
imp 6375 89
imp 6376 2264
all 6377
all 6378
+ 1496 127
s 6380
* 6381 5
s 6382
= 1125 6383
imp 6384 89
all 6385
imp 6386 89
* 1 6383
+ 6388 1123
= 17 6389
imp 6390 89
all 6391
imp 6392 89
imp 6393 89
imp 6387 6394
imp 6395 89
imp 6396 89
imp 6379 6397
imp 6398 89
imp 6399 89
imp 247 6400
imp 6401 89
imp 6402 89
all 6403
imp 6404 89
imp 6405 89
all 6406
imp 6407 89
imp 3183 6408
all 6409
all 6410
imp 5543 6411
spec 3816 267 3817
spec 6412 112 6413
mp 6371 6414 2479
spec 6347 5 6415
spec 6315 1 6416
mp 5325 6417 2479
subst 6274 547 127 2479 6418
mp 6168 6244 6419
mp 6141 6420 2479
= 326 326
= 1413 5390
imp 6423 89
spec 6424 1 2479
refl 326
law 6426
mp 6422 6425 6427
intro 6428
subst 1272 326 17 6421 6429
mp 6117 2479 6430
intro 6431
gen 6432
mp 5327 6113 6433
intro 6434
dne 6435
mp 330 2479 6436
intro 6437
gen 6438
mp 131 2479 6439
intro 6440
dne 6441
intro 6442
intro 6443
intro 6444
gen 6445
gen 6446
gen 6447
gen 6448
gen 6449
mp 1217 6112 6450
intro 6451
+ 762 861
= 169 6453
imp 6454 89
all 6455
imp 6456 89
imp 6457 1100
all 6458
all 6459
+ 584 633
s 6461
* 6462 5
s 6463
= 1125 6464
imp 6465 89
all 6466
imp 6467 89
* 1 6464
+ 6469 1123
= 17 6470
imp 6471 89
all 6472
imp 6473 89
imp 6474 89
imp 6468 6475
imp 6476 89
imp 6477 89
imp 6460 6478
imp 6479 89
imp 6480 89
imp 247 6481
imp 6482 89
imp 6483 89
all 6484
imp 6485 89
imp 6486 89
all 6487
imp 6488 89
imp 4151 6489
all 6490
imp 1156 6491
all 6492
imp 251 1012
all 6494
all 6495
imp 6496 953
imp 6497 89
imp 6498 89
imp 247 6499
imp 6500 89
imp 6501 89
all 6502
imp 6503 89
imp 6504 89
all 6505
imp 6506 89
+ 591 0
= 169 6508
imp 6509 89
all 6510
imp 6511 89
imp 6512 1012
all 6513
all 6514
+ 267 0
s 6516
* 6517 5
s 6518
= 3692 6519
imp 6520 89
all 6521
imp 6522 89
* 1 6519
+ 6524 1913
= 17 6525
imp 6526 89
all 6527
imp 6528 89
imp 6529 89
imp 6523 6530
imp 6531 89
imp 6532 89
imp 6515 6533
imp 6534 89
imp 6535 89
imp 247 6536
imp 6537 89
imp 6538 89
all 6539
imp 6540 89
imp 6541 89
all 6542
imp 6543 89
imp 6507 6544
all 6545
ind 1156
+ 762 0
= 169 6548
imp 6549 89
all 6550
imp 6551 89
imp 6552 1100
all 6553
all 6554
+ 584 0
s 6556
* 6557 5
s 6558
= 737 6559
imp 6560 89
all 6561
imp 6562 89
* 1 6559
+ 6564 112
= 17 6565
imp 6566 89
all 6567
imp 6568 89
imp 6569 89
imp 6563 6570
imp 6571 89
imp 6572 89
imp 6555 6573
imp 6574 89
imp 6575 89
imp 247 6576
imp 6577 89
imp 6578 89
all 6579
imp 6580 89
imp 6581 89
all 6582
imp 6583 89
= 1 69
= 70 17
imp 251 1100
all 6587
all 6588
imp 6589 953
imp 6590 89
imp 6591 89
imp 247 6592
imp 6593 89
imp 6594 89
all 6595
imp 6596 89
imp 6597 89
all 6598
imp 6599 89
imp 6600 965
spec 967 112 2479
spec 6601 1 6602
mp 6507 6603 2479
subst 4057 1 51 6604 4077
spec 53 5 2479
subst 6586 51 1 6605 6606
refl 59
law 6608
subst 6585 59 5 6607 6609
imp 583 1100
all 6611
all 6612
= 1706 6249
imp 6614 89
all 6615
imp 6616 89
+ 6254 267
= 17 6618
imp 6619 89
all 6620
imp 6621 89
imp 6622 89
imp 6617 6623
imp 6624 89
imp 6625 89
imp 6613 6626
imp 6627 89
imp 6628 89
imp 247 6629
imp 6630 89
imp 6631 89
all 6632
imp 6633 89
imp 6634 89
all 6635
imp 6636 89
+ 17 0
+ 112 0
= 1 6639
add0 17
law 6641
refl 6638
law 6643
subst 6640 6638 17 6642 6644
subst 6637 17 6638 6645 2479
subst 6584 5 59 6610 6646
intro 6647
gen 6648
mp 6546 6547 6649
imp 4087 1250
all 6651
all 6652
imp 6653 4107
imp 6654 89
imp 6655 89
imp 247 6656
imp 6657 89
imp 6658 89
all 6659
imp 6660 89
imp 6661 89
all 6662
imp 6663 89
= 5 3008
imp 6665 89
imp 5810 6666
imp 6667 89
imp 6668 89
all 6669
imp 6670 89
imp 6664 6671
imp 865 1512
all 6673
all 6674
imp 6675 981
imp 6676 89
imp 6677 89
imp 247 6678
imp 6679 89
imp 6680 89
all 6681
imp 6682 89
imp 6683 89
all 6684
imp 6685 89
= 5 3088
imp 6687 89
imp 1819 6688
imp 6689 89
imp 6690 89
all 6691
imp 6692 89
imp 6686 6693
all 6694
spec 1053 127 2479
spec 6695 5 6696
spec 6672 1 6697
mp 4151 6698 2479
+ 795 1281
= 169 6700
imp 6701 89
all 6702
imp 6703 89
imp 6704 1250
all 6705
all 6706
* 584 127
s 6708
+ 6709 1
+ 591 635
s 6711
* 6712 5
s 6713
= 6710 6714
imp 6715 89
all 6716
imp 6717 89
* 1 6714
+ 6719 6708
= 17 6720
imp 6721 89
all 6722
imp 6723 89
imp 6724 89
imp 6718 6725
imp 6726 89
imp 6727 89
imp 6707 6728
imp 6729 89
imp 6730 89
imp 247 6731
imp 6732 89
imp 6733 89
all 6734
imp 6735 89
imp 6736 89
all 6737
imp 6738 89
+ 1234 2028
= 169 6740
imp 6741 89
all 6742
imp 6743 89
imp 6744 1512
all 6745
all 6746
s 6453
* 6748 5
s 6749
= 737 6750
imp 6751 89
all 6752
imp 6753 89
* 1 6750
+ 6755 112
= 17 6756
imp 6757 89
all 6758
imp 6759 89
imp 6760 89
imp 6754 6761
imp 6762 89
imp 6763 89
imp 6747 6764
imp 6765 89
imp 6766 89
imp 247 6767
imp 6768 89
imp 6769 89
all 6770
imp 6771 89
imp 6772 89
all 6773
imp 6774 89
* 326 267
* 5390 584
= 6777 1
* 112 4152
* 127 922
= 6780 1413
subst 1607 5 4152 2479 4173
refl 6779
law 6783
subst 6781 4152 5 6782 6784
* 1 869
= 1 6780
= 6780 1
* 1043 267
* 3829 1
* 5 1413
= 6790 6791
spec 85 112 3842
spec 6792 267 6793
= 6777 3008
spec 6045 1 6046
refl 6776
law 6797
subst 6795 326 1043 6796 6798
= 1 6777
* 5390 1
* 127 59
= 6801 6802
spec 6058 1 6059
spec 6803 267 6804
subst 6800 6776 6779 6805 6798
subst 6788 6776 6789 6799 6806
subst 6788 6789 6786 6794 6807
subst 6787 6779 6786 6808 6784
subst 6778 6789 6786 6794 6799
subst 6778 6786 6779 6809 6810
subst 6778 6779 148 6785 6811
imp 583 1512
all 6813
all 6814
* 6169 795
s 6816
+ 6817 1
= 6818 6249
imp 6819 89
all 6820
imp 6821 89
+ 6254 6816
= 17 6823
imp 6824 89
all 6825
imp 6826 89
imp 6827 89
imp 6822 6828
imp 6829 89
imp 6830 89
imp 6815 6831
imp 6832 89
imp 6833 89
imp 247 6834
imp 6835 89
imp 6836 89
all 6837
imp 6838 89
imp 6839 89
all 6840
imp 6841 89
s 133
+ 127 168
+ 267 112
s 6845
= 6846 1
+ 17 127
+ 51 6848
+ 267 371
= 1 6850
= 6850 1
+ 51 17
+ 127 6853
+ 51 112
+ 267 6855
= 6856 1
+ 51 133
+ 51 6845
= 6859 304
+ 1 267
= 1329 6861
spec 15 127 2479
spec 6862 17 6863
refl 6858
law 6865
subst 6860 133 6848 6864 6866
+ 267 304
+ 51 1329
= 6868 6869
+ 584 8
+ 5 1488
= 6871 6872
all 6873
spec 34 127 2479
spec 6874 51 6875
spec 6870 17 6876
subst 6857 6858 6849 6867 6877
= 6850 1329
= 371 1
+ 17 51
= 113 1842
spec 15 17 2479
spec 6882 51 6883
+ 112 51
= 1 6885
= 6885 1
s 6638
s 6639
= 6889 193
refl 6888
law 6891
subst 6890 6638 17 6642 6892
addS 17 0
law 6894
subst 6887 6888 168 6893 6895
refl 6881
law 6897
subst 6886 6881 168 6896 6898
subst 6880 6881 6853 6884 6899
refl 6844
law 6901
subst 6879 168 6853 6900 6902
subst 6852 6854 6849 6878 6903
subst 6851 6844 6849 6904 6902
+ 6848 51
+ 112 267
+ 6907 51
= 6908 1
+ 51 127
+ 17 6910
+ 112 304
+ 51 113
= 6912 6913
+ 127 8
+ 5 128
= 6915 6916
all 6917
spec 34 17 2479
spec 6918 51 6919
spec 6914 127 6920
+ 127 51
+ 17 6922
+ 267 51
+ 112 6924
= 6925 113
spec 6862 51 6863
refl 6923
law 6928
subst 6926 6922 6910 6927 6929
+ 6907 1
+ 112 1329
= 6931 6932
+ 3184 1
= 6934 6915
all 6935
spec 23 17 2479
spec 6936 127 6937
spec 6933 51 6938
subst 6909 6923 6911 6930 6939
subst 6909 6911 6849 6921 6940
s 6848
= 1 6908
+ 6848 0
s 6944
+ 6907 0
s 6946
= 6947 193
add0 6848
law 6949
refl 6945
law 6951
subst 6948 6944 6848 6950 6952
addS 6848 0
law 6954
subst 6909 6945 6942 6953 6955
refl 6906
law 6957
subst 6943 6906 6942 6956 6958
= 6846 193
refl 6843
law 6961
subst 6960 133 6848 6864 6962
subst 6847 6942 6906 6959 6963
subst 6847 6906 6849 6941 6964
subst 6847 6849 6844 6905 6965
imp 1643 1250
all 6967
all 6968
= 6144 1650
imp 6970 89
all 6971
imp 6972 89
+ 1655 6142
= 17 6974
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
imp 6973 6979
imp 6980 89
imp 6981 89
imp 6969 6982
imp 6983 89
imp 6984 89
imp 247 6985
imp 6986 89
imp 6987 89
all 6988
imp 6989 89
imp 6990 89
all 6991
imp 6992 89
imp 3480 1512
all 6994
all 6995
imp 6996 3500
imp 6997 89
imp 6998 89
imp 247 6999
imp 7000 89
imp 7001 89
all 7002
imp 7003 89
imp 7004 89
all 7005
imp 7006 89
s 3476
= 169 7008
imp 7009 89
all 7010
imp 7011 89
imp 7012 1512
all 7013
all 7014
* 112 795
s 7016
+ 7017 1
s 3484
* 7019 5
s 7020
= 7018 7021
imp 7022 89
all 7023
imp 7024 89
* 1 7021
+ 7026 7016
= 17 7027
imp 7028 89
all 7029
imp 7030 89
imp 7031 89
imp 7025 7032
imp 7033 89
imp 7034 89
imp 7015 7035
imp 7036 89
imp 7037 89
imp 247 7038
imp 7039 89
imp 7040 89
all 7041
imp 7042 89
imp 7043 89
all 7044
imp 7045 89
imp 7007 7046
imp 865 1755
all 7048
all 7049
= 5709 874
imp 7051 89
all 7052
imp 7053 89
+ 879 5707
= 17 7055
imp 7056 89
all 7057
imp 7058 89
imp 7059 89
imp 7054 7060
imp 7061 89
imp 7062 89
imp 7050 7063
imp 7064 89
imp 7065 89
imp 247 7066
imp 7067 89
imp 7068 89
all 7069
imp 7070 89
imp 7071 89
all 7072
imp 7073 89
imp 5360 7074
all 7075
spec 902 267 2479
spec 7076 133 7077
spec 7047 326 7078
= 6285 3486
imp 7080 89
all 7081
imp 7082 89
+ 3491 6283
= 17 7084
imp 7085 89
all 7086
imp 7087 89
imp 7088 89
imp 7083 7089
imp 7090 89
imp 7091 89
imp 6996 7092
imp 7093 89
imp 7094 89
imp 247 7095
imp 7096 89
imp 7097 89
all 7098
imp 7099 89
imp 7100 89
all 7101
imp 7102 89
imp 5810 7103
spec 7104 1 2479
mp 1264 7105 2479
mp 6993 7079 7106
subst 6842 6843 6844 6966 7107
subst 6775 6776 148 6812 7108
intro 7109
mp 4153 2479 2479
intro 7111
intro 7112
mp 4155 2479 7113
intro 7114
dne 7115
mp 4153 7110 7116
intro 7117
mp 1264 2479 2479
intro 7119
intro 7120
mp 4155 2479 7121
intro 7122
dne 7123
mp 1264 7118 7124
intro 7125
mp 4156 7126 2479
mp 6739 2479 7127
intro 7128
gen 7129
mp 4158 6699 7130
intro 7131
dne 7132
intro 7133
gen 7134
intro 7135
gen 7136
mp 6493 6650 7137
intro 7138
gen 7139
gen 7140
gen 7141
mp 1161 6452 7142
intro 7143
= 634 4093
imp 7145 89
all 7146
imp 7147 89
+ 4098 127
= 17 7149
imp 7150 89
all 7151
imp 7152 89
imp 7153 89
imp 7148 7154
imp 7155 89
imp 7156 89
imp 4090 7157
imp 7158 89
imp 7159 89
imp 247 7160
imp 7161 89
imp 7162 89
all 7163
imp 7164 89
imp 7165 89
all 7166
imp 7167 89
imp 4118 104
imp 7168 7169
all 7170
all 7171
imp 1082 7172
all 7173
= 634 234
imp 7175 89
all 7176
imp 7177 89
+ 239 127
= 17 7179
imp 7180 89
all 7181
imp 7182 89
imp 7183 89
imp 7178 7184
imp 7185 89
imp 7186 89
imp 4060 7187
imp 7188 89
imp 7189 89
imp 247 7190
imp 7191 89
imp 7192 89
all 7193
imp 7194 89
imp 7195 89
all 7196
imp 7197 89
imp 4071 104
imp 7198 7199
all 7200
all 7201
ind 1082
= 17 1
imp 6507 965
spec 967 17 2479
spec 7205 1 7206
mp 4071 7207 2479
subst 4057 1 51 7208 4077
spec 7205 5 7206
mp 7198 7210 2479
subst 7204 51 1 7209 7211
intro 7212
intro 7213
gen 7214
gen 7215
mp 7202 7203 7216
= 17 1636
imp 7218 89
imp 4129 7219
imp 7220 89
imp 7221 89
all 7222
imp 5450 1100
all 7224
all 7225
= 737 5458
imp 7227 89
all 7228
imp 7229 89
+ 5463 112
= 17 7231
imp 7232 89
all 7233
imp 7234 89
imp 7235 89
imp 7230 7236
imp 7237 89
imp 7238 89
imp 7226 7239
imp 7240 89
imp 7241 89
imp 247 7242
imp 7243 89
imp 7244 89
all 7245
imp 7246 89
imp 7247 89
all 7248
imp 7249 89
imp 1308 4154
imp 7251 89
imp 7252 89
all 7253
imp 7254 89
imp 7250 7255
imp 865 1250
all 7257
all 7258
imp 7259 981
imp 7260 89
imp 7261 89
imp 247 7262
imp 7263 89
imp 7264 89
all 7265
imp 7266 89
imp 7267 89
all 7268
imp 7269 89
imp 1571 6666
imp 7271 89
imp 7272 89
all 7273
imp 7274 89
imp 7270 7275
all 7276
spec 1053 112 2479
spec 7277 17 7278
spec 7256 5 7279
mp 7168 7280 2479
= 17 4152
imp 7282 89
imp 1308 7283
imp 7284 89
imp 7285 89
all 7286
= 634 5458
imp 7288 89
all 7289
imp 7290 89
+ 5463 127
= 17 7292
imp 7293 89
all 7294
imp 7295 89
imp 7296 89
imp 7291 7297
imp 7298 89
imp 7299 89
imp 7226 7300
imp 7301 89
imp 7302 89
imp 247 7303
imp 7304 89
imp 7305 89
all 7306
imp 7307 89
imp 7308 89
all 7309
imp 7310 89
imp 5495 1250
all 7312
all 7313
= 737 5504
imp 7315 89
all 7316
imp 7317 89
+ 5509 112
= 17 7319
imp 7320 89
all 7321
imp 7322 89
imp 7323 89
imp 7318 7324
imp 7325 89
imp 7326 89
imp 7314 7327
imp 7328 89
imp 7329 89
imp 247 7330
imp 7331 89
imp 7332 89
all 7333
imp 7334 89
imp 7335 89
all 7336
imp 7337 89
imp 5344 6666
imp 7339 89
imp 7340 89
all 7341
imp 7342 89
imp 7338 7343
spec 6695 112 6696
spec 7344 5 7345
mp 7311 7346 2479
= 112 17
= 3512 1
= 1 112
mp 7282 2479 2479
intro 7351
intro 7352
mp 7284 2479 7353
intro 7354
dne 7355
refl 17
law 7357
subst 7350 17 4152 7356 7358
= 3512 3008
imp 1280 5164
imp 7361 89
imp 7362 89
imp 247 7363
imp 7364 89
imp 7365 89
all 7366
imp 7367 89
imp 7368 89
all 7369
imp 7370 89
= 1706 2982
imp 7372 89
all 7373
imp 7374 89
+ 2987 267
= 17 7376
imp 7377 89
all 7378
imp 7379 89
imp 7380 89
imp 7375 7381
imp 7382 89
imp 7383 89
imp 5333 7384
imp 7385 89
imp 7386 89
imp 247 7387
imp 7388 89
imp 7389 89
all 7390
imp 7391 89
imp 7392 89
all 7393
imp 7394 89
imp 5344 7204
imp 7395 7396
imp 5532 6211
imp 7398 89
imp 7399 89
imp 247 7400
imp 7401 89
imp 7402 89
all 7403
imp 7404 89
imp 7405 89
all 7406
imp 7407 89
imp 5543 104
imp 7408 7409
all 7410
spec 7411 5 2479
spec 7397 1 7412
= 112 268
imp 7414 89
imp 7371 7415
mp 7371 2479 2479
intro 7417
intro 7418
mp 7416 2479 7419
intro 7420
dne 7421
mp 7371 7413 7422
mp 1308 2479 2479
intro 7424
intro 7425
mp 7284 2479 7426
intro 7427
dne 7428
mp 1308 7423 7429
subst 7360 5 1 7430 3652
subst 7349 4152 17 7359 7431
mp 7414 2479 2479
intro 7433
intro 7434
mp 7416 2479 7435
intro 7436
dne 7437
subst 4433 268 17 7432 7438
mp 7348 2479 7439
intro 7440
gen 7441
mp 7287 7347 7442
intro 7443
dne 7444
mp 37 2479 7445
intro 7446
gen 7447
mp 7223 7281 7448
intro 7449
dne 7450
intro 7451
intro 7452
gen 7453
gen 7454
intro 7455
gen 7456
mp 7174 7217 7457
gen 7458
mp 1084 7144 7459
intro 7460
imp 7223 89
= 112 4152
imp 7463 89
imp 1308 7464
imp 7465 89
imp 7466 89
all 7467
imp 7468 89
* 635 17
s 7470
= 7 7471
imp 7472 89
all 7473
imp 7474 89
* 1 7471
+ 7476 5
= 112 7477
imp 7478 89
all 7479
imp 7480 89
imp 7481 89
imp 7475 7482
imp 7483 89
imp 7484 89
all 7485
= 267 259
imp 7487 89
all 7488
imp 7489 89
imp 7490 89
imp 257 7491
imp 7492 89
imp 7493 89
all 7494
imp 7495 89
all 7496
spec 408 5 2479
spec 7497 1 7498
spec 406 112 7499
= 127 3008
imp 7501 89
imp 5344 7502
imp 7503 89
imp 7504 89
all 7505
imp 7506 89
spec 7505 1 2479
= 127 240
imp 7509 89
all 7510
imp 7511 89
imp 7512 89
imp 238 7513
imp 7514 89
= 584 259
imp 7516 89
all 7517
imp 7518 89
imp 7519 89
imp 257 7520
imp 7521 89
= 584 1092
imp 7523 89
all 7524
imp 7525 89
imp 7526 89
imp 1091 7527
imp 7528 89
imp 7522 7529
imp 1165 7530
all 7531
all 7532
= 169 1170
imp 7534 89
all 7535
imp 7536 89
+ 1175 17
= 127 7538
imp 7539 89
all 7540
imp 7541 89
imp 7542 89
imp 7537 7543
imp 7544 89
imp 7545 89
imp 7533 7546
imp 7547 89
imp 7548 89
imp 7515 7549
imp 7550 89
imp 7551 89
all 7552
imp 7553 89
spec 1306 17 2479
* 51 17
s 7556
= 232 7557
imp 7558 89
all 7559
imp 7560 89
* 1 7557
+ 7562 51
= 112 7563
imp 7564 89
all 7565
imp 7566 89
imp 7567 89
imp 7561 7568
imp 7569 89
* 271 127
s 7571
= 999 7572
imp 7573 89
all 7574
imp 7575 89
* 1 7572
+ 7577 997
= 267 7578
imp 7579 89
all 7580
imp 7581 89
imp 7582 89
imp 7576 7583
imp 7584 89
imp 819 7585
imp 996 7586
all 7587
all 7588
imp 7589 7485
imp 7590 89
imp 7591 89
imp 7570 7592
imp 7593 89
spec 7552 5 2479
mp 7570 2479 2479
= 737 2028
imp 7597 89
all 7598
imp 7599 89
= 7 456
imp 7601 89
all 7602
imp 7603 89
* 1 456
+ 7605 5
= 584 7606
imp 7607 89
all 7608
imp 7609 89
imp 7610 89
imp 7604 7611
imp 7612 89
s 371
* 7614 267
s 7615
= 1087 7616
imp 7617 89
all 7618
imp 7619 89
* 1 7616
+ 7621 1085
= 584 7622
imp 7623 89
all 7624
imp 7625 89
imp 7626 89
imp 7620 7627
imp 7628 89
imp 7613 7629
imp 7600 7630
* 271 584
s 7632
= 1237 7633
imp 7634 89
all 7635
imp 7636 89
* 1 7633
+ 7638 1235
= 591 7639
imp 7640 89
all 7641
imp 7642 89
imp 7643 89
imp 7637 7644
imp 7645 89
imp 600 7646
imp 5495 7647
all 7648
spec 7649 5 2479
spec 7631 1 7650
= 1731 1281
imp 7652 89
all 7653
imp 7654 89
= 737 762
imp 7656 89
all 7657
imp 7658 89
= 737 5
imp 7660 89
all 7661
imp 7662 89
imp 3545 7663
imp 7659 7664
= 634 17
imp 7666 89
all 7667
imp 7668 89
= 634 5
imp 7670 89
all 7671
imp 7672 89
imp 108 7673
imp 7669 7674
all 7675
spec 125 6 2479
spec 7676 584 7677
spec 7665 861 7678
mp 996 7679 2479
spec 102 584 2479
mp 7655 7680 7681
mp 4087 7651 7682
mp 819 7683 2479
intro 7684
intro 7685
gen 7686
gen 7687
mp 7589 2479 7688
mp 7484 7689 2479
intro 7690
mp 7591 7596 7691
intro 7692
mp 7594 7595 7693
intro 7694
mp 7554 7555 7695
intro 7696
mp 1308 2479 7697
* 4091 17
s 7699
= 924 7700
imp 7701 89
all 7702
imp 7703 89
* 1 7700
+ 7705 922
= 112 7706
imp 7707 89
all 7708
imp 7709 89
imp 7710 89
imp 7704 7711
imp 7712 89
= 634 7700
imp 7714 89
all 7715
imp 7716 89
+ 7705 127
= 112 7718
imp 7719 89
all 7720
imp 7721 89
imp 7722 89
imp 7717 7723
imp 7724 89
* 5456 112
s 7726
= 1706 7727
imp 7728 89
all 7729
imp 7730 89
* 1 7727
+ 7732 267
= 127 7733
imp 7734 89
all 7735
imp 7736 89
imp 7737 89
imp 7731 7738
imp 7739 89
= 7 7727
imp 7741 89
all 7742
imp 7743 89
+ 7732 5
= 127 7745
imp 7746 89
all 7747
imp 7748 89
imp 7749 89
imp 7744 7750
imp 7751 89
imp 7752 4433
imp 7740 7753
* 5502 127
s 7755
= 169 7756
imp 7757 89
all 7758
imp 7759 89
* 1 7756
+ 7761 17
= 267 7762
imp 7763 89
all 7764
imp 7765 89
imp 7766 89
imp 7760 7767
imp 7768 89
= 7 7756
imp 7770 89
all 7771
imp 7772 89
+ 7761 5
= 267 7774
imp 7775 89
all 7776
imp 7777 89
imp 7778 89
imp 7773 7779
imp 7780 89
imp 7781 104
imp 7769 7782
all 7783
= 169 456
imp 7785 89
all 7786
imp 7787 89
+ 7605 17
= 584 7789
imp 7790 89
all 7791
imp 7792 89
imp 7793 89
imp 7788 7794
imp 7795 89
imp 7613 104
imp 7796 7797
all 7798
all 7799
= 591 534
imp 7801 89
all 7802
imp 7803 89
imp 7804 89
imp 532 7805
imp 7806 89
= 591 689
imp 7808 89
all 7809
imp 7810 89
imp 7811 89
imp 688 7812
imp 7813 89
imp 7814 104
imp 7807 7815
all 7816
all 7817
all 7818
spec 702 17 2479
spec 7819 5 7820
spec 7800 633 7821
spec 7784 112 7822
spec 7754 4152 7823
mp 7725 7824 2479
= 1706 635
imp 7826 89
all 7827
imp 7828 89
= 1942 861
imp 7830 89
all 7831
imp 7832 89
* 861 112
s 7834
= 7 7835
imp 7836 89
all 7837
imp 7838 89
* 1 7835
+ 7840 5
= 127 7841
imp 7842 89
all 7843
imp 7844 89
imp 7845 89
imp 7839 7846
imp 7847 89
= 832 7727
imp 7849 89
all 7850
imp 7851 89
+ 7732 830
= 127 7853
imp 7854 89
all 7855
imp 7856 89
imp 7857 89
imp 7852 7858
imp 7859 89
imp 7848 7860
imp 7833 7861
imp 4087 7586
all 7863
spec 7864 127 2479
spec 7862 1 7865
spec 92 633 2479
mp 7829 7866 7867
mp 7484 7868 2479
mp 7713 7825 7869
mp 7463 7698 7870
intro 7871
mp 7466 7508 7872
intro 7873
mp 7507 2479 7874
intro 7875
gen 7876
mp 7486 7500 7877
intro 7878
dne 7879
intro 7880
mp 980 2479 2479
intro 7882
intro 7883
mp 982 2479 7884
intro 7885
dne 7886
mp 980 7881 7887
intro 7888
mp 868 2479 2479
intro 7890
intro 7891
mp 982 2479 7892
intro 7893
dne 7894
mp 868 7889 7895
intro 7896
mp 983 2479 2479
intro 7898
intro 7899
mp 985 2479 7900
intro 7901
dne 7902
mp 983 7897 7903
intro 7904
mp 247 2479 2479
intro 7906
intro 7907
mp 985 2479 7908
intro 7909
dne 7910
mp 247 7905 7911
intro 7912
mp 986 7913 2479
mp 7469 2479 7914
intro 7915
gen 7916
mp 988 2479 7917
intro 7918
dne 7919
mp 7462 2479 7920
intro 7921
gen 7922
mp 991 2479 7923
intro 7924
dne 7925
intro 7926
gen 7927
gen 7928
gen 7929
mp 1054 7461 7930
intro 7931
= 5 51
= 17 51
= 634 7557
imp 7935 89
all 7936
imp 7937 89
+ 7562 127
= 112 7939
imp 7940 89
all 7941
imp 7942 89
imp 7943 89
imp 7938 7944
imp 7945 89
= 7 7557
imp 7947 89
all 7948
imp 7949 89
+ 7562 5
= 112 7951
imp 7952 89
all 7953
imp 7954 89
imp 7955 89
imp 7950 7956
imp 7957 89
= 112 1
imp 7958 7959
imp 7946 7960
* 51 112
s 7962
= 169 7963
imp 7964 89
all 7965
imp 7966 89
* 1 7963
+ 7968 17
= 127 7969
imp 7970 89
all 7971
imp 7972 89
imp 7973 89
imp 7967 7974
imp 7975 89
= 7 7963
imp 7977 89
all 7978
imp 7979 89
+ 7968 5
= 127 7981
imp 7982 89
all 7983
imp 7984 89
imp 7985 89
imp 7980 7986
imp 7987 89
imp 7988 104
imp 7976 7989
all 7990
= 584 534
imp 7992 89
all 7993
imp 7994 89
imp 7995 89
imp 532 7996
imp 7997 89
= 584 689
imp 7999 89
all 8000
imp 8001 89
imp 8002 89
imp 688 8003
imp 8004 89
imp 8005 104
imp 7998 8006
all 8007
all 8008
all 8009
spec 702 5 2479
spec 8010 1 8011
spec 700 0 8012
spec 7991 17 8013
spec 7961 51 8014
mp 952 8015 2479
mp 247 8016 2479
intro 8017
mp 952 2479 2479
intro 8019
intro 8020
mp 954 2479 8021
intro 8022
dne 8023
mp 952 8018 8024
intro 8025
mp 940 2479 2479
intro 8027
intro 8028
mp 954 2479 8029
intro 8030
dne 8031
mp 940 8026 8032
intro 8033
mp 955 2479 2479
intro 8035
intro 8036
mp 957 2479 8037
intro 8038
dne 8039
mp 955 8034 8040
intro 8041
mp 957 2479 7908
intro 8043
dne 8044
mp 247 8042 8045
intro 8046
mp 958 8047 2479
mp 7934 2479 8048
intro 8049
gen 8050
mp 960 2479 8051
intro 8052
dne 8053
mp 7933 2479 8054
intro 8055
gen 8056
mp 963 2479 8057
intro 8058
dne 8059
intro 8060
gen 8061
gen 8062
mp 968 7932 8063
intro 8064
= 1268 112
imp 8066 89
all 8067
imp 8068 89
= 6802 17
spec 8067 59 2479
* 267 69
= 8072 1
* 6066 5
= 8074 1
= 8074 64
refl 6801
law 8077
subst 8076 5390 112 2479 8078
subst 8075 326 17 2479 8079
= 1 8074
* 6066 1
* 267 70
= 8082 8083
* 584 5
* 8085 1
* 584 59
= 8086 8087
all 8088
spec 86 127 2479
spec 8089 5 8090
spec 8084 1 8091
subst 8081 6801 6802 8092 8078
subst 8073 6801 17 8080 8093
mp 8070 8071 8094
intro 8095
mp 8069 2479 8096
intro 8097
gen 8098
mp 329 2479 8099
intro 8100
dne 8101
mp 5821 2479 8102
intro 8103
gen 8104
mp 329 2479 8105
intro 8106
dne 8107
intro 8108
intro 8109
gen 8110
gen 8111
gen 8112
mp 921 8065 8113
intro 8114
imp 992 89
all 8116
imp 8117 89
imp 906 8118
all 8119
imp 964 89
all 8121
imp 8122 89
ind 906
spec 8121 51 2479
mp 302 8125 2547
intro 8126
mp 8123 8124 8127
imp 4118 89
all 8129
imp 8130 89
spec 8129 1364 2479
s 2117
+ 8133 1
= 8134 4093
imp 8135 89
all 8136
imp 8137 89
+ 4098 2117
= 17 8139
imp 8140 89
all 8141
imp 8142 89
imp 8143 89
imp 8138 8144
imp 8145 89
imp 8146 89
imp 4090 8147
imp 8148 89
imp 8149 89
imp 247 8150
imp 8151 89
imp 8152 89
all 8153
imp 8154 89
imp 8155 89
all 8156
imp 8157 89
imp 1042 8158
s 2245
+ 8160 1
= 8161 874
imp 8162 89
all 8163
imp 8164 89
+ 879 2245
= 17 8166
imp 8167 89
all 8168
imp 8169 89
imp 8170 89
imp 8165 8171
imp 8172 89
imp 8173 89
imp 4140 8174
imp 8175 89
imp 8176 89
imp 247 8177
imp 8178 89
imp 8179 89
all 8180
imp 8181 89
imp 8182 89
all 8183
imp 8184 89
imp 1114 8185
all 8186
spec 902 17 2479
spec 8187 5 8188
spec 8159 1 8189
mp 860 8190 2479
mp 899 8132 8191
intro 8192
mp 8131 2479 8193
intro 8194
gen 8195
mp 905 2479 8196
intro 8197
dne 8198
intro 8199
gen 8200
mp 8120 8128 8201
gen 8202
mp 908 8115 8203
intro 8204
s 1770
+ 8206 1
= 8207 4093
imp 8208 89
all 8209
imp 8210 89
+ 4098 1770
= 17 8212
imp 8213 89
all 8214
imp 8215 89
imp 8216 89
imp 8211 8217
imp 8218 89
imp 8219 89
imp 4090 8220
imp 8221 89
imp 8222 89
imp 247 8223
imp 8224 89
imp 8225 89
all 8226
imp 8227 89
imp 8228 89
all 8229
imp 8230 89
s 2572
+ 8232 1
= 8233 5458
imp 8234 89
all 8235
imp 8236 89
+ 5463 2572
= 17 8238
imp 8239 89
all 8240
imp 8241 89
imp 8242 89
imp 8237 8243
imp 8244 89
imp 8245 89
imp 7226 8246
imp 8247 89
imp 8248 89
imp 247 8249
imp 8250 89
imp 8251 89
all 8252
imp 8253 89
imp 8254 89
all 8255
imp 8256 89
= 7 453
imp 8258 89
all 8259
imp 8260 89
* 1 453
+ 8262 5
= 584 8263
imp 8264 89
all 8265
imp 8266 89
imp 8267 89
imp 8261 8268
imp 8269 89
imp 8270 266
imp 5450 8271
all 8272
all 8273
imp 8274 89
imp 8245 8275
imp 8276 89
imp 8277 89
all 8278
imp 8279 89
imp 8280 89
all 8281
imp 600 266
imp 5495 8283
all 8284
all 8285
imp 8286 89
imp 7326 8287
imp 8288 89
imp 8289 89
all 8290
imp 8291 89
imp 8292 89
all 8293
imp 8294 89
= 795 764
imp 8296 89
all 8297
imp 8298 89
imp 8299 89
imp 761 8300
imp 8301 89
imp 8302 266
imp 755 8303
all 8304
all 8305
imp 8306 89
imp 751 8307
imp 8308 89
imp 8309 89
all 8310
imp 8311 89
imp 8312 89
all 8313
imp 8314 89
all 8315
all 8316
spec 787 5 2479
spec 8317 1 8318
spec 785 371 8319
spec 8295 6020 8320
s 2597
+ 8322 1
= 8323 5504
imp 8324 89
all 8325
imp 8326 89
+ 5509 2597
= 17 8328
imp 8329 89
all 8330
imp 8331 89
imp 8332 89
imp 8327 8333
imp 8334 89
imp 8335 89
imp 7314 8336
imp 8337 89
imp 8338 89
imp 247 8339
imp 8340 89
imp 8341 89
all 8342
imp 8343 89
imp 8344 89
all 8345
imp 8346 89
imp 5554 1512
all 8348
all 8349
s 2731
+ 8351 1
= 8352 5560
imp 8353 89
all 8354
imp 8355 89
+ 5565 2731
= 17 8357
imp 8358 89
all 8359
imp 8360 89
imp 8361 89
imp 8356 8362
imp 8363 89
imp 8364 89
imp 8350 8365
imp 8366 89
imp 8367 89
imp 247 8368
imp 8369 89
imp 8370 89
all 8371
imp 8372 89
imp 8373 89
all 8374
imp 8375 89
= 112 240
imp 8377 89
all 8378
imp 8379 89
imp 8380 89
imp 238 8381
imp 8382 89
= 267 1242
imp 8384 89
all 8385
imp 8386 89
imp 8387 89
imp 1241 8388
imp 8389 89
imp 7493 8390
imp 5495 8391
all 8392
all 8393
= 112 8328
imp 8395 89
all 8396
imp 8397 89
imp 8398 89
imp 8327 8399
imp 8400 89
imp 8401 89
imp 8394 8402
imp 8403 89
imp 8404 89
imp 8383 8405
imp 8406 89
imp 8407 89
all 8408
imp 8409 89
spec 8374 5 2479
spec 8408 1 2479
= 232 7963
imp 8413 89
all 8414
imp 8415 89
+ 7968 51
= 127 8417
imp 8418 89
all 8419
imp 8420 89
imp 8421 89
imp 8416 8422
imp 8423 89
= 304 861
imp 8425 89
all 8426
imp 8427 89
= 304 1281
imp 8429 89
all 8430
imp 8431 89
* 51 127
s 8433
= 7 8434
imp 8435 89
all 8436
imp 8437 89
* 1 8434
+ 8439 5
= 267 8440
imp 8441 89
all 8442
imp 8443 89
imp 8444 89
imp 8438 8445
imp 8446 89
imp 8447 7958
imp 8432 8448
spec 8273 0 2479
spec 8449 51 8450
spec 308 267 2479
mp 8428 8451 8452
mp 8424 8453 2479
mp 247 2479 8454
= 5 591
imp 8456 89
* 271 267
s 8458
= 1087 8459
imp 8460 89
all 8461
imp 8462 89
* 1 8459
+ 8464 1085
= 584 8465
imp 8466 89
all 8467
imp 8468 89
imp 8469 89
imp 8463 8470
imp 8471 89
+ 271 1
= 8473 2028
imp 8474 89
all 8475
imp 8476 89
+ 7614 1
= 8478 3902
imp 8479 89
all 8480
imp 8481 89
* 7614 584
s 8483
= 7 8484
imp 8485 89
all 8486
imp 8487 89
* 1 8484
+ 8489 5
= 591 8490
imp 8491 89
all 8492
imp 8493 89
imp 8494 89
imp 8488 8495
imp 8496 89
* 7614 127
s 8498
= 7 8499
imp 8500 89
all 8501
imp 8502 89
* 1 8499
+ 8504 5
= 267 8505
imp 8506 89
all 8507
imp 8508 89
imp 8509 89
imp 8503 8510
imp 8511 89
imp 8497 8512
imp 8482 8513
imp 771 8270
imp 5554 8515
all 8516
spec 8517 6 2479
spec 8514 3187 8518
= 8478 6
imp 8520 89
all 8521
imp 8522 89
imp 7663 8523
spec 175 6 2479
spec 8524 591 8525
mp 1165 8526 2479
mp 8477 8519 8527
= 737 795
imp 8529 89
all 8530
imp 8531 89
* 371 584
s 8533
= 7 8534
imp 8535 89
all 8536
imp 8537 89
* 1 8534
+ 8539 5
= 591 8540
imp 8541 89
all 8542
imp 8543 89
imp 8544 89
imp 8538 8545
imp 8546 89
= 1237 8484
imp 8548 89
all 8549
imp 8550 89
+ 8489 1235
= 591 8552
imp 8553 89
all 8554
imp 8555 89
imp 8556 89
imp 8551 8557
imp 8558 89
imp 8547 8559
imp 8532 8560
* 271 591
s 8562
= 1499 8563
imp 8564 89
all 8565
imp 8566 89
* 1 8563
+ 8568 1497
= 762 8569
imp 8570 89
all 8571
imp 8572 89
imp 8573 89
imp 8567 8574
imp 8575 89
imp 771 8576
imp 2977 8577
all 8578
spec 8579 5 2479
spec 8561 1 8580
mp 1165 8581 2479
all 8517
imp 5612 805
all 8584
all 8585
= 737 3902
imp 8587 89
all 8588
imp 8589 89
imp 696 8547
imp 8590 8591
imp 8586 8592
s 1739
= 169 8594
imp 8595 89
all 8596
imp 8597 89
* 168 795
s 8599
= 7 8600
imp 8601 89
all 8602
imp 8603 89
* 1 8600
+ 8605 5
= 1234 8606
imp 8607 89
all 8608
imp 8609 89
imp 8610 89
imp 8604 8611
imp 8612 89
imp 8613 771
imp 8598 8614
all 8615
all 8616
imp 8270 771
imp 5554 8618
imp 8617 8619
all 8620
* 168 1234
s 8622
= 7 8623
imp 8624 89
all 8625
imp 8626 89
* 1 8623
+ 8628 5
= 1496 8629
imp 8630 89
all 8631
imp 8632 89
imp 8633 89
imp 8627 8634
imp 8635 89
imp 8636 804
imp 583 8637
all 8638
all 8639
imp 600 804
imp 812 8641
imp 8640 8642
all 8643
all 8644
* 168 1496
s 8646
= 7 8647
imp 8648 89
all 8649
imp 8650 89
* 1 8647
+ 8652 5
= 1739 8653
imp 8654 89
all 8655
imp 8656 89
imp 8657 89
imp 8651 8658
imp 8659 89
= 1234 593
imp 8661 89
all 8662
imp 8663 89
imp 8664 89
imp 590 8665
imp 8666 89
imp 8660 8667
imp 583 8668
all 8669
all 8670
= 762 715
imp 8672 89
all 8673
imp 8674 89
imp 8675 89
imp 713 8676
imp 8677 89
imp 8678 8613
imp 812 8679
imp 8671 8680
all 8681
all 8682
all 8683
* 168 1739
s 8685
= 7 8686
imp 8687 89
all 8688
imp 8689 89
* 1 8686
+ 8691 5
= 2120 8692
imp 8693 89
all 8694
imp 8695 89
imp 8696 89
imp 8690 8697
imp 8698 89
imp 8699 600
imp 583 8700
all 8701
all 8702
imp 819 8636
imp 812 8704
imp 8703 8705
all 8706
all 8707
all 8708
all 8709
= 2248 797
imp 8711 89
all 8712
imp 8713 89
imp 8714 89
imp 794 8715
imp 8716 89
imp 8717 600
imp 583 8718
all 8719
all 8720
= 1739 593
imp 8722 89
all 8723
imp 8724 89
imp 8725 89
imp 590 8726
imp 8727 89
imp 819 8728
imp 812 8729
imp 8721 8730
all 8731
all 8732
all 8733
all 8734
all 8735
spec 828 267 2479
spec 8736 127 8737
spec 8710 112 8738
spec 8684 17 8739
spec 8645 1281 8740
spec 8621 5 8741
spec 8593 1 8742
mp 8583 8743 2479
mp 5450 8744 2479
mp 266 8745 2479
mp 8270 8582 8746
mp 8472 8528 8747
intro 8748
= 25 762
imp 8750 89
all 8751
imp 8752 89
imp 7204 89
imp 8754 7663
imp 121 8755
spec 210 5 2479
spec 8756 591 8757
= 737 6
imp 8759 89
all 8760
imp 8761 89
imp 8762 121
spec 340 5 2479
spec 8763 591 8764
mp 5450 8765 2479
mp 8753 8758 8766
mp 8457 8767 2479
mp 1165 8749 8768
mp 1099 2479 8769
intro 8770
* 17 1234
s 8772
+ 8773 1
s 6
* 8775 127
s 8776
= 8774 8777
imp 8778 89
all 8779
imp 8780 89
* 1 8777
+ 8782 8772
= 267 8783
imp 8784 89
all 8785
imp 8786 89
imp 8787 89
imp 8781 8788
imp 8789 89
subst 1607 5 591 2479 4173
* 5616 127
s 8792
= 1237 8793
imp 8794 89
all 8795
imp 8796 89
* 1 8793
+ 8798 1235
= 267 8799
imp 8800 89
all 8801
imp 8802 89
imp 8803 89
imp 8797 8804
imp 8805 89
* 2028 112
s 8807
= 7 8808
imp 8809 89
all 8810
imp 8811 89
* 1 8808
+ 8813 5
= 127 8814
imp 8815 89
all 8816
imp 8817 89
imp 8818 89
imp 8812 8819
imp 8820 89
= 1970 8808
imp 8822 89
all 8823
imp 8824 89
+ 8813 591
= 127 8826
imp 8827 89
all 8828
imp 8829 89
imp 8830 89
imp 8825 8831
imp 8832 89
* 3902 127
s 8834
= 2029 8835
imp 8836 89
all 8837
imp 8838 89
* 1 8835
+ 8840 762
= 267 8841
imp 8842 89
all 8843
imp 8844 89
imp 8845 89
imp 8839 8846
imp 8847 89
= 7 8835
imp 8849 89
all 8850
imp 8851 89
+ 8840 5
= 267 8853
imp 8854 89
all 8855
imp 8856 89
imp 8857 89
imp 8852 8858
imp 8859 89
= 591 1
imp 8860 8861
imp 8848 8862
* 4502 267
s 8864
= 169 8865
imp 8866 89
all 8867
imp 8868 89
* 1 8865
+ 8870 17
= 584 8871
imp 8872 89
all 8873
imp 8874 89
imp 8875 89
imp 8869 8876
imp 8877 89
= 7 8865
imp 8879 89
all 8880
imp 8881 89
+ 8870 5
= 584 8883
imp 8884 89
all 8885
imp 8886 89
imp 8887 89
imp 8882 8888
imp 8889 89
imp 8890 104
imp 8878 8891
all 8892
= 169 8534
imp 8894 89
all 8895
imp 8896 89
+ 8539 17
= 591 8898
imp 8899 89
all 8900
imp 8901 89
imp 8902 89
imp 8897 8903
imp 8904 89
imp 8547 104
imp 8905 8906
all 8907
all 8908
= 762 534
imp 8910 89
all 8911
imp 8912 89
imp 8913 89
imp 532 8914
imp 8915 89
= 762 689
imp 8917 89
all 8918
imp 8919 89
imp 8920 89
imp 688 8921
imp 8922 89
imp 8923 104
imp 8916 8924
all 8925
all 8926
all 8927
spec 702 112 2479
spec 8928 17 8929
spec 8909 591 8930
spec 8893 584 8931
spec 8863 1 8932
* 2028 267
s 8934
= 1970 8935
imp 8936 89
all 8937
imp 8938 89
* 1 8935
+ 8940 591
= 584 8941
imp 8942 89
all 8943
imp 8944 89
imp 8945 89
imp 8939 8946
imp 8947 89
= 2029 2028
imp 8949 89
all 8950
imp 8951 89
+ 3902 1
= 8953 3902
imp 8954 89
all 8955
imp 8956 89
* 3902 584
s 8958
= 7 8959
imp 8960 89
all 8961
imp 8962 89
* 1 8959
+ 8964 5
= 591 8965
imp 8966 89
all 8967
imp 8968 89
imp 8969 89
imp 8963 8970
imp 8971 89
imp 8972 8860
imp 8957 8973
spec 8517 591 2479
spec 8974 584 8975
spec 92 1281 2479
mp 8952 8976 8977
mp 8948 8978 2479
mp 8833 8933 8979
= 169 497
imp 8981 89
all 8982
imp 8983 89
* 1 497
+ 8985 17
= 267 8986
imp 8987 89
all 8988
imp 8989 89
imp 8990 89
imp 8984 8991
imp 8992 89
subst 8993 5 591 2479 2479
mp 8821 8980 8994
subst 8806 584 1 8995 2479
subst 8790 591 5 8791 8996
mp 1099 2479 8997
intro 8998
mp 8457 8771 8999
intro 9000
dne 9001
intro 9002
intro 9003
gen 9004
gen 9005
mp 7226 2479 9006
mp 8245 9007 2479
intro 9008
mp 8248 8455 9009
intro 9010
mp 8251 8412 9011
intro 9012
mp 8410 8411 9013
intro 9014
intro 9015
mp 8274 2479 2479
intro 9017
intro 9018
mp 8276 2479 9019
intro 9020
dne 9021
mp 8274 9016 9022
intro 9023
mp 8245 2479 2479
intro 9025
intro 9026
mp 8276 2479 9027
intro 9028
dne 9029
mp 8245 9024 9030
intro 9031
mp 8277 9032 2479
mp 8376 2479 9033
intro 9034
gen 9035
mp 8279 2479 9036
intro 9037
dne 9038
mp 8347 2479 9039
intro 9040
gen 9041
mp 8282 8321 9042
intro 9043
dne 9044
intro 9045
mp 751 2479 2479
intro 9047
intro 9048
mp 850 2479 9049
intro 9050
dne 9051
mp 751 9046 9052
intro 9053
mp 848 2479 2479
intro 9055
intro 9056
mp 850 2479 9057
intro 9058
dne 9059
mp 848 9054 9060
intro 9061
mp 851 2479 2479
intro 9063
intro 9064
mp 853 2479 9065
intro 9066
dne 9067
mp 851 9062 9068
intro 9069
mp 853 2479 7908
intro 9071
dne 9072
mp 247 9070 9073
intro 9074
mp 854 9075 2479
mp 8257 2479 9076
intro 9077
gen 9078
mp 856 2479 9079
intro 9080
dne 9081
mp 8231 2479 9082
intro 9083
gen 9084
mp 859 2479 9085
intro 9086
dne 9087
intro 9088
gen 9089
gen 9090
gen 9091
mp 903 8205 9092
intro 9093
* 371 591
s 9095
= 7 9096
imp 9097 89
all 9098
imp 9099 89
* 1 9096
+ 9101 5
= 762 9102
imp 9103 89
all 9104
imp 9105 89
imp 9106 89
imp 9100 9107
imp 9108 89
imp 9109 89
all 9110
imp 804 89
all 9112
imp 9113 89
= 1234 259
imp 9115 89
all 9116
imp 9117 89
imp 9118 89
imp 257 9119
imp 9120 89
imp 9121 89
all 9122
imp 9123 89
all 9124
spec 408 584 2479
spec 9125 267 9126
spec 9114 5 9127
= 169 9096
imp 9129 89
all 9130
imp 9131 89
+ 9101 17
= 762 9133
imp 9134 89
all 9135
imp 9136 89
imp 9137 89
imp 9132 9138
imp 9139 89
* 633 762
s 9141
= 7 9142
imp 9143 89
all 9144
imp 9145 89
* 1 9142
+ 9147 5
= 795 9148
imp 9149 89
all 9150
imp 9151 89
imp 9152 89
imp 9146 9153
imp 9154 89
* 633 584
s 9156
= 169 9157
imp 9158 89
all 9159
imp 9160 89
* 1 9157
+ 9162 17
= 591 9163
imp 9164 89
all 9165
imp 9166 89
imp 9167 89
imp 9161 9168
imp 9169 89
= 7 9157
imp 9171 89
all 9172
imp 9173 89
+ 9162 5
= 591 9175
imp 9176 89
all 9177
imp 9178 89
imp 9179 89
imp 9174 9180
imp 9181 89
imp 9182 104
imp 9170 9183
* 635 591
s 9185
= 169 9186
imp 9187 89
all 9188
imp 9189 89
* 1 9186
+ 9191 17
= 762 9192
imp 9193 89
all 9194
imp 9195 89
imp 9196 89
imp 9190 9197
imp 9198 89
= 7 9186
imp 9200 89
all 9201
imp 9202 89
+ 9191 5
= 762 9204
imp 9205 89
all 9206
imp 9207 89
imp 9208 89
imp 9203 9209
imp 9210 89
imp 9211 104
imp 9199 9212
all 9213
* 371 762
s 9215
= 169 9216
imp 9217 89
all 9218
imp 9219 89
* 1 9216
+ 9221 17
= 795 9222
imp 9223 89
all 9224
imp 9225 89
imp 9226 89
imp 9220 9227
imp 9228 89
= 7 9216
imp 9230 89
all 9231
imp 9232 89
+ 9221 5
= 795 9234
imp 9235 89
all 9236
imp 9237 89
imp 9238 89
imp 9233 9239
imp 9240 89
imp 9241 104
imp 9229 9242
all 9243
all 9244
= 1234 534
imp 9246 89
all 9247
imp 9248 89
imp 9249 89
imp 532 9250
imp 9251 89
= 1234 689
imp 9253 89
all 9254
imp 9255 89
imp 9256 89
imp 688 9257
imp 9258 89
imp 9259 104
imp 9252 9260
all 9261
all 9262
all 9263
spec 702 267 2479
spec 9264 127 9265
spec 9245 17 9266
spec 9214 1 9267
spec 9184 5 9268
= 737 127
imp 9270 89
all 9271
imp 9272 89
= 634 267
imp 9274 89
all 9275
imp 9276 89
imp 9155 9182
imp 9277 9278
imp 755 8614
all 9280
spec 9281 17 2479
spec 9279 1 9282
mp 9273 9283 2479
mp 9109 9284 2479
mp 7613 9269 9285
mp 7796 9286 2479
subst 9155 1 5 9287 2479
mp 9140 2479 9288
intro 9289
gen 9290
mp 9111 9128 9291
intro 9292
dne 9293
intro 9294
intro 9295
intro 9296
gen 9297
gen 9298
gen 9299
gen 9300
gen 9301
gen 9302
gen 9303
mp 829 9094 9304
intro 9305
imp 436 356
imp 317 9307
all 9308
+ 267 17
+ 9310 1
= 9311 5
imp 9312 89
all 9313
imp 9314 89
imp 9315 89
imp 9309 9316
imp 9317 89
imp 9318 89
imp 317 9319
imp 9320 89
imp 9321 89
all 9322
+ 584 112
+ 9324 1
= 9325 5
imp 9326 89
all 9327
imp 9328 89
imp 9329 89
imp 359 9330
imp 9331 89
imp 9332 89
imp 317 9333
imp 9334 89
imp 9335 89
all 9336
imp 9337 89
spec 369 113 2479
spec 9338 5 9339
imp 804 266
imp 996 9341
all 9342
all 9343
imp 9344 89
imp 1066 9345
imp 9346 89
imp 9347 89
all 9348
imp 9349 89
imp 9350 89
all 9351
imp 9352 89
imp 771 722
imp 755 9354
all 9355
all 9356
imp 9357 89
all 9358
imp 4432 356
imp 317 9360
all 9361
= 1488 5
imp 9363 89
all 9364
imp 9365 89
imp 804 722
imp 996 9367
all 9368
all 9369
imp 9370 89
all 9371
imp 9372 89
imp 9366 9373
imp 9362 9374
imp 317 9375
imp 8613 722
imp 583 9377
all 9378
all 9379
imp 9380 89
all 9381
imp 9382 89
imp 4571 9383
imp 359 9384
imp 317 9385
all 9386
= 1496 593
imp 9388 89
all 9389
imp 9390 89
imp 9391 89
imp 590 9392
imp 9393 89
imp 9394 722
imp 583 9395
all 9396
all 9397
imp 9398 89
all 9399
imp 9400 89
imp 3545 9401
imp 359 9402
imp 317 9403
all 9404
all 9405
spec 735 127 2479
spec 9406 112 9407
spec 9387 17 9408
spec 9376 1 9409
mp 317 9410 2479
mp 9309 9411 2479
= 1329 9310
imp 9413 89
all 9414
imp 9415 89
= 1488 9324
imp 9417 89
all 9418
imp 9419 89
imp 9329 9366
imp 9420 9421
imp 108 4571
imp 4535 9423
all 9424
spec 125 127 2479
spec 9425 3184 9426
spec 9422 1 9427
= 3184 3184
spec 9414 5 2479
refl 3184
law 9431
mp 9429 9430 9432
intro 9433
mp 9416 9428 9434
mp 9315 9435 2479
mp 4428 9412 9436
imp 8613 266
imp 1165 9438
all 9439
all 9440
imp 9441 89
imp 1718 9442
imp 9443 89
imp 9444 89
all 9445
imp 9446 89
imp 9447 89
all 9448
imp 9449 89
* 635 112
s 9451
= 634 9452
imp 9453 89
all 9454
imp 9455 89
* 1 9452
+ 9457 127
= 5 9458
imp 9459 89
all 9460
imp 9461 89
imp 9462 89
imp 9456 9463
imp 9464 89
= 127 8263
imp 9466 89
all 9467
imp 9468 89
imp 9469 89
imp 8261 9470
imp 9471 89
= 112 8263
imp 9473 89
all 9474
imp 9475 89
imp 9476 89
imp 8261 9477
imp 9478 89
imp 9472 9479
imp 996 9480
all 9481
all 9482
imp 9483 89
imp 9465 9484
imp 9485 89
imp 9486 89
all 9487
imp 4432 488
imp 317 9489
all 9490
= 8 584
imp 9492 89
all 9493
imp 9494 89
imp 9495 569
imp 317 9496
all 9497
* 861 127
s 9499
= 169 9500
imp 9501 89
all 9502
imp 9503 89
* 1 9500
+ 9505 17
= 5 9506
imp 9507 89
all 9508
imp 9509 89
imp 9510 89
imp 9504 9511
imp 9512 89
= 267 593
imp 9514 89
all 9515
imp 9516 89
imp 9517 89
imp 590 9518
imp 9519 89
imp 9520 607
imp 1165 9521
all 9522
all 9523
imp 9524 89
imp 9513 9525
imp 9526 89
imp 9527 89
all 9528
imp 9529 89
imp 352 9530
imp 9498 9531
imp 565 9532
imp 352 440
imp 317 9534
all 9535
= 5 7789
imp 9537 89
all 9538
imp 9539 89
imp 9540 89
imp 7788 9541
imp 9542 89
= 584 764
imp 9544 89
all 9545
imp 9546 89
imp 9547 89
imp 761 9548
imp 9549 89
= 112 764
imp 9551 89
all 9552
imp 9553 89
imp 9554 89
imp 761 9555
imp 9556 89
imp 9550 9557
imp 583 9558
all 9559
all 9560
imp 9561 89
imp 9543 9562
imp 9563 89
imp 9564 89
all 9565
imp 9566 89
imp 436 9567
imp 9536 9568
imp 432 9569
all 9570
spec 623 1 2479
spec 622 5 9572
spec 9571 112 9573
spec 9533 17 9574
mp 313 9575 2479
mp 9491 9576 2479
= 9325 17
imp 9578 89
all 9579
imp 9580 89
= 113 9324
imp 9582 89
all 9583
imp 9584 89
+ 591 127
= 128 9586
imp 9587 89
all 9588
imp 9589 89
+ 9586 1
= 9591 5
imp 9592 89
all 9593
imp 9594 89
imp 9595 707
imp 9590 9596
imp 108 4428
imp 4703 9598
all 9599
spec 125 17 2479
spec 9600 9310 9601
spec 9597 5 9602
= 2620 9310
spec 9583 267 2479
spec 6882 267 6883
mp 9604 9605 9606
intro 9607
mp 9585 9603 9608
mp 9581 9609 2479
mp 117 9577 9610
imp 8636 266
imp 1277 9612
all 9613
all 9614
imp 9615 89
imp 2937 9616
imp 9617 89
imp 9618 89
all 9619
imp 9620 89
imp 9621 89
all 9622
imp 9623 89
spec 9622 1 2479
imp 804 9479
imp 996 9626
all 9627
all 9628
imp 9629 89
imp 9465 9630
imp 9631 89
spec 9445 17 2479
mp 9465 2479 2479
= 267 8540
imp 9635 89
all 9636
imp 9637 89
imp 9638 89
imp 8538 9639
imp 9640 89
= 127 8540
imp 9642 89
all 9643
imp 9644 89
imp 9645 89
imp 8538 9646
imp 9647 89
imp 9641 9648
imp 7659 9649
= 267 764
imp 9651 89
all 9652
imp 9653 89
imp 9654 89
imp 761 9655
imp 9656 89
imp 9550 9657
imp 1277 9658
all 9659
spec 9660 5 2479
spec 9650 1 9661
mp 996 9662 2479
* 371 795
s 9664
= 7 9665
imp 9666 89
all 9667
imp 9668 89
* 1 9665
+ 9670 5
= 1234 9671
imp 9672 89
all 9673
imp 9674 89
imp 9675 89
imp 9669 9676
imp 9677 89
imp 9678 9641
imp 7659 9679
imp 8636 9550
imp 1277 9681
all 9682
spec 9683 5 2479
spec 9680 1 9684
mp 996 9685 2479
mp 804 9686 2479
mp 9472 9663 9687
intro 9688
intro 9689
gen 9690
gen 9691
mp 9629 9634 9692
intro 9693
mp 9632 9633 9694
intro 9695
mp 9447 9625 9696
intro 9697
intro 9698
mp 9483 2479 2479
intro 9700
intro 9701
mp 9485 2479 9702
intro 9703
dne 9704
mp 9483 9699 9705
intro 9706
intro 9634
intro 9708
mp 9485 2479 9709
intro 9710
dne 9711
mp 9465 9707 9712
intro 9713
mp 9486 9714 2479
mp 9624 2479 9715
intro 9716
gen 9717
mp 9488 9611 9718
intro 9719
dne 9720
mp 9450 2479 9721
intro 9722
gen 9723
mp 9359 9437 9724
intro 9725
dne 9726
intro 9727
mp 9315 2479 2479
intro 9729
intro 9730
mp 9317 2479 9731
intro 9732
dne 9733
mp 9315 9728 9734
intro 9735
mp 9309 2479 2479
intro 9737
intro 9738
mp 9317 2479 9739
intro 9740
dne 9741
mp 9309 9736 9742
intro 9743
mp 9318 2479 2479
intro 9745
intro 9746
mp 9320 2479 9747
intro 9748
dne 9749
mp 9318 9744 9750
intro 9751
mp 317 2479 2479
intro 9753
intro 9754
mp 9320 2479 9755
intro 9756
dne 9757
mp 317 9752 9758
intro 9759
mp 9321 9760 2479
mp 9353 2479 9761
intro 9762
gen 9763
mp 9323 9340 9764
intro 9765
dne 9766
gen 9767
gen 9768
gen 9769
gen 9770
mp 788 9306 9771
intro 9772
= 169 127
imp 9774 89
all 9775
imp 9776 89
imp 771 9479
imp 9777 9778
all 9779
all 9780
imp 9781 89
all 9782
imp 9783 89
imp 352 9784
all 9785
= 25 17
imp 9787 89
all 9788
imp 9789 89
spec 9785 5 2479
spec 92 5 2479
mp 9790 9791 9792
intro 9793
= 169 633
imp 9795 89
all 9796
imp 9797 89
imp 9798 9778
all 9799
all 9800
imp 9801 89
all 9802
imp 9803 89
imp 495 9804
imp 9785 9805
all 9806
= 2 17
imp 9808 89
all 9809
imp 9810 89
imp 251 723
all 9812
all 9813
imp 9814 89
all 9815
imp 9816 89
imp 9811 9817
ind 9785
= 0 259
imp 9820 89
all 9821
imp 9822 89
imp 9823 89
imp 257 9824
imp 9825 89
imp 8270 9826
imp 251 9827
all 9828
all 9829
spec 9815 0 2479
= 169 17
imp 9832 89
all 9833
imp 9834 89
spec 181 5 2479
= 737 0
imp 9837 89
all 9838
imp 9839 89
imp 97 7663
imp 9840 9841
spec 7676 0 7677
spec 9842 5 9843
mp 251 9844 2479
spec 97 5 2479
mp 9811 9845 9846
mp 9835 9836 9847
intro 9848
dne 9849
intro 9850
intro 9851
gen 9852
gen 9853
mp 9830 9831 9854
intro 9855
intro 9856
mp 9818 9819 9857
mp 352 2479 2479
= 169 635
imp 9860 89
all 9861
imp 9862 89
imp 804 607
imp 9863 9864
all 9865
all 9866
imp 9867 89
all 9868
imp 9869 89
imp 8547 89
all 9871
imp 771 89
all 9873
imp 9874 89
= 795 259
imp 9876 89
all 9877
imp 9878 89
imp 9879 89
imp 257 9880
imp 9881 89
imp 9882 89
all 9883
imp 9884 89
all 9885
spec 408 267 2479
spec 9886 127 9887
spec 9875 5 9888
imp 8613 9557
imp 865 9890
all 9891
all 9892
imp 9893 89
all 9894
imp 9895 89
* 633 267
s 9897
= 169 9898
imp 9899 89
all 9900
imp 9901 89
* 1 9898
+ 9903 17
= 5 9904
imp 9905 89
all 9906
imp 9907 89
imp 9908 89
imp 9902 9909
imp 9910 89
imp 9657 9557
imp 755 9912
all 9913
all 9914
imp 9915 89
imp 9911 9916
imp 9917 89
imp 9918 89
all 9919
= 304 267
imp 9921 89
all 9922
imp 9923 89
imp 4432 4441
imp 317 9925
all 9926
* 635 584
s 9928
= 169 9929
imp 9930 89
all 9931
imp 9932 89
* 1 9929
+ 9934 17
= 5 9935
imp 9936 89
all 9937
imp 9938 89
imp 9939 89
imp 9933 9940
imp 9941 89
= 584 797
imp 9943 89
all 9944
imp 9945 89
imp 9946 89
imp 794 9947
imp 9948 89
= 112 797
imp 9950 89
all 9951
imp 9952 89
imp 9953 89
imp 794 9954
imp 9955 89
imp 9949 9956
imp 996 9957
all 9958
all 9959
imp 9960 89
imp 9942 9961
imp 9962 89
imp 9963 89
all 9964
imp 9965 89
imp 4432 9966
imp 9927 9967
imp 9924 9968
imp 352 4455
imp 317 9970
all 9971
= 5 9133
imp 9973 89
all 9974
imp 9975 89
imp 9976 89
imp 9132 9977
imp 9978 89
= 591 8606
imp 9980 89
all 9981
imp 9982 89
imp 9983 89
imp 8604 9984
imp 9985 89
= 112 8606
imp 9987 89
all 9988
imp 9989 89
imp 9990 89
imp 8604 9991
imp 9992 89
imp 9986 9993
imp 583 9994
all 9995
all 9996
imp 9997 89
imp 9979 9998
imp 9999 89
imp 10000 89
all 10001
imp 10002 89
imp 9495 10003
imp 9972 10004
imp 3582 10005
all 10006
= 762 593
imp 10008 89
all 10009
imp 10010 89
imp 10011 89
imp 590 10012
imp 10013 89
imp 10014 607
imp 583 10015
all 10016
all 10017
imp 10018 89
imp 579 10019
imp 10020 89
imp 10021 89
all 10022
imp 10023 89
imp 352 10024
imp 572 10025
imp 565 10026
all 10027
all 10028
spec 623 5 2479
spec 10029 112 10030
spec 10007 17 10031
spec 9969 1 10032
mp 432 10033 2479
= 8 591
imp 10035 89
all 10036
imp 10037 89
imp 10038 4441
imp 317 10039
spec 10040 1 2479
mp 317 10041 2479
= 128 584
imp 10043 89
all 10044
imp 10045 89
= 25 267
imp 10047 89
all 10048
imp 10049 89
imp 4428 108
imp 10050 10051
spec 125 1 2479
spec 124 112 10053
spec 10052 267 10054
mp 436 10055 2479
mp 10046 10056 2479
mp 9495 10042 10057
intro 10058
intro 10059
gen 10060
mp 443 10034 10061
= 1731 127
imp 10063 89
all 10064
imp 10065 89
imp 3545 108
imp 8753 10067
spec 124 584 10053
spec 10068 112 10069
* 633 591
s 10071
= 7 10072
imp 10073 89
all 10074
imp 10075 89
* 1 10072
+ 10077 5
= 762 10078
imp 10079 89
all 10080
imp 10081 89
imp 10082 89
imp 10076 10083
imp 10084 89
= 8 762
imp 10086 89
all 10087
imp 10088 89
imp 10085 10089
= 8 795
imp 10091 89
all 10092
imp 10093 89
imp 804 10094
all 10095
= 8 1234
imp 10097 89
all 10098
imp 10099 89
imp 9121 10100
all 10101
all 10102
spec 628 584 2479
spec 10103 267 10104
spec 10096 17 10105
spec 10090 1 10106
mp 8547 10107 2479
mp 10038 10070 10108
mp 10066 10109 2479
mp 436 10062 10110
imp 8636 9956
imp 4087 10112
all 10113
all 10114
imp 10115 89
all 10116
imp 10117 89
spec 10116 1 2479
= 5 267
imp 10120 89
= 737 591
imp 10122 89
all 10123
imp 10124 89
= 584 9234
imp 10126 89
all 10127
imp 10128 89
imp 10129 89
imp 9233 10130
imp 10131 89
= 127 9234
imp 10133 89
all 10134
imp 10135 89
imp 10136 89
imp 9233 10137
imp 10138 89
imp 10132 10139
imp 10125 10140
= 267 8606
imp 10142 89
all 10143
imp 10144 89
imp 10145 89
imp 8604 10146
imp 10147 89
imp 9986 10148
imp 1165 10149
all 10150
spec 10151 5 2479
spec 10141 1 10152
mp 755 10153 2479
* 371 1234
s 10155
= 7 10156
imp 10157 89
all 10158
imp 10159 89
* 1 10156
+ 10161 5
= 1496 10162
imp 10163 89
all 10164
imp 10165 89
imp 10166 89
imp 10160 10167
imp 10168 89
imp 10169 10132
imp 10125 10170
imp 8660 9986
imp 1165 10172
all 10173
spec 10174 5 2479
spec 10171 1 10175
mp 755 10176 2479
mp 8613 10177 2479
mp 9657 10154 10178
intro 10179
= 25 584
imp 10181 89
all 10182
imp 10183 89
spec 8756 267 8757
spec 8763 267 8764
mp 865 10186 2479
mp 10184 10185 10187
mp 10121 10188 2479
mp 755 10180 10189
mp 9557 2479 10190
intro 10191
* 6 762
s 10193
= 169 10194
imp 10195 89
all 10196
imp 10197 89
* 1 10194
+ 10199 17
= 127 10200
imp 10201 89
all 10202
imp 10203 89
imp 10204 89
imp 10198 10205
imp 10206 89
subst 1607 5 267 2479 4173
* 861 795
s 10209
= 7 10210
imp 10211 89
all 10212
imp 10213 89
* 1 10210
+ 10215 5
= 1234 10216
imp 10217 89
all 10218
imp 10219 89
imp 10220 89
imp 10214 10221
imp 10222 89
* 1281 762
s 10224
= 7 10225
imp 10226 89
all 10227
imp 10228 89
* 1 10225
+ 10230 5
= 127 10231
imp 10232 89
all 10233
imp 10234 89
imp 10235 89
imp 10229 10236
imp 10237 89
= 634 10210
imp 10239 89
all 10240
imp 10241 89
+ 10215 127
= 1234 10243
imp 10244 89
all 10245
imp 10246 89
imp 10247 89
imp 10242 10248
imp 10249 89
* 1281 1234
s 10251
= 1706 10252
imp 10253 89
all 10254
imp 10255 89
* 1 10252
+ 10257 267
= 1496 10258
imp 10259 89
all 10260
imp 10261 89
imp 10262 89
imp 10256 10263
imp 10264 89
= 7 10252
imp 10266 89
all 10267
imp 10268 89
+ 10257 5
= 1496 10270
imp 10271 89
all 10272
imp 10273 89
imp 10274 89
imp 10269 10275
imp 10276 89
imp 10277 4433
imp 10265 10278
* 2028 1496
s 10280
= 169 10281
imp 10282 89
all 10283
imp 10284 89
* 1 10281
+ 10286 17
= 1739 10287
imp 10288 89
all 10289
imp 10290 89
imp 10291 89
imp 10285 10292
imp 10293 89
= 7 10281
imp 10295 89
all 10296
imp 10297 89
+ 10286 5
= 1739 10299
imp 10300 89
all 10301
imp 10302 89
imp 10303 89
imp 10298 10304
imp 10305 89
imp 10306 104
imp 10294 10307
all 10308
* 371 1739
s 10310
= 169 10311
imp 10312 89
all 10313
imp 10314 89
* 1 10311
+ 10316 17
= 2120 10317
imp 10318 89
all 10319
imp 10320 89
imp 10321 89
imp 10315 10322
imp 10323 89
= 7 10311
imp 10325 89
all 10326
imp 10327 89
+ 10316 5
= 2120 10329
imp 10330 89
all 10331
imp 10332 89
imp 10333 89
imp 10328 10334
imp 10335 89
imp 10336 104
imp 10324 10337
all 10338
all 10339
= 2248 534
imp 10341 89
all 10342
imp 10343 89
imp 10344 89
imp 532 10345
imp 10346 89
= 2248 689
imp 10348 89
all 10349
imp 10350 89
imp 10351 89
imp 688 10352
imp 10353 89
imp 10354 104
imp 10347 10355
all 10356
all 10357
all 10358
spec 702 795 2479
spec 10359 762 10360
spec 10340 267 10361
spec 10309 112 10362
spec 10279 1 10363
mp 10250 10364 2479
mp 10223 10365 2479
subst 10238 112 1 10366 2479
intro 10367
* 6 1234
s 10369
= 169 10370
imp 10371 89
all 10372
imp 10373 89
* 1 10370
+ 10375 17
= 1496 10376
imp 10377 89
all 10378
imp 10379 89
imp 10380 89
imp 10374 10381
imp 10382 89
= 1 584
refl 267
law 10385
subst 10384 267 5 10208 10386
subst 10383 5 267 10387 2479
mp 10223 10368 10388
subst 10207 267 5 10208 10389
mp 9557 2479 10390
intro 10391
mp 10121 10192 10392
intro 10393
dne 10394
intro 10395
intro 10396
gen 10397
gen 10398
mp 9893 10119 10399
intro 10400
intro 10401
mp 9915 2479 2479
intro 10403
intro 10404
mp 9917 2479 10405
intro 10406
dne 10407
mp 9915 10402 10408
intro 10409
mp 9911 2479 2479
intro 10411
intro 10412
mp 9917 2479 10413
intro 10414
dne 10415
mp 9911 10410 10416
intro 10417
mp 9918 10418 2479
mp 10118 2479 10419
intro 10420
gen 10421
mp 9920 10111 10422
intro 10423
dne 10424
mp 9896 2479 10425
intro 10426
gen 10427
mp 9872 9889 10428
intro 10429
dne 10430
mp 9870 2479 10431
intro 10432
gen 10433
mp 9783 9859 10434
intro 10435
dne 10436
intro 10437
= 25 168
imp 10439 89
all 10440
imp 10441 89
imp 186 108
imp 10442 10443
spec 124 193 10053
spec 10444 17 10445
spec 102 1 2479
mp 102 10446 10447
mp 495 10448 2479
mp 352 10438 10449
intro 10450
intro 10451
gen 10452
mp 9807 9858 10453
mp 9786 9794 10454
intro 10455
intro 10456
intro 10457
gen 10458
gen 10459
gen 10460
gen 10461
mp 736 9773 10462
intro 10463
+ 542 5
= 10465 267
imp 10466 89
all 10467
imp 10468 89
imp 10469 89
imp 688 10470
imp 10471 89
+ 542 17
= 10473 267
imp 10474 89
all 10475
imp 10476 89
imp 10477 89
imp 532 10478
imp 10479 89
= 737 9898
imp 10481 89
all 10482
imp 10483 89
* 9898 1
+ 10485 112
= 10486 584
imp 10487 89
all 10488
imp 10489 89
imp 10490 89
imp 10484 10491
imp 10492 89
= 7 9898
imp 10494 89
all 10495
imp 10496 89
+ 10485 5
= 10498 584
imp 10499 89
all 10500
imp 10501 89
imp 10502 89
imp 10497 10503
imp 10504 89
imp 10505 7204
imp 10493 10506
* 9929 1
+ 10508 17
= 10509 591
imp 10510 89
all 10511
imp 10512 89
imp 10513 89
imp 9933 10514
imp 10515 89
= 7 9929
imp 10517 89
all 10518
imp 10519 89
+ 10508 5
= 10521 591
imp 10522 89
all 10523
imp 10524 89
imp 10525 89
imp 10520 10526
imp 10527 89
imp 10528 104
imp 10516 10529
all 10530
= 659 762
imp 10532 89
all 10533
imp 10534 89
imp 10535 89
imp 658 10536
imp 10537 89
= 377 762
imp 10539 89
all 10540
imp 10541 89
imp 10542 89
imp 375 10543
imp 10544 89
imp 10545 104
imp 10538 10546
all 10547
all 10548
spec 678 127 2479
spec 10549 252 10550
spec 10531 5 10551
spec 10507 1 10552
+ 9903 5
= 584 10554
imp 10555 89
all 10556
imp 10557 89
imp 10558 89
imp 10497 10559
imp 10560 89
imp 10561 10505
* 586 1
+ 10563 5
= 10564 591
imp 10565 89
all 10566
imp 10567 89
imp 10568 89
imp 590 10569
imp 10570 89
imp 600 10571
all 10572
= 762 259
imp 10574 89
all 10575
imp 10576 89
imp 10577 89
imp 257 10578
imp 10579 89
= 391 762
imp 10581 89
all 10582
imp 10583 89
imp 10584 89
imp 257 10585
imp 10586 89
imp 10580 10587
all 10588
all 10589
spec 683 127 2479
spec 10590 112 10591
spec 10573 17 10592
spec 10562 5 10593
mp 541 10594 2479
mp 10480 10553 10595
spec 10562 1 10593
mp 696 10597 2479
mp 10472 10596 10598
intro 10599
intro 10600
gen 10601
gen 10602
gen 10603
gen 10604
gen 10605
mp 703 10464 10606
intro 10607
mp 257 2479 2479
intro 10609
intro 10610
mp 265 2479 10611
intro 10612
dne 10613
mp 257 2479 10614
mp 263 2479 2479
intro 10616
intro 10617
mp 265 2479 10618
intro 10619
dne 10620
spec 10475 1 2479
* 500 5
+ 10623 17
= 10624 1
= 1 267
refl 127
law 10627
subst 10626 127 259 2479 10628
= 10624 42
= 542 533
spec 66 253 2479
spec 10631 1 10632
refl 391
law 10634
subst 10630 390 258 10633 10635
subst 10625 259 127 10629 10636
mp 392 10622 10637
intro 10638
mp 10477 2479 10639
intro 10640
gen 10641
mp 262 10621 10642
intro 10643
dne 10644
mp 395 10615 10645
intro 10646
intro 10647
gen 10648
gen 10649
gen 10650
gen 10651
mp 684 10608 10652
intro 10653
imp 645 89
all 10655
+ 640 17
= 641 10657
+ 1 127
= 10659 1842
= 127 112
imp 10660 10661
= 6861 13
= 267 5
imp 10663 10664
all 10665
spec 46 112 2479
spec 10666 17 10667
spec 10662 640 10668
+ 7470 127
= 10670 1
= 584 1
* 635 1
+ 10673 112
+ 7470 112
= 10674 10675
imp 352 7204
imp 121 10677
spec 214 5 2479
spec 10678 1 10679
= 737 635
imp 10681 89
all 10682
imp 10683 89
= 634 861
imp 10685 89
all 10686
imp 10687 89
+ 1016 112
= 10689 584
+ 10673 127
= 10691 584
imp 10692 204
imp 10690 10693
imp 10688 10694
= 1706 1281
imp 10696 89
all 10697
imp 10698 89
+ 1169 127
= 10700 591
* 861 1
+ 10702 267
= 10703 591
imp 10704 204
imp 10701 10705
imp 10699 10706
all 10707
= 1942 2028
imp 10709 89
all 10710
imp 10711 89
+ 1282 267
= 10713 762
* 1281 1
+ 10715 17
= 10716 762
imp 10717 204
imp 10714 10718
imp 10712 10719
all 10720
all 10721
= 634 3902
imp 10723 89
all 10724
imp 10725 89
+ 2981 112
= 10727 795
* 2028 1
+ 10729 17
= 10730 795
imp 10731 204
imp 10728 10732
imp 10726 10733
all 10734
all 10735
all 10736
= 641 1234
= 644 1234
imp 10739 204
imp 10738 10740
imp 639 10741
all 10742
all 10743
all 10744
all 10745
spec 653 267 2479
spec 10746 127 10747
spec 10737 17 10748
spec 10722 112 10749
spec 10708 1 10750
spec 10695 5 10751
mp 10684 10752 2479
mp 645 10753 2479
mp 642 10754 2479
mp 108 10680 10755
= 1706 861
imp 10757 89
all 10758
imp 10759 89
= 10670 584
= 10674 584
imp 10762 352
imp 10761 10763
imp 10760 10764
= 1942 1281
imp 10766 89
all 10767
imp 10768 89
+ 1169 267
= 10770 591
+ 10702 127
= 10772 591
imp 10773 204
imp 10771 10774
imp 10769 10775
all 10776
= 1970 2028
imp 10778 89
all 10779
imp 10780 89
+ 1282 584
= 10782 762
imp 10783 10718
imp 10781 10784
all 10785
all 10786
spec 10737 112 10748
spec 10787 17 10788
spec 10777 5 10789
spec 10765 1 10790
mp 639 10791 2479
mp 642 10792 2479
mp 645 10793 2479
mp 204 10756 10794
subst 1607 5 1 10795 4173
subst 4057 1 5 10796 4077
refl 10657
law 10798
subst 10676 5 1 10797 10799
= 1 10689
refl 644
law 10802
subst 10801 644 267 2479 10803
subst 10672 644 10657 10800 10804
subst 10671 267 10657 10805 2479
mp 10658 10669 10806
mp 7348 2479 10807
intro 10808
gen 10809
mp 10656 2479 10810
intro 10811
dne 10812
mp 37 2479 10813
intro 10814
gen 10815
mp 662 2479 10816
intro 10817
dne 10818
intro 10819
mp 670 2479 2479
intro 10821
intro 10822
mp 672 2479 10823
intro 10824
dne 10825
mp 670 10820 10826
intro 10827
mp 375 2479 2479
intro 10829
intro 10830
mp 672 2479 10831
intro 10832
dne 10833
mp 375 10828 10834
intro 10835
mp 673 10836 2479
intro 10837
mp 663 2479 2479
intro 10839
intro 10840
mp 665 2479 10841
intro 10842
dne 10843
mp 663 10838 10844
intro 10845
mp 658 2479 2479
intro 10847
intro 10848
mp 665 2479 10849
intro 10850
dne 10851
mp 658 10846 10852
intro 10853
mp 666 10854 2479
intro 10855
intro 10856
gen 10857
gen 10858
gen 10859
gen 10860
mp 679 10654 10861
intro 10862
s 10670
+ 10864 1
= 10865 10670
imp 10866 89
all 10867
imp 10868 89
spec 181 641 2479
+ 10689 1
= 10871 10670
imp 10872 89
all 10873
imp 10874 89
= 10865 10689
imp 10876 89
all 10877
imp 10878 89
+ 7834 267
s 10880
+ 10881 1
* 861 17
+ 10883 127
= 10882 10884
imp 10885 89
all 10886
imp 10887 89
+ 10884 1
= 10889 5
imp 10890 89
all 10891
imp 10892 89
= 10882 5
imp 10894 89
all 10895
imp 10896 89
imp 10893 10897
imp 10888 10898
* 1281 127
+ 10900 584
s 10901
+ 10902 1
= 10903 17
imp 10904 89
all 10905
imp 10906 89
= 10903 5
imp 10908 89
all 10909
imp 10910 89
imp 108 10911
imp 10907 10912
all 10913
s 641
spec 125 10915 2479
spec 10914 644 10916
spec 10899 641 10917
+ 7470 635
+ 10919 1
= 10920 10689
imp 10921 89
all 10922
imp 10923 89
= 10865 10919
imp 10925 89
all 10926
imp 10927 89
+ 7834 861
= 10882 10929
imp 10930 89
all 10931
imp 10932 89
+ 10929 1
= 10934 5
imp 10935 89
all 10936
imp 10937 89
imp 10938 10897
imp 10933 10939
+ 640 633
spec 10914 10941 10916
spec 10940 644 10942
+ 7470 633
+ 10944 1
= 10945 10919
imp 10946 89
all 10947
imp 10948 89
= 10865 10944
imp 10950 89
all 10951
imp 10952 89
+ 7834 635
= 10882 10954
imp 10955 89
all 10956
imp 10957 89
+ 10954 1
= 10959 5
imp 10960 89
all 10961
imp 10962 89
imp 10963 10897
imp 10958 10964
+ 640 371
spec 10914 10966 10916
spec 10965 10941 10967
= 10915 10966
= 10864 1
imp 10970 10897
spec 110 10915 2479
spec 10971 10966 10972
= 1 10944
addS 640 112
law 10975
refl 10966
law 10977
subst 10974 10966 10915 10976 10978
mp 10969 10973 10979
mp 10953 10968 10980
+ 7470 1
= 10982 7470
imp 10983 89
all 10984
imp 10985 89
+ 7834 1
= 10987 7834
imp 10988 89
all 10989
imp 10990 89
= 1706 5
imp 10992 89
all 10993
imp 10994 89
+ 7834 5
= 10959 10996
imp 10997 89
all 10998
imp 10999 89
imp 10995 11000
imp 10991 11001
+ 10900 1
= 11003 10900
imp 11004 89
all 11005
imp 11006 89
+ 10900 17
+ 11008 1
+ 10900 5
= 11009 11010
imp 11011 89
all 11012
imp 11013 89
imp 108 11014
imp 11007 11015
all 11016
+ 8934 1
= 11018 112
imp 11019 89
all 11020
imp 11021 89
+ 8934 17
+ 11023 1
= 11024 135
imp 11025 89
all 11026
imp 11027 89
imp 108 11028
imp 11022 11029
all 11030
all 11031
spec 144 640 2479
spec 11032 640 11033
spec 11017 371 11034
spec 11002 633 11035
spec 92 640 2479
mp 10986 11036 11037
mp 639 11038 2479
mp 10949 10981 11039
mp 10928 10943 11040
+ 1016 1
= 11042 10689
imp 11043 89
all 11044
imp 11045 89
= 10920 1016
imp 11047 89
all 11048
imp 11049 89
= 10934 10883
imp 11051 89
all 11052
imp 11053 89
+ 10883 1
= 11055 5
imp 11056 89
all 11057
imp 11058 89
imp 11059 10938
imp 11054 11060
+ 10900 1281
+ 11062 1
= 11063 17
imp 11064 89
all 11065
imp 11066 89
= 11063 5
imp 11068 89
all 11069
imp 11070 89
imp 108 11071
imp 11067 11072
all 11073
spec 125 10941 2479
spec 11074 643 11075
spec 11061 644 11076
* 635 168
+ 11078 1
= 11079 1016
imp 11080 89
all 11081
imp 11082 89
= 10920 11078
imp 11084 89
all 11085
imp 11086 89
* 861 371
= 10934 11088
imp 11089 89
all 11090
imp 11091 89
+ 11088 1
= 11093 5
imp 11094 89
all 11095
imp 11096 89
imp 11097 10938
imp 11092 11098
* 633 6
spec 11074 11100 11075
spec 11099 643 11101
= 10941 11100
= 10919 1
imp 11104 10938
spec 110 10941 2479
spec 11105 11100 11106
= 1 11078
mulS 633 5
law 11109
refl 11100
law 11111
subst 11108 11100 10941 11110 11112
mp 11103 11107 11113
mp 11087 11102 11114
= 11093 1169
imp 11116 89
all 11117
imp 11118 89
imp 7663 11119
imp 7833 11120
= 1970 1281
imp 11122 89
all 11123
imp 11124 89
* 1281 17
+ 11126 1
= 11127 1282
imp 11128 89
all 11129
imp 11130 89
imp 108 11131
imp 11125 11132
all 11133
= 2029 112
imp 11135 89
all 11136
imp 11137 89
* 2028 17
+ 11139 1
= 11140 148
imp 11141 89
all 11142
imp 11143 89
imp 108 11144
imp 11138 11145
all 11146
all 11147
spec 157 633 2479
spec 11148 633 11149
spec 11134 6 11150
spec 11121 1 11151
mp 7829 11152 7867
mp 186 11153 2479
mp 11083 11115 11154
mp 11050 11077 11155
= 644 644
spec 11044 17 2479
mp 11157 11158 10803
intro 11159
mp 11046 11156 11160
mp 10924 11041 11161
mp 10879 10918 11162
= 644 641
= 10689 1
imp 11165 10893
spec 110 644 2479
spec 11166 641 11167
= 1 10670
refl 641
law 11170
subst 11169 641 267 2479 11171
subst 11165 267 641 11172 2479
mp 11164 11168 11173
mp 10875 11163 11174
mp 10869 10870 11175
intro 11176
imp 204 89
spec 631 1 2479
spec 630 5 11179
mp 11178 11180 2479
mp 186 11177 11181
intro 11182
dne 11183
intro 11184
intro 11185
intro 11186
gen 11187
gen 11188
gen 11189
gen 11190
gen 11191
gen 11192
mp 654 10863 11193
intro 11194
imp 4057 89
spec 210 1 2479
spec 209 5 11197
imp 360 352
spec 206 5 2479
spec 11199 1 11200
mp 200 11201 2479
mp 204 11198 11202
imp 7204 121
spec 110 5 2479
spec 11204 1 11205
subst 4057 1 5 2479 4077
mp 104 11206 11207
mp 108 2479 11208
intro 11209
mp 11196 11203 11210
intro 11211
gen 11212
gen 11213
mp 632 11195 11214
intro 11215
+ 5 258
= 11217 127
spec 10048 258 2479
* 5 500
+ 17 11220
= 11221 1
= 25 42
spec 15 5 2479
spec 11223 258 11224
subst 11222 259 127 10629 11225
mp 11218 11219 11226
intro 11227
mp 10050 2479 11228
intro 11229
gen 11230
mp 262 10621 11231
intro 11232
dne 11233
intro 11234
gen 11235
gen 11236
gen 11237
gen 11238
mp 629 11216 11239
intro 11240
= 7 127
imp 11242 89
all 11243
imp 11244 89
* 6 267
s 11246
* 11247 1
* 9898 17
s 11249
= 11248 11250
imp 11251 89
all 11252
imp 11253 89
imp 11245 11254
all 11255
imp 11256 89
all 11257
imp 204 440
imp 317 11259
all 11260
* 6 584
s 11262
* 11263 1
* 8534 17
s 11265
= 11264 11266
imp 11267 89
all 11268
imp 11269 89
imp 495 11270
all 11271
imp 11272 89
all 11273
imp 11274 89
imp 11261 11275
imp 432 11276
spec 514 17 2479
spec 11277 5 11278
mp 565 11279 2479
mp 572 11280 2479
+ 9903 112
= 5 11282
imp 11283 89
all 11284
imp 11285 89
imp 11286 89
imp 10484 11287
imp 11288 89
imp 771 9557
imp 755 11290
all 11291
all 11292
imp 11293 89
imp 11289 11294
imp 11295 89
imp 11296 89
all 11297
imp 11298 89
s 10623
* 499 267
+ 11301 17
* 11300 11302
+ 267 11303
= 11304 534
imp 11305 89
all 11306
imp 11307 89
imp 11308 89
imp 532 11309
imp 11310 89
* 9929 112
s 11312
* 9928 591
+ 11314 127
* 11313 11315
+ 591 11316
= 11317 593
imp 11318 89
all 11319
imp 11320 89
imp 11321 89
imp 590 11322
imp 11323 89
imp 600 11324
imp 583 11325
all 11326
all 11327
imp 11328 89
imp 11311 11329
imp 11330 89
s 390
* 252 127
+ 11333 5
* 11332 11334
+ 127 11335
spec 11297 11336 2479
= 25 499
imp 11338 89
all 11339
imp 11340 89
imp 121 8762
spec 175 5 2479
spec 11342 252 11343
= 128 499
imp 11345 89
all 11346
imp 11347 89
imp 4428 121
imp 4676 11349
imp 108 707
imp 1314 11351
all 11352
spec 125 5 2479
spec 11353 112 11354
spec 11350 252 11355
mp 4424 11356 2479
+ 8433 1
= 11358 499
imp 11359 89
all 11360
imp 11361 89
= 128 8433
imp 11363 89
all 11364
imp 11365 89
* 51 267
= 1329 11367
imp 11368 89
all 11369
imp 11370 89
+ 11367 1
= 11372 5
imp 11373 89
all 11374
imp 11375 89
imp 11376 4428
imp 11371 11377
imp 108 9366
imp 4482 11379
all 11380
spec 125 112 2479
spec 11381 7962 11382
spec 11378 252 11383
= 112 7962
imp 4433 4428
spec 110 112 2479
spec 11386 7962 11387
= 1 8433
spec 56 112 2479
refl 7962
law 11391
subst 11389 7962 112 11390 11392
mp 11385 11388 11393
mp 11366 11384 11394
= 128 127
imp 11396 89
all 11397
imp 11398 89
= 304 371
imp 11400 89
all 11401
imp 11402 89
= 304 633
imp 11404 89
all 11405
imp 11406 89
= 11372 640
imp 11408 89
all 11409
imp 11410 89
imp 4428 11411
imp 11407 11412
= 304 635
imp 11414 89
all 11415
imp 11416 89
+ 7556 1
= 11418 1016
imp 11419 89
all 11420
imp 11421 89
imp 108 11422
imp 11417 11423
all 11424
= 11418 148
imp 11426 89
all 11427
imp 11428 89
imp 108 11429
imp 565 11430
all 11431
all 11432
spec 157 51 2479
spec 11433 168 11434
spec 11425 112 11435
spec 11413 112 11436
spec 308 17 2479
mp 11403 11437 11438
spec 92 112 2479
mp 11399 11439 11440
mp 11362 11395 11441
mp 11348 11357 11442
mp 11341 11344 11443
mp 532 2479 11444
* 1 11334
+ 11446 127
* 11447 253
+ 11448 5
= 11336 11449
spec 11306 11447 2479
s 542
* 11452 11302
+ 267 11453
* 1 11302
+ 11455 267
* 11456 500
+ 11457 17
= 11454 11458
s 10485
* 9897 584
+ 11461 5
* 11460 11462
+ 584 11463
* 1 11462
+ 11465 584
* 11466 9898
+ 11467 5
= 11464 11468
all 11469
s 10508
* 9928 17
+ 11472 5
* 11471 11473
+ 17 11474
* 1 11473
+ 11476 17
* 11477 9929
+ 11478 5
= 11475 11479
all 11480
all 11481
spec 527 252 2479
spec 11482 127 11483
spec 11470 5 11484
spec 11459 1 11485
mp 11450 11451 11486
intro 11487
mp 11308 11445 11488
intro 11489
mp 11311 2479 11490
= 10563 11316
imp 11492 89
all 11493
imp 11494 89
* 9096 1
= 11496 5
imp 11497 89
all 11498
imp 11499 89
+ 762 5
= 11501 9133
imp 11502 89
all 11503
imp 11504 89
imp 11505 89
imp 9132 11506
imp 11507 89
imp 11500 11508
imp 9140 11509
+ 11461 112
* 11250 11511
= 169 9142
imp 11513 89
all 11514
imp 11515 89
+ 9147 17
= 795 11517
imp 11518 89
all 11519
imp 11520 89
imp 11521 89
imp 11516 11522
imp 11523 89
* 9142 1
= 11525 5
imp 11526 89
all 11527
imp 11528 89
+ 795 5
= 11530 11517
imp 11531 89
all 11532
imp 11533 89
imp 11534 89
imp 11516 11535
imp 11536 89
imp 11529 11537
imp 11524 11538
all 11539
= 169 9665
imp 11541 89
all 11542
imp 11543 89
+ 9670 17
= 1234 11545
imp 11546 89
all 11547
imp 11548 89
imp 11549 89
imp 11544 11550
imp 11551 89
* 9665 1
= 11553 5
imp 11554 89
all 11555
imp 11556 89
+ 1234 5
= 11558 11545
imp 11559 89
all 11560
imp 11561 89
imp 11562 89
imp 11544 11563
imp 11564 89
imp 11557 11565
imp 11552 11566
all 11567
all 11568
= 1496 534
imp 11570 89
all 11571
imp 11572 89
imp 11573 89
imp 532 11574
imp 11575 89
+ 1496 5
= 11577 534
imp 11578 89
all 11579
imp 11580 89
imp 11581 89
imp 532 11582
imp 11583 89
imp 546 11584
imp 11576 11585
all 11586
all 11587
all 11588
spec 560 584 2479
spec 11589 267 11590
spec 11569 5 11591
spec 11540 1 11592
spec 11510 11512 11593
mp 600 11594 2479
= 10563 11313
imp 11596 89
all 11597
imp 11598 89
* 861 591
s 11600
* 11601 127
s 11602
= 11496 11603
imp 11604 89
all 11605
imp 11606 89
* 11603 5
= 11496 11608
imp 11609 89
all 11610
imp 11611 89
imp 11607 11612
= 11525 17
imp 11614 89
all 11615
imp 11616 89
= 11525 69
imp 11618 89
all 11619
imp 11620 89
imp 11617 11621
all 11622
spec 337 11247 2479
spec 11623 11250 11624
spec 11613 11511 11625
= 7 584
imp 11627 89
all 11628
imp 11629 89
* 6 591
s 11631
* 11632 1
= 11633 11603
imp 11634 89
all 11635
imp 11636 89
imp 11630 11637
spec 11638 5 2479
mp 583 11639 2479
mp 11599 11626 11640
mp 11495 11595 11641
intro 11642
intro 11643
gen 11644
gen 11645
mp 11328 11491 11646
intro 11647
mp 11331 11337 11648
intro 11649
mp 11299 2479 11650
intro 11651
gen 11652
mp 11258 11281 11653
intro 11654
dne 11655
intro 11656
intro 11657
intro 11658
gen 11659
gen 11660
gen 11661
gen 11662
mp 624 11241 11663
intro 11664
mp 532 2479 2479
intro 11666
intro 11667
mp 540 2479 11668
intro 11669
dne 11670
mp 532 2479 11671
mp 538 2479 2479
intro 11673
intro 11674
mp 540 2479 11675
intro 11676
dne 11677
+ 584 17
= 11679 11282
imp 11680 89
all 11681
imp 11682 89
= 10485 17
imp 11684 89
all 11685
+ 591 112
+ 9934 127
= 11687 11688
imp 11689 89
all 11690
imp 11691 89
* 8 9898
+ 11693 112
= 11679 11694
spec 11690 8 2479
* 18 9929
+ 11697 127
= 1842 11698
* 5 9898
+ 11700 112
= 1 591
refl 584
law 11703
subst 11702 584 11701 2479 11704
* 17 9929
+ 11706 127
+ 11707 1
= 11708 11698
* 9929 5
= 1 11710
refl 10485
law 11712
subst 11711 10485 17 2479 11713
subst 7350 17 10485 11714 7358
+ 11707 11710
= 11716 1
* 1 6030
* 5 6030
+ 268 112
+ 11719 11720
+ 5 11721
+ 4152 11722
+ 11718 11723
+ 1 11724
= 1 11698
= 11698 1
+ 11719 268
+ 5 11728
+ 4152 11729
+ 11718 11730
+ 1 11731
+ 11732 112
* 267 584
* 5 11734
* 17 11734
+ 11736 3512
+ 17 11737
+ 922 11738
+ 11735 11739
+ 5 11740
+ 11741 127
= 11742 1
+ 11731 112
+ 1 11744
+ 11740 127
+ 5 11746
= 11747 8
= 11746 1
+ 11730 112
+ 11718 11750
+ 11739 127
+ 11735 11752
+ 11735 1
= 11753 11754
= 11752 1
+ 11729 112
+ 4152 11757
+ 11738 127
+ 922 11759
+ 922 1
= 11760 11761
= 11759 1
+ 11728 112
+ 5 11764
+ 11737 127
+ 17 11766
= 11767 25
+ 11737 1
+ 3512 1
+ 11736 11770
= 11769 11771
* 584 591
* 112 11773
+ 11774 5
+ 11775 1
+ 11774 8
= 11776 11777
all 11778
spec 23 11719 2479
spec 11779 268 11780
spec 11772 112 11781
refl 11765
law 11783
subst 11768 11764 11721 11782 11784
+ 11738 1
+ 17 11769
= 11786 11787
+ 112 8
= 159 11789
all 11790
spec 23 5 2479
spec 11791 11728 11792
spec 11788 112 11793
subst 11763 11765 11722 11785 11794
refl 11758
law 11796
subst 11762 11757 11722 11795 11797
+ 11739 1
+ 922 11786
= 11799 11800
+ 5366 5
+ 11802 1
+ 5366 8
= 11803 11804
all 11805
spec 23 4152 2479
spec 11806 11729 11807
spec 11801 112 11808
subst 11756 11758 11723 11798 11809
refl 11751
law 11811
subst 11755 11750 11723 11810 11812
+ 11740 1
+ 11735 11799
= 11814 11815
* 17 11773
+ 11817 5
+ 11818 1
+ 11817 8
= 11819 11820
all 11821
spec 23 11718 2479
spec 11822 11730 11823
spec 11816 112 11824
subst 11749 11751 11724 11813 11825
refl 11745
law 11827
subst 11748 11744 11724 11826 11828
+ 11741 1
+ 5 11814
= 11830 11831
spec 23 1 2479
spec 22 11731 11833
spec 11832 112 11834
subst 11743 11745 11725 11829 11835
= 11698 10659
= 11697 1
+ 6030 267
+ 51 11839
* 13 11840
+ 5 17
+ 11734 584
+ 51 11843
* 11842 11844
= 11845 1
+ 11718 4152
+ 1 11847
+ 11848 11729
+ 11735 922
+ 5 11850
+ 11851 11738
= 11852 1
+ 11847 11729
+ 1 11854
+ 11850 11738
+ 5 11856
= 11857 8
+ 11850 1
+ 11735 11761
= 11859 11860
spec 11822 4152 11823
spec 11861 11729 11862
refl 11855
law 11864
subst 11858 11854 11731 11863 11865
+ 11851 1
+ 5 11859
= 11867 11868
spec 22 11847 11833
spec 11869 11729 11870
subst 11853 11855 11732 11866 11871
* 1 11840
* 5 11840
+ 11873 11874
* 5 11844
* 17 11844
+ 11876 11877
= 11878 1
+ 11848 11874
+ 11851 11877
= 11881 11867
= 11877 1
* 5 51
* 5 11839
+ 11884 11885
* 17 51
* 17 11843
+ 11887 11888
= 11889 1
+ 5 11885
+ 17 11888
= 11892 25
+ 11734 1
* 17 11894
+ 11736 70
= 11895 11896
* 112 8
+ 148 326
= 11898 11899
all 11900
spec 74 5 2479
spec 11901 6030 11902
spec 11897 267 11903
refl 11891
law 11905
subst 11893 11885 11728 11904 11906
+ 1 11888
= 11889 11908
refl 11886
law 11910
subst 11909 11884 5 6606 11911
subst 11890 11891 11729 11907 11912
* 17 304
+ 11887 70
= 11914 11915
spec 11901 51 11902
spec 11916 11839 11917
subst 11883 11886 11729 11913 11918
refl 11880
law 11920
subst 11882 11874 11729 11919 11921
+ 1 11877
= 11878 11923
= 11876 1
* 1 11839
+ 52 11926
* 5 11843
+ 11884 11928
= 11929 1
+ 1 11926
+ 5 11928
= 11932 8
* 5 11894
+ 11735 59
= 11934 11935
spec 74 1 2479
spec 73 6030 11937
spec 11936 267 11938
refl 11931
law 11940
subst 11933 11926 11847 11939 11941
+ 1 11928
= 11929 11943
spec 53 1 2479
refl 11927
law 11946
subst 11944 52 1 11945 11947
subst 11930 11931 11848 11942 11948
* 5 304
+ 11884 59
= 11950 11951
spec 73 51 11937
spec 11952 11839 11953
subst 11925 11927 11848 11949 11954
refl 11875
law 11956
subst 11924 11873 11848 11955 11957
subst 11879 11880 11849 11922 11958
* 11842 1
+ 59 70
= 11960 11961
spec 80 1 2479
spec 79 5 11963
spec 11962 11840 11964
subst 11846 11875 11849 11959 11965
subst 11846 11849 11732 11872 11966
* 13 9898
* 11842 9929
= 11969 11960
= 9929 1
+ 11839 51
+ 11843 51
= 11973 1
+ 51 267
+ 6030 11975
+ 11734 304
+ 51 11894
= 11977 11978
+ 11773 8
+ 11773 1
+ 5 11981
= 11980 11982
all 11983
spec 34 6030 2479
spec 11984 51 11985
spec 11979 267 11986
+ 6030 6924
+ 584 51
+ 11734 11989
= 11990 11894
+ 1 584
= 1488 11992
spec 15 267 2479
spec 11993 51 11994
refl 11988
law 11996
subst 11991 6924 11975 11995 11997
+ 11843 1
+ 11734 1488
= 11999 12000
+ 11773 5
+ 12002 1
= 12003 11980
all 12004
spec 23 6030 2479
spec 12005 267 12006
spec 12001 51 12007
subst 11974 11988 11976 11998 12008
subst 11974 11976 11840 11987 12009
s 11839
= 1 11973
+ 11839 0
s 12013
+ 11843 0
s 12015
= 12016 193
add0 11839
law 12018
refl 12014
law 12020
subst 12017 12013 11839 12019 12021
addS 11839 0
law 12023
subst 11974 12014 12011 12022 12024
refl 11972
law 12026
subst 12012 11972 12011 12025 12027
= 9929 193
= 9928 1
* 6910 267
* 11975 584
= 12032 1
+ 267 6030
spec 11993 6030 11994
+ 11367 6030
* 51 584
+ 12037 11734
+ 1 11734
= 12038 12039
spec 56 267 2479
refl 12036
law 12042
subst 12040 11367 267 12041 12043
* 11975 1
+ 55 1268
= 12045 12046
+ 51 5
* 12048 1
+ 55 59
= 12049 12050
all 12051
spec 80 51 2479
spec 12052 127 12053
spec 12047 267 12054
subst 12033 12036 12034 12044 12055
subst 12033 12034 11839 12035 12056
= 9928 3008
= 635 1
= 1 6924
= 6924 1
+ 127 0
s 12062
= 6517 193
add0 127
law 12065
refl 12063
law 12067
subst 12064 12062 127 12066 12068
addS 127 0
law 12070
subst 12061 12063 633 12069 12071
refl 6922
law 12073
subst 12060 6922 633 12072 12074
subst 12059 6922 6910 6927 12075
refl 9897
law 12077
subst 12058 633 6910 12076 12078
subst 12030 12031 11839 12057 12079
refl 9898
law 12081
subst 12029 9897 11839 12080 12082
subst 11971 12011 11972 12028 12083
subst 11971 11972 11840 12010 12084
refl 11968
law 12086
subst 11970 9898 11840 12085 12087
= 11697 9934
spec 11223 1 11224
refl 11693
law 12091
subst 12089 8 13 12090 12092
subst 11838 11968 11841 12088 12093
subst 11838 11841 11732 11967 12094
refl 11694
law 12096
subst 11837 11693 11732 12095 12097
subst 11727 11733 11725 11836 12098
subst 11726 11694 11725 12099 12097
+ 11722 11848
+ 3512 127
+ 11736 12102
+ 17 12103
+ 12104 11851
= 12105 1
+ 4152 11721
+ 11718 12107
+ 1 12108
+ 5 12109
+ 922 12103
+ 11735 12111
+ 5 12112
+ 17 12113
= 12114 1
+ 5 12108
+ 1 12116
+ 17 12112
+ 5 12118
= 12119 8
= 12118 1
+ 5 12107
+ 11718 12122
+ 17 12111
+ 11735 12124
= 12125 11754
+ 17 11761
+ 922 25
= 12127 12128
+ 5 113
= 11789 12130
all 12131
spec 34 5 2479
spec 12132 4152 12133
spec 12129 11721 12134
refl 12123
law 12136
subst 12126 12122 11723 12135 12137
+ 17 11754
+ 11735 25
= 12139 12140
spec 12132 11718 12133
spec 12141 12107 12142
subst 12121 12123 11724 12138 12143
refl 12117
law 12145
subst 12120 12116 11724 12144 12146
spec 12132 1 12133
spec 32 12108 12148
subst 12115 12117 11725 12147 12149
+ 11721 11848
+ 5 12151
+ 12103 11851
+ 17 12153
= 12154 25
= 12153 1
+ 4152 11720
+ 11718 12157
+ 1 12158
+ 11719 12159
+ 922 12102
+ 11735 12161
+ 5 12162
+ 11736 12163
= 12164 1
+ 11719 12158
+ 1 12166
+ 11736 12162
+ 5 12168
= 12169 8
= 12168 1
+ 11719 12157
+ 11718 12172
+ 11736 12161
+ 11735 12174
= 12175 11754
+ 11736 11761
+ 11736 1
+ 922 12178
= 12177 12179
+ 11774 1
+ 5 12181
= 11777 12182
all 12183
spec 34 11719 2479
spec 12184 4152 12185
spec 12180 11720 12186
refl 12173
law 12188
subst 12176 12172 12107 12187 12189
+ 11736 11754
+ 11735 12178
= 12191 12192
spec 12184 11718 12185
spec 12193 12157 12194
subst 12171 12173 12108 12190 12195
refl 12167
law 12197
subst 12170 12166 12108 12196 12198
+ 11736 8
+ 5 12178
= 12200 12201
spec 12184 1 12185
spec 12202 12158 12203
subst 12165 12167 12109 12199 12204
+ 11720 11848
+ 11719 12206
+ 12102 11851
+ 11736 12208
= 12209 12178
= 12208 1
+ 4152 112
+ 11718 12212
+ 1 12213
+ 268 12214
+ 922 127
+ 11735 12216
+ 5 12217
+ 3512 12218
= 12219 1
+ 268 12213
+ 1 12221
+ 3512 12217
+ 5 12223
= 12224 8
= 12223 1
+ 268 12212
+ 11718 12227
+ 3512 12216
+ 11735 12229
= 12230 11754
+ 3512 11761
+ 922 11770
= 12232 12233
+ 2245 8
+ 2245 1
+ 5 12236
= 12235 12237
all 12238
spec 34 268 2479
spec 12239 4152 12240
spec 12234 112 12241
refl 12228
law 12243
subst 12231 12227 12157 12242 12244
+ 3512 11754
+ 11735 11770
= 12246 12247
spec 12239 11718 12240
spec 12248 12212 12249
subst 12226 12228 12158 12245 12250
refl 12222
law 12252
subst 12225 12221 12158 12251 12253
+ 3512 8
+ 5 11770
= 12255 12256
spec 12239 1 12240
spec 12257 12213 12258
subst 12220 12222 12159 12254 12259
+ 112 11848
+ 268 12261
+ 127 11851
+ 3512 12263
= 12264 11770
= 12263 1
+ 112 11847
+ 1 12267
+ 127 11850
+ 5 12269
= 12270 8
= 12269 1
+ 112 4152
+ 11718 12273
+ 127 922
+ 11735 12275
= 12276 11754
= 128 10659
spec 15 112 2479
spec 12278 4152 12279
refl 12274
law 12281
subst 12277 12273 12212 12280 12282
+ 127 11754
+ 11735 128
= 12284 12285
+ 267 8
+ 5 1329
= 12287 12288
all 12289
spec 34 112 2479
spec 12290 11718 12291
spec 12286 4152 12292
subst 12272 12274 12213 12283 12293
refl 12268
law 12295
subst 12271 12267 12213 12294 12296
spec 12290 1 12291
spec 6917 11847 12298
subst 12266 12268 12214 12297 12299
refl 12262
law 12301
subst 12265 12261 12214 12300 12302
+ 12102 1
+ 3512 128
= 12304 12305
+ 2245 5
+ 12307 1
= 12308 12235
all 12309
spec 23 268 2479
spec 12310 112 12311
spec 12306 11848 12312
subst 12211 12262 12215 12303 12313
subst 12211 12215 12159 12260 12314
refl 12207
law 12316
subst 12210 12206 12159 12315 12317
+ 12103 1
+ 11736 12304
= 12319 12320
spec 11779 11720 11780
spec 12321 11848 12322
subst 12156 12207 12160 12318 12323
subst 12156 12160 12109 12205 12324
refl 12152
law 12326
subst 12155 12151 12109 12325 12327
+ 12104 1
+ 17 12319
= 12329 12330
spec 11791 11721 11792
spec 12331 11848 12332
subst 12106 12152 12110 12328 12333
subst 12106 12110 11725 12150 12334
+ 11722 10485
+ 12104 11710
= 12337 12329
= 11710 1
* 11840 1
* 11844 5
= 12341 1
* 11839 1
+ 55 12343
* 11843 5
+ 233 12345
= 12346 1
+ 1 12343
+ 5 12345
= 12349 8
= 12345 1
+ 6073 1268
* 11734 5
+ 12353 8085
= 12354 1
+ 11718 1268
+ 11735 8085
= 12357 11754
= 1539 3008
spec 66 267 2479
spec 12359 1 12360
refl 12356
law 12362
subst 12358 1268 4152 12361 12363
+ 1 8085
= 12354 12365
= 12353 1
* 127 4152
* 267 922
= 12369 1
* 1636 267
* 268 1
* 5 1268
= 12372 12373
spec 85 127 3842
spec 12374 267 12375
* 1413 267
* 6054 584
= 12378 3008
spec 6023 1 6024
refl 12377
law 12381
subst 12379 1413 1636 12380 12382
= 1 12378
spec 8089 1 8090
spec 6057 267 12385
subst 12384 12377 12368 12386 12382
subst 12370 12377 12371 12383 12387
subst 12370 12371 11718 12376 12388
* 267 8085
= 12390 1268
refl 6074
law 12392
subst 12391 1268 4152 12361 12393
* 11734 1
* 267 1539
= 12395 12396
spec 8089 267 8090
spec 12397 1 12398
subst 12367 6074 12368 12394 12399
subst 12367 12368 11718 12389 12400
refl 12352
law 12402
subst 12366 6073 11718 12401 12403
subst 12355 12356 11847 12364 12404
* 11843 1
+ 12395 1539
= 12406 12407
* 12002 1
* 11773 1
+ 12410 59
= 12409 12411
all 12412
spec 80 6030 2479
spec 12413 267 12414
spec 12408 1 12415
subst 12351 12352 11847 12405 12416
refl 12348
law 12418
subst 12350 12343 11847 12417 12419
+ 1 12345
= 12346 12421
refl 12344
law 12423
subst 12422 55 1 2515 12424
subst 12347 12348 11848 12420 12425
* 11844 1
+ 55 12406
= 12427 12428
spec 12052 11839 12053
spec 12429 1 12430
subst 12342 12344 11848 12426 12431
= 11710 64
subst 12433 9898 11840 12085 11713
subst 12339 12340 11848 12432 12434
refl 12336
law 12436
subst 12338 10485 11848 12435 12437
+ 1 11710
= 11716 12439
= 11707 1
= 11707 10659
= 11706 1
= 11706 70
refl 11700
law 12445
subst 12444 9898 11840 12085 12446
subst 12443 11874 11729 11919 12447
refl 11701
law 12449
subst 12442 11700 11729 12448 12450
subst 12441 11757 11722 11795 12451
+ 11701 10485
refl 12453
law 12454
subst 12440 11701 11722 12452 12455
subst 11717 12336 12101 12438 12456
subst 11717 12101 11725 12335 12457
subst 11717 11725 11694 12100 12458
subst 11709 10485 17 11715 12459
subst 11699 11701 584 11705 12460
mp 11695 11696 12461
intro 12462
mp 11692 2479 12463
intro 12464
gen 12465
mp 11686 2479 12466
intro 12467
dne 12468
mp 11683 2479 12469
intro 12470
gen 12471
mp 537 11678 12472
intro 12473
dne 12474
mp 551 11672 12475
intro 12476
intro 12477
intro 12478
gen 12479
gen 12480
gen 12481
gen 12482
gen 12483
mp 561 11665 12484
intro 12485
+ 1913 17
* 738 12487
+ 112 12488
= 12489 1
* 1 5376
* 112 112
* 17 12492
* 1 12493
+ 17 5376
+ 5 12495
+ 12494 12496
+ 12491 12497
+ 3836 12498
+ 64 12499
* 5 12487
+ 12501 112
* 12502 633
+ 12503 17
= 1 12504
= 12504 1
+ 12494 12495
+ 12491 12507
+ 3836 12508
+ 64 12509
+ 12510 5
* 5 6020
* 127 127
* 112 12513
* 5 12514
+ 112 2516
+ 12515 12516
+ 6027 12517
+ 12512 12518
+ 3825 12519
+ 12520 17
= 12521 1
+ 12509 5
+ 64 12523
+ 12519 17
+ 3825 12525
+ 3825 1
= 12526 12527
= 12525 1
+ 12508 5
+ 3836 12530
+ 12518 17
+ 12512 12532
+ 12512 1
= 12533 12534
= 12532 1
+ 12507 5
+ 12491 12537
+ 12517 17
+ 6027 12539
+ 6027 1
= 12540 12541
= 12539 1
+ 12495 5
+ 12494 12544
+ 12516 17
+ 12515 12546
+ 12515 1
= 12547 12548
= 12546 1
+ 5 5376
+ 17 12551
+ 112 25
+ 17 113
= 12553 12554
spec 6918 5 6919
spec 12555 5376 12556
+ 5376 5
+ 17 12558
+ 2516 17
+ 112 12560
= 12561 113
+ 2516 1
+ 1 2516
= 12563 12564
spec 15 5376 2479
spec 12565 5 12566
refl 12559
law 12568
subst 12562 12558 12551 12567 12569
+ 12516 1
+ 112 12563
= 12571 12572
spec 6936 5376 6937
spec 12573 5 12574
subst 12550 12559 12552 12570 12575
subst 12550 12552 12496 12557 12576
refl 12545
law 12578
subst 12549 12544 12496 12577 12579
+ 12517 1
+ 12515 12571
= 12581 12582
* 267 267
* 127 12584
* 17 12585
+ 12586 5
+ 12587 1
+ 12586 8
= 12588 12589
all 12590
spec 23 12494 2479
spec 12591 12495 12592
spec 12583 5 12593
subst 12543 12545 12497 12580 12594
refl 12538
law 12596
subst 12542 12537 12497 12595 12597
+ 12518 1
+ 6027 12581
= 12599 12600
* 17 6030
+ 12602 5
+ 12603 1
+ 12602 8
= 12604 12605
all 12606
spec 23 12491 2479
spec 12607 12507 12608
spec 12601 5 12609
subst 12536 12538 12498 12598 12610
refl 12531
law 12612
subst 12535 12530 12498 12611 12613
+ 12519 1
+ 12512 12599
= 12615 12616
* 17 869
+ 12618 5
+ 12619 1
+ 12618 8
= 12620 12621
all 12622
spec 23 3836 2479
spec 12623 12508 12624
spec 12617 5 12625
subst 12529 12531 12499 12614 12626
refl 12524
law 12628
subst 12528 12523 12499 12627 12629
+ 12520 1
+ 3825 12615
= 12631 12632
+ 12558 1
+ 5376 8
= 12634 12635
all 12636
spec 23 64 2479
spec 12637 12509 12638
spec 12633 5 12639
subst 12522 12524 12500 12630 12640
= 12504 42
= 12503 1
+ 12491 17
+ 64 12644
* 12645 6855
+ 6027 112
+ 3825 12647
* 12648 6910
= 12649 1
+ 64 3836
+ 12651 12508
+ 3825 12512
+ 12653 1
+ 3825 12534
= 12654 12655
spec 12637 3836 12638
spec 12656 12508 12657
* 64 6855
* 12644 6855
+ 12659 12660
* 3825 6910
* 12647 6910
+ 12662 12663
= 12664 1
+ 12651 12660
+ 12653 12663
= 12667 12654
= 12663 1
+ 12491 12494
+ 12670 12495
+ 6027 12515
+ 12672 1
+ 6027 12548
= 12673 12674
spec 12607 12494 12608
spec 12675 12495 12676
* 12491 6855
* 17 6855
+ 12678 12679
* 6027 6910
* 112 6910
+ 12681 12682
= 12683 1
+ 12670 12679
+ 12672 12682
= 12686 12673
= 12682 1
+ 11887 5376
* 112 51
+ 12690 2516
= 12691 12564
spec 53 17 2479
refl 12689
law 12694
subst 12692 11887 17 12693 12695
* 112 304
+ 12690 326
= 12697 12698
* 127 8
+ 5390 1413
= 12700 12701
all 12702
spec 74 17 2479
spec 12703 51 12704
spec 12699 112 12705
subst 12688 12689 12495 12696 12706
refl 12685
law 12708
subst 12687 12679 12495 12707 12709
+ 1 12682
= 12683 12711
= 12681 1
* 12491 51
* 12491 112
+ 12714 12715
* 6027 51
* 6027 127
+ 12717 12718
= 12719 1
+ 12491 12715
+ 6027 12718
= 12722 12541
= 12718 1
* 5376 112
* 1 12725
* 2516 127
* 5 12727
= 12728 59
* 2516 1
* 112 1413
= 12730 12731
all 6803
spec 86 17 2479
spec 12733 112 12734
spec 12732 112 12735
refl 12726
law 12737
subst 12729 12725 12493 12736 12738
* 6027 1
* 5 12730
= 12740 12741
spec 85 5376 3842
spec 12742 112 12743
subst 12724 12726 12494 12739 12744
refl 12721
law 12746
subst 12723 12715 12494 12745 12747
+ 1 12718
= 12719 12749
spec 53 12491 2479
refl 12716
law 12752
subst 12750 12714 12491 12751 12753
subst 12720 12721 12670 12748 12754
* 6027 304
+ 12717 12740
= 12756 12757
* 12602 8
* 12602 5
* 12602 1
+ 12760 12761
= 12759 12762
all 12763
spec 74 12491 2479
spec 12764 51 12765
spec 12758 112 12766
subst 12713 12716 12670 12755 12767
refl 12680
law 12769
subst 12712 12678 12670 12768 12770
subst 12684 12685 12671 12710 12771
* 12647 1
+ 12740 326
= 12773 12774
* 12603 1
+ 12761 59
= 12776 12777
all 12778
spec 80 12491 2479
spec 12779 17 12780
spec 12775 6855 12781
subst 12669 12680 12671 12772 12782
subst 12669 12671 12508 12677 12783
refl 12666
law 12785
subst 12668 12660 12508 12784 12786
+ 1 12663
= 12664 12788
= 12662 1
* 64 51
+ 12791 3685
* 3825 51
+ 12793 3826
= 12794 1
+ 64 3685
+ 3825 3826
= 12797 12527
refl 12796
law 12799
subst 12798 3685 3836 3844 12800
+ 1 3826
= 12794 12802
spec 53 64 2479
refl 12792
law 12805
subst 12803 12791 64 12804 12806
subst 12795 12796 12651 12801 12807
* 3825 304
+ 12793 3839
= 12809 12810
* 5376 8
* 5376 5
* 5376 1
+ 12813 12814
= 12812 12815
all 12816
spec 74 64 2479
spec 12817 51 12818
spec 12811 112 12819
subst 12790 12792 12651 12808 12820
refl 12661
law 12822
subst 12789 12659 12651 12821 12823
subst 12665 12666 12652 12787 12824
* 12648 1
+ 3839 12773
= 12826 12827
* 12558 1
+ 12814 59
= 12829 12830
all 12831
spec 80 64 2479
spec 12832 12644 12833
spec 12828 6855 12834
subst 12650 12661 12652 12825 12835
subst 12650 12652 12510 12658 12836
* 12645 371
* 12648 633
= 12839 12826
= 633 1
spec 12278 51 12279
= 1 6922
= 6922 1
= 12063 193
add0 112
law 12846
refl 6889
law 12848
subst 12845 6639 112 12847 12849
addS 112 0
law 12851
subst 12844 6889 371 12850 12852
refl 6885
law 12854
subst 12843 6885 371 12853 12855
subst 12841 6885 6855 12842 12856
refl 12838
law 12858
subst 12840 371 6855 12857 12859
* 1 633
= 12503 12861
= 12502 1
+ 64 12491
+ 12864 17
+ 3825 6027
+ 12866 1
+ 3825 12541
= 12867 12868
spec 12637 12491 12638
spec 12869 17 12870
= 12502 1842
= 12501 1
* 1 12551
* 5 25
+ 3825 59
= 12875 12876
spec 73 5 11937
spec 12877 5376 12878
= 12501 59
= 12487 1
= 12487 42
spec 6045 17 6046
refl 517
law 12884
subst 12882 421 5376 12883 12885
subst 12881 12558 12551 12567 12886
refl 520
law 12888
subst 12880 517 12551 12887 12889
subst 12873 12874 12864 12879 12890
refl 521
law 12892
subst 12872 520 12864 12891 12893
subst 12863 12865 12645 12871 12894
refl 522
law 12896
subst 12862 521 12645 12895 12897
subst 12643 12838 12646 12860 12898
subst 12643 12646 12510 12837 12899
refl 523
law 12901
subst 12642 522 12510 12900 12902
subst 12506 12511 12500 12641 12903
subst 12505 523 12500 12904 12902
+ 12494 12551
+ 12491 12906
+ 3836 12907
+ 64 12908
+ 17 12909
+ 17 2516
+ 12515 12911
+ 6027 12912
+ 12512 12913
+ 3825 12914
+ 112 12915
= 12916 1
+ 17 12908
+ 64 12918
+ 112 12914
+ 3825 12920
= 12921 12527
= 12920 1
+ 17 12907
+ 3836 12924
+ 112 12913
+ 12512 12926
= 12927 12534
= 12926 1
+ 17 12906
+ 12491 12930
+ 112 12912
+ 6027 12932
= 12933 12541
= 12932 1
+ 12494 12552
+ 112 12911
+ 12515 12937
= 12938 12548
refl 12936
law 12940
subst 12939 12552 12496 12557 12941
+ 112 12548
+ 12515 113
= 12943 12944
spec 6918 12494 6919
spec 12945 12551 12946
subst 12935 12936 12497 12942 12947
refl 12931
law 12949
subst 12934 12930 12497 12948 12950
+ 112 12541
+ 6027 113
= 12952 12953
spec 6918 12491 6919
spec 12954 12906 12955
subst 12929 12931 12498 12951 12956
refl 12925
law 12958
subst 12928 12924 12498 12957 12959
+ 112 12534
+ 12512 113
= 12961 12962
spec 6918 3836 6919
spec 12963 12907 12964
subst 12923 12925 12499 12960 12965
refl 12919
law 12967
subst 12922 12918 12499 12966 12968
+ 112 12527
+ 3825 113
= 12970 12971
spec 6918 64 6919
spec 12972 12908 12973
subst 12917 12919 12500 12969 12974
= 12489 113
= 12488 1
+ 1 1043
+ 51 12978
* 12979 12551
+ 5 3829
+ 51 12981
* 12982 12911
= 12983 1
+ 3836 12670
+ 64 12985
+ 12551 12986
+ 12512 12672
+ 3825 12988
+ 12911 12989
= 12990 1
+ 12494 5376
+ 12491 12992
+ 3836 12993
+ 64 12994
+ 5 12995
+ 12515 2516
+ 6027 12997
+ 12512 12998
+ 3825 12999
+ 17 13000
= 13001 1
+ 5 12994
+ 64 13003
+ 17 12999
+ 3825 13005
= 13006 12527
= 13005 1
+ 5 12993
+ 3836 13009
+ 17 12998
+ 12512 13011
= 13012 12534
= 13011 1
+ 5 12992
+ 12491 13015
+ 17 12997
+ 6027 13017
= 13018 12541
+ 17 12548
+ 12515 25
= 13020 13021
spec 12132 12494 12133
spec 13022 5376 13023
refl 13016
law 13025
subst 13019 13015 12906 13024 13026
+ 17 12541
+ 6027 25
= 13028 13029
spec 12132 12491 12133
spec 13030 12992 13031
subst 13014 13016 12907 13027 13032
refl 13010
law 13034
subst 13013 13009 12907 13033 13035
+ 17 12534
+ 12512 25
= 13037 13038
spec 12132 3836 12133
spec 13039 12993 13040
subst 13008 13010 12908 13036 13041
refl 13004
law 13043
subst 13007 13003 12908 13042 13044
+ 17 12527
+ 3825 25
= 13046 13047
spec 12132 64 12133
spec 13048 12994 13049
subst 13002 13004 12909 13045 13050
+ 5376 12986
+ 5 13052
+ 2516 12989
+ 17 13054
= 13055 25
= 13054 1
+ 5376 12985
+ 64 13058
+ 2516 12988
+ 3825 13060
= 13061 12527
= 13060 1
+ 5376 12670
+ 3836 13064
+ 2516 12672
+ 12512 13066
= 13067 12534
= 13066 1
+ 5376 12494
+ 12491 13070
+ 2516 12515
+ 6027 13072
= 13073 12541
spec 12565 12494 12566
refl 13071
law 13076
subst 13074 13070 12992 13075 13077
+ 2516 12541
+ 6027 12563
= 13079 13080
+ 6030 8
+ 6030 1
+ 5 13083
= 13082 13084
all 13085
spec 34 5376 2479
spec 13086 12491 13087
spec 13081 12494 13088
subst 13069 13071 12993 13078 13089
refl 13065
law 13091
subst 13068 13064 12993 13090 13092
+ 2516 12534
+ 12512 12563
= 13094 13095
spec 13086 3836 13087
spec 13096 12670 13097
subst 13063 13065 12994 13093 13098
refl 13059
law 13100
subst 13062 13058 12994 13099 13101
+ 2516 12527
+ 3825 12563
= 13103 13104
spec 13086 64 13087
spec 13105 12985 13106
subst 13057 13059 12995 13102 13107
refl 13053
law 13109
subst 13056 13052 12995 13108 13110
+ 12911 1
+ 17 12563
= 13112 13113
spec 11791 5376 11792
spec 13114 12986 13115
subst 12991 13053 12996 13111 13116
subst 12991 12996 12909 13051 13117
* 51 12551
* 12978 12551
+ 13119 13120
* 51 12911
* 12981 12911
+ 13122 13123
= 13124 1
+ 12551 13120
+ 12911 13123
= 13127 13112
= 13123 1
+ 3836 12494
+ 12864 13130
+ 12512 12515
+ 12866 13132
= 13133 1
+ 12491 13130
+ 64 13135
+ 6027 13132
+ 3825 13137
= 13138 12527
+ 6027 12534
+ 12512 12541
= 13140 13141
+ 12602 1
+ 5 13143
= 12605 13144
all 13145
spec 34 12491 2479
spec 13146 3836 13147
spec 13142 12494 13148
refl 13136
law 13150
subst 13139 13135 12985 13149 13151
spec 12869 13130 12870
subst 13134 13136 12986 13152 13153
* 1043 12551
+ 12874 13155
* 5 12911
* 3829 12911
+ 13157 13158
= 13159 1
+ 12864 13155
+ 12866 13158
= 13162 12867
= 13158 1
* 1043 5
* 1043 5376
+ 13165 13166
* 3829 17
* 3829 2516
+ 13168 13169
= 13170 1
+ 3836 13166
+ 12512 13169
= 13173 12534
= 13169 1
* 112 5376
* 1 13176
* 127 2516
* 5 13178
= 13179 59
= 13178 1
* 421 112
* 1913 127
= 13183 1636
refl 13182
law 13185
subst 13184 421 5376 12883 13186
= 1 13183
* 1913 1
* 127 326
= 13189 13190
spec 6058 17 6059
spec 13191 112 13192
subst 13188 13182 13176 13193 13186
subst 13181 13182 12725 13187 13194
subst 13181 12725 12493 12736 13195
refl 13177
law 13197
subst 13180 13176 12493 13196 13198
spec 6792 5376 6793
subst 13175 13177 12494 13199 13200
refl 13172
law 13202
subst 13174 13166 12494 13201 13203
+ 1 13169
= 13170 13205
= 13168 1
* 1 148
* 5 146
= 13209 59
refl 13208
law 13211
subst 13210 148 3835 6047 13212
spec 6792 5 6793
subst 13207 13208 3836 13213 13214
refl 13167
law 13216
subst 13206 13165 3836 13215 13217
subst 13171 13172 13130 13204 13218
* 3829 25
+ 13168 6790
= 13220 13221
* 6034 8
* 6034 5
* 6034 1
+ 13224 13225
= 13223 13226
all 13227
spec 74 1043 2479
spec 13228 5 13229
spec 13222 5376 13230
subst 13164 13167 13130 13219 13231
refl 13161
law 13233
subst 13163 13155 13130 13232 13234
+ 1 13158
= 13159 13236
refl 13156
law 13238
subst 13237 12874 12864 12879 13239
subst 13160 13161 13131 13235 13240
* 12981 1
+ 59 6790
= 13242 13243
spec 79 1043 11963
spec 13244 12551 13245
subst 13129 13156 13131 13241 13246
subst 13129 13131 12986 13154 13247
refl 13126
law 13249
subst 13128 13120 12986 13248 13250
+ 1 13123
= 13124 13252
= 13122 1
* 51 5376
+ 233 13255
* 51 2516
+ 7556 13257
= 13258 1
+ 5 13255
+ 17 13257
= 13261 25
spec 56 5376 2479
refl 13260
law 13264
subst 13262 13255 5376 13263 13265
+ 1 13257
= 13258 13267
spec 56 5 2479
refl 13256
law 13270
subst 13268 233 5 13269 13271
subst 13259 13260 12551 13266 13272
* 51 25
+ 7556 55
= 13274 13275
* 51 8
+ 233 55
= 13277 13278
all 13279
spec 74 51 2479
spec 13280 5 13281
spec 13276 5376 13282
subst 13254 13256 12551 13273 13283
refl 13121
law 13285
subst 13253 13119 12551 13284 13286
subst 13125 13126 12987 13251 13287
* 12982 1
+ 55 13242
= 13289 13290
spec 12052 12978 12053
spec 13291 12551 13292
subst 12984 13121 12987 13288 13293
subst 12984 12987 12909 13118 13294
* 12979 517
* 12982 12487
= 13297 13289
refl 13296
law 13299
subst 13298 517 12551 12887 13300
* 1 12487
= 12488 13302
= 738 1
+ 12978 51
+ 12981 51
= 13306 1
+ 51 1043
+ 1 13308
+ 5 304
+ 51 8
= 13310 13311
spec 34 1 2479
spec 33 51 13313
spec 13312 1043 13314
+ 1043 51
+ 1 13316
+ 3829 51
+ 5 13318
= 13319 8
+ 3829 1
+ 1 3829
= 13321 13322
spec 15 1043 2479
spec 13323 51 13324
refl 13317
law 13326
subst 13320 13316 13308 13325 13327
+ 12981 1
+ 5 13321
= 13329 13330
spec 22 1043 11833
spec 13331 51 13332
subst 13307 13317 13309 13328 13333
subst 13307 13309 12979 13315 13334
s 12978
= 1 13306
+ 12978 0
s 13338
+ 12981 0
s 13340
= 13341 193
add0 12978
law 13343
refl 13339
law 13345
subst 13342 13338 12978 13344 13346
addS 12978 0
law 13348
subst 13307 13339 13336 13347 13349
refl 13305
law 13351
subst 13337 13305 13336 13350 13352
= 738 193
= 640 1
* 6855 1
* 6910 5
= 13357 1
+ 55 326
+ 233 5390
= 13360 1
+ 1 326
+ 5 5390
= 13363 8
refl 13362
law 13365
subst 13364 326 1043 6796 13366
+ 1 5390
= 13360 13368
refl 13359
law 13370
subst 13369 55 1 2515 13371
subst 13361 13362 12978 13367 13372
* 6910 1
+ 55 1413
= 13374 13375
spec 12052 112 12053
spec 13376 1 13377
subst 13358 13359 12978 13373 13378
= 640 64
refl 376
law 13381
subst 13380 371 6855 12857 13382
subst 13355 13356 12978 13379 13383
refl 516
law 13385
subst 13354 376 12978 13384 13386
subst 13304 13336 13305 13353 13387
subst 13304 13305 12979 13335 13388
refl 518
law 13390
subst 13303 516 12979 13389 13391
subst 12977 13296 12980 13301 13392
subst 12977 12980 12909 13295 13393
refl 519
law 13395
subst 12976 518 12909 13394 13396
subst 12490 12910 12500 12975 13397
subst 12490 12500 523 12905 13398
gen 13399
gen 13400
gen 13401
gen 13402
mp 528 12486 13403
intro 13404
imp 495 11254
all 13406
imp 13407 89
all 13408
imp 13409 89
imp 204 13410
all 13411
spec 13411 1 2479
spec 92 1 2479
mp 92 13413 13414
intro 13415
imp 375 11254
all 13417
imp 13418 89
all 13419
imp 13420 89
imp 451 13421
imp 13411 13422
all 13423
= 7 0
imp 13425 89
all 13426
imp 13427 89
imp 13428 506
all 13429
imp 13430 89
all 13431
imp 13432 89
imp 97 13433
ind 13411
* 6 112
s 13436
* 13437 1
* 253 0
s 13439
= 13438 13440
imp 13441 89
all 13442
imp 13443 89
imp 13428 13444
all 13445
spec 13431 0 2479
spec 181 1 2479
imp 97 186
imp 251 13449
= 737 17
imp 13451 89
all 13452
imp 13453 89
imp 108 7663
imp 13454 13455
all 13456
spec 125 193 2479
spec 13457 0 13458
spec 13450 1 13459
mp 13428 13460 2479
spec 97 1 2479
mp 97 13461 13462
mp 180 13448 13463
intro 13464
dne 13465
intro 13466
gen 13467
mp 13446 13447 13468
intro 13469
intro 13470
mp 13434 13435 13471
spec 10444 5 10445
mp 102 13473 10447
mp 451 13474 2479
mp 204 2479 13475
= 7 633
imp 13477 89
all 13478
imp 13479 89
* 9929 17
s 13481
= 11264 13482
imp 13483 89
all 13484
imp 13485 89
imp 13480 13486
all 13487
imp 13488 89
all 13489
imp 13490 89
* 456 5
= 13492 11460
imp 13493 89
all 13494
imp 13495 89
imp 13496 89
all 13497
= 113 112
imp 13499 89
all 13500
imp 13501 89
* 586 5
= 13503 11471
imp 13504 89
all 13505
imp 13506 89
imp 13507 89
all 13508
imp 13509 89
imp 11245 13510
imp 11399 13511
imp 9927 13512
imp 9924 13513
imp 9495 4455
imp 317 13515
all 13516
* 757 5
s 11496
= 13518 13519
imp 13520 89
all 13521
imp 13522 89
imp 13523 89
all 13524
imp 13525 89
imp 451 13526
imp 10050 13527
imp 13517 13528
imp 3582 13529
all 13530
imp 436 4476
imp 317 13532
all 13533
* 790 5
* 9216 1
s 13536
= 13535 13537
imp 13538 89
all 13539
imp 13540 89
imp 13541 89
all 13542
imp 13543 89
imp 451 13544
imp 447 13545
imp 13534 13546
imp 3608 13547
all 13548
all 13549
spec 472 112 2479
spec 13550 17 13551
spec 13531 17 13552
spec 13514 5 13553
mp 432 13554 2479
mp 443 13555 2479
spec 92 17 2479
mp 13502 13556 13557
mp 812 13558 2479
= 7 635
imp 13560 89
all 13561
imp 13562 89
* 11601 17
s 13564
= 11633 13565
imp 13566 89
all 13567
imp 13568 89
imp 13563 13569
all 13570
imp 13571 89
all 13572
imp 13573 89
= 7 861
imp 13575 89
all 13576
imp 13577 89
* 10194 1
* 10225 17
s 13580
= 13579 13581
imp 13582 89
all 13583
imp 13584 89
imp 13578 13585
all 13586
imp 13587 89
all 13588
imp 13589 89
* 127 13565
+ 13591 17
* 11601 13592
s 13593
= 11633 13594
imp 13595 89
all 13596
imp 13597 89
imp 13563 13598
all 13599
* 17 11460
+ 13601 1
spec 13588 13602 2479
* 790 1
= 13604 5
imp 13605 89
all 13606
imp 13607 89
s 11710
* 11313 13609
* 112 13609
+ 13611 5
* 9929 13612
s 13613
= 1 13594
* 11601 1
s 13616
* 127 13617
+ 13618 1
* 11601 13619
s 13620
* 11603 13617
= 13621 13622
* 10225 1
s 13624
* 5 13625
+ 13626 1
* 10225 13627
s 13628
* 10225 5
s 13630
* 13631 13625
= 13629 13632
all 13633
spec 483 9929 2479
spec 13634 112 13635
spec 13623 5 13636
refl 13614
law 13638
subst 13615 13614 13610 13637 13639
= 1 127
imp 13641 89
* 11603 13565
= 11633 13643
imp 13644 89
all 13645
imp 13646 89
* 10225 267
s 13648
= 13604 13649
imp 13650 89
all 13651
imp 13652 89
* 13649 5
= 13604 13654
imp 13655 89
all 13656
imp 13657 89
imp 13653 13658
= 11553 17
imp 13660 89
all 13661
imp 13662 89
= 11553 69
imp 13664 89
all 13665
imp 13666 89
imp 13663 13667
all 13668
* 193 584
s 13670
spec 337 13671 2479
spec 13669 11313 13672
spec 13659 13609 13673
= 7 267
imp 13675 89
all 13676
imp 13677 89
= 13579 13649
imp 13679 89
all 13680
imp 13681 89
imp 11630 13682
spec 13683 1 2479
spec 209 127 11197
spec 340 1 2479
spec 339 127 13686
mp 13563 13687 2479
mp 4432 13685 13688
mp 13642 13689 2479
mp 13678 13684 13690
mp 11637 13674 13691
mp 13647 2479 13692
intro 13693
* 10225 112
s 13695
* 13649 13696
= 13579 13697
imp 13698 89
all 13699
imp 13700 89
subst 4057 1 127 2479 4077
* 861 762
s 13703
* 13704 1
= 13705 5
imp 13706 89
all 13707
imp 13708 89
* 13609 11313
= 1 13643
* 11603 1
* 1 11603
= 13712 13713
spec 66 11313 2479
spec 13714 13609 13715
refl 13610
law 13717
subst 13711 13610 13710 13716 13718
* 9186 1
= 13720 13565
imp 13721 89
all 13722
imp 13723 89
= 13705 13696
imp 13725 89
all 13726
imp 13727 89
* 13696 5
= 13705 13729
imp 13730 89
all 13731
imp 13732 89
imp 13728 13733
* 1281 795
s 13735
* 13736 1
= 13737 17
imp 13738 89
all 13739
imp 13740 89
= 13737 69
imp 13742 89
all 13743
imp 13744 89
imp 13741 13745
all 13746
spec 337 9157 2479
spec 13747 13609 13748
spec 13734 11313 13749
* 9157 17
= 13751 13609
spec 13722 17 2479
mp 13752 13753 2479
intro 13754
mp 13724 13750 13755
subst 13709 13710 13610 13719 13756
subst 13701 127 1 13702 13757
mp 13647 2479 13758
intro 13759
mp 13642 13694 13760
intro 13761
dne 13762
subst 13608 13610 13614 13640 13763
intro 13764
gen 13765
mp 13600 13603 13766
intro 13767
mp 13590 2479 13768
intro 13769
gen 13770
mp 13495 2479 13771
intro 13772
dne 13773
mp 13574 2479 13774
intro 13775
gen 13776
mp 13498 13559 13777
intro 13778
dne 13779
mp 13491 2479 13780
intro 13781
gen 13782
mp 13409 13476 13783
intro 13784
dne 13785
intro 13786
intro 13787
gen 13788
mp 13424 13472 13789
mp 13412 13416 13790
intro 13791
intro 13792
gen 13793
gen 13794
mp 515 13405 13795
intro 13796
s 148
* 17 13798
+ 13799 5
* 112 13800
s 13801
= 13802 1
* 17 17
* 5 13804
* 1 13805
+ 1364 3825
+ 13806 13807
+ 51 13808
s 421
* 13810 13798
= 1 13811
= 13811 1
+ 51 3825
+ 51 1364
* 13814 13815
+ 51 5376
+ 51 3835
* 13817 13818
= 13819 1
+ 13806 3825
+ 13815 13821
* 5 12493
+ 13823 5376
+ 13818 13824
= 13825 1
+ 1364 13821
+ 51 13827
+ 3835 13824
+ 51 13829
= 13830 304
+ 13823 1
+ 3835 13832
+ 3835 1
+ 13823 13834
= 13833 13835
+ 6020 8
+ 6020 1
+ 5 13838
= 13837 13839
all 13840
spec 34 1364 2479
spec 13841 13806 13842
spec 13836 3825 13843
refl 13828
law 13845
subst 13831 13827 13808 13844 13846
+ 13818 1
+ 51 13834
= 13848 13849
+ 12048 1
= 13851 13311
all 13852
spec 23 51 2479
spec 13853 1364 13854
spec 13850 13821 13855
subst 13826 13828 13809 13847 13856
* 51 13815
* 3825 13815
+ 13858 13859
* 51 13818
* 5376 13818
+ 13861 13862
= 13863 1
+ 13815 13859
+ 13818 13862
= 13866 13848
= 13862 1
+ 3825 13806
+ 5376 1
+ 1 5376
= 13870 13871
spec 15 3825 2479
spec 13872 13806 13873
* 3825 1364
+ 12793 13875
* 5376 51
* 5376 3835
+ 13877 13878
= 13879 1
+ 3825 13875
+ 5376 13878
= 13882 13870
= 13878 1
* 1 13804
* 5 13885
* 5 12492
* 17 13887
= 13888 1
* 64 13804
spec 3841 13804 3843
* 59 13804
* 69 12492
* 1 12492
= 13893 13894
refl 13892
law 13896
subst 13895 59 64 3850 13897
= 1 13893
spec 84 13804 3860
subst 13899 13892 13886 13900 13897
subst 13889 13892 13890 13898 13901
subst 13889 13890 13806 13891 13902
* 17 1364
* 5 13904
* 112 3835
* 17 13906
= 13907 70
= 13906 1
* 1364 17
* 3835 1
* 5 326
= 13911 13912
spec 85 17 3842
spec 13913 17 13914
* 70 17
* 148 112
= 13917 1043
= 326 1043
spec 66 17 2479
spec 13919 1 13920
refl 13916
law 13922
subst 13918 70 1364 13921 13923
= 1 13917
spec 12733 1 12734
spec 3857 17 13926
subst 13925 13916 13904 13927 13923
subst 13909 13916 13910 13924 13928
subst 13909 13910 13885 13915 13929
refl 13905
law 13931
subst 13908 13904 13885 13930 13932
* 17 326
= 12814 13934
spec 3858 17 3859
spec 13935 1364 13936
subst 13884 13905 13886 13933 13937
subst 13884 13886 13806 13903 13938
refl 13881
law 13940
subst 13883 13875 13806 13939 13941
+ 1 13878
= 13879 13943
spec 53 3825 2479
refl 13876
law 13946
subst 13944 12793 3825 13945 13947
subst 13880 13881 13869 13942 13948
* 5376 304
+ 13877 12814
= 13950 13951
* 2516 8
+ 6029 12730
= 13953 13954
all 13955
spec 74 3825 2479
spec 13956 51 13957
spec 13952 1364 13958
subst 13868 13876 13869 13949 13959
subst 13868 13869 13821 13874 13960
refl 13865
law 13962
subst 13867 13859 13821 13961 13963
+ 1 13862
= 13863 13965
= 13861 1
* 51 51
* 51 1364
+ 13968 13969
* 51 3835
+ 13968 13971
= 13972 1
+ 51 13969
+ 51 13971
= 13975 304
spec 56 1364 2479
refl 13974
law 13978
subst 13976 13969 1364 13977 13979
+ 1 13971
= 13972 13981
spec 56 51 2479
refl 13970
law 13984
subst 13982 13968 51 13983 13985
subst 13973 13974 13815 13980 13986
* 51 304
+ 13968 55
= 13988 13989
spec 13280 51 13281
spec 13990 1364 13991
subst 13967 13970 13815 13987 13992
refl 13860
law 13994
subst 13966 13858 13815 13993 13995
subst 13864 13865 13822 13964 13996
* 13817 1
+ 55 12814
= 13998 13999
spec 12052 3825 12053
spec 14000 13815 14001
subst 13820 13860 13822 13997 14002
subst 13820 13822 13809 13857 14003
* 13814 474
* 13817 13798
= 14006 13998
= 13798 1
+ 1364 51
+ 1 3835
= 13834 14010
spec 15 1364 2479
spec 14011 51 14012
s 1364
+ 3835 51
= 1 14015
= 14015 1
+ 1364 0
s 14018
+ 3835 0
s 14020
= 14021 193
add0 1364
law 14023
refl 14019
law 14025
subst 14022 14018 1364 14024 14026
addS 1364 0
law 14028
subst 14017 14019 14014 14027 14029
refl 14009
law 14031
subst 14016 14009 14014 14030 14032
= 13798 193
refl 474
law 14035
subst 14034 70 1364 13921 14036
subst 14008 14014 14009 14033 14037
subst 14008 14009 13815 14013 14038
refl 14005
law 14040
subst 14007 474 13815 14039 14041
* 1 13798
= 13811 14043
= 13810 1
+ 3825 51
spec 13872 51 13873
s 3825
+ 5376 51
= 1 14049
= 14049 1
+ 3825 0
s 14052
+ 5376 0
s 14054
= 14055 193
add0 3825
law 14057
refl 14053
law 14059
subst 14056 14052 3825 14058 14060
addS 3825 0
law 14062
subst 14051 14053 14048 14061 14063
refl 14046
law 14065
subst 14050 14046 14048 14064 14066
= 13810 193
spec 13919 5 13920
refl 479
law 14070
subst 14068 69 3825 14069 14071
subst 14045 14048 14046 14067 14072
subst 14045 14046 13814 14047 14073
refl 480
law 14075
subst 14044 479 13814 14074 14076
subst 13813 14005 13816 14042 14077
subst 13813 13816 13809 14004 14078
subst 13812 480 13809 14079 14076
+ 13808 51
+ 3835 5376
+ 13823 14082
+ 14083 51
= 14084 1
+ 51 13807
+ 13806 14086
+ 13823 304
+ 51 13832
= 14088 14089
* 17 12514
+ 14091 8
+ 14091 1
+ 5 14093
= 14092 14094
all 14095
spec 34 13806 2479
spec 14096 51 14097
spec 14090 13807 14098
+ 13807 51
+ 13806 14100
+ 14082 51
+ 13823 14102
= 14103 13832
= 14102 1
+ 1364 13814
+ 3835 304
= 14107 13849
spec 13841 51 13842
spec 14108 3825 14109
+ 1364 14046
+ 3835 14049
= 14112 13834
refl 14111
law 14114
subst 14113 14046 13814 14047 14115
+ 14082 1
+ 3835 13870
= 14117 14118
+ 6020 5
+ 14120 1
= 14121 13837
all 14122
spec 23 1364 2479
spec 14123 3825 14124
spec 14119 51 14125
subst 14105 14111 14106 14116 14126
subst 14105 14106 14086 14110 14127
refl 14101
law 14129
subst 14104 14100 14086 14128 14130
+ 14083 1
+ 13823 14117
= 14132 14133
+ 14091 5
+ 14135 1
= 14136 14092
all 14137
spec 23 13806 2479
spec 14138 13807 14139
spec 14134 51 14140
subst 14085 14101 14087 14131 14141
subst 14085 14087 13809 14099 14142
s 13808
= 1 14084
+ 13808 0
s 14146
+ 14083 0
s 14148
= 14149 193
add0 13808
law 14151
refl 14147
law 14153
subst 14150 14146 13808 14152 14154
addS 13808 0
law 14156
subst 14085 14147 14144 14155 14157
refl 14081
law 14159
subst 14145 14081 14144 14158 14160
= 13802 193
= 13801 1
* 1 3825
+ 14164 5
+ 1 14165
* 17 14166
* 5 5376
+ 14168 17
+ 5 14169
* 112 14170
= 14171 1
* 17 14165
+ 70 14173
* 112 14169
+ 148 14175
= 14176 1
+ 1364 14173
+ 3835 14175
= 14179 13834
= 14175 1
* 17 14164
+ 14182 69
* 112 14168
+ 14184 421
= 14185 1
+ 13806 69
+ 13823 421
= 14188 13832
refl 14187
law 14190
subst 14189 69 3825 14069 14191
+ 1 421
= 14185 14193
= 14184 1
* 17 3825
* 1 14196
* 5 13176
= 14198 59
= 13176 1
* 3825 17
spec 13935 17 13936
* 69 17
= 13182 1043
refl 14203
law 14205
subst 14204 69 3825 14069 14206
= 1 13182
* 112 70
= 1220 14209
spec 12733 5 12734
spec 14210 17 14211
subst 14208 14203 14196 14212 14206
subst 14200 14203 14201 14207 14213
subst 14200 14201 13805 14202 14214
refl 14197
law 14216
subst 14199 14196 13805 14215 14217
* 1364 3825
spec 13913 3825 13914
* 70 3825
* 148 5376
= 14222 12491
refl 14221
law 14224
subst 14223 70 1364 13921 14225
= 1 14222
spec 3857 3825 13926
subst 14227 14221 14182 14228 14225
subst 14195 14221 14219 14226 14229
subst 14195 14219 14197 14220 14230
subst 14195 14197 13806 14218 14231
refl 14183
law 14233
subst 14194 14182 13806 14232 14234
subst 14186 14187 13821 14192 14235
+ 14168 1
* 112 14237
+ 14184 326
= 14238 14239
spec 12703 14164 12704
spec 14240 5 14241
subst 14181 14183 13821 14236 14242
refl 14178
law 14244
subst 14180 14173 13821 14243 14245
+ 1 14175
= 14176 14247
refl 14174
law 14249
subst 14248 70 1364 13921 14250
subst 14177 14178 13827 14246 14251
spec 12703 1 12704
spec 11900 14165 14253
subst 14172 14174 13827 14252 14254
subst 14172 13827 13808 13844 14255
= 13801 326
= 13800 1
+ 14165 1
+ 14169 5
= 14260 1
+ 14164 13
+ 14168 8
+ 5 14237
= 14263 14264
* 17 2516
+ 14266 8
+ 14266 1
+ 5 14268
= 14267 14269
all 14270
spec 34 14164 2479
spec 14271 1 14272
spec 14265 5 14273
+ 14164 8
+ 14168 18
= 14276 14237
refl 14275
law 14278
subst 14277 8 13 12090 14279
+ 14169 1
+ 14168 25
= 14281 14282
+ 14266 5
+ 14284 1
= 14285 14267
all 14286
spec 23 14164 2479
spec 14287 5 14288
spec 14283 1 14289
subst 14261 14275 14262 14280 14290
subst 14261 14262 14166 14274 14291
= 13800 13
= 13799 1
* 5 13815
* 17 13818
= 14296 1
+ 5 14164
spec 11223 14164 11224
* 5 1364
+ 11884 14300
* 17 3835
+ 11887 14302
= 14303 1
+ 5 14300
+ 17 14302
= 14306 25
= 14302 1
* 64 17
spec 3841 17 3843
* 59 17
* 69 112
= 14312 1043
refl 14311
law 14314
subst 14313 59 64 3850 14315
= 1 14312
spec 84 17 3860
subst 14317 14311 14300 14318 14315
subst 14308 14311 14309 14316 14319
subst 14308 14309 14164 14310 14320
refl 14305
law 14322
subst 14307 14300 14164 14321 14323
+ 1 14302
= 14303 14325
refl 14301
law 14327
subst 14326 11884 5 6606 14328
subst 14304 14305 14298 14324 14329
spec 11916 1364 11917
subst 14297 14301 14298 14330 14331
subst 14297 14298 14165 14299 14332
= 13799 70
refl 475
law 14335
subst 14334 474 13815 14039 14336
subst 14294 14295 14165 14333 14337
refl 476
law 14339
subst 14293 475 14165 14338 14340
subst 14258 14259 14166 14292 14341
refl 477
law 14343
subst 14257 476 14166 14342 14344
subst 14163 14167 13808 14256 14345
refl 478
law 14347
subst 14162 477 13808 14346 14348
subst 13803 14144 14081 14161 14349
subst 13803 14081 13809 14143 14350
subst 13803 13809 480 14080 14351
gen 14352
gen 14353
gen 14354
mp 484 13797 14355
intro 14356
* 8534 5
* 9157 1
s 14359
= 14358 14360
imp 14361 89
all 14362
imp 14363 89
imp 14364 89
all 14365
imp 14366 89
= 58 267
imp 14368 89
all 14369
spec 9926 193 2479
spec 308 1 2479
mp 308 14371 14372
= 113 127
imp 14374 89
all 14375
imp 14376 89
imp 707 186
imp 9777 14378
spec 13457 17 13458
spec 14379 112 14380
+ 193 5
= 14382 17
spec 493 5 2479
+ 6 17
= 14385 1
+ 51 13
+ 168 5
= 1 14388
= 14388 1
+ 6853 5
= 14391 1
+ 51 18
= 14393 304
refl 13311
law 14395
subst 14394 8 13 12090 14396
+ 6853 1
+ 51 25
= 14398 14399
spec 13853 5 13854
spec 14400 1 14401
subst 14392 13311 14387 14397 14402
= 14388 13
= 168 1
+ 5 51
spec 11223 51 11224
= 1 6881
= 6881 1
+ 5 0
s 14410
= 6888 193
add0 5
law 14413
refl 14411
law 14415
subst 14412 14410 5 14414 14416
addS 5 0
law 14418
subst 14409 14411 6 14417 14419
refl 14406
law 14421
subst 14408 14406 6 14420 14422
subst 14405 14406 12048 14407 14423
refl 7
law 14425
subst 14404 6 12048 14424 14426
subst 14390 13851 14387 14403 14427
subst 14389 7 14387 14428 14426
+ 304 5
spec 13853 1 13854
spec 13852 5 14431
= 14385 42
= 6 1
spec 15 1 2479
spec 14 51 14435
= 1 14406
= 14406 1
+ 1 0
s 14439
= 14411 193
add0 1
law 14442
refl 14440
law 14444
subst 14441 14439 1 14443 14445
addS 1 0
law 14447
subst 14438 14440 193 14446 14448
refl 2020
law 14450
subst 14437 2020 193 14449 14451
subst 14434 2020 304 14436 14452
refl 14382
law 14454
subst 14433 193 304 14453 14455
subst 14386 14430 14387 14432 14456
subst 14386 14387 7 14429 14457
subst 14386 7 17 2479 14458
mp 14383 14384 14459
intro 14460
mp 495 14381 14461
mp 14377 14462 2479
mp 11245 14373 14463
* 10072 5
s 13720
= 14465 14466
imp 14467 89
all 14468
imp 14469 89
imp 14470 89
all 14471
imp 14472 89
* 8534 1
* 8533 8533
* 8533 14475
s 14476
= 14474 14477
imp 14478 89
all 14479
= 304 8533
imp 14481 89
all 14482
imp 14483 89
spec 419 452 2479
= 304 640
imp 14486 89
all 14487
imp 14488 89
imp 317 14489
imp 11407 14490
spec 324 168 2479
spec 14491 267 14492
mp 11403 14493 11438
mp 3582 14494 2479
mp 14484 14485 14495
* 635 762
s 14497
* 14498 5
s 13705
= 14499 14500
imp 14501 89
all 14502
imp 14503 89
imp 14504 89
all 14505
imp 14506 89
* 633 17
* 633 10071
* 14508 14509
+ 14510 5
* 10072 14511
= 14512 14466
imp 14513 89
all 14514
imp 14515 89
* 371 8533
* 6248 14517
+ 14518 1
spec 14505 14519 2479
* 8534 14519
* 9157 14518
s 14522
= 14521 14523
spec 14514 14518 2479
= 14512 1
* 8534 14518
+ 14527 14474
* 10072 14510
+ 14529 14465
= 14530 1
+ 14527 14477
* 10071 10071
* 10071 14533
s 14534
+ 14529 14535
= 14536 1
* 585 14518
s 14538
+ 14527 14539
* 9095 14510
s 14541
+ 14529 14542
= 14543 1
+ 8534 585
* 14545 14518
s 14546
+ 10072 9095
* 14548 14510
s 14549
* 1 14510
s 14551
= 14550 14552
= 1 9186
= 9186 1
+ 371 168
* 14556 584
s 14557
+ 633 371
* 14559 591
s 14560
= 14561 1
+ 8533 585
s 14563
= 1 14548
+ 10072 1
+ 10071 1
s 14567
= 14566 14568
spec 11 8533 2479
spec 14569 585 14570
refl 14545
law 14572
subst 14565 14545 14564 14571 14573
= 14561 193
* 14559 1
+ 643 376
= 14576 14577
+ 635 5
* 14579 1
+ 10673 59
= 14580 14581
all 14582
spec 80 371 2479
spec 14583 168 14584
spec 14578 584 14585
refl 14558
law 14587
subst 14575 14557 14563 14586 14588
subst 14562 14564 14545 14574 14589
s 3088
= 9186 14591
+ 371 17
s 14593
= 1 14559
addS 371 17
law 14596
refl 14556
law 14598
subst 14595 14556 14594 14597 14599
= 635 193
+ 633 112
= 1 14602
refl 14593
law 14604
subst 14603 14593 127 2479 14605
refl 633
law 14607
subst 14601 127 14593 14606 14608
subst 12059 14594 14556 14600 14609
refl 9157
law 14611
subst 14592 633 14556 14610 14612
subst 14555 14558 14545 14590 14613
subst 14554 9157 14545 14614 14612
refl 14547
law 14616
subst 14553 14545 9157 14615 14617
+ 14527 14538
s 14619
+ 14529 14541
s 14621
= 14622 193
= 1 14549
* 14548 1
* 10072 1
* 9095 1
+ 14626 14627
= 14625 14628
+ 14498 5
* 14630 1
* 14498 1
+ 14632 59
= 14631 14633
all 14634
spec 80 8534 2479
spec 14635 585 14636
spec 14629 14518 14637
refl 14546
law 14639
subst 14624 14546 14619 14638 14640
refl 14620
law 14642
subst 14623 14619 14546 14641 14643
addS 14527 14538
law 14645
subst 14544 14620 14547 14644 14646
subst 14544 14547 14523 14618 14647
+ 14529 193
= 14536 14649
= 1 14541
= 14541 1
* 168 6248
* 584 14517
* 14653 14654
* 591 14509
* 1 14656
= 14657 14534
* 371 14508
= 1 14659
= 14659 1
* 168 5
* 371 14662
* 371 17
* 633 14664
= 14665 643
refl 14663
law 14667
subst 14666 14662 584 2479 14668
+ 14168 3835
+ 3825 14670
+ 5 14671
= 1 14665
= 14665 1
+ 5 3825
* 6855 14675
* 6910 12495
= 14677 1
+ 14675 14670
+ 12495 1
+ 17 13870
= 14680 14681
spec 11791 3825 11792
spec 14682 14670 14683
* 51 14675
* 112 14675
+ 14685 14686
* 51 12495
* 127 12495
+ 14688 14689
= 14690 1
+ 14675 14686
+ 12495 14689
= 14693 14680
= 14689 1
+ 3835 14168
+ 1 6020
= 13838 14697
spec 15 3835 2479
spec 14698 14168 14699
* 112 3825
+ 148 14701
* 127 5376
+ 146 14703
= 14704 1
+ 3835 14701
+ 6020 14703
= 14707 13838
= 14703 1
* 5 421
* 17 1913
= 14711 70
refl 14710
law 14713
subst 14712 421 5376 12883 14714
* 3835 17
spec 6040 17 6041
* 148 17
* 146 112
= 14719 1043
refl 14718
law 14721
subst 14720 148 3835 6047 14722
= 1 14719
spec 6053 17 6060
subst 14724 14718 14701 14725 14722
subst 14709 14718 14716 14723 14726
subst 14709 14716 14710 14717 14727
subst 14709 14710 14168 14715 14728
refl 14706
law 14730
subst 14708 14701 14168 14729 14731
+ 1 14703
= 14704 14733
refl 14702
law 14735
subst 14734 148 3835 6047 14736
subst 14705 14706 14696 14732 14737
* 127 25
+ 146 1413
= 14739 14740
* 267 8
+ 6054 1268
= 14742 14743
all 14744
spec 74 112 2479
spec 14745 5 14746
spec 14741 3825 14747
subst 14695 14702 14696 14738 14748
subst 14695 14696 14670 14700 14749
refl 14692
law 14751
subst 14694 14686 14670 14750 14752
+ 1 14689
= 14690 14754
= 14688 1
* 51 3825
+ 233 14757
+ 7556 13255
= 14759 1
+ 5 14757
+ 17 13255
= 14762 25
spec 56 3825 2479
refl 14761
law 14765
subst 14763 14757 3825 14764 14766
+ 1 13255
= 14759 14768
refl 14758
law 14770
subst 14769 233 5 13269 14771
subst 14760 14761 14675 14767 14772
spec 13276 3825 13282
subst 14756 14758 14675 14773 14774
refl 14687
law 14776
subst 14755 14685 14675 14775 14777
subst 14691 14692 14679 14753 14778
spec 13376 14675 13377
subst 14678 14687 14679 14779 14780
subst 14678 14679 14672 14684 14781
* 6855 14662
* 6910 14664
= 14784 13374
= 14664 1
* 6853 5
* 6855 17
= 14788 1
+ 233 69
+ 7556 421
= 14791 1
+ 5 69
+ 17 421
= 14794 25
refl 14793
law 14796
subst 14795 69 3825 14069 14797
= 14791 14193
refl 14790
law 14800
subst 14799 233 5 13269 14801
subst 14792 14793 14675 14798 14802
= 13356 13359
spec 12052 17 12053
spec 14804 5 14805
subst 14789 14790 14675 14803 14806
= 14664 1364
refl 14662
law 14809
subst 14808 168 6853 6900 14810
subst 14786 14787 14675 14807 14811
refl 14783
law 14813
subst 14785 14662 14675 14812 14814
* 1 14664
= 14665 14816
subst 14817 371 6855 12857 14668
subst 14674 14783 14676 14815 14818
subst 14674 14676 14672 14782 14819
subst 14673 14663 14672 14820 14668
+ 5 3835
* 6853 14822
+ 17 6020
* 6855 14824
= 14825 1
+ 3825 14168
+ 14822 14827
+ 5376 14266
+ 14824 14829
= 14830 1
+ 3835 14827
+ 5 14832
+ 6020 14829
+ 17 14834
= 14835 25
= 14834 1
+ 3825 14696
+ 6020 14266
+ 5376 14839
= 14840 13870
refl 14838
law 14842
subst 14841 14696 14670 14700 14843
+ 6020 13870
+ 5376 13838
= 14845 14846
+ 869 8
+ 869 1
+ 5 14849
= 14848 14850
all 14851
spec 34 3835 2479
spec 14852 3825 14853
spec 14847 14168 14854
subst 14837 14838 14671 14844 14855
refl 14833
law 14857
subst 14836 14832 14671 14856 14858
+ 14824 1
+ 17 13838
= 14860 14861
spec 11791 3835 11792
spec 14862 14827 14863
subst 14831 14833 14672 14859 14864
* 51 14822
* 17 14822
+ 14866 14867
* 51 14824
* 112 14824
+ 14869 14870
= 14871 1
+ 14822 14867
+ 14824 14870
= 14874 14860
= 14870 1
+ 69 14302
* 112 6020
+ 421 14878
= 14879 1
+ 3825 14302
+ 5376 14878
= 14882 13870
= 14878 1
* 3825 112
spec 13935 112 13936
* 421 127
= 14887 1636
refl 14312
law 14889
subst 14888 69 3825 14069 14890
= 1 14887
spec 14210 112 14211
subst 14892 14312 14302 14893 14890
subst 14884 14312 14885 14891 14894
subst 14884 14885 14168 14886 14895
refl 14881
law 14897
subst 14883 14302 14168 14896 14898
+ 1 14878
= 14879 14900
refl 14877
law 14902
subst 14901 69 3825 14069 14903
subst 14880 14881 14827 14899 14904
* 112 25
+ 421 326
= 14906 14907
spec 12703 5 12704
spec 14908 3835 14909
subst 14876 14877 14827 14905 14910
refl 14873
law 14912
subst 14875 14867 14827 14911 14913
+ 1 14870
= 14871 14915
= 14869 1
+ 233 13971
* 51 6020
+ 7556 14919
= 14920 1
+ 5 13971
+ 17 14919
= 14923 25
spec 56 3835 2479
refl 14922
law 14926
subst 14924 13971 3835 14925 14927
+ 1 14919
= 14920 14929
refl 14918
law 14931
subst 14930 233 5 13269 14932
subst 14921 14922 14822 14928 14933
spec 13276 3835 13282
subst 14917 14918 14822 14934 14935
refl 14868
law 14937
subst 14916 14866 14822 14936 14938
subst 14872 14873 14828 14914 14939
spec 14804 14822 14805
subst 14826 14868 14828 14940 14941
subst 14826 14828 14672 14865 14942
* 6853 6248
* 6855 14508
= 14945 13356
= 14508 1
* 6855 5
* 6910 17
= 14949 1
+ 233 148
+ 7556 146
= 14952 1
+ 5 148
+ 17 146
= 14955 25
refl 14954
law 14957
subst 14956 148 3835 6047 14958
+ 1 146
= 14952 14960
refl 14951
law 14962
subst 14961 233 5 13269 14963
subst 14953 14954 14822 14959 14964
spec 13376 5 13377
subst 14950 14951 14822 14965 14966
= 14508 1364
refl 6248
law 14969
subst 14968 371 6855 12857 14970
subst 14947 14948 14822 14967 14971
refl 14944
law 14973
subst 14946 6248 14822 14972 14974
* 1 14508
= 14659 14976
refl 14653
law 14978
subst 14977 168 6853 6900 14979
subst 14661 14944 14823 14975 14980
subst 14661 14823 14672 14943 14981
subst 14661 14672 14663 14821 14982
subst 14661 14663 8533 14669 14983
subst 14660 14653 8533 14984 14979
* 10071 1
= 14986 14534
= 1 14656
= 14656 1
* 584 371
* 14990 8533
* 591 633
* 14992 10071
* 1 10071
= 14993 14994
= 1783 3088
spec 66 584 2479
spec 14996 371 14997
refl 14991
law 14999
subst 14995 14990 8533 14998 15000
= 1 14993
* 14992 1
* 591 643
= 15003 15004
* 762 5
* 15006 1
* 762 59
= 15007 15008
all 15009
spec 86 584 2479
spec 15010 371 15011
spec 15005 8533 15012
subst 15002 14991 14654 15013 15000
subst 14989 14991 14475 15001 15014
refl 14654
law 15016
subst 14988 14654 14475 15015 15017
refl 14476
law 15019
subst 14987 14475 14654 15018 15020
subst 14658 8533 14653 14985 15021
* 14508 1
* 9095 15023
* 14659 1783
= 15024 15025
* 9141 59
* 640 2164
= 15027 15028
all 15029
* 7470 59
* 1016 70
= 15031 15032
all 15033
all 15034
spec 427 168 2479
spec 15035 584 15036
spec 15030 6248 15037
spec 15026 14517 15038
subst 14652 14655 14476 15022 15039
refl 14538
law 15041
subst 14651 14538 14476 15040 15042
refl 14532
law 15044
subst 14650 14476 14538 15043 15045
subst 14537 14540 14523 14648 15046
+ 14529 1
= 14530 15048
refl 14528
law 15050
subst 15049 14474 14477 2479 15051
subst 14531 14532 14523 15047 15052
+ 14510 1
* 10072 15054
+ 14529 14626
= 15055 15056
* 14498 8
+ 14499 14632
= 15058 15059
all 15060
spec 74 8534 2479
spec 15061 14518 15062
spec 15057 1 15063
subst 14526 14528 14523 15053 15064
mp 14524 14525 15065
intro 15066
mp 14516 14520 15067
intro 15068
mp 14507 2479 15069
intro 15070
gen 15071
mp 14480 14496 15072
intro 15073
dne 15074
mp 14473 2479 15075
intro 15076
gen 15077
mp 14370 14464 15078
intro 15079
dne 15080
mp 14367 2479 15081
intro 15082
gen 15083
mp 450 2479 15084
intro 15085
dne 15086
intro 15087
intro 15088
intro 15089
intro 15090
gen 15091
gen 15092
gen 15093
gen 15094
mp 473 14357 15095
intro 15096
* 1913 69
= 15098 1
* 112 83
* 112 69
* 127 15101
= 15102 1
* 112 3840
* 146 148
= 1 15105
spec 6053 70 6060
refl 423
law 15108
subst 15106 423 15104 15107 15109
= 15102 1413
= 15101 1
* 17 148
= 1 15113
= 15113 1
= 15113 70
refl 3840
law 15117
subst 15116 70 1364 13921 15118
subst 15115 14300 14164 14321 15119
subst 15114 3840 14164 15120 15118
* 17 64
= 14701 1
* 1 69
= 14710 59
refl 15124
law 15126
subst 15125 69 3825 14069 15127
* 1364 5
spec 13913 5 13914
* 70 5
= 14718 1364
refl 15131
law 15133
subst 15132 70 1364 13921 15134
= 1 14718
spec 3857 5 13926
subst 15136 15131 15122 15137 15134
subst 15123 15131 15129 15135 15138
subst 15123 15129 15124 15130 15139
subst 15123 15124 14164 15128 15140
= 15101 326
refl 83
law 15143
subst 15142 59 64 3850 15144
subst 15112 15122 14164 15141 15145
subst 15112 14164 3840 15121 15146
refl 15100
law 15148
subst 15111 83 3840 15147 15149
subst 15103 15104 423 15110 15150
spec 13191 59 13192
subst 15099 15100 423 15151 15152
gen 15153
gen 15154
gen 15155
gen 15156
mp 428 15097 15157
intro 15158
spec 410 1 2479
mp 317 15160 2479
* 168 1
* 17 13804
s 15163
= 15162 15164
imp 15165 89
all 15166
imp 15167 89
s 59
* 6 15169
= 15170 414
spec 15166 15169 2479
s 64
* 193 15173
* 1 1
* 1 15175
s 15176
= 15174 15177
subst 1607 5 193 2479 4173
* 6 5
s 15180
* 8775 15181
= 15182 1
+ 15175 15176
+ 15175 15184
+ 15175 15185
+ 1 15186
+ 1 15187
+ 1 15188
+ 51 15189
+ 51 15190
* 193 193
* 193 15192
s 15193
* 6 6
* 6 15195
s 15196
= 1 15197
= 15197 1
+ 15190 51
+ 412 413
+ 412 15201
+ 412 15202
+ 5 15203
+ 5 15204
+ 5 15205
+ 51 15206
+ 15207 51
= 15208 1
+ 15189 51
+ 51 15210
+ 15206 51
+ 51 15212
= 15213 304
= 15212 1
+ 51 15188
+ 1 15216
spec 13312 15188 13314
+ 15188 51
+ 1 15219
+ 15205 51
+ 5 15221
= 15222 8
= 15221 1
+ 51 15187
+ 1 15225
spec 13312 15187 13314
+ 15187 51
+ 1 15228
+ 15204 51
+ 5 15230
= 15231 8
= 15230 1
+ 51 15186
+ 1 15234
spec 13312 15186 13314
+ 15186 51
+ 1 15237
+ 15203 51
+ 5 15239
= 15240 8
= 15239 1
+ 51 15185
+ 15175 15243
+ 412 304
+ 412 1
+ 51 15246
= 15245 15247
+ 13804 8
+ 13804 1
+ 5 15250
= 15249 15251
all 15252
spec 34 15175 2479
spec 15253 51 15254
spec 15248 15185 15255
+ 15185 51
+ 15175 15257
+ 15202 51
+ 412 15259
= 15260 15246
= 15259 1
+ 51 15184
+ 15175 15263
spec 15248 15184 15255
+ 15184 51
+ 15175 15266
+ 15201 51
+ 412 15268
= 15269 15246
= 15268 1
+ 51 15176
+ 15175 15272
spec 15248 15176 15255
+ 15176 51
+ 15175 15275
+ 413 51
+ 412 15277
= 15278 15246
+ 413 1
+ 1 413
= 15280 15281
spec 15 15176 2479
spec 15282 51 15283
refl 15276
law 15285
subst 15279 15275 15272 15284 15286
+ 15201 1
+ 412 15280
= 15288 15289
+ 13804 5
+ 15291 1
= 15292 15249
all 15293
spec 23 15175 2479
spec 15294 15176 15295
spec 15290 51 15296
subst 15271 15276 15273 15287 15297
subst 15271 15273 15263 15274 15298
refl 15267
law 15300
subst 15270 15266 15263 15299 15301
+ 15202 1
+ 412 15288
= 15303 15304
spec 15294 15184 15295
spec 15305 51 15306
subst 15262 15267 15264 15302 15307
subst 15262 15264 15243 15265 15308
refl 15258
law 15310
subst 15261 15257 15243 15309 15311
+ 15203 1
+ 412 15303
= 15313 15314
spec 15294 15185 15295
spec 15315 51 15316
subst 15242 15258 15244 15312 15317
subst 15242 15244 15234 15256 15318
refl 15238
law 15320
subst 15241 15237 15234 15319 15321
+ 15204 1
+ 5 15313
= 15323 15324
spec 22 15186 11833
spec 15325 51 15326
subst 15233 15238 15235 15322 15327
subst 15233 15235 15225 15236 15328
refl 15229
law 15330
subst 15232 15228 15225 15329 15331
+ 15205 1
+ 5 15323
= 15333 15334
spec 22 15187 11833
spec 15335 51 15336
subst 15224 15229 15226 15332 15337
subst 15224 15226 15216 15227 15338
refl 15220
law 15340
subst 15223 15219 15216 15339 15341
+ 15206 1
+ 5 15333
= 15343 15344
spec 22 15188 11833
spec 15345 51 15346
subst 15215 15220 15217 15342 15347
subst 15215 15217 15190 15218 15348
refl 15211
law 15350
subst 15214 15210 15190 15349 15351
+ 15207 1
+ 51 15343
= 15353 15354
spec 13853 15189 13854
spec 15355 51 15356
subst 15209 15211 15191 15352 15357
s 15190
= 1 15208
+ 15190 0
s 15361
+ 15207 0
s 15363
= 15364 193
add0 15190
law 15366
refl 15362
law 15368
subst 15365 15361 15190 15367 15369
addS 15190 0
law 15371
subst 15209 15362 15359 15370 15372
refl 15200
law 15374
subst 15360 15200 15359 15373 15375
= 15197 193
= 15196 1
+ 1 15175
+ 1 15379
+ 51 15380
* 304 15381
+ 5 412
+ 5 15383
+ 51 15384
* 12048 15385
= 15386 1
+ 1 15185
+ 15381 15388
+ 5 15202
+ 15385 15390
= 15391 1
+ 15380 15388
+ 51 15393
+ 15384 15390
+ 51 15395
= 15396 304
= 15395 1
+ 15379 15388
+ 1 15399
+ 15383 15390
+ 5 15401
= 15402 8
= 15401 1
+ 15175 15388
+ 1 15405
+ 412 15390
+ 5 15407
= 15408 8
+ 412 8
+ 5 15246
= 15410 15411
spec 15253 1 15254
spec 15412 15185 15413
refl 15406
law 15415
subst 15409 15405 15187 15414 15416
+ 15383 1
= 15418 15411
spec 22 15175 11833
spec 15419 15388 15420
subst 15404 15406 15188 15417 15421
refl 15400
law 15423
subst 15403 15399 15188 15422 15424
+ 15384 1
+ 5 15418
= 15426 15427
spec 22 15379 11833
spec 15428 15388 15429
subst 15398 15400 15189 15425 15430
refl 15394
law 15432
subst 15397 15393 15189 15431 15433
+ 15385 1
+ 51 15426
= 15435 15436
spec 13853 15380 13854
spec 15437 15388 15438
subst 15392 15394 15190 15434 15439
* 51 15381
* 1 15381
+ 15441 15442
* 51 15385
* 5 15385
+ 15444 15445
= 15446 1
+ 15381 15442
+ 15385 15445
= 15449 15435
= 15445 1
* 1 15380
+ 52 15452
* 5 15384
+ 11884 15454
= 15455 1
+ 1 15452
+ 5 15454
= 15458 8
= 15454 1
* 1 15379
+ 15175 15461
* 5 15383
+ 412 15463
= 15464 15246
* 5 8
+ 412 59
= 15466 15467
spec 73 1 11937
spec 15468 15175 15469
refl 15462
law 15471
subst 15465 15461 15184 15470 15472
spec 15468 15379 15469
subst 15460 15462 15185 15473 15474
refl 15457
law 15476
subst 15459 15452 15185 15475 15477
+ 1 15454
= 15455 15479
refl 15453
law 15481
subst 15480 52 1 11945 15482
subst 15456 15457 15388 15478 15483
spec 11952 15380 11953
subst 15451 15453 15388 15484 15485
refl 15448
law 15487
subst 15450 15442 15388 15486 15488
+ 1 15445
= 15446 15490
= 15444 1
* 51 15380
+ 13968 15493
* 51 15384
+ 13968 15495
= 15496 1
+ 51 15493
+ 51 15495
= 15499 304
= 15495 1
* 51 15379
+ 55 15502
* 51 15383
+ 233 15504
= 15505 1
+ 1 15502
+ 5 15504
= 15508 8
= 15504 1
* 51 15175
+ 55 15511
* 51 412
+ 233 15513
= 15514 1
+ 1 15511
+ 5 15513
= 15517 8
spec 56 15175 2479
refl 15516
law 15520
subst 15518 15511 15175 15519 15521
+ 1 15513
= 15514 15523
refl 15512
law 15525
subst 15524 55 1 2515 15526
subst 15515 15516 15379 15522 15527
spec 13280 1 13281
spec 13279 15175 15529
subst 15510 15512 15379 15528 15530
refl 15507
law 15532
subst 15509 15502 15379 15531 15533
+ 1 15504
= 15505 15535
refl 15503
law 15537
subst 15536 55 1 2515 15538
subst 15506 15507 15380 15534 15539
spec 13279 15379 15529
subst 15501 15503 15380 15540 15541
refl 15498
law 15543
subst 15500 15493 15380 15542 15544
+ 1 15495
= 15496 15546
refl 15494
law 15548
subst 15547 13968 51 13983 15549
subst 15497 15498 15381 15545 15550
spec 13990 15380 13991
subst 15492 15494 15381 15551 15552
refl 15443
law 15554
subst 15491 15441 15381 15553 15555
subst 15447 15448 15389 15489 15556
spec 12052 1 12053
spec 12051 15381 15558
subst 15387 15443 15389 15557 15559
subst 15387 15389 15190 15440 15560
* 304 15192
* 12048 15195
= 15563 12049
= 15195 1
* 304 304
* 12048 12048
= 15567 1
+ 304 15379
spec 13852 15379 14431
* 1 304
+ 13988 15571
* 51 12048
* 5 12048
+ 15573 15574
= 15575 1
+ 304 15571
+ 12048 15574
= 15578 13851
= 15574 1
+ 52 15175
+ 11884 412
+ 1 412
= 15582 15583
refl 15581
law 15585
subst 15584 52 1 11945 15586
spec 11952 1 11953
subst 15580 15581 15379 15587 15588
refl 15577
law 15590
subst 15579 15571 15379 15589 15591
+ 1 15574
= 15575 15593
= 15573 1
+ 13968 233
= 15596 1
+ 51 55
+ 51 233
= 15599 304
refl 15598
law 15601
subst 15600 55 1 2515 15602
+ 1 233
= 15596 15604
refl 13989
law 15606
subst 15605 13968 51 13983 15607
subst 15597 15598 304 15603 15608
spec 13990 1 13991
subst 15595 13989 304 15609 15610
refl 15572
law 15612
subst 15594 13988 304 15611 15613
subst 15576 15577 15569 15592 15614
spec 12051 304 15558
subst 15568 15572 15569 15615 15616
subst 15568 15569 15381 15570 15617
* 304 193
* 12048 6
= 15620 12049
refl 15619
law 15622
subst 15621 193 304 14453 15623
* 1 6
= 15195 15625
refl 15192
law 15627
subst 15626 193 304 14453 15628
subst 15565 15619 15566 15624 15629
subst 15565 15566 15381 15618 15630
refl 15562
law 15632
subst 15564 15192 15381 15631 15633
* 1 15195
= 15196 15635
refl 15193
law 15637
subst 15636 193 304 14453 15638
subst 15378 15562 15382 15634 15639
subst 15378 15382 15190 15561 15640
refl 15194
law 15642
subst 15377 15193 15190 15641 15643
subst 15199 15359 15200 15376 15644
subst 15199 15200 15191 15358 15645
subst 15198 15194 15191 15646 15643
+ 51 304
+ 51 15379
* 15648 15649
+ 51 12048
+ 51 15383
* 15651 15652
= 15653 1
+ 1 15388
+ 51 15655
+ 15649 15656
+ 5 15390
+ 51 15658
+ 15652 15659
= 15660 1
+ 15379 15656
+ 51 15662
+ 15383 15659
+ 51 15664
= 15665 304
= 15664 1
+ 15175 15656
+ 1 15668
+ 412 15659
+ 5 15670
= 15671 8
= 15670 1
+ 15175 15655
+ 51 15674
+ 412 15658
+ 51 15676
= 15677 304
= 15676 1
spec 15412 15388 15413
subst 15679 15406 15188 15417 15680
refl 15675
law 15682
subst 15678 15674 15188 15681 15683
spec 15248 15655 15255
subst 15673 15675 15216 15684 15685
refl 15669
law 15687
subst 15672 15668 15216 15686 15688
spec 15419 15656 15420
subst 15667 15669 15217 15689 15690
subst 15667 15217 15190 15218 15691
refl 15663
law 15693
subst 15666 15662 15190 15692 15694
+ 15652 1
+ 51 15418
= 15696 15697
spec 13853 15379 13854
spec 15698 15656 15699
subst 15661 15663 15191 15695 15700
* 51 15649
* 304 15649
+ 15702 15703
* 51 15652
* 12048 15652
+ 15705 15706
= 15707 1
+ 15649 15703
+ 15652 15706
= 15710 15696
= 15706 1
+ 1 15184
+ 15649 15713
+ 5 15201
+ 15652 15715
= 15716 1
+ 15379 15713
+ 51 15718
+ 15383 15715
+ 51 15720
= 15721 304
= 15720 1
+ 15175 15713
+ 1 15724
+ 412 15715
+ 5 15726
= 15727 8
spec 15412 15184 15413
refl 15725
law 15730
subst 15728 15724 15388 15729 15731
spec 15419 15713 15420
subst 15723 15725 15655 15732 15733
refl 15719
law 15735
subst 15722 15718 15655 15734 15736
spec 15698 15713 15699
subst 15717 15719 15656 15737 15738
* 1 15649
+ 15702 15740
* 5 15652
+ 15705 15742
= 15743 1
+ 15649 15740
+ 15652 15742
= 15746 15696
= 15742 1
+ 52 15461
+ 11884 15463
= 15750 1
+ 1 15461
+ 5 15463
= 15753 8
refl 15752
law 15755
subst 15754 15461 15184 15470 15756
+ 1 15463
= 15750 15758
refl 15749
law 15760
subst 15759 52 1 11945 15761
subst 15751 15752 15713 15757 15762
spec 11952 15379 11953
subst 15748 15749 15713 15763 15764
refl 15745
law 15766
subst 15747 15740 15713 15765 15767
+ 1 15742
= 15743 15769
= 15705 1
+ 13968 15502
+ 13968 15504
= 15773 1
+ 51 15502
+ 51 15504
= 15776 304
refl 15775
law 15778
subst 15777 15502 15379 15531 15779
= 15773 15535
refl 15772
law 15782
subst 15781 13968 51 13983 15783
subst 15774 15775 15649 15780 15784
spec 13990 15379 13991
subst 15771 15772 15649 15785 15786
refl 15741
law 15788
subst 15770 15702 15649 15787 15789
subst 15744 15745 15714 15768 15790
spec 12051 15649 15558
subst 15712 15741 15714 15791 15792
subst 15712 15714 15656 15739 15793
refl 15709
law 15795
subst 15711 15703 15656 15794 15796
+ 1 15706
= 15707 15798
refl 15704
law 15800
subst 15799 15702 15649 15787 15801
subst 15708 15709 15657 15797 15802
* 15651 1
+ 55 12049
= 15804 15805
spec 12052 304 12053
spec 15806 15649 15807
subst 15654 15704 15657 15803 15808
subst 15654 15657 15191 15701 15809
* 193 1
s 15811
* 15648 15812
* 15651 15181
= 15814 15804
= 15181 1
+ 15379 51
+ 15383 51
= 15818 1
+ 51 15175
+ 1 15820
spec 13312 15175 13314
+ 15175 51
+ 1 15823
+ 412 51
+ 5 15825
= 15826 8
= 15246 15583
spec 15 15175 2479
spec 15828 51 15829
refl 15824
law 15831
subst 15827 15823 15820 15830 15832
spec 15419 51 15420
subst 15819 15824 15821 15833 15834
subst 15819 15821 15649 15822 15835
s 15379
= 1 15818
+ 15379 0
s 15839
+ 15383 0
s 15841
= 15842 193
add0 15379
law 15844
refl 15840
law 15846
subst 15843 15839 15379 15845 15847
addS 15379 0
law 15849
subst 15819 15840 15837 15848 15850
refl 15817
law 15852
subst 15838 15817 15837 15851 15853
= 15181 193
= 15180 1
* 304 1
* 12048 5
= 15858 1
+ 55 15175
+ 233 412
= 15861 15583
refl 15860
law 15863
subst 15862 55 1 2515 15864
spec 12051 1 15558
subst 15859 15860 15379 15865 15866
= 15180 64
refl 15811
law 15869
subst 15868 193 304 14453 15870
subst 15856 15857 15379 15867 15871
refl 15812
law 15873
subst 15855 15811 15379 15872 15874
subst 15816 15837 15817 15854 15875
subst 15816 15817 15649 15836 15876
refl 15813
law 15878
subst 15815 15812 15649 15877 15879
* 1 15181
= 15182 15881
s 193
= 8775 1
+ 304 51
+ 12048 51
= 15886 1
+ 51 2020
+ 51 14406
= 15889 304
refl 15888
law 15891
subst 15890 2020 304 14436 15892
spec 13852 51 14431
subst 15887 15888 15648 15893 15894
s 304
= 1 15886
+ 304 0
s 15898
+ 12048 0
s 15900
= 15901 193
add0 304
law 15903
refl 15899
law 15905
subst 15902 15898 304 15904 15906
addS 304 0
law 15908
subst 15887 15899 15896 15907 15909
refl 15885
law 15911
subst 15897 15885 15896 15910 15912
= 8775 193
refl 15883
law 15915
subst 15914 193 304 14453 15916
subst 15884 15896 15885 15913 15917
subst 15884 15885 15648 15895 15918
* 15883 15812
refl 15920
law 15921
subst 15882 15883 15648 15919 15922
subst 15183 15813 15650 15880 15923
subst 15183 15650 15191 15810 15924
subst 15183 15191 15194 15647 15925
subst 15178 193 5 15179 15926
mp 15171 15172 15927
intro 15928
mp 15168 2479 15929
intro 15930
gen 15931
mp 196 15161 15932
intro 15933
dne 15934
intro 15935
gen 15936
mp 420 15159 15937
intro 15938
spec 198 1 2479
spec 3576 1 3577
mp 317 15941 2479
subst 4057 1 0 2479 4077
mp 3574 15942 15943
intro 15944
mp 192 15940 15945
intro 15946
gen 15947
mp 411 15939 15948
intro 15949
imp 398 89
all 15951
= 10465 17
imp 15953 89
all 15954
imp 15955 89
imp 15956 89
imp 688 15957
imp 15958 89
imp 15959 89
all 15960
imp 15961 89
* 193 5
spec 388 15963 2479
spec 15962 17 15964
imp 696 89
all 15966
imp 15967 89
spec 15966 1 2479
imp 10472 696
* 453 1
+ 15971 5
= 15972 584
imp 15973 89
all 15974
imp 15975 89
imp 15976 89
imp 8261 15977
imp 15978 89
imp 15979 8270
all 15980
= 391 591
imp 15982 89
all 15983
imp 15984 89
imp 15985 89
imp 257 15986
imp 15987 89
= 591 259
imp 15989 89
all 15990
imp 15991 89
imp 15992 89
imp 257 15993
imp 15994 89
imp 15988 15995
all 15996
all 15997
spec 402 112 2479
spec 15998 17 15999
spec 15981 5 16000
spec 15970 1 16001
mp 398 16002 2479
mp 266 15969 16003
intro 16004
mp 15968 2479 16005
intro 16006
gen 16007
mp 15952 15965 16008
intro 16009
dne 16010
gen 16011
gen 16012
gen 16013
mp 409 15950 16014
intro 16015
mp 397 2479 10611
intro 16017
dne 16018
mp 257 2479 16019
mp 395 2479 2479
intro 16021
intro 16022
mp 397 2479 16023
intro 16024
dne 16025
spec 536 1 2479
= 1 10624
subst 16028 391 127 2479 10635
subst 5401 391 259 10636 16029
mp 260 16027 16030
intro 16031
mp 538 2479 16032
intro 16033
gen 16034
mp 394 16026 16035
intro 16036
dne 16037
mp 263 16020 16038
intro 16039
intro 16040
gen 16041
gen 16042
gen 16043
gen 16044
mp 403 16016 16045
intro 16046
= 377 168
imp 16048 89
all 16049
imp 16050 89
imp 16051 89
imp 375 16052
imp 16053 89
imp 16054 89
all 16055
imp 16056 89
imp 387 16057
all 16058
= 7 168
imp 16060 89
all 16061
imp 16062 89
+ 15162 5
= 16064 0
imp 16065 89
all 16066
imp 16067 89
imp 16068 89
imp 16063 16069
imp 16070 89
imp 16071 89
all 16072
imp 16073 89
ind 387
+ 58 0
= 16076 0
imp 16077 89
all 16078
imp 16079 89
imp 16080 89
imp 308 16081
imp 16082 89
spec 16072 0 2479
mp 308 2479 14372
* 193 0
+ 16086 0
= 16087 0
spec 16078 0 2479
* 6 0
+ 16090 0
= 16091 1
mul0 193
law 16093
add0 16086
law 16095
subst 16092 16086 0 16094 16096
mp 16088 16089 16097
intro 16098
mp 16080 16085 16099
intro 16100
mp 16083 16084 16101
intro 16102
mp 16074 16075 16103
+ 643 5
= 16105 371
imp 16106 89
all 16107
imp 16108 89
imp 16109 89
imp 13480 16110
imp 16111 89
imp 16112 89
all 16113
imp 16114 89
mp 381 2479 2479
intro 16116
intro 16117
mp 383 2479 16118
intro 16119
dne 16120
+ 10673 5
= 16122 633
imp 16123 89
all 16124
imp 16125 89
imp 16126 89
imp 13563 16127
imp 16128 89
imp 16129 89
all 16130
imp 16131 89
= 6 371
imp 16133 89
= 8473 633
imp 16135 89
all 16136
imp 16137 89
+ 643 168
= 16139 371
imp 16140 89
all 16141
imp 16142 89
imp 16143 89
imp 16138 16144
imp 16145 89
spec 16130 6 2479
imp 14405 89
= 8478 5
imp 16149 89
all 16150
imp 16151 89
imp 16148 16152
imp 7663 16153
spec 210 6 2479
spec 16154 371 16155
mp 9798 16156 2479
mp 16134 16157 2479
mp 16138 2479 16158
+ 376 6
= 16160 168
spec 16141 1 2479
+ 640 168
= 16163 1
s 377
s 10657
= 16166 193
refl 16165
law 16168
subst 16167 377 17 2479 16169
addS 376 5
law 16171
subst 16164 16165 168 16170 16172
mp 16161 16162 16173
intro 16174
mp 16143 16159 16175
intro 16176
mp 16146 16147 16177
intro 16178
mp 16132 2479 16179
intro 16180
+ 643 0
= 16182 371
imp 16183 89
all 16184
imp 16185 89
imp 16186 89
imp 11407 16187
imp 16188 89
spec 16130 0 2479
spec 308 112 2479
mp 11407 2479 16191
* 371 193
+ 16193 0
= 16194 168
spec 16184 193 2479
+ 11100 0
= 16197 1
+ 376 371
= 10941 1
+ 64 1
+ 64 168
= 16201 16202
= 1 633
= 1 168
refl 6
law 16206
subst 16205 6 371 2479 16207
refl 371
law 16209
subst 16204 371 6 16208 16210
+ 58 6
refl 16212
law 16213
subst 16203 6 371 16211 16214
subst 16200 16160 168 16173 16215
mulS 371 1
law 16217
add0 16193
law 16219
subst 16198 16193 16199 16218 16220
subst 16198 16199 168 16216 16221
mp 16195 16196 16222
intro 16223
mp 16186 16192 16224
intro 16225
mp 16189 16190 16226
intro 16227
mp 16132 2479 16228
intro 16229
mp 16134 16181 16230
intro 16231
dne 16232
mp 16132 2479 16233
intro 16234
gen 16235
mp 380 16121 16236
intro 16237
dne 16238
intro 16239
mp 383 2479 10831
intro 16241
dne 16242
mp 375 16240 16243
mp 16115 2479 16244
intro 16245
gen 16246
mp 386 2479 16247
intro 16248
dne 16249
intro 16250
gen 16251
mp 16059 16104 16252
gen 16253
mp 389 16047 16254
intro 16255
= 8 371
imp 16257 89
all 16258
imp 16259 89
imp 16260 356
imp 317 16261
all 16262
imp 16263 360
imp 16264 89
imp 16265 89
imp 317 16266
imp 16267 89
imp 16268 89
all 16269
imp 16270 89
imp 368 16271
all 16272
imp 216 89
all 16274
imp 16275 89
imp 16276 356
imp 317 16277
all 16278
imp 16279 200
imp 16280 89
imp 16281 89
imp 317 16282
imp 16283 89
imp 16284 89
all 16285
imp 16286 89
ind 368
= 59 168
imp 16289 89
all 16290
imp 16291 89
imp 16276 16292
imp 317 16293
all 16294
imp 102 89
imp 16295 16296
imp 16297 89
imp 16298 89
imp 308 16299
imp 16300 89
spec 16285 193 2479
= 304 0
imp 16303 89
all 16304
imp 16305 89
spec 181 0 2479
spec 3618 1 3619
spec 3617 0 16308
mp 317 16309 2479
mp 16276 16310 2479
mp 16306 16307 16311
intro 16312
dne 16313
intro 16314
intro 16315
gen 16316
mp 16295 2479 16317
mp 102 16318 10447
intro 16319
mp 16298 16085 16320
intro 16321
mp 16301 16302 16322
intro 16323
mp 16287 16288 16324
= 8 633
imp 16326 89
all 16327
imp 16328 89
imp 16329 356
imp 317 16330
all 16331
imp 707 89
imp 16332 16333
imp 16334 89
imp 16335 89
imp 317 16336
imp 16337 89
imp 16338 89
all 16339
imp 16340 89
* 5 168
= 304 16342
imp 16343 89
all 16344
imp 16345 89
* 17 371
= 59 16347
imp 16348 89
all 16349
imp 16350 89
imp 16260 16351
imp 317 16352
all 16353
= 113 16342
imp 16355 89
all 16356
imp 16357 89
imp 16358 89
imp 16354 16359
imp 16360 89
imp 16361 89
imp 16346 16362
imp 16363 89
spec 16339 15625 2479
= 304 168
imp 16366 89
all 16367
imp 16368 89
spec 323 6 4175
mp 317 16370 2479
spec 308 5 2479
mp 16369 16371 16372
mp 16346 2479 16373
imp 16205 89
= 70 112
imp 16376 89
all 16377
imp 16378 89
= 70 148
imp 16380 89
all 16381
imp 16382 89
imp 16379 16383
spec 337 1 2479
spec 336 5 16385
spec 16384 168 16386
imp 436 488
imp 317 16388
spec 16389 1 2479
mp 317 16390 2479
spec 339 17 13686
spec 209 168 11197
mp 16260 16393 2479
mp 16375 16394 2479
mp 375 16392 16395
mp 352 16391 16396
mp 356 16387 16397
mp 16351 2479 16398
intro 16399
= 64 16342
spec 16349 5 2479
= 1364 16347
subst 4057 1 168 2479 4077
* 1 371
= 376 16405
spec 66 168 2479
spec 16406 5 16407
subst 16403 168 1 16404 16408
mp 16401 16402 16409
intro 16410
mp 16351 2479 16411
intro 16412
mp 16375 16400 16413
intro 16414
dne 16415
intro 16416
intro 16417
gen 16418
mp 16354 2479 16419
= 8 16342
imp 16421 89
all 16422
imp 16423 89
spec 9600 1 9601
spec 11352 15625 16425
mp 121 16426 2479
spec 347 1 2479
spec 346 6 16428
mp 16369 16429 16372
mp 16424 16427 16430
mp 16358 16420 16431
intro 16432
mp 16361 16374 16433
intro 16434
mp 16364 16365 16435
intro 16436
intro 16437
mp 121 2479 2479
intro 16439
intro 16440
mp 361 2479 16441
intro 16442
dne 16443
mp 121 16438 16444
intro 16445
mp 359 2479 2479
intro 16447
intro 16448
mp 361 2479 16449
intro 16450
dne 16451
mp 359 16446 16452
intro 16453
mp 362 2479 2479
intro 16455
intro 16456
mp 364 2479 16457
intro 16458
dne 16459
mp 362 16454 16460
intro 16461
mp 364 2479 9755
intro 16463
dne 16464
mp 317 16462 16465
intro 16466
mp 365 16467 2479
mp 16341 2479 16468
intro 16469
gen 16470
mp 367 2479 16471
intro 16472
dne 16473
intro 16474
gen 16475
mp 16273 16325 16476
gen 16477
mp 370 16256 16478
intro 16479
+ 11887 1
= 16481 69
imp 16482 89
all 16483
imp 16484 89
= 25 11887
imp 16486 89
all 16487
imp 16488 89
= 113 12690
imp 16490 89
all 16491
imp 16492 89
+ 12690 1
= 16494 5
imp 16495 89
all 16496
imp 16497 89
imp 16498 121
imp 16493 16499
spec 11353 11884 11354
spec 16500 59 16501
= 5 11884
spec 11204 11884 11205
= 1 11887
refl 11884
law 16506
subst 16505 11884 5 6606 16507
mp 16503 16504 16508
mp 16489 16502 16509
= 16494 148
imp 16511 89
all 16512
imp 16513 89
imp 317 16514
imp 13502 16515
= 147 5390
imp 16517 89
all 16518
imp 16519 89
imp 108 16520
imp 11399 16521
all 16522
+ 6066 1
= 16524 148
imp 16525 89
all 16526
imp 16527 89
imp 108 16528
imp 4461 16529
all 16530
all 16531
spec 157 5 2479
spec 16532 5 16533
spec 16523 51 16534
spec 16516 1 16535
mp 9790 16536 9792
mp 317 16537 2479
mp 16485 16510 16538
intro 16539
gen 16540
gen 16541
mp 348 16480 16542
intro 16543
+ 6881 1
= 16545 14406
imp 16546 89
all 16547
imp 16548 89
= 6934 18
imp 16550 89
all 16551
imp 16552 89
imp 16553 1314
all 16554
spec 166 5 2479
spec 16555 1 16556
spec 164 51 16557
= 169 14406
imp 16559 89
all 16560
imp 16561 89
= 16545 168
imp 16563 89
all 16564
imp 16565 89
+ 6885 1
= 16567 371
imp 16568 89
all 16569
imp 16570 89
= 16567 5
imp 16572 89
all 16573
imp 16574 89
imp 7663 16575
imp 16571 16576
+ 6922 1
= 16578 17
imp 16579 89
all 16580
imp 16581 89
= 16578 5
imp 16583 89
all 16584
imp 16585 89
imp 108 16586
imp 16582 16587
all 16588
spec 125 14406 2479
spec 16589 6 16590
spec 16577 2020 16591
= 14406 6
imp 14409 16575
spec 110 14406 2479
spec 16594 6 16595
subst 16205 6 12048 14424 16207
subst 14409 12048 6 16597 14407
mp 16593 16596 16598
mp 16566 16592 16599
= 7 14406
imp 16601 89
all 16602
imp 16603 89
= 737 168
imp 16605 89
all 16606
imp 16607 89
imp 186 7663
imp 16608 16609
spec 7676 193 7677
spec 16610 2020 16611
mp 173 16612 2479
= 193 2020
imp 14434 186
spec 110 193 2479
spec 16615 2020 16616
subst 14437 2020 304 14436 14451
subst 14434 304 2020 16618 14453
mp 16614 16617 16619
mp 16604 16613 16620
mp 16562 16600 16621
mp 16549 16558 16622
intro 16623
gen 16624
gen 16625
mp 341 16544 16626
intro 16627
= 1413 421
imp 16629 89
all 16630
imp 16631 89
* 112 64
= 16633 69
spec 16630 64 2479
* 127 3825
= 16636 1
* 326 5
* 5390 17
= 16639 1364
refl 16638
law 16641
subst 16640 326 17 2479 16642
= 1 16639
spec 6803 5 6804
subst 16644 16638 16633 16645 16642
subst 16637 16638 69 16643 16646
mp 16634 16635 16647
intro 16648
mp 16632 2479 16649
intro 16650
gen 16651
mp 329 2479 16652
intro 16653
dne 16654
intro 16655
gen 16656
gen 16657
gen 16658
mp 338 16628 16659
intro 16660
+ 13968 1
= 16662 69
imp 16663 89
all 16664
imp 16665 89
= 304 13968
imp 16667 89
all 16668
imp 16669 89
= 16662 5
imp 16671 89
all 16672
imp 16673 89
imp 16674 317
imp 16670 16675
spec 3618 13968 3619
spec 16676 59 16677
= 51 13968
= 51 1
imp 16680 317
spec 110 51 2479
spec 16681 13968 16682
= 1 13968
refl 13968
law 16685
subst 16684 13968 51 13983 16686
mp 16679 16683 16687
mp 16670 16678 16688
= 16662 148
imp 16690 89
all 16691
imp 16692 89
imp 317 16693
imp 565 16694
= 11418 5390
imp 16696 89
all 16697
imp 16698 89
imp 108 16699
imp 432 16700
all 16701
spec 11433 5 11434
spec 16702 51 16703
spec 16695 1 16704
mp 313 16705 2479
mp 317 16706 2479
mp 16666 16689 16707
intro 16708
intro 16709
gen 16710
gen 16711
mp 325 16661 16712
intro 16713
imp 97 308
spec 175 0 2479
spec 16715 1 16716
mp 97 16717 13462
gen 16718
mp 309 16714 16719
intro 16720
= 51 240
imp 16722 89
all 16723
imp 16724 89
imp 16725 89
imp 238 16726
imp 16727 89
= 51 259
imp 16729 89
all 16730
imp 16731 89
imp 16732 89
imp 257 16733
imp 16734 89
s 3829
+ 16736 1
= 16737 273
imp 16738 89
all 16739
imp 16740 89
+ 278 3829
= 51 16742
imp 16743 89
all 16744
imp 16745 89
imp 16746 89
imp 16741 16747
imp 16748 89
imp 16735 16749
imp 251 16750
all 16751
all 16752
imp 16728 89
imp 16753 16754
imp 16755 89
imp 16756 89
imp 16728 16757
imp 16758 89
imp 16759 89
all 16760
imp 16761 89
spec 300 51 2479
s 13968
= 232 16764
imp 16765 89
all 16766
imp 16767 89
* 1 16764
+ 16769 51
= 51 16770
imp 16771 89
all 16772
imp 16773 89
imp 16774 89
imp 16768 16775
imp 16776 89
* 168 51
s 16778
= 7 16779
imp 16780 89
all 16781
imp 16782 89
* 1 16779
+ 16784 5
= 51 16785
imp 16786 89
all 16787
imp 16788 89
imp 16789 89
imp 16783 16790
imp 16791 89
s 3835
+ 16793 1
* 271 51
s 16795
= 16794 16796
imp 16797 89
all 16798
imp 16799 89
* 1 16796
+ 16801 3835
= 51 16802
imp 16803 89
all 16804
imp 16805 89
imp 16806 89
imp 16800 16807
imp 16808 89
imp 16792 16809
imp 251 16810
all 16811
all 16812
imp 16777 89
imp 16813 16814
imp 16815 89
imp 16816 89
imp 16777 16817
imp 16818 89
spec 16760 51 2479
+ 231 0
= 16821 16764
spec 16766 0 2479
= 16821 1
+ 51 51
= 1 16764
= 16764 1
= 1 16825
= 16825 1
+ 51 0
s 16830
= 16831 193
add0 51
law 16833
refl 16831
law 16835
subst 16832 16830 51 16834 16836
addS 51 0
law 16838
subst 16829 16831 231 16837 16839
refl 16825
law 16841
subst 16828 16825 231 16840 16842
= 16764 193
refl 16764
law 16845
subst 16844 13968 51 13983 16846
subst 16827 231 16825 16843 16847
subst 16826 16764 16825 16848 16846
+ 16825 0
add0 16825
law 16851
= 16821 14439
refl 16821
law 16854
subst 16853 231 16825 16843 16855
subst 16824 16850 16825 16852 16856
subst 16824 16825 16764 16849 16857
mp 16822 16823 16858
intro 16859
mp 16768 2479 16860
* 0 16764
+ 16862 51
= 51 16863
spec 16772 0 2479
= 1 16863
= 16863 1
+ 0 51
spec 3 51 2479
= 16863 2020
= 16862 1
* 0 16825
spec 49 16825 2479
= 16862 48
refl 16862
law 16875
subst 16874 16764 16825 16848 16876
subst 16871 16872 0 16873 16877
refl 16863
law 16879
subst 16870 16862 0 16878 16880
subst 16867 16868 51 16869 16881
subst 16866 16863 51 16882 16880
mp 16864 16865 16883
intro 16884
mp 16774 16861 16885
intro 16886
mp 16777 2479 16887
mp 16813 2479 9854
mp 16777 16889 16887
intro 16890
mp 16816 16888 16891
intro 16892
mp 16819 16820 16893
intro 16894
mp 16762 16763 16895
intro 16896
gen 16897
mp 303 16721 16898
intro 16899
imp 117 89
= 221 220
= 220 6004
= 17 112
imp 16903 16904
imp 14377 16905
= 6004 221
imp 16907 1595
imp 1314 16908
all 16909
spec 226 5 2479
spec 16910 17 16911
spec 16906 1 16912
imp 16333 436
spec 206 17 2479
spec 16914 5 16915
mp 16901 16916 2479
mp 447 16913 16917
* 112 6
= 1 16919
refl 220
law 16921
subst 16920 220 221 2479 16922
mp 16902 16918 16923
subst 1607 5 17 16924 4173
mp 37 2479 16925
intro 16926
= 6004 220
imp 16928 7348
imp 132 16929
* 127 193
= 16931 221
imp 16932 4301
imp 4703 16933
all 16934
spec 226 17 2479
spec 16935 5 16936
spec 16930 1 16937
mp 117 16938 2479
mp 222 16939 2479
mp 37 2479 16940
intro 16941
mp 16901 16927 16942
intro 16943
dne 16944
intro 16945
gen 16946
gen 16947
gen 16948
mp 230 16900 16949
intro 16950
= 15625 0
= 127 128
= 1 12062
refl 6639
law 16955
subst 16954 6639 112 12847 16956
subst 16953 0 1 15943 16957
subst 4433 113 17 2479 16958
intro 16959
= 16201 0
= 12527 0
imp 16962 191
spec 218 64 2479
spec 16963 1 16964
+ 3825 5
= 16966 1
= 1 16342
mulS 1 5
law 16969
refl 15625
law 16971
subst 16968 15625 16201 16970 16972
subst 16967 15625 0 2479 16973
mp 16961 16965 16974
mp 191 16960 16975
intro 16976
+ 16919 15625
+ 16919 0
= 16978 16979
+ 1 16342
= 16981 14439
= 16342 0
imp 16982 16983
+ 1 16347
= 16985 13
= 16347 5
imp 16986 16987
all 16988
spec 46 15625 2479
spec 16989 0 16990
spec 16984 16919 16991
* 127 168
+ 16993 16342
= 16994 1
* 113 6
* 3184 168
= 16997 1
* 17 6
* 112 168
= 17000 1
+ 16993 0
= 1 17002
add0 16919
law 17004
refl 16979
law 17006
subst 17003 16979 16919 17005 17007
= 1 16993
refl 16919
law 17010
subst 17009 16919 16999 2479 17011
subst 17001 16919 16979 17008 17012
* 1 168
= 16997 17014
refl 16996
law 17016
subst 17015 113 17 2479 17017
subst 16998 16999 16979 17013 17018
+ 3835 112
+ 64 17020
+ 1 17021
= 1 16997
* 1842 12048
* 2553 6853
= 17025 1
+ 1 64
+ 17027 17020
+ 14675 1
+ 5 12527
= 17029 17030
spec 22 64 11833
spec 17031 17020 17032
* 1 12048
* 112 12048
+ 17034 17035
* 5 6853
* 127 6853
+ 17037 17038
= 17039 1
+ 17027 17035
+ 14675 17038
= 17042 17029
= 17038 1
+ 112 3835
spec 12278 3835 12279
+ 12690 148
* 127 51
+ 17048 146
= 17049 1
+ 112 148
+ 127 146
= 17052 128
refl 17051
law 17054
subst 17053 148 3835 6047 17055
= 17049 14960
spec 53 112 2479
refl 17047
law 17059
subst 17057 12690 112 17058 17060
subst 17050 17051 17045 17056 17061
* 127 304
+ 17048 1413
= 17063 17064
spec 14745 51 14746
spec 17065 5 17066
subst 17044 17047 17045 17062 17067
subst 17044 17045 17020 17046 17068
refl 17041
law 17070
subst 17043 17035 17020 17069 17071
+ 1 17038
= 17039 17073
= 17037 1
+ 52 64
+ 11884 3825
+ 1 3825
= 17077 17078
refl 17076
law 17080
subst 17079 52 1 11945 17081
spec 11952 5 11953
subst 17075 17076 17027 17082 17083
refl 17036
law 17085
subst 17074 17034 17027 17084 17086
subst 17040 17041 17028 17072 17087
* 2553 1
+ 59 1413
= 17089 17090
spec 79 112 11963
spec 17091 12048 17092
subst 17026 17036 17028 17088 17093
subst 17026 17028 17022 17033 17094
* 1842 6
* 2553 168
= 17097 17089
refl 17096
law 17099
subst 17098 6 12048 14424 17100
spec 12278 1 12279
subst 17015 113 1842 17102 17017
subst 16998 17096 17024 17101 17103
subst 16998 17024 17022 17095 17104
subst 17023 16996 17022 17105 17017
+ 17020 17027
+ 6020 127
+ 17108 14675
= 17109 1
+ 64 112
+ 1 17111
+ 3835 17112
+ 3825 127
+ 5 17114
+ 6020 17115
= 17116 1
+ 3835 17111
+ 1 17118
+ 6020 17114
+ 5 17120
= 17121 8
+ 6020 12527
+ 3825 13838
= 17123 17124
spec 14852 64 14853
spec 17125 112 17126
refl 17119
law 17128
subst 17122 17118 17021 17127 17129
spec 14852 1 14853
spec 13840 17111 17131
subst 17117 17119 17022 17130 17132
+ 112 17027
+ 3835 17134
+ 127 14675
+ 6020 17136
= 17137 13838
= 17136 1
+ 112 64
+ 1 17140
+ 127 3825
+ 5 17142
= 17143 8
spec 12278 64 12279
refl 17141
law 17146
subst 17144 17140 17111 17145 17147
spec 6917 64 12298
subst 17139 17141 17112 17148 17149
refl 17135
law 17151
subst 17138 17134 17112 17150 17152
+ 17108 1
+ 6020 128
= 17154 17155
+ 869 5
+ 17157 1
= 17158 14848
all 17159
spec 23 3835 2479
spec 17160 112 17161
spec 17156 17027 17162
subst 17110 17135 17113 17153 17163
subst 17110 17113 17022 17133 17164
+ 17020 15625
+ 17108 16342
= 17167 17154
= 16342 1
= 16342 59
subst 17170 6 12048 14424 16972
subst 17169 17034 17027 17084 17171
refl 17166
law 17173
subst 17168 15625 17027 17172 17174
= 16994 16981
= 16993 1
= 16993 1413
subst 17178 6 12048 14424 17011
subst 17177 17035 17020 17069 17179
refl 16978
law 17181
subst 17176 16919 17020 17180 17182
subst 16995 17166 17107 17175 17183
subst 16995 17107 17022 17165 17184
subst 16995 17022 16996 17106 17185
subst 16995 16996 16979 17019 17186
mp 16980 16992 17187
mp 16952 16977 17188
mp 7348 2479 17189
intro 17190
gen 17191
mp 116 2479 17192
intro 17193
dne 17194
intro 17195
intro 17196
gen 17197
gen 17198
gen 17199
mp 227 16951 17200
intro 17201
+ 5 193
= 17203 0
= 193 0
imp 17204 17205
imp 217 17206
all 17207
= 14439 0
imp 17209 1453
ind 217
intro 3643
mp 17210 17211 17212
= 9 0
nz 8
law 17215
s 18
= 17217 1
+ 17 6
= 1 17219
addS 5 1
law 17221
refl 17203
law 17223
subst 17220 17203 9 17222 17224
subst 17218 17203 0 2479 17225
mp 17214 17216 17226
intro 17227
dne 17228
intro 17229
intro 17230
gen 17231
mp 17208 17213 17232
gen 17233
mp 219 17202 17234
intro 17235
spec 7676 1 7677
spec 13456 5 17237
spec 8756 1 8757
mp 108 17239 2479
mp 187 17240 2479
mp 186 17238 17241
mp 204 17242 2479
mp 9835 9836 17243
intro 17244
dne 17245
intro 17246
intro 17247
gen 17248
gen 17249
mp 215 17236 17250
intro 17251
mp 192 15940 2479
= 634 112
imp 17254 89
all 17255
imp 17256 89
spec 17255 1 2479
+ 633 5
= 17259 1
= 1 133
refl 135
law 17262
subst 17261 135 17 2479 17263
subst 7350 17 135 17264 7358
= 17259 128
+ 51 1842
+ 112 193
+ 127 6
= 1 17269
= 17269 1
+ 127 12048
= 17272 1
+ 51 3184
= 17274 304
refl 6913
law 17276
subst 17275 113 1842 17102 17277
+ 127 304
+ 51 128
= 17279 17280
spec 12290 51 12291
spec 17281 1 17282
subst 17273 6913 17267 17278 17283
= 17269 128
refl 17268
law 17286
subst 17285 193 304 14453 17287
subst 17271 6912 17267 17284 17288
subst 17270 17268 17267 17289 17287
+ 6855 1
+ 6910 5
= 17292 1
+ 6910 1
= 17294 17280
spec 13853 112 13854
spec 17295 1 17296
subst 17293 6913 17267 17278 17297
= 17259 13
refl 737
law 17300
subst 17299 371 6855 12857 17301
subst 17260 17291 17267 17298 17302
subst 17260 17267 17268 17290 17303
subst 17266 193 5 15179 17304
subst 17260 135 17 17265 17305
mp 13451 17258 17306
intro 17307
mp 17257 2479 17308
intro 17309
gen 17310
mp 196 17253 17311
intro 17312
dne 17313
mp 13454 2479 17314
intro 17315
= 112 113
subst 17317 0 1 15943 6645
subst 7959 25 5 2479 17318
mp 37 2479 17319
intro 17320
dne 17321
mp 13454 2479 17322
intro 17323
mp 192 17316 17324
intro 17325
dne 17326
mp 13454 2479 17327
intro 17328
gen 17329
mp 107 2479 17330
intro 17331
dne 17332
intro 17333
intro 17334
gen 17335
gen 17336
mp 211 17252 17337
intro 17338
imp 186 89
= 8 168
imp 17341 89
all 17342
imp 17343 89
imp 17340 17344
all 17345
imp 206 17346
all 17347
imp 97 89
imp 17349 16276
all 17350
ind 206
mp 97 2479 13462
intro 17353
dne 17354
intro 17355
gen 17356
mp 17351 17352 17357
= 25 371
imp 17359 89
all 17360
imp 17361 89
spec 175 1 2479
spec 174 17 17363
spec 16914 1 2479
= 634 6
imp 17366 89
all 17367
imp 17368 89
imp 707 17369
spec 175 17 2479
spec 17370 1 17371
mp 121 17372 2479
subst 7673 193 5 15179 17373
mp 13454 2479 17374
intro 17375
mp 360 17365 17376
mp 352 17364 17377
subst 16329 193 5 15179 17378
mp 17362 2479 17379
intro 17380
gen 17381
mp 196 17253 17382
intro 17383
dne 17384
mp 17344 2479 17385
intro 17386
spec 97 6 2479
subst 16260 0 1 15943 17388
mp 17344 2479 17389
intro 17390
mp 192 17387 17391
intro 17392
dne 17393
intro 17394
gen 17395
intro 17396
gen 17397
mp 17348 17358 17398
mp 207 17339 17399
intro 17400
imp 17205 89
= 6 193
imp 17403 89
all 17404
imp 17405 89
imp 17402 17406
imp 198 17407
all 17408
= 0 193
imp 17410 89
all 17411
imp 17412 89
imp 1466 17413
ind 198
dne 4983
intro 17416
mp 17414 17415 17417
= 193 193
spec 17404 1 2479
refl 193
law 17421
mp 17419 17420 17422
intro 17423
intro 17424
intro 17425
gen 17426
mp 17409 17418 17427
mp 199 17401 17428
intro 17429
mp 186 17238 2479
spec 110 1 2479
spec 109 5 17432
subst 1607 5 1 2479 4173
mp 4057 17433 17434
mp 204 17431 17435
mp 9835 9836 17436
intro 17437
intro 17438
gen 17439
gen 17440
mp 190 17430 17441
intro 17442
nz 1
law 17444
= 17203 14410
+ 1 6
= 17447 14439
= 6 0
imp 17448 17449
+ 1 168
= 17451 13
= 168 5
imp 17452 17453
all 17454
spec 46 193 2479
spec 17455 0 17456
spec 17450 5 17457
= 17219 1
= 1 6638
refl 14410
law 17461
subst 17460 14410 5 14414 17462
subst 14390 5 14410 17463 2479
+ 17 12048
= 17465 1
+ 17 304
= 17467 14399
spec 12132 51 12133
spec 17468 1 17469
subst 17466 13311 14387 14397 17470
= 17219 25
subst 17472 193 304 14453 17224
subst 17459 13310 14387 17471 17473
subst 17459 14387 7 14429 17474
subst 17459 7 14410 17464 17475
mp 17446 17458 17476
mp 17205 17445 17477
mp 89 2479 17478
intro 17479
gen 17480
mp 179 2479 17481
intro 17482
dne 17483
intro 17484
gen 17485
mp 182 17443 17486
intro 17487
spec 16606 1 2479
+ 371 5
= 17490 193
= 1 135
refl 25
law 17493
subst 17492 25 5 2479 17494
subst 1607 5 25 17495 4173
= 17490 1
+ 51 42
s 25
s 135
= 1 17500
= 17500 1
+ 42 51
+ 5 112
+ 17504 51
= 17505 1
+ 1 6853
spec 13312 17 13314
+ 1 6881
+ 5 6885
= 17510 8
refl 17509
law 17512
subst 17511 6881 6853 6884 17513
+ 17504 1
= 17515 12130
spec 22 17 11833
spec 17516 51 17517
subst 17506 17509 17507 17514 17518
subst 17506 17507 17498 17508 17519
s 42
= 1 17505
+ 42 0
s 17523
+ 17504 0
s 17525
= 17526 193
add0 42
law 17528
refl 17524
law 17530
subst 17527 17523 42 17529 17531
addS 42 0
law 17533
subst 17506 17524 17521 17532 17534
refl 17503
law 17536
subst 17522 17503 17521 17535 17537
= 17500 193
spec 6882 1 6883
refl 17499
law 17541
subst 17539 25 42 17540 17542
subst 17502 17521 17503 17538 17543
subst 17502 17503 17498 17520 17544
subst 17501 17499 17498 17545 17542
+ 6855 5
= 17547 1
+ 51 135
= 17549 304
refl 14399
law 17551
subst 17550 25 42 17540 17552
= 17291 6913
spec 13853 17 13854
spec 17554 1 17555
subst 17548 14399 17498 17553 17556
= 17490 13
refl 169
law 17559
subst 17558 168 6853 6900 17560
subst 17497 14398 17498 17557 17561
subst 17497 17498 17499 17546 17562
subst 17491 25 5 17496 17563
mp 170 17489 17564
intro 17565
mp 16608 2479 17566
intro 17567
gen 17568
mp 107 2479 17569
intro 17570
dne 17571
intro 17572
gen 17573
gen 17574
mp 176 17488 17575
intro 17576
spec 130 1 2479
+ 113 5
= 17579 18
= 6934 113
= 3184 112
imp 17581 17582
= 9311 8
= 9310 5
imp 17584 17585
all 17586
spec 40 113 2479
spec 17587 17 17588
spec 17583 5 17589
+ 3184 17
= 17591 1
+ 1 17504
+ 133 5
= 1 17594
= 17594 1
+ 6848 5
= 17597 1
+ 5 1842
spec 32 112 12148
+ 17 3184
= 17601 25
refl 12130
law 17603
subst 17602 113 1842 17102 17604
+ 6848 1
+ 17 128
= 17606 17607
spec 11791 112 11792
spec 17608 1 17609
subst 17598 12130 17599 17605 17610
subst 17598 17599 17593 17600 17611
= 17594 13
spec 12278 5 12279
refl 159
law 17615
subst 17613 135 17504 17614 17616
subst 17596 17515 17593 17612 17617
subst 17595 159 17593 17618 17616
+ 1842 5
+ 2553 17
= 17621 1
+ 1 135
+ 5 133
= 17624 8
refl 17623
law 17626
subst 17625 135 17504 17614 17627
+ 2553 1
= 17629 6916
spec 22 112 11833
spec 17630 5 17631
subst 17622 17623 17593 17628 17632
= 17591 42
refl 17579
law 17635
subst 17634 113 1842 17102 17636
subst 17592 17620 17593 17633 17637
subst 17592 17593 159 17619 17638
subst 17592 159 18 2479 17639
mp 17580 17590 17640
mp 114 17578 17641
intro 17642
mp 132 2479 17643
intro 17644
gen 17645
mp 162 2479 17646
intro 17647
dne 17648
intro 17649
gen 17650
gen 17651
gen 17652
mp 167 17577 17653
intro 17654
+ 1123 1
= 17656 146
imp 17657 89
all 17658
imp 17659 89
+ 6708 1
= 17661 1123
imp 17662 89
all 17663
imp 17664 89
+ 3835 1413
+ 1123 17666
= 17667 146
spec 17663 17666 2479
+ 6020 64
+ 6708 17670
= 17671 1043
= 1 11679
refl 547
law 17674
subst 17673 547 127 2479 17675
subst 10626 127 547 17676 10628
* 11679 5
+ 6020 17678
+ 6708 17679
* 11679 1
= 17680 17681
= 1 3184
refl 113
law 17684
subst 17683 113 17 2479 17685
subst 7350 17 113 17686 7358
= 17680 1
+ 3835 869
+ 4152 17689
+ 64 17690
* 547 113
* 11679 3184
= 1 17693
= 17693 1
+ 5 267
* 17696 1842
+ 17 584
* 17698 2553
= 17699 1
+ 64 3835
+ 4152 869
+ 17701 17702
+ 3825 6020
+ 922 1770
+ 17704 17705
= 17706 1
+ 3835 17702
+ 64 17708
+ 6020 17705
+ 3825 17710
= 17711 12527
+ 6020 11761
+ 922 13838
= 17713 17714
spec 14852 4152 14853
spec 17715 869 17716
refl 17709
law 17718
subst 17712 17708 17690 17717 17719
+ 17704 1
= 17721 17124
spec 12637 3835 12638
spec 17722 17702 17723
subst 17707 17709 17691 17720 17724
* 5 1842
* 267 1842
+ 17726 17727
* 17 2553
* 584 2553
+ 17729 17730
= 17731 1
+ 17701 17727
+ 17704 17730
= 17734 17721
= 17730 1
+ 1268 1123
+ 8085 6708
= 17738 1
+ 4152 1123
+ 922 6708
= 17741 11761
spec 12359 112 12360
refl 17740
law 17744
subst 17742 1123 869 17743 17745
+ 1 6708
= 17738 17747
refl 17737
law 17749
subst 17748 1268 4152 12361 17750
subst 17739 17740 17702 17746 17751
* 584 8
+ 8085 1539
= 17753 17754
* 591 8
* 591 5
+ 17757 1783
= 17756 17758
all 17759
spec 74 267 2479
spec 17760 1 17761
spec 17755 112 17762
subst 17736 17737 17702 17752 17763
refl 17733
law 17765
subst 17735 17727 17702 17764 17766
+ 1 17730
= 17731 17768
= 17729 1
+ 59 3835
+ 69 6020
= 17772 14697
refl 17771
law 17774
subst 17773 59 64 3850 17775
spec 11901 1 11902
spec 72 112 17777
subst 17770 17771 17701 17776 17778
refl 17728
law 17780
subst 17769 17726 17701 17779 17781
subst 17732 17733 17703 17767 17782
* 17698 1
+ 70 1539
= 17784 17785
* 135 1
+ 326 59
= 17787 17788
all 17789
spec 80 5 2479
spec 17790 267 17791
spec 17786 1842 17792
subst 17700 17728 17703 17783 17793
subst 17700 17703 17691 17725 17794
* 17696 113
* 17698 3184
= 17797 17784
refl 17796
law 17799
subst 17798 113 1842 17102 17800
* 1 3184
= 17693 17802
spec 11993 5 11994
refl 17692
law 17805
subst 17803 547 17696 17804 17806
subst 17695 17796 17697 17801 17807
subst 17695 17697 17691 17795 17808
subst 17694 17692 17691 17809 17806
+ 4152 3835
+ 64 17811
+ 869 17812
+ 922 6020
+ 3825 17814
+ 1770 17815
= 17816 1
+ 869 17811
+ 64 17818
+ 1770 17814
+ 3825 17820
= 17821 12527
= 17820 1
+ 869 3835
+ 4152 17824
+ 1770 6020
+ 922 17826
= 17827 11761
+ 1770 1
+ 1 1770
= 17829 17830
spec 15 869 2479
spec 17831 3835 17832
refl 17825
law 17834
subst 17828 17824 17689 17833 17835
+ 1770 11761
+ 922 17829
= 17837 17838
+ 2572 8
+ 2572 1
+ 5 17841
= 17840 17842
all 17843
spec 34 869 2479
spec 17844 4152 17845
spec 17839 3835 17846
subst 17823 17825 17690 17836 17847
refl 17819
law 17849
subst 17822 17818 17690 17848 17850
+ 1770 12527
+ 3825 17829
= 17852 17853
spec 17844 64 17845
spec 17854 17811 17855
subst 17817 17819 17691 17851 17856
* 547 1
+ 3835 17858
+ 869 17859
+ 1770 17679
= 17861 17829
= 17679 1
+ 64 4152
+ 3835 17864
+ 3825 922
+ 6020 17866
= 17867 1
+ 3835 4152
+ 64 17869
+ 6020 922
+ 3825 17871
= 17872 12527
spec 14698 4152 14699
refl 17870
law 17875
subst 17873 17869 17811 17874 17876
spec 17125 4152 17126
subst 17868 17870 17812 17877 17878
= 17679 13838
= 17678 1
* 17696 1
* 17698 5
= 17883 1
+ 59 1268
+ 69 8085
= 17886 1
+ 64 1268
+ 3825 8085
= 17889 12527
refl 17888
law 17891
subst 17890 1268 4152 12361 17892
= 17886 12365
refl 17885
law 17895
subst 17894 59 64 3850 17896
subst 17887 17888 17864 17893 17897
spec 17786 1 17792
subst 17884 17885 17864 17898 17899
= 17678 64
refl 17858
law 17902
subst 17901 547 17696 17804 17903
subst 17881 17882 17864 17900 17904
refl 17859
law 17906
subst 17880 17858 17864 17905 17907
subst 17863 17865 17812 17879 17908
refl 17860
law 17910
subst 17862 17859 17812 17909 17911
+ 1 17679
= 17680 17913
+ 1123 17859
refl 17915
law 17916
subst 17914 1123 869 17743 17917
subst 17688 17860 17813 17912 17918
subst 17688 17813 17691 17857 17919
subst 17688 17691 17692 17810 17920
subst 17682 113 17 17687 17921
subst 17672 547 127 17677 17922
mp 17668 17669 17923
intro 17924
mp 17665 2479 17925
intro 17926
gen 17927
mp 116 2479 17928
intro 17929
dne 17930
mp 17660 2479 17931
intro 17932
gen 17933
mp 131 2479 17934
intro 17935
dne 17936
intro 17937
intro 17938
gen 17939
gen 17940
gen 17941
gen 17942
mp 158 17655 17943
intro 17944
+ 6845 1
= 17946 133
imp 17947 89
all 17948
imp 17949 89
+ 1126 1
= 17951 6845
imp 17952 89
all 17953
imp 17954 89
+ 6845 8
= 17956 133
spec 17953 8 2479
+ 1126 18
= 17959 1842
+ 11679 1
= 17959 17961
= 17959 1
+ 5 6907
+ 1 17964
+ 547 113
+ 11679 3184
= 1 17967
= 17967 1
+ 17696 1842
+ 17698 2553
= 17971 1
+ 1 6907
+ 5 17973
spec 32 6907 12148
+ 267 1842
+ 5 17976
+ 584 2553
+ 17 17978
= 17979 25
= 17978 1
+ 1 6845
+ 5 1126
= 17983 8
spec 11993 112 11994
refl 17982
law 17986
subst 17984 6845 6907 17985 17987
+ 591 8
+ 5 1731
= 17989 17990
all 17991
spec 34 267 2479
spec 17992 1 17993
spec 6873 112 17994
subst 17981 17982 17973 17988 17995
refl 17977
law 17997
subst 17980 17976 17973 17996 17998
+ 17698 1
+ 17 1488
= 18000 18001
spec 11791 267 11792
spec 18002 1842 18003
subst 17972 17977 17974 17999 18004
subst 17972 17974 17965 17975 18005
+ 17696 113
+ 17698 3184
= 18008 18000
refl 18007
law 18010
subst 18009 113 1842 17102 18011
+ 1 3184
= 17967 18013
refl 17966
law 18015
subst 18014 547 17696 17804 18016
subst 17969 18007 17970 18012 18017
subst 17969 17970 17965 18006 18018
subst 17968 17966 17965 18019 18016
+ 6907 13
+ 127 584
+ 18022 11842
= 18023 1
+ 1 17696
+ 112 18025
+ 5 17698
+ 127 18027
= 18028 1
+ 112 17696
+ 1 18030
+ 127 17698
+ 5 18032
= 18033 8
+ 127 25
= 18035 17607
spec 12290 5 12291
spec 18036 267 18037
refl 18031
law 18039
subst 18034 18030 17964 18038 18040
spec 6917 17696 12298
subst 18029 18031 17965 18041 18042
+ 267 13
+ 112 18044
+ 584 11842
+ 127 18046
= 18047 128
= 18046 1
+ 1 547
+ 5 11679
= 18051 8
refl 18050
law 18053
subst 18052 547 17696 17804 18054
spec 6873 5 17994
subst 18049 18050 18025 18055 18056
refl 18045
law 18058
subst 18048 18044 18025 18057 18059
+ 18022 1
+ 127 1488
= 18061 18062
+ 547 1
= 18064 12287
all 18065
spec 23 112 2479
spec 18066 267 18067
spec 18063 13 18068
subst 18024 18045 18026 18060 18069
subst 18024 18026 17965 18043 18070
+ 6907 8
+ 18022 18
= 18073 18061
refl 18072
law 18075
subst 18074 8 13 12090 18076
+ 1 18
= 17959 18078
refl 17956
law 18080
subst 18079 6845 6907 17985 18081
subst 17963 18072 18021 18077 18082
subst 17963 18021 17965 18071 18083
subst 17963 17965 17966 18020 18084
subst 17962 113 17 17687 18085
subst 17960 547 127 17677 18086
mp 17957 17958 18087
intro 18088
mp 17955 2479 18089
intro 18090
gen 18091
mp 116 2479 18092
intro 18093
dne 18094
mp 17950 2479 18095
intro 18096
gen 18097
mp 131 2479 18098
intro 18099
dne 18100
intro 18101
intro 18102
gen 18103
gen 18104
gen 18105
gen 18106
mp 145 17945 18107
intro 18108
= 6915 17
spec 4459 8 2479
+ 267 18
= 18112 1
= 18112 13
= 1 9310
subst 18115 3184 112 2479 9432
refl 112
law 18117
subst 13641 112 3184 18116 18118
+ 1 2553
+ 9310 5
= 1 18121
= 18121 1
+ 2620 5
= 18124 1
+ 5 10659
spec 32 127 12148
+ 17 547
= 18128 25
spec 6862 1 6863
refl 6916
law 18131
subst 18129 128 10659 18130 18132
+ 2620 1
+ 17 1329
= 18134 18135
spec 11791 127 11792
spec 18136 1 18137
subst 18125 6916 18126 18133 18138
subst 18125 18126 18120 18127 18139
= 18121 13
spec 6862 5 6863
refl 6934
law 18143
subst 18141 3184 2553 18142 18144
subst 18123 17629 18120 18140 18145
subst 18122 6934 18120 18146 18144
+ 127 13
+ 267 11842
= 18149 1
+ 5 9310
= 18151 8
refl 18013
law 18153
subst 18152 3184 2553 18142 18154
spec 6874 1 6875
spec 12289 5 18156
subst 18150 18013 18120 18155 18157
= 18112 1329
refl 6915
law 18160
subst 18159 8 13 12090 18161
subst 18113 18148 18120 18158 18162
subst 18113 18120 6934 18147 18163
subst 18114 3184 112 18119 18164
subst 18113 113 17 17687 18165
mp 18110 18111 18166
intro 18167
mp 4461 2479 18168
intro 18169
gen 18170
mp 116 2479 18171
intro 18172
dne 18173
mp 1314 2479 18174
intro 18175
gen 18176
mp 116 2479 18177
intro 18178
dne 18179
intro 18180
intro 18181
gen 18182
gen 18183
gen 18184
mp 126 18109 18185
intro 18186
= 14410 1
spec 106 0 2479
= 6638 1
subst 18190 5 1 2479 14414
mp 18188 18189 18191
intro 18192
intro 18193
gen 18194
gen 18195
mp 111 18187 18196
intro 18197
= 2020 193
spec 100 51 2479
= 1 6
subst 18201 193 304 14453 17422
subst 14438 304 193 18202 14436
mp 18199 18200 18203
intro 18204
gen 18205
mp 103 18198 18206
intro 18207
spec 95 1 2479
spec 3 1 2479
mp 3 18209 18210
intro 18211
gen 18212
mp 98 18208 18213
intro 18214
= 14439 1
spec 90 0 2479
mp 18216 18217 14443
intro 18218
gen 18219
mp 93 18215 18220
intro 18221
* 69 193
* 17 221
= 18223 18224
imp 84 18225
all 18226
* 59 0
* 1 0
* 5 18229
= 18228 18230
ind 84
* 69 0
= 18233 1
* 5 0
* 17 0
= 18236 70
= 1 18235
mul0 1
law 18239
refl 18229
law 18241
subst 18238 18229 0 18240 18242
refl 18235
law 18244
subst 18237 0 18229 18243 18245
= 1 18236
mul0 5
law 18248
subst 18247 18235 0 18249 18245
subst 3574 18235 18230 18246 18250
mul0 59
law 18252
subst 18234 0 18230 18251 18253
mp 18231 18232 18254
* 421 6
= 18256 1
+ 82 69
* 421 5
+ 18259 421
= 18260 1
+ 83 69
+ 15101 421
= 18263 1
+ 59 5
* 17 18265
+ 69 17
* 112 18267
= 18268 326
= 1 16999
mulS 5 1
law 18271
refl 221
law 18273
subst 18270 221 18265 18272 18274
refl 18266
law 18276
subst 18269 18265 221 18275 18277
= 1 18268
+ 69 1
* 112 18280
+ 15101 326
= 18281 18282
spec 12703 59 12704
spec 18283 5 18284
subst 18279 18266 18262 18285 18277
subst 18264 18266 18224 18278 18286
= 18260 14193
refl 18258
law 18289
subst 18288 82 83 2479 18290
subst 18261 18262 18224 18287 18291
mulS 69 1
law 18293
subst 18257 18258 18224 18292 18294
intro 18295
gen 18296
mp 18227 18255 18297
gen 18298
gen 18299
mp 87 18222 18300
intro 18301
+ 112 17
* 18303 5
= 18304 1
* 1 18
* 5 18303
= 18307 1
+ 1364 64
+ 3835 3825
= 18310 1
+ 70 64
+ 148 3825
+ 148 1
= 18313 18314
spec 66 1 2479
spec 65 5 18316
refl 18312
law 18318
subst 18315 64 59 18317 18319
= 18310 17078
spec 65 17 18316
refl 18309
law 18323
subst 18321 1364 70 18322 18324
subst 18311 18312 77 18320 18325
* 5 113
+ 3835 59
= 18327 18328
spec 73 17 11937
spec 18329 5 18330
subst 18308 18309 77 18326 18331
* 18303 1
* 1 18303
= 18333 18334
spec 66 18 2479
spec 18335 1 18336
subst 18305 18306 77 18332 18337
gen 18338
gen 18339
gen 18340
mp 81 18302 18341
intro 18342
* 17 17203
+ 69 220
= 18344 18345
imp 72 18346
all 18347
* 5 14439
+ 59 18235
= 18349 18350
ind 72
* 17 14410
= 18353 1
= 69 1
+ 59 0
+ 69 0
= 18357 18280
refl 18356
law 18359
subst 18358 0 18235 18250 18360
= 1 18357
add0 59
law 18363
subst 18362 18356 59 18364 18360
subst 18355 18356 18350 18361 18365
= 18353 70
refl 18349
law 18368
subst 18367 14439 1 14443 18369
subst 18354 59 18350 18366 18370
mp 18351 18352 18371
* 112 17219
= 18373 1
* 17 9
* 112 17217
= 18376 1
+ 68 17
* 112 18
+ 18379 112
= 18380 1
+ 71 17
+ 421 148
+ 18383 112
= 18384 1
+ 70 17
+ 69 18386
+ 148 112
+ 421 18388
+ 421 1
= 18389 18390
mulS 17 1
law 18392
subst 16920 220 18386 18393 16922
refl 18387
law 18395
subst 18391 18386 220 18394 18396
+ 18383 1
+ 421 18314
= 18398 18399
+ 1913 5
+ 18401 1
+ 1913 8
= 18402 18403
all 18404
spec 23 69 2479
spec 18405 70 18406
spec 18400 17 18407
subst 18385 18387 18345 18397 18408
= 18380 1842
refl 18378
law 18411
subst 18410 68 71 2479 18412
subst 18381 18382 18345 18409 18413
mulS 17 8
law 18415
subst 18377 18378 18345 18414 18416
= 18373 326
refl 18344
law 18419
subst 18418 17203 9 17222 18420
subst 18374 18375 18345 18417 18421
intro 18422
gen 18423
mp 18348 18372 18424
gen 18425
gen 18426
mp 75 18343 18427
intro 18428
= 221 15963
imp 65 18430
all 18431
= 18229 48
ind 65
= 18235 1
* 0 5
= 1 18436
spec 49 1 2479
refl 48
law 18439
subst 18437 48 0 18438 18440
subst 18435 0 48 18441 18240
mp 18433 18434 18442
= 16999 1
= 18267 1
+ 64 5
* 6 17
= 1 18447
spec 62 1 2479
spec 61 5 18449
refl 15963
law 18451
subst 18448 15963 18446 18450 18452
= 18267 42
refl 18265
law 18455
subst 18454 59 64 2479 18456
subst 18445 18446 15963 18453 18457
subst 18444 18265 15963 18458 18272
intro 18459
gen 18460
mp 18432 18443 18461
gen 18462
mp 67 18429 18463
intro 18464
* 6 193
+ 221 193
= 18466 18467
imp 61 18468
all 18469
+ 18229 0
= 16086 18471
ind 61
= 16090 1
+ 18235 0
= 1 18475
add0 18229
law 18477
refl 18471
law 18479
subst 18476 18471 18229 18478 18480
subst 3574 18229 18471 18481 18243
subst 18474 0 18471 18482 16094
mp 18472 18473 18483
* 168 6
= 18485 1
+ 14662 168
= 18487 1
+ 60 6
+ 69 5
+ 18490 168
= 18491 1
+ 60 5
s 18493
+ 18490 17
s 18495
= 18496 1
+ 18265 1
s 18498
+ 18267 5
s 18500
= 18501 1
+ 18265 193
+ 18267 6
= 18504 17447
refl 18503
law 18506
subst 18505 18265 221 18275 18507
= 1 18504
addS 18265 1
law 18510
subst 18509 18503 18499 18511 18507
subst 18502 18503 18467 18508 18512
= 18496 193
+ 18490 1
+ 18280 5
= 18515 18516
+ 517 1
+ 18390 5
= 18518 18519
all 18520
spec 29 59 2479
spec 18521 1 18522
spec 18517 5 18523
refl 18494
law 18525
subst 18514 18493 18498 18524 18526
subst 18497 18499 18467 18513 18527
addS 60 5
law 18529
subst 18492 18494 18467 18528 18530
= 18487 17451
subst 18532 58 60 2479 16214
subst 18488 18489 18467 18531 18533
mulS 6 1
law 18535
subst 18486 16212 18467 18534 18536
intro 18537
gen 18538
mp 18470 18484 18539
gen 18540
mp 63 18465 18541
intro 18542
* 51 193
= 18544 193
imp 56 18545
all 18546
* 51 0
= 18548 0
ind 56
mul0 51
law 18551
mp 18549 18550 18552
* 51 6
= 18554 1
+ 55 51
+ 233 51
= 18557 1
+ 55 0
s 18559
+ 233 0
s 18561
= 18562 1
s 55
= 234 193
refl 18564
law 18566
subst 18565 55 1 2479 18567
= 18562 193
add0 55
law 18570
refl 18560
law 18572
subst 18569 18559 55 18571 18573
subst 18563 18564 193 18568 18574
addS 55 0
law 18576
subst 18558 18560 193 18575 18577
mulS 51 1
law 18579
subst 18555 18556 193 18578 18580
intro 18581
gen 18582
mp 18547 18553 18583
mp 57 18543 18584
intro 18585
= 11884 1
+ 18229 1
+ 18235 5
= 18589 1
= 18589 13
refl 18588
law 18592
subst 18591 18229 0 18240 18593
subst 18590 2 1 18210 18594
mulS 1 0
law 18596
subst 18587 18588 1 18595 18597
gen 18598
mp 54 18586 18599
intro 18600
* 0 193
= 18602 0
imp 49 18603
all 18604
* 0 0
= 18606 0
ind 49
mul0 0
law 18609
mp 18607 18608 18610
* 0 6
= 18612 1
+ 48 0
+ 18436 0
= 18615 1
add0 48
law 18617
subst 18616 48 0 2479 18618
mulS 0 1
law 18620
subst 18613 18614 0 18619 18621
intro 18622
gen 18623
mp 18605 18611 18624
mp 50 18601 18625
intro 18626
= 113 25
imp 18628 7348
= 128 8
imp 18630 4301
all 18631
spec 40 17 2479
spec 18632 5 18633
spec 18629 1 18634
= 135 1
= 17504 1
spec 14 5 14435
subst 18637 13 8 18638 2479
subst 18636 42 8 18639 17540
mp 36 18635 18640
intro 18641
gen 18642
gen 18643
gen 18644
mp 47 18627 18645
intro 18646
+ 17 193
= 18648 17203
imp 18649 37
imp 38 18650
all 18651
= 14410 14439
imp 18653 104
ind 38
subst 18190 14439 1 14443 2479
subst 7204 14410 1 18656 17463
intro 18657
mp 18654 18655 18658
= 17499 9
inj 25 8
law 18661
+ 112 6
= 18663 1
subst 18664 17203 9 17222 2479
= 1 18663
addS 17 1
law 18667
refl 18648
law 18669
subst 18666 18648 17499 18668 18670
subst 17502 18648 9 18665 18671
mp 18660 18662 18672
mp 36 2479 18673
intro 18674
intro 18675
gen 18676
mp 18652 18659 18677
gen 18678
gen 18679
mp 41 18647 18680
intro 18681
+ 112 18
= 18683 1
+ 18303 5
= 18685 1
+ 11842 1
+ 17 112
+ 18688 1
= 18689 12554
spec 11791 17 11792
spec 18690 1 18691
= 18685 13
spec 6882 5 6883
refl 19
law 18695
subst 18693 18 11842 18694 18696
subst 18686 18687 31 18692 18697
= 1 18685
+ 18303 1
= 18700 12553
spec 6936 5 6937
spec 18701 1 18702
subst 18699 19 20 18703 18696
subst 18684 19 31 18698 18704
gen 18705
gen 18706
gen 18707
mp 35 18682 18708
intro 18709
+ 17 13
+ 135 17
= 1 18712
spec 6936 1 6937
spec 11790 5 18714
refl 26
law 18716
subst 18713 26 18711 18715 18717
= 18683 113
refl 20
law 18720
subst 18719 8 13 12090 18721
subst 18684 18711 26 18718 18722
subst 18686 20 26 18723 18703
gen 18724
gen 18725
gen 18726
mp 30 18710 18727
intro 18728
+ 18 193
+ 17 17203
= 18730 18731
imp 21 18732
all 18733
+ 8 0
+ 5 14439
= 18735 18736
ind 21
+ 18 0
= 18739 1
= 18 25
= 1 14410
refl 14439
law 18743
subst 18742 14439 1 14443 18744
refl 8
law 18746
subst 18741 1 14439 18745 18747
add0 8
law 18749
subst 18740 8 18736 18748 18750
mp 18737 18738 18751
+ 18303 6
= 18753 1
s 19
s 18685
= 18756 1
s 20
s 18683
= 18759 1
+ 17 9
+ 112 17217
= 18762 113
refl 18761
law 18764
subst 18763 9 17203 17225 18765
= 1 18762
addS 17 8
law 18768
subst 18767 18761 18758 18769 18765
subst 18760 18761 18731 18766 18770
= 18756 193
refl 18755
law 18773
subst 18772 19 20 2479 18774
subst 18757 18758 18731 18771 18775
addS 18 1
law 18777
subst 18754 18755 18731 18776 18778
intro 18779
gen 18780
mp 18734 18752 18781
gen 18782
gen 18783
mp 24 18729 18784
intro 18785
= 17203 14382
imp 14 18787
all 18788
= 14439 2
ind 14
+ 0 5
= 1 18792
refl 2
law 18794
subst 18793 2 1 18210 18795
subst 18188 1 2 18796 14443
mp 18790 18791 18797
s 13
= 1 14385
spec 11 1 2479
spec 10 5 18801
subst 18800 14382 18799 18802 14455
= 17217 193
refl 9
law 18805
subst 18804 8 13 2479 18806
subst 17218 18799 14382 18803 18807
subst 17459 9 14382 18808 17222
intro 18809
gen 18810
mp 18789 18798 18811
gen 18812
mp 16 18786 18813
intro 18814
+ 6 193
s 17203
= 18816 18817
imp 10 18818
all 18819
+ 193 0
= 18821 14440
ind 10
+ 6 0
= 18824 1
subst 17403 1 14439 18745 17422
add0 193
law 18827
subst 18825 193 14440 18826 18828
mp 18822 18823 18829
+ 168 6
= 18831 1
s 7
s 14388
= 18834 1
s 9
s 17217
= 18837 193
refl 18836
law 18839
subst 18838 9 17203 17225 18840
= 18834 193
refl 18833
law 18843
subst 18842 7 9 2479 18844
subst 18835 18836 18817 18841 18845
addS 6 1
law 18847
subst 18832 18833 18817 18846 18848
intro 18849
gen 18850
mp 18820 18830 18851
gen 18852
mp 12 18815 18853
intro 18854
+ 0 193
= 18856 193
imp 3 18857
all 18858
+ 0 0
= 18860 0
ind 3
add0 0
law 18863
mp 18861 18862 18864
+ 0 6
= 18866 1
s 2
s 18792
= 18869 193
refl 18868
law 18871
subst 18870 2 1 2479 18872
addS 0 1
law 18874
subst 18867 18868 193 18873 18875
intro 18876
gen 18877
mp 18859 18865 18878
mp 4 18855 18879"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 9
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 6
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
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 9 result9
    (link Peanis.Theory.pa target part9.rest 6 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((n1 = 0) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((((n0 * n1) = 0) → (n2 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n4) = (n0 * n1)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((((n0 * n1) = 0) → False) → (((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n1 = 0) → (n3 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n4) = n1) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = (n3 + (Nat.succ 0))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → (((n1 = 0) → False) → (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n2 = 0)) ∧ ((((n0 * n1) = 0) → (n2 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) ∧ ((n5 * n4) = (n0 * n1)))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → ((((n0 * n1) = 0) → False) → ((∃ n5 : Nat, ((n0 * n5) = n4)) → False))))))) → ((∃ n4 : Nat, (((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n1 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) ∧ ((n5 * n4) = n1))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((n1 = 0) → False) → ((∃ n5 : Nat, ((n0 * n5) = n4)) → False))))))) → (n2 = (n3 + (Nat.succ 0))))))))))) :=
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
