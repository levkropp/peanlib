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
  peanis_table% "v n0
z
= 0 1
bot
imp 2 3
v n3
+ 5 0
s 1
= 6 7
imp 8 3
all 9
imp 10 3
imp 11 2
v n2
= 13 1
imp 14 2
s 7
+ 16 0
v n1
* 7 18
s 19
= 17 20
imp 21 3
all 22
imp 23 3
* 0 20
+ 25 7
= 13 26
imp 27 3
all 28
imp 29 3
imp 30 3
imp 24 31
imp 32 3
s 13
+ 34 0
v n6
= 35 36
imp 37 3
all 38
imp 39 3
s 18
+ 41 0
* 34 5
s 43
= 42 44
imp 45 3
all 46
imp 47 3
v n4
* 0 44
+ 50 18
= 49 51
imp 52 3
all 53
imp 54 3
imp 55 3
imp 48 56
imp 57 3
v n8
* 18 59
s 60
+ 61 0
s 34
* 63 5
s 64
= 62 65
imp 66 3
all 67
imp 68 3
* 0 65
+ 70 60
= 49 71
imp 72 3
all 73
imp 74 3
imp 75 3
imp 69 76
imp 77 3
imp 58 78
imp 40 79
all 80
all 81
s 5
+ 83 0
s 49
* 85 18
s 86
= 84 87
imp 88 3
all 89
imp 90 3
* 0 87
+ 92 5
= 13 93
imp 94 3
all 95
imp 96 3
imp 97 3
imp 91 98
imp 99 3
imp 100 3
imp 82 101
imp 102 3
imp 103 3
imp 33 104
imp 105 3
imp 106 3
all 107
imp 108 3
imp 109 3
all 110
imp 111 3
* 0 13
= 113 5
imp 114 3
imp 112 115
imp 116 3
imp 117 3
all 118
imp 119 3
= 17 5
imp 121 3
all 122
imp 123 3
imp 14 3
* 5 0
= 126 13
imp 127 3
all 128
imp 129 3
imp 130 3
imp 125 131
imp 124 132
imp 133 3
imp 120 134
imp 135 3
imp 136 3
imp 15 137
imp 138 3
imp 139 3
imp 12 140
imp 141 3
imp 142 3
all 143
imp 144 3
= 0 7
imp 145 146
all 147
imp 4 148
all 149"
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
= 55 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
= 8 0
imp 221 196
all 222
all 223
* 17 198
* 5 198
= 225 226
imp 227 37
imp 122 228
all 229
all 230
all 231
all 228
all 233
all 234
s 51
+ 236 1
* 51 5
s 238
= 237 239
imp 240 89
all 241
imp 242 89
* 1 239
+ 244 51
= 17 245
imp 246 89
all 247
imp 248 89
imp 249 89
imp 243 250
imp 251 89
= 174 0
imp 253 89
all 254
imp 255 89
* 173 117
s 257
= 7 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 5
= 132 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
v n5
* 5 272
s 273
+ 274 1
s 173
* 276 117
s 277
= 275 278
imp 279 89
all 280
imp 281 89
* 1 278
+ 283 273
= 132 284
imp 285 89
all 286
imp 287 89
imp 288 89
imp 282 289
imp 290 89
imp 271 291
imp 256 292
all 293
all 294
imp 252 89
imp 295 296
imp 297 89
imp 298 89
imp 252 299
imp 300 89
imp 301 89
all 302
imp 303 89
imp 304 89
all 305
imp 306 89
all 307
+ 51 1
= 309 6
imp 310 89
all 311
imp 312 89
all 313
= 309 17
imp 315 89
all 316
imp 317 89
= 309 5
imp 319 89
all 320
imp 321 89
= 309 69
imp 323 89
all 324
imp 325 89
imp 322 326
imp 318 327
all 328
all 329
* 117 1
= 331 17
imp 332 89
all 333
imp 334 89
= 331 69
imp 336 89
all 337
imp 338 89
imp 335 339
all 340
all 341
all 342
imp 178 113
all 344
all 345
= 25 69
imp 347 89
all 348
imp 349 89
imp 322 350
all 351
all 352
= 8 117
imp 354 89
all 355
imp 356 89
= 59 17
imp 358 89
all 359
imp 360 89
imp 357 361
imp 322 362
all 363
imp 126 89
imp 364 365
imp 366 89
imp 367 89
imp 322 368
imp 369 89
imp 370 89
all 371
imp 372 89
all 373
all 374
s 117
= 7 376
imp 377 89
all 378
imp 379 89
* 376 1
+ 381 5
= 382 17
imp 383 89
all 384
imp 385 89
imp 386 89
imp 380 387
imp 388 89
imp 389 89
all 390
imp 391 89
all 392
all 393
* 258 1
+ 395 5
= 396 132
imp 397 89
all 398
imp 399 89
imp 400 89
imp 262 401
imp 402 89
imp 403 271
all 404
all 405
all 406
all 407
imp 271 89
all 409
imp 410 89
all 411
all 412
all 413
imp 322 202
all 415
* 5 5
* 5 417
s 418
= 58 419
imp 420 89
all 421
imp 422 89
imp 322 423
all 424
* 117 17
* 426 59
* 153 70
= 427 428
all 429
all 430
all 431
all 432
= 309 132
imp 434 89
all 435
imp 436 89
= 8 132
imp 438 89
all 439
imp 440 89
= 59 272
imp 442 89
all 443
imp 444 89
imp 441 445
imp 322 446
all 447
= 25 117
imp 449 89
all 450
imp 451 89
= 7 17
imp 453 89
all 454
imp 455 89
* 173 272
s 457
* 458 5
* 376 272
s 460
* 461 1
s 462
= 459 463
imp 464 89
all 465
imp 466 89
imp 467 89
all 468
imp 469 89
imp 456 470
imp 452 471
imp 448 472
imp 437 473
all 474
all 475
all 476
all 477
s 70
* 5 479
+ 480 1
* 17 481
s 482
s 69
* 484 479
= 483 485
all 486
all 487
all 488
= 59 117
imp 490 89
all 491
imp 492 89
imp 209 493
imp 322 494
all 495
= 7 117
imp 497 89
all 498
imp 499 89
* 6 132
s 501
* 502 1
* 376 132
s 504
* 505 17
s 506
= 503 507
imp 508 89
all 509
imp 510 89
imp 500 511
all 512
imp 513 89
all 514
imp 515 89
imp 496 516
imp 318 517
all 518
all 519
s 381
+ 426 5
* 521 522
+ 17 523
* 1 522
+ 525 17
* 526 376
+ 527 5
= 524 528
all 529
all 530
all 531
all 532
= 174 505
imp 534 89
all 535
imp 536 89
* 1 505
+ 538 17
= 272 539
imp 540 89
all 541
imp 542 89
imp 543 89
imp 537 544
imp 545 89
* 505 1
= 547 5
imp 548 89
all 549
imp 550 89
+ 272 5
= 552 539
imp 553 89
all 554
imp 555 89
imp 556 89
imp 537 557
imp 558 89
imp 551 559
imp 546 560
all 561
all 562
all 563
all 564
all 565
= 309 117
imp 567 89
all 568
imp 569 89
= 59 132
imp 571 89
all 572
imp 573 89
imp 357 574
imp 322 575
all 576
= 5 539
imp 578 89
all 579
imp 580 89
imp 581 89
imp 537 582
imp 583 89
= 174 272
imp 585 89
all 586
imp 587 89
v n6
* 173 589
s 590
= 7 591
imp 592 89
all 593
imp 594 89
v n7
* 1 591
+ 597 5
= 596 598
imp 599 89
all 600
imp 601 89
imp 602 89
imp 595 603
imp 604 89
= 117 598
imp 606 89
all 607
imp 608 89
imp 609 89
imp 595 610
imp 611 89
imp 605 612
imp 588 613
all 614
all 615
imp 616 89
imp 584 617
imp 618 89
imp 619 89
all 620
imp 621 89
imp 357 622
imp 577 623
imp 570 624
all 625
all 626
all 627
all 628
imp 271 441
all 630
all 631
all 632
all 633
imp 205 456
all 635
all 636
s 132
+ 638 1
s 272
= 639 640
imp 641 89
all 642
imp 643 89
* 638 5
+ 645 117
= 646 272
* 638 1
+ 648 17
= 649 272
imp 650 209
imp 647 651
imp 644 652
all 653
all 654
all 655
all 656
all 657
all 658
= 174 376
imp 660 89
all 661
imp 662 89
+ 381 17
= 664 132
imp 665 89
all 666
imp 667 89
imp 668 89
imp 663 669
imp 670 89
= 382 132
imp 672 89
all 673
imp 674 89
imp 675 89
imp 380 676
imp 677 89
imp 678 109
imp 671 679
all 680
all 681
all 682
all 683
imp 271 403
all 685
all 686
all 687
all 688
= 7 505
imp 690 89
all 691
imp 692 89
+ 538 5
= 272 694
imp 695 89
all 696
imp 697 89
imp 698 89
imp 693 699
imp 700 89
imp 701 109
imp 546 702
all 703
all 704
all 705
all 706
all 707
= 133 5
imp 709 89
all 710
imp 711 89
* 173 132
s 713
= 7 714
imp 715 89
all 716
imp 717 89
* 1 714
+ 719 5
= 117 720
imp 721 89
all 722
imp 723 89
imp 724 89
imp 718 725
imp 726 89
imp 605 727
imp 588 728
all 729
all 730
imp 731 89
all 732
imp 733 89
imp 712 734
imp 364 735
imp 322 736
all 737
all 738
all 739
all 740
+ 376 1
s 645
= 742 743
imp 744 89
all 745
imp 746 89
* 1 743
+ 748 117
= 17 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 747 754
imp 755 89
= 174 589
imp 757 89
all 758
imp 759 89
* 173 596
s 761
= 7 762
imp 763 89
all 764
imp 765 89
v n8
* 1 762
+ 768 5
= 767 769
imp 770 89
all 771
imp 772 89
imp 773 89
imp 766 774
imp 775 89
imp 776 271
imp 760 777
all 778
all 779
imp 780 89
imp 756 781
imp 782 89
imp 783 89
all 784
imp 785 89
imp 786 89
all 787
imp 788 89
all 789
all 790
all 791
all 792
* 173 767
s 794
= 7 795
imp 796 89
all 797
imp 798 89
v n9
* 1 795
+ 801 5
= 800 802
imp 803 89
all 804
imp 805 89
imp 806 89
imp 799 807
imp 808 89
imp 809 605
imp 588 810
all 811
all 812
= 174 117
imp 814 89
all 815
imp 816 89
= 272 720
imp 818 89
all 819
imp 820 89
imp 821 89
imp 718 822
imp 823 89
imp 824 605
imp 817 825
imp 813 826
all 827
all 828
all 829
all 830
all 831
all 832
all 833
* 5 596
s 835
+ 836 1
= 837 278
imp 838 89
all 839
imp 840 89
+ 283 835
= 132 842
imp 843 89
all 844
imp 845 89
imp 846 89
imp 841 847
imp 848 89
imp 271 849
imp 760 850
all 851
all 852
imp 756 89
imp 853 854
imp 855 89
imp 856 89
imp 252 857
imp 858 89
imp 859 89
all 860
imp 861 89
imp 862 89
all 863
imp 864 89
s 589
= 174 866
imp 867 89
all 868
imp 869 89
imp 870 850
all 871
all 872
* 117 272
s 874
+ 875 1
s 638
* 877 5
s 878
= 876 879
imp 880 89
all 881
imp 882 89
* 1 879
+ 884 874
= 17 885
imp 886 89
all 887
imp 888 89
imp 889 89
imp 883 890
imp 891 89
imp 892 89
imp 873 893
imp 894 89
imp 895 89
imp 252 896
imp 897 89
imp 898 89
all 899
imp 900 89
imp 901 89
all 902
imp 903 89
imp 865 904
all 905
all 906
all 907
imp 865 89
all 909
imp 910 89
all 911
all 912
* 5 589
s 914
+ 915 1
= 916 278
imp 917 89
all 918
imp 919 89
+ 283 914
= 132 921
imp 922 89
all 923
imp 924 89
imp 925 89
imp 920 926
imp 927 89
imp 271 928
imp 256 929
all 930
all 931
= 742 239
imp 933 89
all 934
imp 935 89
+ 244 117
= 17 937
imp 938 89
all 939
imp 940 89
imp 941 89
imp 936 942
imp 943 89
imp 944 89
imp 932 945
imp 946 89
imp 947 89
imp 252 948
imp 949 89
imp 950 89
all 951
imp 952 89
imp 953 89
all 954
imp 955 89
= 1 51
imp 956 957
all 958
all 959
= 742 879
imp 961 89
all 962
imp 963 89
+ 884 117
= 17 965
imp 966 89
all 967
imp 968 89
imp 969 89
imp 964 970
imp 971 89
imp 972 89
imp 873 973
imp 974 89
imp 975 89
imp 252 976
imp 977 89
imp 978 89
all 979
imp 980 89
imp 981 89
all 982
imp 983 89
= 174 596
imp 985 89
all 986
imp 987 89
* 5 767
s 989
+ 990 1
= 991 278
imp 992 89
all 993
imp 994 89
+ 283 989
= 132 996
imp 997 89
all 998
imp 999 89
imp 1000 89
imp 995 1001
imp 1002 89
imp 271 1003
imp 988 1004
all 1005
all 1006
* 640 5
s 1008
= 742 1009
imp 1010 89
all 1011
imp 1012 89
* 1 1009
+ 1014 117
= 17 1015
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
imp 1013 1020
imp 1021 89
imp 1022 89
imp 1007 1023
imp 1024 89
imp 1025 89
imp 252 1026
imp 1027 89
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
all 1032
imp 1033 89
* 1 117
= 5 1035
imp 1036 89
imp 1034 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
imp 984 1042
all 1043
all 1044
all 1045
imp 865 322
all 1047
all 1048
imp 322 1049
all 1050
= 133 51
imp 1052 89
all 1053
imp 1054 89
= 5 0
imp 1055 1056
= 17 0
imp 1058 1056
* 5 800
s 1060
+ 1061 1
= 1062 278
imp 1063 89
all 1064
imp 1065 89
+ 283 1060
= 132 1067
imp 1068 89
all 1069
imp 1070 89
imp 1071 89
imp 1066 1072
imp 1073 89
imp 271 1074
imp 988 1075
all 1076
all 1077
imp 1078 1023
imp 1079 89
imp 1080 89
imp 252 1081
imp 1082 89
imp 1083 89
all 1084
imp 1085 89
imp 1086 89
all 1087
imp 1088 89
= 64 117
imp 1090 89
imp 1089 1091
imp 1092 89
imp 1093 89
all 1094
imp 1095 89
= 237 132
imp 1097 89
all 1098
imp 1099 89
imp 1058 89
* 132 1
= 1102 5
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
imp 1101 1107
imp 1100 1108
imp 1109 89
imp 1096 1110
imp 1111 89
imp 1112 89
imp 1059 1113
imp 1114 89
imp 1115 89
imp 1057 1116
imp 1117 89
imp 1118 1057
all 1119
all 1120
all 1121
all 1122
+ 272 1
= 1124 51
imp 1125 89
all 1126
imp 1127 89
imp 1128 1058
= 117 0
imp 1130 1058
= 174 767
imp 1132 89
all 1133
imp 1134 89
v n10
* 5 1136
s 1137
+ 1138 1
= 1139 278
imp 1140 89
all 1141
imp 1142 89
+ 283 1137
= 132 1144
imp 1145 89
all 1146
imp 1147 89
imp 1148 89
imp 1143 1149
imp 1150 89
imp 271 1151
imp 1135 1152
all 1153
all 1154
* 866 5
s 1156
= 742 1157
imp 1158 89
all 1159
imp 1160 89
* 1 1157
+ 1162 117
= 17 1163
imp 1164 89
all 1165
imp 1166 89
imp 1167 89
imp 1161 1168
imp 1169 89
imp 1170 89
imp 1155 1171
imp 1172 89
imp 1173 89
imp 252 1174
imp 1175 89
imp 1176 89
all 1177
imp 1178 89
imp 1179 89
all 1180
imp 1181 89
* 1 17
= 1183 132
imp 1184 89
imp 1182 1185
imp 1186 89
imp 1187 89
all 1188
imp 1189 89
= 237 272
imp 1191 89
all 1192
imp 1193 89
imp 1130 89
* 272 1
= 1196 17
imp 1197 89
all 1198
imp 1199 89
imp 1200 89
imp 1195 1201
imp 1194 1202
imp 1203 89
imp 1190 1204
imp 1205 89
imp 1206 89
imp 1131 1207
imp 1208 89
imp 1209 89
imp 1129 1210
imp 1211 89
imp 1089 322
imp 1212 1213
all 1214
all 1215
all 1216
all 1217
all 1218
= 639 1009
imp 1220 89
all 1221
imp 1222 89
+ 1014 132
= 17 1224
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
imp 1223 1229
imp 1230 89
imp 1231 89
imp 1007 1232
imp 1233 89
imp 1234 89
imp 252 1235
imp 1236 89
imp 1237 89
all 1238
imp 1239 89
imp 1240 89
all 1241
imp 1242 89
imp 1034 109
imp 1243 1244
all 1245
all 1246
all 1247
all 1248
imp 1089 1090
imp 1212 1250
all 1251
all 1252
all 1253
all 1254
all 1255
= 70 5
imp 1257 89
all 1258
imp 1259 89
= 331 5
imp 1261 89
all 1262
imp 1263 89
imp 1260 1264
imp 335 1265
all 1266
all 1267
all 1268
imp 760 1075
all 1270
all 1271
imp 1272 854
imp 1273 89
imp 1274 89
imp 252 1275
imp 1276 89
imp 1277 89
all 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
+ 767 589
= 174 1284
imp 1285 89
all 1286
imp 1287 89
imp 1288 1075
all 1289
all 1290
* 272 117
s 1292
+ 1293 1
+ 589 132
s 1295
* 1296 5
s 1297
= 1294 1298
imp 1299 89
all 1300
imp 1301 89
* 1 1298
+ 1303 1292
= 17 1304
imp 1305 89
all 1306
imp 1307 89
imp 1308 89
imp 1302 1309
imp 1310 89
imp 1311 89
imp 1291 1312
imp 1313 89
imp 1314 89
imp 252 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
imp 1283 1323
all 1324
all 1325
imp 865 1326
all 1327
all 1328
all 1329
imp 1135 1075
all 1331
all 1332
= 639 1157
imp 1334 89
all 1335
imp 1336 89
+ 1162 132
= 17 1338
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
imp 1337 1343
imp 1344 89
imp 1345 89
imp 1333 1346
imp 1347 89
imp 1348 89
imp 252 1349
imp 1350 89
imp 1351 89
all 1352
imp 1353 89
imp 1354 89
all 1355
imp 1356 89
imp 1089 1260
imp 1357 1358
imp 137 1359
all 1360
all 1361
all 1362
all 1363
all 1364
* 426 1
= 1366 153
imp 1367 89
all 1368
imp 1369 89
imp 1370 1260
imp 1101 1371
all 1372
all 1373
all 1374
imp 988 1152
all 1376
all 1377
imp 1378 1023
imp 1379 89
imp 1380 89
imp 252 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1389 1090
all 1390
= 1196 5
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
= 174 800
imp 1397 89
all 1398
imp 1399 89
imp 1400 1152
all 1401
all 1402
s 596
* 1404 5
s 1405
= 742 1406
imp 1407 89
all 1408
imp 1409 89
* 1 1406
+ 1411 117
= 17 1412
imp 1413 89
all 1414
imp 1415 89
imp 1416 89
imp 1410 1417
imp 1418 89
imp 1419 89
imp 1403 1420
imp 1421 89
imp 1422 89
imp 252 1423
imp 1424 89
imp 1425 89
all 1426
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
imp 1431 574
all 1432
= 133 17
imp 1434 89
all 1435
imp 1436 89
imp 1433 1437
imp 1437 1433
imp 1439 89
imp 1438 1440
imp 1441 89
imp 1396 1442
imp 1391 1443
imp 1101 1444
imp 1194 1445
all 1446
all 1447
all 1448
all 1449
all 1450
all 1250
imp 1118 1452
all 1453
all 1454
all 1455
all 1456
imp 1118 1109
all 1458
all 1459
all 1460
all 1461
imp 1089 574
all 1463
imp 1118 1464
all 1465
all 1466
all 1467
all 1468
= 118 51
imp 1470 89
all 1471
imp 1472 89
imp 1473 1056
= 0 0
imp 1475 1056
= 64 0
imp 1477 89
imp 1034 1478
imp 1479 89
imp 1480 89
all 1481
imp 1482 89
= 237 117
imp 1484 89
all 1485
imp 1486 89
imp 1475 89
imp 1264 89
imp 1488 1489
imp 1487 1490
imp 1491 89
imp 1483 1492
imp 1493 89
imp 1494 89
imp 1476 1495
imp 1496 89
imp 1497 89
imp 1474 1498
imp 1499 89
imp 1500 1056
all 1501
all 1502
all 1503
+ 589 1
= 1505 51
imp 1506 89
all 1507
imp 1508 89
imp 1509 1130
= 132 0
imp 1511 1130
v n11
* 5 1513
s 1514
+ 1515 1
= 1516 278
imp 1517 89
all 1518
imp 1519 89
+ 283 1514
= 132 1521
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
imp 1520 1526
imp 1527 89
imp 271 1528
imp 1400 1529
all 1530
all 1531
imp 1532 1420
imp 1533 89
imp 1534 89
imp 252 1535
imp 1536 89
imp 1537 89
all 1538
imp 1539 89
imp 1540 89
all 1541
imp 1542 89
= 1035 272
imp 1544 89
imp 1543 1545
imp 1546 89
imp 1547 89
all 1548
imp 1549 89
= 237 589
imp 1551 89
all 1552
imp 1553 89
imp 1511 89
* 589 1
= 1556 117
imp 1557 89
all 1558
imp 1559 89
imp 1560 89
imp 1555 1561
imp 1554 1562
imp 1563 89
imp 1550 1564
imp 1565 89
imp 1566 89
imp 1512 1567
imp 1568 89
imp 1569 89
imp 1510 1570
imp 1571 89
imp 1509 1056
imp 1511 1056
imp 988 1529
all 1575
all 1576
imp 1577 1023
imp 1578 89
imp 1579 89
imp 252 1580
imp 1581 89
imp 1582 89
all 1583
imp 1584 89
imp 1585 89
all 1586
imp 1587 89
= 64 272
imp 1589 89
imp 1588 1590
imp 1591 89
imp 1592 89
all 1593
imp 1594 89
= 1556 5
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
imp 1555 1600
imp 1554 1601
imp 1602 89
imp 1595 1603
imp 1604 89
imp 1605 89
imp 1574 1606
imp 1607 89
imp 1608 89
imp 1573 1609
imp 1610 89
= 117 5
imp 1611 1612
imp 1572 1613
all 1614
all 1615
all 1616
all 1617
all 1618
all 1619
= 17 1
imp 1611 1621
imp 1572 1622
all 1623
all 1624
all 1625
all 1626
all 1627
all 1628
imp 1509 196
imp 1511 196
imp 760 1529
all 1632
all 1633
imp 1634 854
imp 1635 89
imp 1636 89
imp 252 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
= 1183 272
imp 1646 89
imp 1645 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
= 1556 17
imp 1653 89
all 1654
imp 1655 89
imp 1656 89
imp 1555 1657
imp 1554 1658
imp 1659 89
imp 1652 1660
imp 1661 89
imp 1662 89
imp 1631 1663
imp 1664 89
imp 1665 89
imp 1630 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
= 1 5
imp 1671 1672
all 1673
imp 1118 1674
all 1675
all 1676
all 1677
all 1678
imp 197 113
imp 1260 1680
all 1681
all 1682
= 48 5
imp 1684 89
all 1685
imp 1686 89
imp 1687 196
all 1688
imp 361 109
imp 1260 1690
all 1691
all 1692
= 59 51
imp 1694 89
all 1695
imp 1696 89
imp 1697 957
all 1698
imp 196 1056
= 52 5
imp 1701 89
imp 1034 1702
imp 1703 89
imp 1704 89
all 1705
imp 1706 89
= 331 51
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
imp 197 1712
imp 1487 1713
imp 1714 89
imp 1707 1715
imp 1716 89
imp 1717 89
imp 1700 1718
imp 1719 89
imp 1720 89
imp 1474 1721
imp 1722 89
imp 865 1723
imp 1487 1724
all 1725
all 1726
all 1727
= 1 17
imp 1056 1729
imp 1118 1730
all 1731
all 1732
all 1733
all 1734
= 25 51
imp 1736 89
all 1737
imp 1738 89
imp 1055 196
imp 1058 196
= 1183 117
imp 1742 89
imp 1283 1743
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
= 1102 17
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
imp 1101 1753
imp 1100 1754
imp 1755 89
imp 1748 1756
imp 1757 89
imp 1758 89
imp 1741 1759
imp 1760 89
imp 1761 89
imp 1740 1762
imp 1763 89
imp 1764 89
all 1765
imp 1766 89
imp 1767 1672
all 1768
imp 1739 1769
all 1770
all 1771
* 5 51
s 1773
+ 1774 1
= 1775 278
imp 1776 89
all 1777
imp 1778 89
+ 283 1773
= 132 1780
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
imp 1779 1785
imp 1786 89
imp 271 1787
imp 588 1788
all 1789
all 1790
* 376 5
s 1792
= 237 1793
imp 1794 89
all 1795
imp 1796 89
* 1 1793
+ 1798 51
= 17 1799
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
imp 1797 1804
imp 1805 89
imp 1806 89
imp 1791 1807
imp 1808 89
imp 1809 89
imp 252 1810
imp 1811 89
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
all 1816
imp 1817 89
all 1818
imp 1056 89
imp 1128 196
imp 760 1152
all 1822
all 1823
imp 1824 854
imp 1825 89
imp 1826 89
imp 252 1827
imp 1828 89
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
all 1833
imp 1834 89
imp 1835 1743
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 1101 1201
imp 1194 1841
imp 1842 89
imp 1840 1843
imp 1844 89
imp 1845 89
imp 1741 1846
imp 1847 89
imp 1848 89
imp 1821 1849
imp 1850 89
imp 1851 89
all 1852
imp 1853 89
imp 1854 957
imp 1243 1855
all 1856
all 1857
imp 1820 1858
all 1859
all 1860
= 174 51
imp 1862 89
all 1863
imp 1864 89
imp 1865 292
all 1866
all 1867
* 236 5
s 1869
= 742 1870
imp 1871 89
all 1872
imp 1873 89
* 1 1870
+ 1875 117
= 17 1876
imp 1877 89
all 1878
imp 1879 89
imp 1880 89
imp 1874 1881
imp 1882 89
imp 1883 89
imp 1868 1884
imp 1885 89
imp 1886 89
imp 252 1887
imp 1888 89
imp 1889 89
all 1890
imp 1891 89
imp 1892 89
all 1893
imp 1894 89
all 1895
imp 1473 196
imp 760 1004
all 1898
all 1899
imp 1900 854
imp 1901 89
imp 1902 89
imp 252 1903
imp 1904 89
imp 1905 89
all 1906
imp 1907 89
imp 1908 89
all 1909
imp 1910 89
imp 1911 1743
imp 1912 89
imp 1913 89
all 1914
imp 1915 89
imp 335 89
imp 1101 1917
imp 1487 1918
imp 1919 89
imp 1916 1920
imp 1921 89
imp 1922 89
imp 1741 1923
imp 1924 89
imp 1925 89
imp 1897 1926
imp 1927 89
imp 1928 89
all 1929
imp 1930 89
imp 1865 929
all 1932
all 1933
= 639 1870
imp 1935 89
all 1936
imp 1937 89
+ 1875 132
= 17 1939
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
imp 1938 1944
imp 1945 89
imp 1946 89
imp 1934 1947
imp 1948 89
imp 1949 89
imp 252 1950
imp 1951 89
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1865 850
all 1959
all 1960
+ 640 1
= 1962 1870
imp 1963 89
all 1964
imp 1965 89
+ 1875 272
= 17 1967
imp 1968 89
all 1969
imp 1970 89
imp 1971 89
imp 1966 1972
imp 1973 89
imp 1974 89
imp 1961 1975
imp 1976 89
imp 1977 89
imp 252 1978
imp 1979 89
imp 1980 89
all 1981
imp 1982 89
imp 1983 89
all 1984
imp 1985 89
imp 1130 196
imp 1283 1185
imp 1988 89
imp 1989 89
all 1990
imp 1991 89
imp 1195 1753
imp 1100 1993
imp 1994 89
imp 1992 1995
imp 1996 89
imp 1997 89
imp 1987 1998
imp 1999 89
imp 2000 89
imp 1740 2001
imp 2002 89
imp 2003 89
all 2004
imp 2005 89
imp 2006 957
imp 1986 2007
imp 1865 1004
all 2009
all 2010
imp 2011 1947
imp 2012 89
imp 2013 89
imp 252 2014
imp 2015 89
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
imp 2022 1855
all 2023
imp 1078 1232
imp 2025 89
imp 2026 89
imp 252 2027
imp 2028 89
imp 2029 89
all 2030
imp 2031 89
imp 2032 89
all 2033
imp 2034 89
imp 1645 1743
imp 2036 89
imp 2037 89
all 2038
imp 2039 89
imp 1101 1657
imp 1554 2041
imp 2042 89
imp 2040 2043
imp 2044 89
imp 2045 89
imp 1741 2046
imp 2047 89
imp 2048 89
imp 1630 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 2054 957
imp 2035 2055
all 2056
all 2057
imp 1101 2058
hyp
spec 1860 5 2060
spec 2059 51 2061
mp 1820 2062 2060
spec 2024 5 2063
spec 2008 1 2064
spec 1895 5 2060
mp 1958 2065 2066
mp 1931 2067 2060
intro 2068
gen 2069
intro 2070
gen 2071
intro 2072
imp 1934 1884
imp 2074 89
imp 2075 89
imp 252 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
spec 56 1 2060
* 117 132
s 2086
+ 2087 1
= 2088 1870
imp 2089 89
all 2090
imp 2091 89
+ 1875 2086
= 17 2093
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
imp 2092 2098
imp 2099 89
imp 2100 89
imp 1934 2101
imp 2102 89
imp 2103 89
imp 252 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
imp 956 2112
spec 907 1 2060
spec 906 0 2114
spec 2113 51 2115
spec 307 1 2060
mp 307 2116 2117
subst 2084 55 1 2085 2118
gen 2119
mp 1896 2073 2120
intro 2121
= 117 51
imp 2123 89
imp 1645 1185
imp 2125 89
imp 2126 89
all 2127
imp 2128 89
imp 1195 1657
imp 1554 2130
imp 2131 89
imp 2129 2132
imp 2133 89
imp 2134 89
imp 1987 2135
imp 2136 89
imp 2137 89
imp 1630 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
imp 2143 957
imp 1055 1058
imp 1056 1058
imp 1333 1171
imp 2147 89
imp 2148 89
imp 252 2149
imp 2150 89
imp 2151 89
all 2152
imp 2153 89
imp 2154 89
all 2155
imp 2156 89
= 52 17
imp 2158 89
imp 2157 2159
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
= 1102 51
imp 2165 89
all 2166
imp 2167 89
imp 2168 89
imp 1820 2169
imp 1100 2170
imp 2171 89
imp 2164 2172
imp 2173 89
imp 2174 89
imp 2146 2175
imp 2176 89
imp 2177 89
imp 2145 2178
imp 2179 89
imp 1128 1130
imp 1058 1130
imp 1431 1091
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
imp 1101 1396
imp 1194 2188
imp 2189 89
imp 2187 2190
imp 2191 89
imp 2192 89
imp 2182 2193
imp 2194 89
imp 2195 89
imp 2181 2196
imp 2197 89
+ 596 1
= 2199 51
imp 2200 89
all 2201
imp 2202 89
imp 2203 196
v n12
* 5 2205
s 2206
+ 2207 1
= 2208 278
imp 2209 89
all 2210
imp 2211 89
+ 283 2206
= 132 2213
imp 2214 89
all 2215
imp 2216 89
imp 2217 89
imp 2212 2218
imp 2219 89
imp 271 2220
imp 760 2221
all 2222
all 2223
imp 2224 854
imp 2225 89
imp 2226 89
imp 252 2227
imp 2228 89
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
all 2233
imp 2234 89
imp 2235 1647
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
= 237 596
imp 2241 89
all 2242
imp 2243 89
* 596 1
= 2245 17
imp 2246 89
all 2247
imp 2248 89
imp 2249 89
imp 1555 2250
imp 2244 2251
imp 2252 89
imp 2240 2253
imp 2254 89
imp 2255 89
imp 1631 2256
imp 2257 89
imp 2258 89
imp 2204 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
imp 2264 1672
all 2265
imp 2198 2266
imp 1130 1056
= 64 132
imp 2269 89
imp 1588 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
imp 1195 1600
imp 1554 2276
imp 2277 89
imp 2275 2278
imp 2279 89
imp 2280 89
imp 2268 2281
imp 2282 89
imp 2283 89
imp 1573 2284
imp 2285 89
+ 767 1
= 2287 51
imp 2288 89
all 2289
imp 2290 89
imp 2291 196
= 272 0
imp 2293 196
v n13
* 5 2295
s 2296
+ 2297 1
= 2298 278
imp 2299 89
all 2300
imp 2301 89
+ 283 2296
= 132 2303
imp 2304 89
all 2305
imp 2306 89
imp 2307 89
imp 2302 2308
imp 2309 89
imp 271 2310
imp 760 2311
all 2312
all 2313
imp 2314 854
imp 2315 89
imp 2316 89
imp 252 2317
imp 2318 89
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
all 2323
imp 2324 89
= 1183 589
imp 2326 89
imp 2325 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
= 237 767
imp 2333 89
all 2334
imp 2335 89
imp 2293 89
* 767 1
= 2338 17
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
imp 2337 2343
imp 2336 2344
imp 2345 89
imp 2332 2346
imp 2347 89
imp 2348 89
imp 2294 2349
imp 2350 89
imp 2351 89
imp 2292 2352
imp 2353 89
imp 2354 89
all 2355
imp 2356 89
imp 2357 1672
all 2358
imp 2286 2359
all 2360
imp 2203 1056
imp 988 2221
all 2363
all 2364
imp 2365 1023
imp 2366 89
imp 2367 89
imp 252 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
imp 2376 1091
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
= 2245 5
imp 2382 89
all 2383
imp 2384 89
imp 2385 89
imp 1101 2386
imp 2244 2387
imp 2388 89
imp 2381 2389
imp 2390 89
imp 2391 89
imp 1059 2392
imp 2393 89
imp 2394 89
imp 2362 2395
imp 2396 89
+ 800 1
= 2398 51
imp 2399 89
all 2400
imp 2401 89
imp 2402 196
v n14
* 5 2404
s 2405
+ 2406 1
= 2407 278
imp 2408 89
all 2409
imp 2410 89
+ 283 2405
= 132 2412
imp 2413 89
all 2414
imp 2415 89
imp 2416 89
imp 2411 2417
imp 2418 89
imp 271 2419
imp 760 2420
all 2421
all 2422
imp 2423 854
imp 2424 89
imp 2425 89
imp 252 2426
imp 2427 89
imp 2428 89
all 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
imp 2434 1647
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
= 237 800
imp 2440 89
all 2441
imp 2442 89
* 800 1
= 2444 17
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
imp 1555 2449
imp 2443 2450
imp 2451 89
imp 2439 2452
imp 2453 89
imp 2454 89
imp 1631 2455
imp 2456 89
imp 2457 89
imp 2403 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
imp 2463 1672
all 2464
imp 2397 2465
all 2466
all 2467
spec 1678 117 2060
spec 2468 5 2469
spec 2361 17 2470
spec 2267 51 2471
imp 196 1130
imp 1431 1702
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
= 1196 51
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
imp 197 2483
imp 1194 2484
imp 2485 89
imp 2478 2486
imp 2487 89
imp 2488 89
imp 2473 2489
imp 2490 89
imp 2491 89
imp 2181 2492
imp 2493 89
imp 2157 2494
imp 1194 2495
imp 1588 1702
imp 2497 89
imp 2498 89
all 2499
imp 2500 89
= 1556 51
imp 2502 89
all 2503
imp 2504 89
imp 2505 89
imp 197 2506
imp 1554 2507
imp 2508 89
imp 2501 2509
imp 2510 89
imp 2511 89
imp 1700 2512
imp 2513 89
imp 2514 89
imp 1573 2515
imp 2516 89
imp 1835 2517
imp 1554 2518
all 2519
spec 1727 117 2060
spec 2520 17 2521
spec 2496 5 2522
= 51 117
imp 2524 89
= 51 1
imp 2526 89
= 237 5
imp 2528 89
all 2529
imp 2530 89
imp 2527 2531
imp 322 2532
spec 215 51 2060
spec 2533 117 2534
= 0 117
imp 2536 89
= 2 132
imp 2538 89
all 2539
imp 2540 89
= 0 1
imp 2542 89
imp 2543 322
imp 102 2544
spec 215 0 2060
spec 2545 117 2546
spec 102 117 2060
mp 2541 2547 2548
refl 0
law 2550
subst 196 0 117 2060 2551
mp 1130 2060 2552
intro 2553
mp 2537 2549 2554
mp 437 2535 2555
refl 51
law 2557
subst 957 51 117 2060 2558
mp 2123 2060 2559
intro 2560
mp 2525 2556 2561
mp 1100 2523 2562
mp 1243 2563 2060
mp 2180 2472 2564
spec 2144 1 2565
mp 1854 2566 2060
mp 957 2060 2567
intro 2568
= 237 1009
imp 2570 89
all 2571
imp 2572 89
+ 1014 51
= 17 2574
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
imp 2573 2579
imp 2580 89
imp 2581 89
imp 1007 2582
imp 2583 89
imp 2584 89
imp 252 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
= 1962 1157
imp 2594 89
all 2595
imp 2596 89
+ 1162 272
= 17 2598
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
imp 2597 2603
imp 2604 89
imp 2605 89
imp 1333 2606
imp 2607 89
imp 2608 89
imp 252 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
imp 2157 1621
imp 2617 2618
= 639 1406
imp 2620 89
all 2621
imp 2622 89
+ 1411 132
= 17 2624
imp 2625 89
all 2626
imp 2627 89
imp 2628 89
imp 2623 2629
imp 2630 89
imp 2631 89
imp 1403 2632
imp 2633 89
imp 2634 89
imp 252 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 2640 89
all 2641
imp 2642 89
imp 1431 109
imp 2643 2644
all 2645
imp 1577 1232
imp 2647 89
imp 2648 89
imp 252 2649
imp 2650 89
imp 2651 89
all 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
imp 1588 109
imp 2657 2658
all 2659
all 2660
spec 1248 117 2060
spec 2661 17 2662
spec 2646 5 2663
spec 2619 51 2664
mp 1243 2665 2060
imp 1135 292
all 2667
all 2668
= 237 1157
imp 2670 89
all 2671
imp 2672 89
+ 1162 51
= 17 2674
imp 2675 89
all 2676
imp 2677 89
imp 2678 89
imp 2673 2679
imp 2680 89
imp 2681 89
imp 2669 2682
imp 2683 89
imp 2684 89
imp 252 2685
imp 2686 89
imp 2687 89
all 2688
imp 2689 89
imp 2690 89
all 2691
imp 2692 89
= 1 132
refl 117
law 2695
subst 2694 117 51 2060 2696
spec 1818 17 2060
subst 2693 51 117 2697 2698
mp 2593 2666 2699
imp 2143 1729
imp 2235 1743
imp 2702 89
imp 2703 89
all 2704
imp 2705 89
imp 1101 2250
imp 2244 2707
imp 2708 89
imp 2706 2709
imp 2710 89
imp 2711 89
imp 1741 2712
imp 2713 89
imp 2714 89
imp 2204 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
imp 2720 1672
all 2721
imp 1128 2722
spec 1771 117 2060
spec 2723 5 2724
= 132 1
= 1124 5
imp 2727 89
all 2728
imp 2729 89
imp 2726 2730
spec 115 117 2060
spec 2731 51 2732
mp 2123 2733 2060
mp 1055 2725 2734
spec 2701 1 2735
mp 1854 2736 2060
subst 109 5 51 2700 2737
mp 957 2060 2738
intro 2739
mp 2124 2569 2740
intro 2741
dne 2742
intro 2743
intro 2744
gen 2745
gen 2746
intro 2747
gen 2748
gen 2749
mp 1861 2122 2750
intro 2751
= 174 640
imp 2753 89
all 2754
imp 2755 89
imp 2756 1788
all 2757
all 2758
s 376
* 2760 5
s 2761
= 237 2762
imp 2763 89
all 2764
imp 2765 89
* 1 2762
+ 2767 51
= 17 2768
imp 2769 89
all 2770
imp 2771 89
imp 2772 89
imp 2766 2773
imp 2774 89
imp 2775 89
imp 2759 2776
imp 2777 89
imp 2778 89
imp 252 2779
imp 2780 89
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
all 2785
imp 2786 89
imp 1818 2787
all 2788
imp 256 1788
all 2790
all 2791
imp 2792 296
imp 2793 89
imp 2794 89
imp 252 2795
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
ind 1818
spec 307 51 2060
mp 2803 2804 2805
imp 870 1788
all 2807
all 2808
imp 2809 973
imp 2810 89
imp 2811 89
imp 252 2812
imp 2813 89
imp 2814 89
all 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
* 51 51
spec 56 51 2060
imp 760 1788
all 2823
all 2824
imp 2825 854
imp 2826 89
imp 2827 89
imp 252 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
imp 2833 89
all 2834
imp 2835 89
* 117 51
s 2837
+ 2838 1
= 2839 879
imp 2840 89
all 2841
imp 2842 89
+ 884 2837
= 17 2844
imp 2845 89
all 2846
imp 2847 89
imp 2848 89
imp 2843 2849
imp 2850 89
imp 2851 89
imp 2809 2852
imp 2853 89
imp 2854 89
imp 252 2855
imp 2856 89
imp 2857 89
all 2858
imp 2859 89
imp 2860 89
all 2861
imp 2862 89
imp 2836 2863
all 2864
spec 907 51 2060
spec 2865 1 2866
spec 2864 51 2867
mp 1818 2868 2060
subst 2820 2821 51 2822 2869
intro 2870
gen 2871
mp 2789 2806 2872
mp 1819 2752 2873
intro 2874
= 5 17
imp 1128 1056
imp 1389 2270
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
imp 1195 1396
imp 1194 2883
imp 2884 89
imp 2882 2885
imp 2886 89
imp 2887 89
imp 2268 2888
imp 2889 89
imp 2890 89
imp 2877 2891
imp 2892 89
= 1 117
imp 1056 2894
imp 2893 2895
imp 1056 2694
imp 1611 2897
all 2898
imp 2397 1730
all 2900
all 2901
spec 1734 117 2060
spec 2902 17 2903
spec 2899 1 2904
spec 2896 5 2905
mp 1764 2906 2060
imp 2893 2877
imp 1611 1573
all 2909
imp 2397 2362
all 2911
all 2912
spec 1122 117 2060
spec 2913 17 2914
spec 2910 1 2915
spec 2908 5 2916
mp 1764 2917 2060
mp 1055 2918 2060
mp 196 2907 2919
mp 2876 2060 2920
intro 2921
gen 2922
mp 1766 2060 2923
intro 2924
dne 2925
intro 2926
gen 2927
intro 2928
gen 2929
gen 2930
mp 1772 2875 2931
intro 2932
= 237 743
imp 2934 89
all 2935
imp 2936 89
+ 748 51
= 17 2938
imp 2939 89
all 2940
imp 2941 89
imp 2942 89
imp 2937 2943
imp 2944 89
imp 2945 89
imp 1900 2946
imp 2947 89
imp 2948 89
imp 252 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
all 2955
imp 2956 89
imp 1543 1647
imp 2958 89
imp 2959 89
all 2960
imp 2961 89
imp 2962 1660
imp 2963 89
imp 2964 89
imp 1512 2965
imp 2966 89
imp 2967 89
imp 1510 2968
imp 2969 89
imp 1182 2269
imp 2970 2971
all 2972
imp 2203 1058
imp 2293 1058
imp 1135 2221
all 2976
all 2977
imp 2978 1171
imp 2979 89
imp 2980 89
imp 252 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
all 2987
imp 2988 89
imp 2989 2327
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
imp 2337 2250
imp 2244 2995
imp 2996 89
imp 2994 2997
imp 2998 89
imp 2999 89
imp 2975 3000
imp 3001 89
imp 3002 89
imp 2974 3003
imp 3004 89
imp 1588 1589
imp 3005 3006
all 3007
all 3008
imp 2291 1058
imp 1135 2311
all 3011
all 3012
imp 3013 1171
imp 3014 89
imp 3015 89
imp 252 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
imp 3024 1185
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
imp 1195 2343
imp 2336 3030
imp 3031 89
imp 3029 3032
imp 3033 89
imp 3034 89
imp 1131 3035
imp 3036 89
imp 3037 89
imp 3010 3038
imp 3039 89
imp 2376 1090
imp 3040 3041
all 3042
all 3043
all 3044
spec 1255 117 2060
spec 3045 17 3046
spec 3009 5 3047
spec 2973 1 3048
spec 1251 51 3049
mp 1118 3050 2060
imp 588 1075
all 3052
all 3053
imp 3054 1807
imp 3055 89
imp 3056 89
imp 252 3057
imp 3058 89
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
all 3063
imp 3064 89
refl 5
law 3066
subst 1729 5 0 2060 3067
spec 307 117 2060
subst 3065 0 5 3068 3069
mp 2957 3051 3070
= 1 238
refl 55
law 3073
subst 3072 55 1 2085 3074
subst 109 55 17 3071 3075
intro 3076
intro 3077
gen 3078
gen 3079
gen 3080
gen 3081
mp 1735 2933 3082
intro 3083
= 237 51
imp 3085 89
all 3086
imp 3087 89
spec 186 51 2060
imp 712 2531
imp 1100 3090
= 237 17
imp 3092 89
all 3093
imp 3094 89
imp 113 2531
imp 3095 3096
all 3097
spec 130 236 2060
spec 3098 17 3099
spec 3091 51 3100
mp 1487 3101 2060
mp 1473 3102 2060
mp 3088 3089 3103
intro 3104
dne 3105
intro 3106
mp 1474 2060 3107
imp 322 2543
spec 194 0 2060
spec 3109 1 3110
imp 1034 322
imp 1283 322
all 3113
spec 1050 17 2060
= 309 236
imp 3116 89
all 3117
imp 3118 89
imp 2531 322
imp 3119 3120
imp 113 322
imp 318 3122
all 3123
spec 130 51 2060
spec 3124 236 3125
spec 3121 17 3126
spec 107 51 2060
mp 3119 3127 3128
mp 1487 3129 2060
mp 570 3115 3130
spec 3114 5 3131
spec 3112 1 3132
mp 865 3133 2060
mp 322 3111 3134
refl 1
law 3136
subst 1672 1 0 2060 3137
mp 2542 3135 3138
intro 3139
mp 196 3140 2060
intro 3141
dne 3142
intro 3143
mp 1700 2060 3144
imp 53 89
imp 865 3146
imp 3147 89
spec 1705 1 2060
mp 865 2060 2060
spec 53 1 2060
mp 53 3150 3151
intro 3152
mp 3148 3149 3153
intro 3154
mp 1707 2060 3155
= 17 51
= 51 17
imp 2531 2527
spec 194 51 2060
spec 3159 17 3160
mp 1487 3161 2060
refl 17
law 3163
subst 2894 17 51 2060 3164
mp 3158 3162 3165
intro 3166
spec 1698 17 2060
mp 1711 3168 2060
mp 3157 3167 3169
intro 3170
intro 3171
intro 3172
mp 1714 3156 3173
intro 3174
mp 1717 3145 3175
intro 3176
mp 1720 3108 3177
intro 3178
intro 3179
intro 3180
gen 3181
gen 3182
gen 3183
mp 1728 3084 3184
intro 3185
spec 1692 1 2060
spec 1691 51 3187
mp 1697 3188 2060
spec 92 1 2060
mp 92 3189 3190
intro 3191
gen 3192
mp 1699 3186 3193
intro 3194
imp 357 1621
imp 126 3196
spec 219 5 2060
spec 3197 1 3198
imp 197 126
imp 1264 3200
spec 1682 5 2060
spec 3201 1 3202
mp 1260 3203 2060
mp 197 3204 2060
mp 113 3199 3205
spec 1682 1 2060
spec 1681 5 3207
mp 361 3208 2060
mp 1820 3209 2060
mp 209 3206 3210
mp 109 2060 3211
intro 3212
subst 109 0 5 3068 2060
intro 3214
= 48 17
imp 3216 89
all 3217
imp 3218 89
spec 1688 5 2060
subst 493 1 0 2060 2060
mp 3219 3220 3221
mp 1056 3215 3222
subst 1672 1 5 3223 3137
mp 109 2060 3224
intro 3225
mp 197 3213 3226
intro 3227
dne 3228
mp 109 2060 3229
intro 3230
subst 1621 0 1 3138 2060
intro 3232
spec 1688 1 2060
subst 361 5 0 2060 2060
mp 1687 3234 3235
mp 196 3233 3236
mp 109 2060 3237
intro 3238
mp 1820 3231 3239
intro 3240
dne 3241
intro 3242
intro 3243
gen 3244
gen 3245
mp 1693 3195 3246
intro 3247
spec 49 1 2060
* 0 5
= 1 3250
refl 48
law 3252
subst 3251 48 5 2060 3253
subst 1621 48 0 3249 3254
mp 1056 2060 3255
intro 3256
gen 3257
mp 1686 2060 3258
intro 3259
dne 3260
intro 3261
gen 3262
mp 1689 3248 3263
intro 3264
+ 153 1
= 3266 17
imp 3267 89
all 3268
imp 3269 89
= 118 153
imp 3271 89
all 3272
imp 3273 89
= 133 151
imp 3275 89
all 3276
imp 3277 89
= 152 5
imp 3279 89
all 3280
imp 3281 89
imp 3282 712
imp 3278 3283
= 1124 17
imp 3285 89
all 3286
imp 3287 89
imp 113 2730
imp 3288 3289
all 3290
spec 130 17 2060
spec 3291 70 3292
spec 3284 5 3293
* 132 5
= 133 3295
imp 3296 89
all 3297
imp 3298 89
imp 322 3299
spec 352 17 2060
spec 3300 1 3301
spec 2545 1 2546
spec 102 1 2060
mp 102 3303 3304
subst 196 0 1 2060 2551
mp 196 2060 3306
intro 3307
mp 2543 3305 3308
mp 322 3302 3309
mp 3274 3294 3310
= 153 1
imp 3312 3282
spec 115 70 2060
spec 3313 5 3314
mp 1257 3315 2060
mp 3270 3311 3316
intro 3317
* 17 0
mul0 17
law 3320
= 153 331
refl 70
law 3323
subst 3322 1 0 2060 3324
subst 3312 3319 0 3321 3325
= 1 153
subst 3327 70 5 2060 3324
subst 1621 70 0 3326 3328
mp 1056 2060 3329
intro 3330
mp 197 3318 3331
mp 122 2060 3332
intro 3333
gen 3334
mp 1259 2060 3335
intro 3336
dne 3337
intro 3338
intro 3339
gen 3340
gen 3341
mp 1683 3265 3342
intro 3343
imp 2293 1056
= 1035 589
imp 3346 89
imp 2376 3347
imp 3348 89
imp 3349 89
all 3350
imp 3351 89
= 2245 117
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
imp 2337 3357
imp 2244 3358
imp 3359 89
imp 3352 3360
imp 3361 89
imp 3362 89
imp 3345 3363
imp 3364 89
imp 3365 89
imp 2362 3366
imp 3367 89
imp 2203 1511
imp 2293 1511
= 174 1136
imp 3371 89
all 3372
imp 3373 89
imp 3374 2221
all 3375
all 3376
s 767
* 3378 5
s 3379
= 742 3380
imp 3381 89
all 3382
imp 3383 89
* 1 3380
+ 3385 117
= 17 3386
imp 3387 89
all 3388
imp 3389 89
imp 3390 89
imp 3384 3391
imp 3392 89
imp 3393 89
imp 3377 3394
imp 3395 89
imp 3396 89
imp 252 3397
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
= 64 589
imp 3406 89
imp 3405 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
imp 2337 2386
imp 2244 3413
imp 3414 89
imp 3412 3415
imp 3416 89
imp 3417 89
imp 3370 3418
imp 3419 89
imp 3420 89
imp 3369 3421
imp 3422 89
imp 3423 1621
imp 3368 3424
= 589 0
imp 3426 1058
* 1 132
= 3428 596
imp 3429 89
imp 3024 3430
imp 3431 89
imp 3432 89
all 3433
imp 3434 89
imp 3426 89
= 2338 132
imp 3437 89
all 3438
imp 3439 89
imp 3440 89
imp 3436 3441
imp 2336 3442
imp 3443 89
imp 3435 3444
imp 3445 89
imp 3446 89
imp 3427 3447
imp 3448 89
imp 3449 89
imp 3010 3450
imp 3451 89
imp 2291 1056
imp 3426 1056
imp 988 2311
all 3455
all 3456
imp 3457 1023
imp 3458 89
imp 3459 89
imp 252 3460
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
= 64 596
imp 3469 89
imp 3468 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
= 2338 5
imp 3476 89
all 3477
imp 3478 89
imp 3479 89
imp 3436 3480
imp 2336 3481
imp 3482 89
imp 3475 3483
imp 3484 89
imp 3485 89
imp 3454 3486
imp 3487 89
imp 3488 89
imp 3453 3489
imp 3490 89
= 117 1
imp 3491 3492
imp 3452 3493
all 3494
imp 2402 1130
= 596 0
imp 3497 1130
imp 1400 2420
all 3499
all 3500
imp 3501 1420
imp 3502 89
imp 3503 89
imp 252 3504
imp 3505 89
imp 3506 89
all 3507
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
= 1035 767
imp 3513 89
imp 3512 3514
imp 3515 89
imp 3516 89
all 3517
imp 3518 89
imp 3497 89
= 2444 117
imp 3521 89
all 3522
imp 3523 89
imp 3524 89
imp 3520 3525
imp 2443 3526
imp 3527 89
imp 3519 3528
imp 3529 89
imp 3530 89
imp 3498 3531
imp 3532 89
imp 3533 89
imp 3496 3534
imp 3535 89
imp 2402 1056
imp 3497 1056
imp 988 2420
all 3539
all 3540
imp 3541 1023
imp 3542 89
imp 3543 89
imp 252 3544
imp 3545 89
imp 3546 89
all 3547
imp 3548 89
imp 3549 89
all 3550
imp 3551 89
= 64 767
imp 3553 89
imp 3552 3554
imp 3555 89
imp 3556 89
all 3557
imp 3558 89
= 2444 5
imp 3560 89
all 3561
imp 3562 89
imp 3563 89
imp 3520 3564
imp 2443 3565
imp 3566 89
imp 3559 3567
imp 3568 89
imp 3569 89
imp 3538 3570
imp 3571 89
imp 3572 89
imp 3537 3573
imp 3574 89
imp 3575 1621
imp 3536 3576
all 3577
all 3578
+ 1136 1
= 3580 51
imp 3581 89
all 3582
imp 3583 89
imp 3584 1130
= 767 0
imp 3586 1130
v n15
* 5 3588
s 3589
+ 3590 1
= 3591 278
imp 3592 89
all 3593
imp 3594 89
+ 283 3589
= 132 3596
imp 3597 89
all 3598
imp 3599 89
imp 3600 89
imp 3595 3601
imp 3602 89
imp 271 3603
imp 1400 3604
all 3605
all 3606
imp 3607 1420
imp 3608 89
imp 3609 89
imp 252 3610
imp 3611 89
imp 3612 89
all 3613
imp 3614 89
imp 3615 89
all 3616
imp 3617 89
= 1035 800
imp 3619 89
imp 3618 3620
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
= 237 1136
imp 3626 89
all 3627
imp 3628 89
imp 3586 89
* 1136 1
= 3631 117
imp 3632 89
all 3633
imp 3634 89
imp 3635 89
imp 3630 3636
imp 3629 3637
imp 3638 89
imp 3625 3639
imp 3640 89
imp 3641 89
imp 3587 3642
imp 3643 89
imp 3644 89
imp 3585 3645
imp 3646 89
imp 3584 1056
imp 3586 1056
imp 988 3604
all 3650
all 3651
imp 3652 1023
imp 3653 89
imp 3654 89
imp 252 3655
imp 3656 89
imp 3657 89
all 3658
imp 3659 89
imp 3660 89
all 3661
imp 3662 89
= 64 800
imp 3664 89
imp 3663 3665
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
= 3631 5
imp 3671 89
all 3672
imp 3673 89
imp 3674 89
imp 3630 3675
imp 3629 3676
imp 3677 89
imp 3670 3678
imp 3679 89
imp 3680 89
imp 3649 3681
imp 3682 89
imp 3683 89
imp 3648 3684
imp 3685 89
imp 3686 1621
imp 3647 3687
all 3688
all 3689
all 3690
+ 1513 1
= 3692 51
imp 3693 89
all 3694
imp 3695 89
imp 3696 1130
v n16
* 5 3698
s 3699
+ 3700 1
= 3701 278
imp 3702 89
all 3703
imp 3704 89
+ 283 3699
= 132 3706
imp 3707 89
all 3708
imp 3709 89
imp 3710 89
imp 3705 3711
imp 3712 89
imp 271 3713
imp 1400 3714
all 3715
all 3716
imp 3717 1420
imp 3718 89
imp 3719 89
imp 252 3720
imp 3721 89
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
imp 3728 1545
imp 3729 89
imp 3730 89
all 3731
imp 3732 89
= 237 1513
imp 3734 89
all 3735
imp 3736 89
* 1513 1
= 3738 117
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
imp 1555 3743
imp 3737 3744
imp 3745 89
imp 3733 3746
imp 3747 89
imp 3748 89
imp 1512 3749
imp 3750 89
imp 3751 89
imp 3697 3752
imp 3753 89
imp 3696 1056
imp 988 3714
all 3756
all 3757
imp 3758 1023
imp 3759 89
imp 3760 89
imp 252 3761
imp 3762 89
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
imp 3769 1590
imp 3770 89
imp 3771 89
all 3772
imp 3773 89
= 3738 5
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
imp 1555 3779
imp 3737 3780
imp 3781 89
imp 3774 3782
imp 3783 89
imp 3784 89
imp 1574 3785
imp 3786 89
imp 3787 89
imp 3755 3788
imp 3789 89
imp 3790 1621
imp 3754 3791
all 3792
all 3793
all 3794
all 3795
spec 1628 272 2060
spec 3796 132 3797
spec 3691 1 3798
spec 3579 5 3799
spec 3495 117 3800
spec 3425 17 3801
mp 1668 3802 2060
mp 1572 3803 2060
mp 2876 2060 3804
intro 3805
gen 3806
mp 1670 2060 3807
intro 3808
dne 3809
intro 3810
gen 3811
intro 3812
gen 3813
gen 3814
gen 3815
gen 3816
mp 1679 3344 3817
intro 3818
imp 1543 89
all 3820
imp 2235 89
all 3822
imp 3823 89
spec 912 272 2060
spec 3824 117 3825
spec 203 1 2060
= 3428 589
imp 3828 89
imp 3405 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
= 2245 132
imp 3835 89
all 3836
imp 3837 89
imp 3838 89
imp 2337 3839
imp 2244 3840
imp 3841 89
imp 3834 3842
imp 3843 89
imp 3844 89
imp 3370 3845
imp 3846 89
imp 3847 89
imp 3369 3848
imp 3849 89
imp 2291 2293
imp 3426 2293
= 174 1513
imp 3853 89
all 3854
imp 3855 89
imp 3856 2311
all 3857
all 3858
s 800
* 3860 5
s 3861
= 742 3862
imp 3863 89
all 3864
imp 3865 89
* 1 3862
+ 3867 117
= 17 3868
imp 3869 89
all 3870
imp 3871 89
imp 3872 89
imp 3866 3873
imp 3874 89
imp 3875 89
imp 3859 3876
imp 3877 89
imp 3878 89
imp 252 3879
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
imp 3884 89
all 3885
imp 3886 89
* 1 272
= 3888 596
imp 3889 89
imp 3887 3890
imp 3891 89
imp 3892 89
all 3893
imp 3894 89
= 2338 272
imp 3896 89
all 3897
imp 3898 89
imp 3899 89
imp 3436 3900
imp 2336 3901
imp 3902 89
imp 3895 3903
imp 3904 89
imp 3905 89
imp 3852 3906
imp 3907 89
imp 3908 89
imp 3851 3909
imp 3910 89
imp 3405 322
imp 3911 3912
imp 2402 3426
imp 3497 3426
= 174 2205
imp 3916 89
all 3917
imp 3918 89
imp 3919 2420
all 3920
all 3921
s 1136
* 3923 5
s 3924
= 742 3925
imp 3926 89
all 3927
imp 3928 89
* 1 3925
+ 3930 117
= 17 3931
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
imp 3929 3936
imp 3937 89
imp 3938 89
imp 3922 3939
imp 3940 89
imp 3941 89
imp 252 3942
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
= 1183 767
imp 3951 89
imp 3950 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
imp 3520 2449
imp 2443 3958
imp 3959 89
imp 3957 3960
imp 3961 89
imp 3962 89
imp 3915 3963
imp 3964 89
imp 3965 89
imp 3914 3966
imp 3967 89
imp 3887 322
imp 3968 3969
all 3970
imp 3584 1058
imp 3586 1058
imp 1135 3604
all 3974
all 3975
imp 3976 1171
imp 3977 89
imp 3978 89
imp 252 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
all 3985
imp 3986 89
= 1183 800
imp 3988 89
imp 3987 3989
imp 3990 89
imp 3991 89
all 3992
imp 3993 89
= 3631 17
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
imp 3630 3999
imp 3629 4000
imp 4001 89
imp 3994 4002
imp 4003 89
imp 4004 89
imp 3973 4005
imp 4006 89
imp 4007 89
imp 3972 4008
imp 4009 89
imp 3552 322
imp 4010 4011
all 4012
all 4013
imp 3696 1058
imp 1135 3714
all 4016
all 4017
imp 4018 1171
imp 4019 89
imp 4020 89
imp 252 4021
imp 4022 89
imp 4023 89
all 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
imp 4029 1185
imp 4030 89
imp 4031 89
all 4032
imp 4033 89
= 3738 17
imp 4035 89
all 4036
imp 4037 89
imp 4038 89
imp 1195 4039
imp 3737 4040
imp 4041 89
imp 4034 4042
imp 4043 89
imp 4044 89
imp 1131 4045
imp 4046 89
imp 4047 89
imp 4015 4048
imp 4049 89
imp 3663 322
imp 4050 4051
all 4052
all 4053
all 4054
spec 1218 589 2060
spec 4055 272 4056
spec 4014 132 4057
spec 3971 117 4058
spec 3913 1 4059
mp 3850 4060 2060
mp 1543 4061 2060
mp 322 3111 4062
mp 2542 4063 3138
intro 4064
mp 197 3827 4065
= 132 17
* 132 198
= 4068 225
* 272 198
* 117 198
= 4070 4071
= 272 117
imp 4072 4073
* 589 198
= 4075 226
= 589 5
imp 4076 4077
all 4078
spec 234 132 2060
spec 4079 17 4080
spec 4074 1 4081
= 1196 331
* 272 17
= 4084 1
* 5 132
* 17 272
= 4087 1
= 596 1
* 5 17
= 1 426
= 331 1035
spec 66 17 2060
spec 4092 5 4093
refl 69
law 4095
subst 4091 69 4090 4094 4096
* 17 117
= 1 4098
imp 2978 1346
imp 4100 89
imp 4101 89
imp 252 4102
imp 4103 89
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 2291 1130
imp 3426 1130
imp 1400 2311
all 4113
all 4114
imp 4115 1420
imp 4116 89
imp 4117 89
imp 252 4118
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
imp 4123 89
all 4124
imp 4125 89
= 1035 596
imp 4127 89
imp 4126 4128
imp 4129 89
imp 4130 89
all 4131
imp 4132 89
= 2338 117
imp 4134 89
all 4135
imp 4136 89
imp 4137 89
imp 3436 4138
imp 2336 4139
imp 4140 89
imp 4133 4141
imp 4142 89
imp 4143 89
imp 4112 4144
imp 4145 89
imp 4146 89
imp 4111 4147
imp 4148 89
imp 2402 1511
imp 3497 1511
imp 3374 2420
all 4152
all 4153
imp 4154 3394
imp 4155 89
imp 4156 89
imp 252 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
= 3428 767
imp 4166 89
imp 4165 4167
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
= 2444 132
imp 4173 89
all 4174
imp 4175 89
imp 4176 89
imp 3520 4177
imp 2443 4178
imp 4179 89
imp 4172 4180
imp 4181 89
imp 4182 89
imp 4151 4183
imp 4184 89
imp 4185 89
imp 4150 4186
imp 4187 89
imp 4126 4127
imp 4188 4189
imp 3584 2293
imp 3586 2293
imp 3856 3604
all 4193
all 4194
imp 4195 3876
imp 4196 89
imp 4197 89
imp 252 4198
imp 4199 89
imp 4200 89
all 4201
imp 4202 89
imp 4203 89
all 4204
imp 4205 89
imp 4206 3989
imp 4207 89
imp 4208 89
all 4209
imp 4210 89
imp 4211 4002
imp 4212 89
imp 4213 89
imp 4192 4214
imp 4215 89
imp 4216 89
imp 4191 4217
imp 4218 89
imp 4165 3553
imp 4219 4220
all 4221
= 800 0
imp 4223 1058
= 1183 1136
imp 4225 89
imp 4029 4226
imp 4227 89
imp 4228 89
all 4229
imp 4230 89
imp 4223 89
imp 4232 4039
imp 3737 4233
imp 4234 89
imp 4231 4235
imp 4236 89
imp 4237 89
imp 4224 4238
imp 4239 89
imp 4240 89
imp 4015 4241
imp 4242 89
imp 3663 3664
imp 4243 4244
all 4245
all 4246
+ 2205 1
= 4248 51
imp 4249 89
all 4250
imp 4251 89
imp 4252 1058
v n17
* 5 4254
s 4255
+ 4256 1
= 4257 278
imp 4258 89
all 4259
imp 4260 89
+ 283 4255
= 132 4262
imp 4263 89
all 4264
imp 4265 89
imp 4266 89
imp 4261 4267
imp 4268 89
imp 271 4269
imp 1135 4270
all 4271
all 4272
imp 4273 1171
imp 4274 89
imp 4275 89
imp 252 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 4284 1185
imp 4285 89
imp 4286 89
all 4287
imp 4288 89
= 237 2205
imp 4290 89
all 4291
imp 4292 89
* 2205 1
= 4294 17
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
imp 1195 4299
imp 4293 4300
imp 4301 89
imp 4289 4302
imp 4303 89
imp 4304 89
imp 1131 4305
imp 4306 89
imp 4307 89
imp 4253 4308
imp 4309 89
imp 3769 1090
imp 4310 4311
all 4312
all 4313
all 4314
spec 1255 596 2060
spec 4315 589 4316
spec 4247 117 4317
spec 4222 17 4318
spec 4190 5 4319
mp 4149 4320 2060
imp 588 2311
all 4322
all 4323
= 1962 1793
imp 4325 89
all 4326
imp 4327 89
+ 1798 272
= 17 4329
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
imp 4328 4334
imp 4335 89
imp 4336 89
imp 4324 4337
imp 4338 89
imp 4339 89
imp 252 4340
imp 4341 89
imp 4342 89
all 4343
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
* 1 589
= 4349 767
imp 4350 89
imp 3950 4351
imp 4352 89
imp 4353 89
all 4354
imp 4355 89
= 2444 589
imp 4357 89
all 4358
imp 4359 89
imp 4360 89
imp 3520 4361
imp 2443 4362
imp 4363 89
imp 4356 4364
imp 4365 89
imp 4366 89
imp 3915 4367
imp 4368 89
imp 4369 89
imp 3914 4370
imp 4371 89
imp 4165 3554
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
imp 4377 3567
imp 4378 89
imp 4379 89
imp 4151 4380
imp 4381 89
imp 4382 89
imp 4150 4383
imp 4384 89
= 589 132
imp 4385 4386
imp 4372 4387
imp 3584 3497
imp 3586 3497
= 174 2295
imp 4391 89
all 4392
imp 4393 89
imp 4394 3604
all 4395
all 4396
s 1513
* 4398 5
s 4399
= 742 4400
imp 4401 89
all 4402
imp 4403 89
* 1 4400
+ 4405 117
= 17 4406
imp 4407 89
all 4408
imp 4409 89
imp 4410 89
imp 4404 4411
imp 4412 89
imp 4413 89
imp 4397 4414
imp 4415 89
imp 4416 89
imp 252 4417
imp 4418 89
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
all 4423
imp 4424 89
* 1 596
= 4426 800
imp 4427 89
imp 4425 4428
imp 4429 89
imp 4430 89
all 4431
imp 4432 89
= 3631 596
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
imp 3630 4438
imp 3629 4439
imp 4440 89
imp 4433 4441
imp 4442 89
imp 4443 89
imp 4390 4444
imp 4445 89
imp 4446 89
imp 4389 4447
imp 4448 89
= 596 5
imp 3686 4450
imp 4449 4451
all 4452
imp 3696 3586
imp 4223 3586
= 174 2404
imp 4456 89
all 4457
imp 4458 89
imp 4459 3714
all 4460
all 4461
s 2205
* 4463 5
s 4464
= 742 4465
imp 4466 89
all 4467
imp 4468 89
* 1 4465
+ 4470 117
= 17 4471
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
imp 4469 4476
imp 4477 89
imp 4478 89
imp 4462 4479
imp 4480 89
imp 4481 89
imp 252 4482
imp 4483 89
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
= 1035 1136
imp 4491 89
imp 4490 4492
imp 4493 89
imp 4494 89
all 4495
imp 4496 89
imp 4232 3743
imp 3737 4498
imp 4499 89
imp 4497 4500
imp 4501 89
imp 4502 89
imp 4455 4503
imp 4504 89
imp 4505 89
imp 4454 4506
imp 4507 89
imp 4223 1056
= 64 1136
imp 4510 89
imp 3769 4511
imp 4512 89
imp 4513 89
all 4514
imp 4515 89
imp 4232 3779
imp 3737 4517
imp 4518 89
imp 4516 4519
imp 4520 89
imp 4521 89
imp 4509 4522
imp 4523 89
imp 4524 89
imp 3755 4525
imp 4526 89
= 767 5
imp 4527 4528
imp 4508 4529
all 4530
all 4531
imp 4252 1130
= 1136 0
imp 4534 1130
imp 1400 4270
all 4536
all 4537
imp 4538 1420
imp 4539 89
imp 4540 89
imp 252 4541
imp 4542 89
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
all 4547
imp 4548 89
= 1035 1513
imp 4550 89
imp 4549 4551
imp 4552 89
imp 4553 89
all 4554
imp 4555 89
imp 4534 89
= 4294 117
imp 4558 89
all 4559
imp 4560 89
imp 4561 89
imp 4557 4562
imp 4293 4563
imp 4564 89
imp 4556 4565
imp 4566 89
imp 4567 89
imp 4535 4568
imp 4569 89
imp 4570 89
imp 4533 4571
imp 4572 89
imp 4252 1056
imp 4534 1056
imp 988 4270
all 4576
all 4577
imp 4578 1023
imp 4579 89
imp 4580 89
imp 252 4581
imp 4582 89
imp 4583 89
all 4584
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
= 64 1513
imp 4590 89
imp 4589 4591
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
= 4294 5
imp 4597 89
all 4598
imp 4599 89
imp 4600 89
imp 4557 4601
imp 4293 4602
imp 4603 89
imp 4596 4604
imp 4605 89
imp 4606 89
imp 4575 4607
imp 4608 89
imp 4609 89
imp 4574 4610
imp 4611 89
imp 4612 1612
imp 4573 4613
all 4614
all 4615
all 4616
+ 2295 1
= 4618 51
imp 4619 89
all 4620
imp 4621 89
imp 4622 1130
v n18
* 5 4624
s 4625
+ 4626 1
= 4627 278
imp 4628 89
all 4629
imp 4630 89
+ 283 4625
= 132 4632
imp 4633 89
all 4634
imp 4635 89
imp 4636 89
imp 4631 4637
imp 4638 89
imp 271 4639
imp 1400 4640
all 4641
all 4642
imp 4643 1420
imp 4644 89
imp 4645 89
imp 252 4646
imp 4647 89
imp 4648 89
all 4649
imp 4650 89
imp 4651 89
all 4652
imp 4653 89
imp 4654 1545
imp 4655 89
imp 4656 89
all 4657
imp 4658 89
= 237 2295
imp 4660 89
all 4661
imp 4662 89
* 2295 1
= 4664 117
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
imp 1555 4669
imp 4663 4670
imp 4671 89
imp 4659 4672
imp 4673 89
imp 4674 89
imp 1512 4675
imp 4676 89
imp 4677 89
imp 4623 4678
imp 4679 89
imp 4622 1056
imp 988 4640
all 4682
all 4683
imp 4684 1023
imp 4685 89
imp 4686 89
imp 252 4687
imp 4688 89
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
all 4693
imp 4694 89
imp 4695 1590
imp 4696 89
imp 4697 89
all 4698
imp 4699 89
= 4664 5
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
imp 1555 4705
imp 4663 4706
imp 4707 89
imp 4700 4708
imp 4709 89
imp 4710 89
imp 1574 4711
imp 4712 89
imp 4713 89
imp 4681 4714
imp 4715 89
imp 4716 1612
imp 4680 4717
all 4718
all 4719
all 4720
all 4721
spec 1619 596 2060
spec 4722 589 4723
spec 4617 272 4724
spec 4532 132 4725
spec 4453 117 4726
spec 4388 17 4727
mp 3911 4728 2060
mp 4149 4729 2060
subst 4348 272 117 4730 2060
mp 4110 4321 4731
refl 4090
law 4733
subst 4099 4090 589 4732 4734
subst 4089 4090 69 4097 4735
= 639 3380
imp 4737 89
all 4738
imp 4739 89
+ 3385 132
= 17 4741
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
imp 4740 4746
imp 4747 89
imp 4748 89
imp 3377 4749
imp 4750 89
imp 4751 89
imp 252 4752
imp 4753 89
imp 4754 89
all 4755
imp 4756 89
imp 4757 89
all 4758
imp 4759 89
imp 3887 3889
imp 4372 4761
imp 4425 3989
imp 4763 89
imp 4764 89
all 4765
imp 4766 89
imp 4767 4002
imp 4768 89
imp 4769 89
imp 4390 4770
imp 4771 89
imp 4772 89
imp 4389 4773
imp 4774 89
imp 3950 3553
imp 4775 4776
all 4777
spec 4247 272 4317
spec 4778 132 4779
spec 4762 5 4780
mp 3911 4781 2060
mp 4760 4782 2060
subst 4088 589 69 4736 4783
= 1196 3888
spec 66 132 2060
spec 4785 5 4786
subst 4085 4086 69 4784 4787
subst 4083 5 198 2060 4788
mp 4069 4082 4789
mp 4067 2060 4790
intro 4791
gen 4792
mp 201 4066 4793
intro 4794
dne 4795
mp 1612 2060 4796
intro 4797
gen 4798
mp 3821 3826 4799
intro 4800
dne 4801
intro 4802
intro 4803
gen 4804
gen 4805
gen 4806
gen 4807
gen 4808
gen 4809
mp 1629 3819 4810
intro 4811
imp 1509 89
= 25 132
imp 4814 89
all 4815
imp 4816 89
= 8 272
imp 4818 89
all 4819
imp 4820 89
imp 4821 2726
imp 2730 4822
spec 219 117 2060
spec 4823 5 4824
= 59 589
imp 4826 89
all 4827
imp 4828 89
imp 1543 4829
all 4830
imp 4831 1437
imp 1437 4831
imp 4833 89
imp 4832 4834
all 3006
imp 2989 3406
all 4837
= 59 596
imp 4839 89
all 4840
imp 4841 89
imp 3405 4842
all 4843
= 1124 117
imp 4845 89
all 4846
imp 4847 89
imp 4844 4848
imp 4848 4844
imp 4850 89
imp 4849 4851
imp 4852 89
imp 2386 4853
imp 4838 4854
imp 2337 4855
imp 2244 4856
imp 3468 3469
all 4858
= 59 767
imp 4860 89
all 4861
imp 4862 89
imp 3887 4863
all 4864
= 1505 17
imp 4866 89
all 4867
imp 4868 89
imp 4865 4869
imp 4869 4865
imp 4871 89
imp 4870 4872
imp 4873 89
imp 3480 4874
imp 4859 4875
imp 3436 4876
imp 2336 4877
all 4878
imp 3552 1090
all 4880
imp 3950 574
all 4882
= 2199 17
imp 4884 89
all 4885
imp 4886 89
imp 4883 4887
imp 4887 4883
imp 4889 89
imp 4888 4890
imp 4891 89
imp 3564 4892
imp 4881 4893
imp 1101 4894
imp 2443 4895
all 4896
all 4897
imp 3663 1090
all 4899
imp 3618 574
all 4901
imp 4902 1437
imp 1437 4902
imp 4904 89
imp 4903 4905
imp 4906 89
imp 3675 4907
imp 4900 4908
imp 1101 4909
imp 3629 4910
all 4911
all 4912
all 4913
spec 1450 272 2060
spec 4914 117 4915
spec 4898 132 4916
spec 4879 5 4917
spec 4857 1 4918
= 2199 5
imp 4920 89
all 4921
imp 4922 89
imp 4923 89
= 7 596
imp 4925 89
all 4926
imp 4927 89
imp 4924 4928
spec 636 272 2060
spec 4929 51 4930
mp 4813 4931 2060
mp 1554 4919 4932
mp 1555 4933 2060
imp 2989 3407
imp 4935 89
imp 4936 89
all 4937
imp 4938 89
imp 4939 3415
imp 4940 89
imp 4941 89
imp 2975 4942
imp 4943 89
imp 4944 89
imp 2974 4945
imp 4946 89
imp 4947 4838
imp 3491 4859
all 4949
imp 3552 1091
imp 4951 89
imp 4952 89
all 4953
imp 4954 89
imp 1101 3564
imp 2443 4956
imp 4957 89
imp 4955 4958
imp 4959 89
imp 4960 89
imp 1059 4961
imp 4962 89
imp 4963 89
imp 3537 4964
imp 4965 89
imp 4966 4881
all 4967
all 4968
spec 1456 272 2060
spec 4969 132 4970
spec 4950 5 4971
spec 4948 1 4972
mp 1611 4973 2060
mp 4836 4934 4974
imp 4947 3414
imp 3491 3482
all 4977
imp 4966 4957
all 4979
all 4980
spec 1461 272 2060
spec 4981 132 4982
spec 4978 5 4983
spec 4976 1 4984
mp 1611 4985 2060
mp 1554 4986 4932
mp 1555 4987 2060
mp 1600 4975 4988
mp 4832 2060 2060
intro 4990
intro 4991
mp 4835 4989 4992
intro 4993
dne 4994
imp 3423 4844
imp 3468 4863
all 4997
imp 3491 4998
all 4999
imp 3552 574
all 5001
imp 4966 5002
all 5003
all 5004
spec 1468 272 2060
spec 5005 132 5006
spec 5000 117 5007
spec 4996 17 5008
mp 1572 5009 2060
mp 4831 4995 5010
mp 1437 4825 5011
imp 1588 4829
all 5013
imp 5014 4817
imp 4817 5014
imp 5016 89
imp 5015 5017
imp 1543 1544
all 5019
imp 3405 3406
all 5021
imp 2989 4842
all 5023
= 118 272
imp 5025 89
all 5026
imp 5027 89
imp 5024 5028
imp 5028 5024
imp 5030 89
imp 5029 5031
imp 5032 89
imp 2386 5033
imp 5022 5034
imp 2337 5035
imp 2244 5036
imp 4126 4863
all 5038
imp 5039 1437
imp 1437 5039
imp 5041 89
imp 5040 5042
imp 5043 89
imp 3480 5044
imp 4859 5045
imp 3436 5046
imp 2336 5047
all 5048
imp 4165 574
all 5050
imp 5051 3288
imp 3288 5051
imp 5053 89
imp 5052 5054
imp 5055 89
imp 3564 5056
imp 4881 5057
imp 1101 5058
imp 2443 5059
all 5060
all 5061
spec 4914 5 4915
spec 5062 132 5063
spec 5049 117 5064
spec 5037 17 5065
mp 1554 5066 4932
mp 1555 5067 2060
imp 3423 5022
spec 4950 117 4971
spec 5069 17 5070
mp 1572 5071 2060
mp 5020 5068 5072
imp 3423 3414
spec 4978 117 4983
spec 5074 17 5075
mp 1572 5076 2060
mp 1554 5077 4932
mp 1555 5078 2060
mp 1561 5073 5079
mp 5015 2060 2060
intro 5081
intro 5082
mp 5018 5080 5083
intro 5084
dne 5085
imp 4947 5024
spec 5000 5 5007
spec 5087 1 5088
mp 1611 5089 2060
mp 5014 5086 5090
mp 4817 5012 5091
mp 1612 2060 5092
intro 5093
imp 1588 1478
imp 5095 89
imp 5096 89
all 5097
imp 5098 89
imp 1488 1600
imp 1554 5100
imp 5101 89
imp 5099 5102
imp 5103 89
imp 5104 89
imp 1476 5105
imp 5106 89
imp 5107 89
imp 1573 5108
imp 5109 89
imp 1475 1058
imp 2989 1478
imp 5112 89
imp 5113 89
all 5114
imp 5115 89
imp 1488 2386
imp 2244 5117
imp 5118 89
imp 5116 5119
imp 5120 89
imp 5121 89
imp 5111 5122
imp 5123 89
imp 5124 89
imp 2974 5125
imp 5126 89
imp 5127 1058
imp 3468 1478
imp 5129 89
imp 5130 89
all 5131
imp 5132 89
imp 1488 3480
imp 2336 5134
imp 5135 89
imp 5133 5136
imp 5137 89
imp 5138 89
imp 1476 5139
imp 5140 89
imp 5141 89
imp 3453 5142
imp 5143 89
imp 5144 1056
all 5145
spec 1503 272 2060
spec 5146 5 5147
spec 5128 1 5148
imp 196 1058
= 1183 5
imp 5151 89
imp 2989 5152
imp 5153 89
imp 5154 89
all 5155
imp 5156 89
imp 197 2250
imp 2244 5158
imp 5159 89
imp 5157 5160
imp 5161 89
imp 5162 89
imp 5150 5163
imp 5164 89
imp 5165 89
imp 2974 5166
imp 5167 89
subst 5168 132 0 2060 2060
mp 5110 5149 5169
subst 1729 5 0 5170 3067
imp 1475 1130
= 1035 0
imp 5173 89
imp 1543 5174
imp 5175 89
imp 5176 89
all 5177
imp 5178 89
imp 1488 1561
imp 1554 5180
imp 5181 89
imp 5179 5182
imp 5183 89
imp 5184 89
imp 5172 5185
imp 5186 89
imp 5187 89
imp 1510 5188
imp 5189 89
imp 1475 1511
imp 3405 1478
imp 5192 89
imp 5193 89
all 5194
imp 5195 89
imp 5196 5119
imp 5197 89
imp 5198 89
imp 5191 5199
imp 5200 89
imp 5201 89
imp 3369 5202
imp 5203 89
imp 5204 1511
spec 5146 117 5147
spec 5205 17 5206
imp 196 1511
= 3428 5
imp 5209 89
imp 3405 5210
imp 5211 89
imp 5212 89
all 5213
imp 5214 89
imp 197 3839
imp 2244 5216
imp 5217 89
imp 5215 5218
imp 5219 89
imp 5220 89
imp 5208 5221
imp 5222 89
imp 5223 89
imp 3369 5224
imp 5225 89
subst 5226 132 0 2060 2060
mp 5190 5207 5227
subst 2726 0 5 5171 5228
mp 1612 2060 5229
intro 5230
mp 1555 5094 5231
intro 5232
dne 5233
mp 1612 2060 5234
intro 5235
imp 4947 2974
imp 3491 3453
all 5238
imp 4966 3537
all 5240
all 5241
spec 1122 272 2060
spec 5242 132 5243
spec 5239 5 5244
spec 5237 1 5245
mp 1611 5246 2060
mp 1509 5247 2060
subst 1729 5 0 5248 3067
imp 3423 3369
spec 5239 117 5244
spec 5250 17 5251
mp 1572 5252 2060
mp 1509 5253 2060
subst 2726 0 5 5249 5254
mp 1612 2060 5255
intro 5256
mp 4813 5236 5257
intro 5258
dne 5259
intro 5260
intro 5261
gen 5262
gen 5263
gen 5264
gen 5265
gen 5266
gen 5267
mp 1620 4812 5268
intro 5269
mp 1475 2060 2551
intro 5271
mp 1491 2060 2060
intro 5273
intro 5274
mp 1493 2060 5275
intro 5276
dne 5277
mp 1491 5272 5278
intro 5279
mp 1483 2060 2060
intro 5281
intro 5282
mp 1493 2060 5283
intro 5284
dne 5285
mp 1483 5280 5286
intro 5287
mp 1494 2060 2060
intro 5289
intro 5290
mp 1496 2060 5291
intro 5292
dne 5293
mp 1494 5288 5294
intro 5295
mp 1476 2060 2060
intro 5297
intro 5298
mp 1496 2060 5299
intro 5300
dne 5301
mp 1476 5296 5302
intro 5303
mp 1497 2060 2060
intro 5305
intro 5306
mp 1499 2060 5307
intro 5308
dne 5309
mp 1497 5304 5310
intro 5311
mp 1474 2060 2060
intro 5313
intro 5314
mp 1499 2060 5315
intro 5316
dne 5317
mp 1474 5312 5318
intro 5319
mp 1500 5320 2060
intro 5321
gen 5322
gen 5323
gen 5324
mp 1504 5270 5325
intro 5326
spec 572 5 2060
imp 1182 1184
imp 1572 5329
imp 3405 2327
imp 5331 89
imp 5332 89
all 5333
imp 5334 89
imp 5335 2997
imp 5336 89
imp 5337 89
imp 3370 5338
imp 5339 89
imp 5340 89
imp 3369 5341
imp 5342 89
imp 1543 1589
imp 5343 5344
all 5345
= 1183 596
imp 5347 89
imp 3024 5348
imp 5349 89
imp 5350 89
all 5351
imp 5352 89
imp 3436 2343
imp 2336 5354
imp 5355 89
imp 5353 5356
imp 5357 89
imp 5358 89
imp 3427 5359
imp 5360 89
imp 5361 89
imp 3010 5362
imp 5363 89
imp 2376 3406
imp 5364 5365
all 5366
all 5367
imp 2402 1058
imp 1135 2420
all 5370
all 5371
imp 5372 1171
imp 5373 89
imp 5374 89
imp 252 5375
imp 5376 89
imp 5377 89
all 5378
imp 5379 89
imp 5380 89
all 5381
imp 5382 89
imp 5383 1185
imp 5384 89
imp 5385 89
all 5386
imp 5387 89
imp 1195 2449
imp 2443 5389
imp 5390 89
imp 5388 5391
imp 5392 89
imp 5393 89
imp 1131 5394
imp 5395 89
imp 5396 89
imp 5369 5397
imp 5398 89
imp 3468 1090
imp 5399 5400
all 5401
all 5402
all 5403
spec 1255 132 2060
spec 5404 117 5405
spec 5368 17 5406
spec 5346 5 5407
spec 5330 1 5408
mp 1212 5409 2060
mp 1089 5410 2060
mp 1090 5328 5411
intro 5412
intro 5413
gen 5414
intro 5415
gen 5416
gen 5417
gen 5418
gen 5419
mp 1469 5327 5420
intro 5421
mp 1100 2060 2060
mp 1101 5423 2060
intro 5424
mp 1109 2060 2060
intro 5426
intro 5427
mp 1111 2060 5428
intro 5429
dne 5430
mp 1109 5425 5431
intro 5432
mp 1096 2060 2060
intro 5434
intro 5435
mp 1111 2060 5436
intro 5437
dne 5438
mp 1096 5433 5439
intro 5440
mp 1112 2060 2060
intro 5442
intro 5443
mp 1114 2060 5444
intro 5445
dne 5446
mp 1112 5441 5447
intro 5448
mp 1059 2060 2060
intro 5450
intro 5451
mp 1114 2060 5452
intro 5453
dne 5454
mp 1059 5449 5455
intro 5456
mp 1115 2060 2060
intro 5458
intro 5459
mp 1117 2060 5460
intro 5461
dne 5462
mp 1115 5457 5463
intro 5464
mp 1057 2060 2060
intro 5466
intro 5467
mp 1117 2060 5468
intro 5469
dne 5470
mp 1057 5465 5471
intro 5472
mp 1118 5473 2060
intro 5474
intro 5475
intro 5476
gen 5477
gen 5478
gen 5479
gen 5480
mp 1462 5422 5481
intro 5482
intro 5411
gen 5484
intro 5485
gen 5486
gen 5487
gen 5488
gen 5489
mp 1457 5483 5490
intro 5491
imp 1389 89
all 5493
imp 1645 89
all 5495
imp 5496 89
spec 912 132 2060
spec 5497 5 5498
imp 3374 1529
all 5500
all 5501
imp 5502 3394
imp 5503 89
imp 5504 89
imp 252 5505
imp 5506 89
imp 5507 89
all 5508
imp 5509 89
imp 5510 89
all 5511
imp 5512 89
imp 5513 89
all 5514
spec 3824 132 3825
= 4090 132
* 17 596
* 5518 1
= 5519 272
imp 5520 89
all 5521
imp 5522 89
= 5519 4098
imp 5524 89
all 5525
imp 5526 89
* 117 767
* 5528 1
= 5529 153
imp 5530 89
all 5531
imp 5532 89
imp 5533 3479
imp 1101 5534
* 151 1
= 5536 3295
imp 5537 89
all 5538
imp 5539 89
imp 5540 1260
imp 1195 5541
all 5542
spec 1374 5 2060
spec 5543 589 5544
spec 5535 17 5545
= 272 1
spec 49 17 2060
subst 5173 0 5 3068 5548
subst 4099 4090 132 2060 4734
subst 5547 4090 0 5549 5550
mp 1511 2060 5551
intro 5552
mp 1820 5546 5553
= 5529 5
imp 5555 89
all 5556
imp 5557 89
subst 5558 132 4090 5550 2060
mp 5527 5554 5559
mp 3356 2060 5560
intro 5561
= 5519 5
imp 5563 89
all 5564
imp 5565 89
= 5529 17
imp 5567 89
all 5568
imp 5569 89
imp 1260 5558
imp 5570 5571
* 132 800
* 5573 1
= 5574 17
imp 5575 89
all 5576
imp 5577 89
= 5574 5
imp 5579 89
all 5580
imp 5581 89
imp 1260 5582
imp 5578 5583
all 5584
spec 1268 914 2060
spec 5585 1 5586
spec 5572 132 5587
= 174 3378
imp 5589 89
all 5590
imp 5591 89
imp 5592 1529
all 5593
all 5594
s 5573
+ 5596 1
s 866
* 5598 5
s 5599
= 5597 5600
imp 5601 89
all 5602
imp 5603 89
* 1 5600
+ 5605 5573
= 17 5606
imp 5607 89
all 5608
imp 5609 89
imp 5610 89
imp 5604 5611
imp 5612 89
imp 5613 89
imp 5595 5614
imp 5615 89
imp 5616 89
imp 252 5617
imp 5618 89
imp 5619 89
all 5620
imp 5621 89
imp 5622 89
all 5623
imp 5624 89
= 639 589
imp 5626 89
all 5627
imp 5628 89
= 1962 596
imp 5630 89
all 5631
imp 5632 89
= 174 3860
imp 5634 89
all 5635
imp 5636 89
imp 5637 2221
all 5638
all 5639
* 272 1136
s 5641
+ 5642 1
s 1404
* 5644 5
s 5645
= 5643 5646
imp 5647 89
all 5648
imp 5649 89
* 1 5646
+ 5651 5641
= 17 5652
imp 5653 89
all 5654
imp 5655 89
imp 5656 89
imp 5650 5657
imp 5658 89
imp 5659 89
imp 5640 5660
imp 5661 89
imp 5662 89
imp 252 5663
imp 5664 89
imp 5665 89
all 5666
imp 5667 89
imp 5668 89
all 5669
imp 5670 89
imp 3856 2221
all 5672
all 5673
imp 5674 3876
imp 5675 89
imp 5676 89
imp 252 5677
imp 5678 89
imp 5679 89
all 5680
imp 5681 89
imp 5682 89
all 5683
imp 5684 89
imp 5685 5558
imp 5671 5686
imp 5633 5687
+ 866 1
= 5689 767
imp 5690 89
all 5691
imp 5692 89
= 174 3923
imp 5694 89
all 5695
imp 5696 89
imp 5697 2311
all 5698
all 5699
s 3378
* 5701 5
s 5702
= 639 5703
imp 5704 89
all 5705
imp 5706 89
* 1 5703
+ 5708 132
= 17 5709
imp 5710 89
all 5711
imp 5712 89
imp 5713 89
imp 5707 5714
imp 5715 89
imp 5716 89
imp 5700 5717
imp 5718 89
imp 5719 89
imp 252 5720
imp 5721 89
imp 5722 89
all 5723
imp 5724 89
imp 5725 89
all 5726
imp 5727 89
imp 3919 2311
all 5729
all 5730
imp 5731 3939
imp 5732 89
imp 5733 89
imp 252 5734
imp 5735 89
imp 5736 89
all 5737
imp 5738 89
imp 5739 89
all 5740
imp 5741 89
imp 5742 1260
imp 5728 5743
imp 5693 5744
all 5745
+ 1404 1
= 5747 117
imp 5748 89
all 5749
imp 5750 89
= 174 4398
imp 5752 89
all 5753
imp 5754 89
imp 5755 2420
all 5756
all 5757
s 3860
* 5759 5
s 5760
= 639 5761
imp 5762 89
all 5763
imp 5764 89
* 1 5761
+ 5766 132
= 17 5767
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
imp 5765 5772
imp 5773 89
imp 5774 89
imp 5758 5775
imp 5776 89
imp 5777 89
imp 252 5778
imp 5779 89
imp 5780 89
all 5781
imp 5782 89
imp 5783 89
all 5784
imp 5785 89
imp 3552 1260
imp 5786 5787
imp 5751 5788
all 5789
all 5790
imp 3976 1346
imp 5792 89
imp 5793 89
imp 252 5794
imp 5795 89
imp 5796 89
all 5797
imp 5798 89
imp 5799 89
all 5800
imp 5801 89
imp 3663 1260
imp 5802 5803
imp 137 5804
all 5805
all 5806
all 5807
spec 1364 589 2060
spec 5808 376 5809
spec 5791 272 5810
spec 5746 914 5811
spec 5688 1 5812
= 1505 132
imp 5814 89
all 5815
imp 5816 89
imp 5817 89
spec 4929 117 4930
mp 5818 5819 2060
mp 5629 5813 5820
imp 1135 1529
all 5822
all 5823
imp 5824 1346
imp 5825 89
imp 5826 89
imp 252 5827
imp 5828 89
imp 5829 89
all 5830
imp 5831 89
imp 5832 89
all 5833
imp 5834 89
imp 1400 2221
all 5836
all 5837
imp 5838 1420
imp 5839 89
imp 5840 89
imp 252 5841
imp 5842 89
imp 5843 89
all 5844
imp 5845 89
imp 5846 89
all 5847
imp 5848 89
* 117 1136
s 5850
+ 5851 1
= 5852 5646
imp 5853 89
all 5854
imp 5855 89
+ 5651 5850
= 17 5857
imp 5858 89
all 5859
imp 5860 89
imp 5861 89
imp 5856 5862
imp 5863 89
imp 5864 89
imp 5640 5865
imp 5866 89
imp 5867 89
imp 252 5868
imp 5869 89
imp 5870 89
all 5871
imp 5872 89
imp 5873 89
all 5874
imp 5875 89
imp 5849 5876
imp 870 2311
all 5878
all 5879
* 117 1513
s 5881
+ 5882 1
= 5883 879
imp 5884 89
all 5885
imp 5886 89
+ 884 5881
= 17 5888
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
imp 5887 5893
imp 5894 89
imp 5895 89
imp 5880 5896
imp 5897 89
imp 5898 89
imp 252 5899
imp 5900 89
imp 5901 89
all 5902
imp 5903 89
imp 5904 89
all 5905
imp 5906 89
imp 2325 5907
all 5908
spec 907 589 2060
spec 5909 117 5910
spec 5877 5 5911
mp 5835 5912 2060
mp 5625 5821 5913
mp 5513 5914 2060
mp 5566 5588 5915
imp 5685 4829
spec 5917 1 2060
mp 5513 5918 2060
mp 445 5916 5919
mp 5523 5562 5920
intro 5921
imp 5849 1544
spec 5923 5 2060
mp 5835 5924 2060
mp 5517 5922 5925
mp 89 2060 5926
intro 5927
gen 5928
mp 5515 5516 5929
intro 5930
dne 5931
mp 89 2060 5932
intro 5933
gen 5934
mp 5494 5499 5935
intro 5936
dne 5937
intro 5938
dne 5939
intro 5940
mp 1438 2060 5941
imp 5824 1171
imp 5943 89
imp 5944 89
imp 252 5945
imp 5946 89
imp 5947 89
all 5948
imp 5949 89
imp 5950 89
all 5951
imp 5952 89
imp 5953 89
all 5954
spec 3824 17 3825
= 70 272
imp 5957 89
all 5958
imp 5959 89
imp 1260 1106
imp 1752 5961
all 5962
spec 1268 5 2060
spec 5963 1 5964
spec 1266 132 5965
imp 5502 4749
imp 5967 89
imp 5968 89
imp 252 5969
imp 5970 89
imp 5971 89
all 5972
imp 5973 89
imp 5974 89
all 5975
imp 5976 89
= 2199 272
imp 5978 89
all 5979
imp 5980 89
= 1962 3862
imp 5982 89
all 5983
imp 5984 89
+ 3867 272
= 17 5986
imp 5987 89
all 5988
imp 5989 89
imp 5990 89
imp 5985 5991
imp 5992 89
imp 5993 89
imp 5674 5994
imp 5995 89
imp 5996 89
imp 252 5997
imp 5998 89
imp 5999 89
all 6000
imp 6001 89
imp 6002 89
all 6003
imp 6004 89
imp 5849 1264
imp 6005 6006
imp 5981 6007
= 2287 589
imp 6009 89
all 6010
imp 6011 89
= 639 3925
imp 6013 89
all 6014
imp 6015 89
+ 3930 132
= 17 6017
imp 6018 89
all 6019
imp 6020 89
imp 6021 89
imp 6016 6022
imp 6023 89
imp 6024 89
imp 5731 6025
imp 6026 89
imp 6027 89
imp 252 6028
imp 6029 89
imp 6030 89
all 6031
imp 6032 89
imp 6033 89
all 6034
imp 6035 89
imp 3374 2311
all 6037
all 6038
imp 6039 3394
imp 6040 89
imp 6041 89
imp 252 6042
imp 6043 89
imp 6044 89
all 6045
imp 6046 89
imp 6047 89
all 6048
imp 6049 89
imp 6050 1260
imp 6036 6051
imp 6012 6052
all 6053
= 2398 117
imp 6055 89
all 6056
imp 6057 89
imp 4394 2420
all 6059
all 6060
= 639 4400
imp 6062 89
all 6063
imp 6064 89
+ 4405 132
= 17 6066
imp 6067 89
all 6068
imp 6069 89
imp 6070 89
imp 6065 6071
imp 6072 89
imp 6073 89
imp 6061 6074
imp 6075 89
imp 6076 89
imp 252 6077
imp 6078 89
imp 6079 89
all 6080
imp 6081 89
imp 6082 89
all 6083
imp 6084 89
imp 6085 5787
imp 6058 6086
all 6087
all 6088
spec 5808 272 5809
spec 6089 117 6090
spec 6054 5 6091
spec 6008 1 6092
mp 5817 6093 2060
mp 5977 6094 2060
mp 5953 6095 2060
mp 1260 5966 6096
spec 443 17 2060
spec 5923 1 2060
mp 5953 6099 2060
mp 1184 6098 6100
intro 6101
mp 445 6097 6102
mp 5960 2060 6103
intro 6104
gen 6105
mp 5955 5956 6106
intro 6107
dne 6108
intro 6109
gen 6110
intro 6111
mp 1439 5942 6112
intro 6113
intro 6114
intro 6115
intro 6116
intro 6117
gen 6118
gen 6119
gen 6120
gen 6121
gen 6122
mp 1451 5492 6123
intro 6124
spec 333 1 2060
= 132 198
imp 6127 89
all 6128
spec 203 117 2060
mp 1195 6130 2060
= 153 17
* 153 198
= 6133 225
* 151 198
= 6135 4071
= 151 117
imp 6136 6137
* 1292 198
= 6139 226
= 1292 5
imp 6140 6141
all 6142
spec 234 153 2060
spec 6143 17 6144
spec 6138 1 6145
= 5536 331
* 151 272
= 6148 1
* 132 117
* 6150 5
* 17 132
* 272 132
* 6153 17
= 6154 1
spec 4785 17 4786
subst 6155 151 6152 6156 2060
* 5 2086
= 1 6154
* 2086 5
* 132 272
* 6161 17
= 6162 1
* 117 4086
* 132 4087
= 6165 1
* 5 117
* 6167 132
* 6152 1
* 17 1102
= 6169 6170
* 153 1
* 117 59
= 6172 6173
all 6174
spec 86 5 2060
spec 6175 117 6176
spec 6171 132 6177
* 153 132
= 6148 3888
= 1102 3428
spec 66 117 2060
spec 6181 5 6182
refl 6179
law 6184
subst 6180 153 6167 6183 6185
= 1 6148
* 132 70
= 5536 6188
* 272 5
* 6190 1
* 272 59
= 6191 6192
all 6193
spec 86 117 2060
spec 6194 5 6195
spec 6189 132 6196
subst 6187 6179 6164 6197 6185
subst 6166 6179 6168 6186 6198
subst 6166 6168 6158 6178 6199
* 117 3295
* 132 4084
= 6202 1102
refl 6201
law 6204
subst 6203 3295 4086 4787 6205
* 6161 1
* 132 1196
= 6207 6208
spec 6194 132 6195
spec 6209 5 6210
subst 6163 6201 6164 6206 6211
subst 6163 6164 6158 6200 6212
= 6154 1183
spec 4785 117 4786
refl 6151
law 6216
subst 6214 6150 2086 6215 6217
subst 6155 6160 6158 6213 6218
subst 6159 6151 6158 6219 6217
subst 6149 6168 6158 6178 6186
subst 6149 6158 6151 6220 6221
subst 6149 6151 6152 6157 6222
subst 6147 132 198 2060 6223
mp 6134 6146 6224
mp 6132 2060 6225
intro 6226
gen 6227
mp 6129 6131 6228
intro 6229
dne 6230
mp 1257 6126 6231
intro 6232
mp 335 2060 6233
intro 6234
gen 6235
mp 1369 2060 6236
intro 6237
dne 6238
intro 6239
intro 6240
gen 6241
gen 6242
gen 6243
mp 1375 6125 6244
intro 6245
spec 3824 1 3825
= 1102 117
imp 6248 89
all 6249
imp 6250 89
= 1962 1406
imp 6252 89
all 6253
imp 6254 89
+ 1411 272
= 17 6256
imp 6257 89
all 6258
imp 6259 89
imp 6260 89
imp 6255 6261
imp 6262 89
imp 6263 89
imp 1532 6264
imp 6265 89
imp 6266 89
imp 252 6267
imp 6268 89
imp 6269 89
all 6270
imp 6271 89
imp 6272 89
all 6273
imp 6274 89
* 589 117
s 6276
+ 6277 1
= 6278 1406
imp 6279 89
all 6280
imp 6281 89
+ 1411 6276
= 17 6283
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
imp 6282 6288
imp 6289 89
imp 6290 89
imp 1532 6291
imp 6292 89
imp 6293 89
imp 252 6294
imp 6295 89
imp 6296 89
all 6297
imp 6298 89
imp 6299 89
all 6300
imp 6301 89
* 596 132
s 6303
+ 6304 1
= 6305 3380
imp 6306 89
all 6307
imp 6308 89
+ 3385 6303
= 17 6310
imp 6311 89
all 6312
imp 6313 89
imp 6314 89
imp 6309 6315
imp 6316 89
imp 6317 89
imp 3377 6318
imp 6319 89
imp 6320 89
imp 252 6321
imp 6322 89
imp 6323 89
all 6324
imp 6325 89
imp 6326 89
all 6327
imp 6328 89
= 3295 1
imp 3405 6330
imp 6329 6331
= 639 3862
imp 6333 89
all 6334
imp 6335 89
+ 3867 132
= 17 6337
imp 6338 89
all 6339
imp 6340 89
imp 6341 89
imp 6336 6342
imp 6343 89
imp 6344 89
imp 3859 6345
imp 6346 89
imp 6347 89
imp 252 6348
imp 6349 89
imp 6350 89
all 6351
imp 6352 89
imp 6353 89
all 6354
imp 6355 89
imp 3887 109
imp 6356 6357
all 6358
imp 3541 1232
imp 6360 89
imp 6361 89
imp 252 6362
imp 6363 89
imp 6364 89
all 6365
imp 6366 89
imp 6367 89
all 6368
imp 6369 89
imp 3552 109
imp 6370 6371
all 6372
all 6373
spec 1248 589 2060
spec 6374 132 6375
spec 6359 331 6376
spec 6332 17 6377
imp 588 2221
all 6379
all 6380
= 6305 1793
imp 6382 89
all 6383
imp 6384 89
+ 1798 6303
= 17 6386
imp 6387 89
all 6388
imp 6389 89
imp 6390 89
imp 6385 6391
imp 6392 89
imp 6393 89
imp 6381 6394
imp 6395 89
imp 6396 89
imp 252 6397
imp 6398 89
imp 6399 89
all 6400
imp 6401 89
imp 6402 89
all 6403
imp 6404 89
+ 1513 596
= 174 6406
imp 6407 89
all 6408
imp 6409 89
imp 6410 2221
all 6411
all 6412
* 596 117
s 6414
+ 6415 1
+ 800 272
s 6417
* 6418 5
s 6419
= 6416 6420
imp 6421 89
all 6422
imp 6423 89
* 1 6420
+ 6425 6414
= 17 6426
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
imp 6424 6431
imp 6432 89
imp 6433 89
imp 6413 6434
imp 6435 89
imp 6436 89
imp 252 6437
imp 6438 89
imp 6439 89
all 6440
imp 6441 89
imp 6442 89
all 6443
imp 6444 89
imp 2376 6445
+ 2205 589
= 174 6447
imp 6448 89
all 6449
imp 6450 89
imp 6451 2311
all 6452
all 6453
* 767 117
s 6455
+ 6456 1
+ 1136 132
s 6458
* 6459 5
s 6460
= 6457 6461
imp 6462 89
all 6463
imp 6464 89
* 1 6461
+ 6466 6455
= 17 6467
imp 6468 89
all 6469
imp 6470 89
imp 6471 89
imp 6465 6472
imp 6473 89
imp 6474 89
imp 6454 6475
imp 6476 89
imp 6477 89
imp 252 6478
imp 6479 89
imp 6480 89
all 6481
imp 6482 89
imp 6483 89
all 6484
imp 6485 89
imp 2325 6486
all 6487
= 5689 3380
imp 6489 89
all 6490
imp 6491 89
+ 3385 589
= 17 6493
imp 6494 89
all 6495
imp 6496 89
imp 6497 89
imp 6492 6498
imp 6499 89
imp 6500 89
imp 5502 6501
imp 6502 89
imp 6503 89
imp 252 6504
imp 6505 89
imp 6506 89
all 6507
imp 6508 89
imp 6509 89
all 6510
imp 6511 89
+ 2295 589
= 174 6513
imp 6514 89
all 6515
imp 6516 89
imp 6517 2420
all 6518
all 6519
+ 1513 132
s 6521
* 6522 5
s 6523
= 1294 6524
imp 6525 89
all 6526
imp 6527 89
* 1 6524
+ 6529 1292
= 17 6530
imp 6531 89
all 6532
imp 6533 89
imp 6534 89
imp 6528 6535
imp 6536 89
imp 6537 89
imp 6520 6538
imp 6539 89
imp 6540 89
imp 252 6541
imp 6542 89
imp 6543 89
all 6544
imp 6545 89
imp 6546 89
all 6547
imp 6548 89
imp 2434 6549
all 6550
all 6551
imp 5685 6552
imp 760 3604
all 6554
all 6555
imp 6556 854
imp 6557 89
imp 6558 89
imp 252 6559
imp 6560 89
imp 6561 89
all 6562
imp 6563 89
imp 6564 89
all 6565
imp 6566 89
imp 1288 3604
all 6568
all 6569
imp 6570 1312
imp 6571 89
imp 6572 89
imp 252 6573
imp 6574 89
imp 6575 89
all 6576
imp 6577 89
imp 6578 89
all 6579
imp 6580 89
imp 6567 6581
all 6582
all 6583
imp 2325 6584
all 6585
spec 1329 589 2060
spec 6586 272 6587
spec 6553 117 6588
mp 6512 6589 2060
spec 6488 5 6590
spec 6446 1 6591
mp 1645 6592 2060
subst 6405 552 132 2060 6593
mp 6302 6378 6594
mp 6275 6595 2060
= 331 331
= 1102 3295
imp 6598 89
spec 6599 1 2060
refl 331
law 6601
mp 6597 6600 6602
intro 6603
subst 1395 331 17 6596 6604
mp 6251 2060 6605
intro 6606
gen 6607
mp 5496 6247 6608
intro 6609
dne 6610
mp 335 2060 6611
intro 6612
gen 6613
mp 136 2060 6614
intro 6615
dne 6616
intro 6617
intro 6618
intro 6619
gen 6620
gen 6621
gen 6622
gen 6623
gen 6624
mp 1365 6246 6625
intro 6626
imp 870 1075
all 6628
all 6629
imp 6630 973
imp 6631 89
imp 6632 89
imp 252 6633
imp 6634 89
imp 6635 89
all 6636
imp 6637 89
imp 6638 89
all 6639
imp 6640 89
+ 767 866
= 174 6642
imp 6643 89
all 6644
imp 6645 89
imp 6646 1075
all 6647
all 6648
+ 589 638
s 6650
* 6651 5
s 6652
= 1294 6653
imp 6654 89
all 6655
imp 6656 89
* 1 6653
+ 6658 1292
= 17 6659
imp 6660 89
all 6661
imp 6662 89
imp 6663 89
imp 6657 6664
imp 6665 89
imp 6666 89
imp 6649 6667
imp 6668 89
imp 6669 89
imp 252 6670
imp 6671 89
imp 6672 89
all 6673
imp 6674 89
imp 6675 89
all 6676
imp 6677 89
imp 6641 6678
all 6679
imp 1325 6680
all 6681
imp 256 1004
all 6683
all 6684
imp 6685 945
imp 6686 89
imp 6687 89
imp 252 6688
imp 6689 89
imp 6690 89
all 6691
imp 6692 89
imp 6693 89
all 6694
imp 6695 89
+ 596 0
= 174 6697
imp 6698 89
all 6699
imp 6700 89
imp 6701 1004
all 6702
all 6703
s 6150
+ 6705 1
+ 272 0
s 6707
* 6708 5
s 6709
= 6706 6710
imp 6711 89
all 6712
imp 6713 89
* 1 6710
+ 6715 6150
= 17 6716
imp 6717 89
all 6718
imp 6719 89
imp 6720 89
imp 6714 6721
imp 6722 89
imp 6723 89
imp 6704 6724
imp 6725 89
imp 6726 89
imp 252 6727
imp 6728 89
imp 6729 89
all 6730
imp 6731 89
imp 6732 89
all 6733
imp 6734 89
imp 6696 6735
all 6736
ind 1325
+ 767 0
= 174 6739
imp 6740 89
all 6741
imp 6742 89
imp 6743 1075
all 6744
all 6745
+ 589 0
s 6747
* 6748 5
s 6749
= 742 6750
imp 6751 89
all 6752
imp 6753 89
* 1 6750
+ 6755 117
= 17 6756
imp 6757 89
all 6758
imp 6759 89
imp 6760 89
imp 6754 6761
imp 6762 89
imp 6763 89
imp 6746 6764
imp 6765 89
imp 6766 89
imp 252 6767
imp 6768 89
imp 6769 89
all 6770
imp 6771 89
imp 6772 89
all 6773
imp 6774 89
= 1 69
= 70 17
imp 256 1075
all 6778
all 6779
imp 6780 945
imp 6781 89
imp 6782 89
imp 252 6783
imp 6784 89
imp 6785 89
all 6786
imp 6787 89
imp 6788 89
all 6789
imp 6790 89
imp 6791 957
spec 959 117 2060
spec 6792 1 6793
mp 6696 6794 2060
subst 1672 1 51 6795 3137
spec 53 5 2060
subst 6777 51 1 6796 6797
refl 59
law 6799
subst 6776 59 5 6798 6800
imp 3054 4337
imp 6802 89
imp 6803 89
imp 252 6804
imp 6805 89
imp 6806 89
all 6807
imp 6808 89
imp 6809 89
all 6810
imp 6811 89
+ 17 0
+ 117 0
= 1 6814
add0 17
law 6816
refl 6813
law 6818
subst 6815 6813 17 6817 6819
subst 6812 17 6813 6820 2060
subst 6775 5 59 6801 6821
intro 6822
gen 6823
mp 6737 6738 6824
= 5 3888
imp 6826 89
imp 1389 6827
imp 6828 89
imp 6829 89
all 6830
= 174 1404
imp 6832 89
all 6833
imp 6834 89
imp 6835 1152
all 6836
all 6837
s 640
* 6839 5
s 6840
= 742 6841
imp 6842 89
all 6843
imp 6844 89
* 1 6841
+ 6846 117
= 17 6847
imp 6848 89
all 6849
imp 6850 89
imp 6851 89
imp 6845 6852
imp 6853 89
imp 6854 89
imp 6838 6855
imp 6856 89
imp 6857 89
imp 252 6858
imp 6859 89
imp 6860 89
all 6861
imp 6862 89
imp 6863 89
all 6864
imp 6865 89
= 5 4349
imp 6867 89
imp 5953 6868
imp 6869 89
imp 6870 89
all 6871
imp 6872 89
imp 6866 6873
imp 870 1529
all 6875
all 6876
imp 6877 973
imp 6878 89
imp 6879 89
imp 252 6880
imp 6881 89
imp 6882 89
all 6883
imp 6884 89
imp 6885 89
all 6886
imp 6887 89
= 5 4426
imp 6889 89
imp 2376 6890
imp 6891 89
imp 6892 89
all 6893
imp 6894 89
imp 6888 6895
all 6896
spec 1045 132 2060
spec 6897 5 6898
spec 6874 1 6899
mp 6641 6900 2060
+ 800 1404
= 174 6902
imp 6903 89
all 6904
imp 6905 89
imp 6906 1152
all 6907
all 6908
* 589 132
s 6910
+ 6911 1
+ 596 640
s 6913
* 6914 5
s 6915
= 6912 6916
imp 6917 89
all 6918
imp 6919 89
* 1 6916
+ 6921 6910
= 17 6922
imp 6923 89
all 6924
imp 6925 89
imp 6926 89
imp 6920 6927
imp 6928 89
imp 6929 89
imp 6909 6930
imp 6931 89
imp 6932 89
imp 252 6933
imp 6934 89
imp 6935 89
all 6936
imp 6937 89
imp 6938 89
all 6939
imp 6940 89
+ 1136 3378
= 174 6942
imp 6943 89
all 6944
imp 6945 89
imp 6946 1529
all 6947
all 6948
s 6642
* 6950 5
s 6951
= 742 6952
imp 6953 89
all 6954
imp 6955 89
* 1 6952
+ 6957 117
= 17 6958
imp 6959 89
all 6960
imp 6961 89
imp 6962 89
imp 6956 6963
imp 6964 89
imp 6965 89
imp 6949 6966
imp 6967 89
imp 6968 89
imp 252 6969
imp 6970 89
imp 6971 89
all 6972
imp 6973 89
imp 6974 89
all 6975
imp 6976 89
* 331 272
* 3295 589
= 6979 1
* 117 3888
* 132 914
= 6982 1102
subst 1729 5 3888 2060 3067
refl 6981
law 6985
subst 6983 3888 5 6984 6986
* 1 874
= 1 6982
= 6982 1
* 1035 272
* 4086 1
* 5 1102
= 6992 6993
spec 86 1 2060
spec 85 117 6995
spec 6994 272 6996
= 6979 4349
spec 6181 1 6182
refl 6978
law 7000
subst 6998 331 1035 6999 7001
= 1 6979
* 3295 1
* 132 59
= 7004 7005
spec 6194 1 6195
spec 7006 272 7007
subst 7003 6978 6981 7008 7001
subst 6990 6978 6991 7002 7009
subst 6990 6991 6988 6997 7010
subst 6989 6981 6988 7011 6986
subst 6980 6991 6988 6997 7002
subst 6980 6988 6981 7012 7013
subst 6980 6981 153 6987 7014
imp 588 1529
all 7016
all 7017
* 6303 800
s 7019
+ 7020 1
= 7021 1793
imp 7022 89
all 7023
imp 7024 89
+ 1798 7019
= 17 7026
imp 7027 89
all 7028
imp 7029 89
imp 7030 89
imp 7025 7031
imp 7032 89
imp 7033 89
imp 7018 7034
imp 7035 89
imp 7036 89
imp 252 7037
imp 7038 89
imp 7039 89
all 7040
imp 7041 89
imp 7042 89
all 7043
imp 7044 89
s 138
+ 132 173
+ 272 117
s 7048
= 7049 1
+ 17 132
+ 51 7051
+ 272 376
= 1 7053
= 7053 1
+ 51 17
+ 132 7056
+ 51 117
+ 272 7058
= 7059 1
+ 51 138
+ 51 7048
= 7062 309
+ 1 272
= 1124 7064
spec 15 132 2060
spec 7065 17 7066
refl 7061
law 7068
subst 7063 138 7051 7067 7069
+ 272 309
+ 51 1124
= 7071 7072
+ 589 8
+ 5 1505
= 7074 7075
all 7076
spec 34 132 2060
spec 7077 51 7078
spec 7073 17 7079
subst 7060 7061 7052 7070 7080
= 7053 1124
= 376 1
+ 17 51
+ 1 117
= 118 7085
spec 15 17 2060
spec 7086 51 7087
+ 117 51
= 1 7089
= 7089 1
s 6813
s 6814
= 7093 198
refl 7092
law 7095
subst 7094 6813 17 6817 7096
addS 17 0
law 7098
subst 7091 7092 173 7097 7099
refl 7084
law 7101
subst 7090 7084 173 7100 7102
subst 7083 7084 7056 7088 7103
refl 7047
law 7105
subst 7082 173 7056 7104 7106
subst 7055 7057 7052 7081 7107
subst 7054 7047 7052 7108 7106
+ 7051 51
+ 117 272
+ 7111 51
= 7112 1
+ 51 132
+ 17 7114
+ 117 309
+ 51 118
= 7116 7117
+ 132 8
+ 5 133
= 7119 7120
all 7121
spec 34 17 2060
spec 7122 51 7123
spec 7118 132 7124
+ 132 51
+ 17 7126
+ 272 51
+ 117 7128
= 7129 118
spec 7065 51 7066
refl 7127
law 7132
subst 7130 7126 7114 7131 7133
+ 7111 1
+ 117 1124
= 7135 7136
+ 132 5
+ 7138 1
= 7139 7119
all 7140
spec 23 17 2060
spec 7141 132 7142
spec 7137 51 7143
subst 7113 7127 7115 7134 7144
subst 7113 7115 7052 7125 7145
s 7051
= 1 7112
+ 7051 0
s 7149
+ 7111 0
s 7151
= 7152 198
add0 7051
law 7154
refl 7150
law 7156
subst 7153 7149 7051 7155 7157
addS 7051 0
law 7159
subst 7113 7150 7147 7158 7160
refl 7110
law 7162
subst 7148 7110 7147 7161 7163
= 7049 198
refl 7046
law 7166
subst 7165 138 7051 7067 7167
subst 7050 7147 7110 7164 7168
subst 7050 7110 7052 7146 7169
subst 7050 7052 7047 7109 7170
+ 800 596
= 174 7172
imp 7173 89
all 7174
imp 7175 89
imp 7176 1152
all 7177
all 7178
+ 596 272
s 7180
* 7181 5
s 7182
= 6278 7183
imp 7184 89
all 7185
imp 7186 89
* 1 7183
+ 7188 6276
= 17 7189
imp 7190 89
all 7191
imp 7192 89
imp 7193 89
imp 7187 7194
imp 7195 89
imp 7196 89
imp 7179 7197
imp 7198 89
imp 7199 89
imp 252 7200
imp 7201 89
imp 7202 89
all 7203
imp 7204 89
imp 7205 89
all 7206
imp 7207 89
+ 1136 767
= 174 7209
imp 7210 89
all 7211
imp 7212 89
imp 7213 1529
all 7214
all 7215
s 1284
* 7217 5
s 7218
= 742 7219
imp 7220 89
all 7221
imp 7222 89
* 1 7219
+ 7224 117
= 17 7225
imp 7226 89
all 7227
imp 7228 89
imp 7229 89
imp 7223 7230
imp 7231 89
imp 7232 89
imp 7216 7233
imp 7234 89
imp 7235 89
imp 252 7236
imp 7237 89
imp 7238 89
all 7239
imp 7240 89
imp 7241 89
all 7242
imp 7243 89
s 7209
= 174 7245
imp 7246 89
all 7247
imp 7248 89
imp 7249 1529
all 7250
all 7251
* 117 800
s 7253
+ 7254 1
s 7217
* 7256 5
s 7257
= 7255 7258
imp 7259 89
all 7260
imp 7261 89
* 1 7258
+ 7263 7253
= 17 7264
imp 7265 89
all 7266
imp 7267 89
imp 7268 89
imp 7262 7269
imp 7270 89
imp 7271 89
imp 7252 7272
imp 7273 89
imp 7274 89
imp 252 7275
imp 7276 89
imp 7277 89
all 7278
imp 7279 89
imp 7280 89
all 7281
imp 7282 89
imp 7244 7283
imp 870 2221
all 7285
all 7286
= 5852 879
imp 7288 89
all 7289
imp 7290 89
+ 884 5850
= 17 7292
imp 7293 89
all 7294
imp 7295 89
imp 7296 89
imp 7291 7297
imp 7298 89
imp 7299 89
imp 7287 7300
imp 7301 89
imp 7302 89
imp 252 7303
imp 7304 89
imp 7305 89
all 7306
imp 7307 89
imp 7308 89
all 7309
imp 7310 89
imp 2235 7311
all 7312
spec 907 272 2060
spec 7313 138 7314
spec 7284 331 7315
= 6416 7219
imp 7317 89
all 7318
imp 7319 89
+ 7224 6414
= 17 7321
imp 7322 89
all 7323
imp 7324 89
imp 7325 89
imp 7320 7326
imp 7327 89
imp 7328 89
imp 7216 7329
imp 7330 89
imp 7331 89
imp 252 7332
imp 7333 89
imp 7334 89
all 7335
imp 7336 89
imp 7337 89
all 7338
imp 7339 89
imp 5953 7340
spec 7341 1 2060
mp 1389 7342 2060
mp 7208 7316 7343
subst 7045 7046 7047 7171 7344
subst 6977 6978 153 7015 7345
intro 7346
mp 6826 2060 2060
intro 7348
intro 7349
mp 6828 2060 7350
intro 7351
dne 7352
mp 6826 7347 7353
intro 7354
mp 1389 2060 2060
intro 7356
intro 7357
mp 6828 2060 7358
intro 7359
dne 7360
mp 1389 7355 7361
intro 7362
mp 6829 7363 2060
mp 6941 2060 7364
intro 7365
gen 7366
mp 6831 6901 7367
intro 7368
dne 7369
intro 7370
gen 7371
intro 7372
gen 7373
mp 6682 6825 7374
intro 7375
gen 7376
gen 7377
gen 7378
mp 1330 6627 7379
intro 7380
= 1196 117
imp 7382 89
all 7383
imp 7384 89
= 7005 17
spec 7383 59 2060
* 272 69
= 7388 1
* 4084 5
= 7390 1
= 7390 64
refl 7004
law 7393
subst 7392 3295 117 2060 7394
subst 7391 331 17 2060 7395
= 1 7390
* 4084 1
* 272 70
= 7398 7399
* 589 5
* 7401 1
* 589 59
= 7402 7403
all 7404
spec 86 132 2060
spec 7405 5 7406
spec 7400 1 7407
subst 7397 7004 7005 7408 7394
subst 7389 7004 17 7396 7409
mp 7386 7387 7410
intro 7411
mp 7385 2060 7412
intro 7413
gen 7414
mp 334 2060 7415
intro 7416
dne 7417
mp 1752 2060 7418
intro 7419
gen 7420
mp 334 2060 7421
intro 7422
dne 7423
intro 7424
intro 7425
gen 7426
gen 7427
gen 7428
mp 1269 7381 7429
intro 7430
imp 1155 1346
imp 7432 89
imp 7433 89
imp 252 7434
imp 7435 89
imp 7436 89
all 7437
imp 7438 89
imp 7439 89
all 7440
imp 7441 89
imp 1532 2632
imp 7443 89
imp 7444 89
imp 252 7445
imp 7446 89
imp 7447 89
all 7448
imp 7449 89
imp 7450 89
all 7451
imp 7452 89
imp 1543 109
imp 7453 7454
imp 3405 109
imp 4760 7456
all 7457
imp 3457 1232
imp 7459 89
imp 7460 89
imp 252 7461
imp 7462 89
imp 7463 89
all 7464
imp 7465 89
imp 7466 89
all 7467
imp 7468 89
imp 3468 109
imp 7469 7470
all 7471
all 7472
spec 1248 272 2060
spec 7473 117 7474
spec 7458 1 7475
spec 7455 5 7476
mp 1182 7477 2060
mp 7442 7478 2060
subst 1544 1 5 7479 2060
intro 7480
mp 1184 2060 2060
intro 7482
intro 7483
mp 1186 2060 7484
intro 7485
dne 7486
mp 1184 7481 7487
intro 7488
mp 1182 2060 2060
intro 7490
intro 7491
mp 1186 2060 7492
intro 7493
dne 7494
mp 1182 7489 7495
intro 7496
mp 1187 7497 2060
mp 5517 2060 7498
intro 7499
gen 7500
mp 1189 2060 7501
intro 7502
dne 7503
intro 7504
mp 1203 2060 2060
intro 7506
intro 7507
mp 1205 2060 7508
intro 7509
dne 7510
mp 1203 7505 7511
intro 7512
mp 1190 2060 2060
intro 7514
intro 7515
mp 1205 2060 7516
intro 7517
dne 7518
mp 1190 7513 7519
intro 7520
mp 1206 2060 2060
intro 7522
intro 7523
mp 1208 2060 7524
intro 7525
dne 7526
mp 1206 7521 7527
intro 7528
mp 1131 2060 2060
intro 7530
intro 7531
mp 1208 2060 7532
intro 7533
dne 7534
mp 1131 7529 7535
intro 7536
mp 1209 2060 2060
intro 7538
intro 7539
mp 1211 2060 7540
intro 7541
dne 7542
mp 1209 7537 7543
intro 7544
mp 1129 2060 2060
intro 7546
intro 7547
mp 1211 2060 7548
intro 7549
dne 7550
mp 1129 7545 7551
intro 7552
mp 1212 7553 2060
intro 7554
intro 7555
gen 7556
gen 7557
gen 7558
gen 7559
gen 7560
mp 1256 7431 7561
intro 7562
imp 6835 1004
all 7564
all 7565
= 639 6841
imp 7567 89
all 7568
imp 7569 89
+ 6846 132
= 17 7571
imp 7572 89
all 7573
imp 7574 89
imp 7575 89
imp 7570 7576
imp 7577 89
imp 7578 89
imp 7566 7579
imp 7580 89
imp 7581 89
imp 252 7582
imp 7583 89
imp 7584 89
all 7585
imp 7586 89
imp 7587 89
all 7588
imp 7589 89
imp 7566 6855
imp 7591 89
imp 7592 89
imp 252 7593
imp 7594 89
imp 7595 89
all 7596
imp 7597 89
imp 7598 89
all 7599
imp 7600 89
imp 7601 109
imp 7590 7602
all 7603
all 7604
imp 1247 7605
all 7606
imp 256 850
all 7608
all 7609
= 639 239
imp 7611 89
all 7612
imp 7613 89
+ 244 132
= 17 7615
imp 7616 89
all 7617
imp 7618 89
imp 7619 89
imp 7614 7620
imp 7621 89
imp 7622 89
imp 7610 7623
imp 7624 89
imp 7625 89
imp 252 7626
imp 7627 89
imp 7628 89
all 7629
imp 7630 89
imp 7631 89
all 7632
imp 7633 89
imp 7610 945
imp 7635 89
imp 7636 89
imp 252 7637
imp 7638 89
imp 7639 89
all 7640
imp 7641 89
imp 7642 89
all 7643
imp 7644 89
imp 7645 109
imp 7634 7646
all 7647
all 7648
ind 1247
imp 6696 957
spec 959 17 2060
spec 7651 1 7652
mp 7645 7653 2060
subst 1672 1 51 7654 3137
spec 7651 5 7652
mp 7634 7656 2060
subst 1621 51 1 7655 7657
intro 7658
intro 7659
gen 7660
gen 7661
mp 7649 7650 7662
= 17 3428
imp 7664 89
imp 2157 7665
imp 7666 89
imp 7667 89
all 7668
imp 5592 1075
all 7670
all 7671
= 742 5600
imp 7673 89
all 7674
imp 7675 89
+ 5605 117
= 17 7677
imp 7678 89
all 7679
imp 7680 89
imp 7681 89
imp 7676 7682
imp 7683 89
imp 7684 89
imp 7672 7685
imp 7686 89
imp 7687 89
imp 252 7688
imp 7689 89
imp 7690 89
all 7691
imp 7692 89
imp 7693 89
all 7694
imp 7695 89
imp 1431 6827
imp 7697 89
imp 7698 89
all 7699
imp 7700 89
imp 7696 7701
imp 870 1152
all 7703
all 7704
imp 7705 973
imp 7706 89
imp 7707 89
imp 252 7708
imp 7709 89
imp 7710 89
all 7711
imp 7712 89
imp 7713 89
all 7714
imp 7715 89
imp 1588 6868
imp 7717 89
imp 7718 89
all 7719
imp 7720 89
imp 7716 7721
all 7722
spec 1045 117 2060
spec 7723 17 7724
spec 7702 5 7725
mp 7590 7726 2060
= 17 3888
imp 7728 89
imp 1431 7729
imp 7730 89
imp 7731 89
all 7732
= 639 5600
imp 7734 89
all 7735
imp 7736 89
+ 5605 132
= 17 7738
imp 7739 89
all 7740
imp 7741 89
imp 7742 89
imp 7737 7743
imp 7744 89
imp 7745 89
imp 7672 7746
imp 7747 89
imp 7748 89
imp 252 7749
imp 7750 89
imp 7751 89
all 7752
imp 7753 89
imp 7754 89
all 7755
imp 7756 89
imp 5637 1152
all 7758
all 7759
= 742 5646
imp 7761 89
all 7762
imp 7763 89
+ 5651 117
= 17 7765
imp 7766 89
all 7767
imp 7768 89
imp 7769 89
imp 7764 7770
imp 7771 89
imp 7772 89
imp 7760 7773
imp 7774 89
imp 7775 89
imp 252 7776
imp 7777 89
imp 7778 89
all 7779
imp 7780 89
imp 7781 89
all 7782
imp 7783 89
imp 5513 6868
imp 7785 89
imp 7786 89
all 7787
imp 7788 89
imp 7784 7789
spec 6897 117 6898
spec 7790 5 7791
mp 7757 7792 2060
= 117 17
* 17 589
= 7795 1
mp 7728 2060 2060
intro 7797
intro 7798
mp 7730 2060 7799
intro 7800
dne 7801
subst 2894 17 3888 7802 3164
= 7795 4349
= 1962 3380
imp 7805 89
all 7806
imp 7807 89
+ 3385 272
= 17 7809
imp 7810 89
all 7811
imp 7812 89
imp 7813 89
imp 7808 7814
imp 7815 89
imp 7816 89
imp 5502 7817
imp 7818 89
imp 7819 89
imp 252 7820
imp 7821 89
imp 7822 89
all 7823
imp 7824 89
imp 7825 89
all 7826
imp 7827 89
imp 5513 1621
imp 7828 7829
imp 5674 6345
imp 7831 89
imp 7832 89
imp 252 7833
imp 7834 89
imp 7835 89
all 7836
imp 7837 89
imp 7838 89
all 7839
imp 7840 89
imp 5685 109
imp 7841 7842
all 7843
spec 7844 5 2060
spec 7830 1 7845
= 117 273
imp 7847 89
imp 2643 7848
mp 2643 2060 2060
intro 7850
intro 7851
mp 7849 2060 7852
intro 7853
dne 7854
mp 2643 7846 7855
mp 1431 2060 2060
intro 7857
intro 7858
mp 7730 2060 7859
intro 7860
dne 7861
mp 1431 7856 7862
refl 273
law 7864
subst 7804 5 1 7863 7865
subst 7796 3888 17 7803 7866
mp 7847 2060 2060
intro 7868
intro 7869
mp 7849 2060 7870
intro 7871
dne 7872
subst 2726 273 17 7867 7873
mp 7794 2060 7874
intro 7875
gen 7876
mp 7733 7793 7877
intro 7878
dne 7879
mp 37 2060 7880
intro 7881
gen 7882
mp 7669 7727 7883
intro 7884
dne 7885
intro 7886
intro 7887
gen 7888
gen 7889
intro 7890
gen 7891
mp 7607 7663 7892
gen 7893
mp 1249 7563 7894
intro 7895
imp 1182 322
imp 1645 322
all 7898
= 309 272
imp 7900 89
all 7901
imp 7902 89
spec 1050 132 2060
= 0 132
imp 7905 89
= 2 272
imp 7907 89
all 7908
imp 7909 89
spec 2545 132 2546
spec 102 132 2060
mp 7910 7911 7912
subst 196 0 132 2060 2551
mp 1511 2060 7914
intro 7915
mp 7906 7913 7916
mp 7903 7904 7917
spec 7899 17 7918
spec 7897 1 7919
mp 1089 7920 2060
mp 322 2060 7921
intro 7922
imp 256 1152
all 7924
all 7925
imp 7926 945
imp 7927 89
imp 7928 89
imp 252 7929
imp 7930 89
imp 7931 89
all 7932
imp 7933 89
imp 7934 89
all 7935
imp 7936 89
imp 7937 957
spec 959 132 2060
spec 7938 1 7939
imp 588 1152
all 7941
all 7942
= 639 1793
imp 7944 89
all 7945
imp 7946 89
+ 1798 132
= 17 7948
imp 7949 89
all 7950
imp 7951 89
imp 7952 89
imp 7947 7953
imp 7954 89
imp 7955 89
imp 7943 7956
imp 7957 89
imp 7958 89
imp 252 7959
imp 7960 89
imp 7961 89
all 7962
imp 7963 89
imp 7964 89
all 7965
imp 7966 89
imp 1543 1590
imp 7968 89
imp 7969 89
all 7970
imp 7971 89
imp 7972 1603
imp 7973 89
imp 7974 89
imp 1512 7975
imp 7976 89
imp 7977 89
imp 1510 7978
imp 7979 89
imp 7980 1510
imp 2376 3407
imp 7982 89
imp 7983 89
all 7984
imp 7985 89
imp 7986 3415
imp 7987 89
imp 7988 89
imp 3345 7989
imp 7990 89
imp 7991 89
imp 2362 7992
imp 7993 89
imp 7994 2362
all 7995
imp 3468 1091
imp 7997 89
imp 7998 89
all 7999
imp 8000 89
imp 1101 3480
imp 2336 8002
imp 8003 89
imp 8001 8004
imp 8005 89
imp 8006 89
imp 1059 8007
imp 8008 89
imp 8009 89
imp 3453 8010
imp 8011 89
imp 8012 3453
all 8013
all 8014
spec 1122 132 2060
spec 8015 117 8016
spec 7996 17 8017
spec 7981 5 8018
mp 1212 8019 2060
= 8 51
imp 8021 89
all 8022
imp 8023 89
= 1 272
refl 132
law 8026
subst 8025 132 0 2060 8027
spec 102 51 2060
subst 8024 0 132 8028 8029
mp 1128 8020 8030
subst 7967 17 0 8031 2060
mp 6791 7940 8032
subst 1672 1 51 8033 3137
spec 313 0 2060
subst 322 51 1 8034 8035
mp 322 2060 8036
intro 8037
mp 1555 7923 8038
intro 8039
dne 8040
intro 8041
intro 8042
gen 8043
gen 8044
gen 8045
gen 8046
gen 8047
mp 1219 7896 8048
intro 8049
mp 1055 2060 2060
intro 8051
mp 1109 8052 5431
intro 8053
mp 1096 8054 5439
intro 8055
mp 1112 8056 5447
intro 8057
mp 1059 8058 5455
intro 8059
mp 1115 8060 5463
intro 8061
mp 1057 8062 5471
intro 8063
mp 1118 8064 2060
intro 8065
intro 8066
gen 8067
gen 8068
gen 8069
gen 8070
mp 1123 8050 8071
intro 8072
imp 984 322
all 8074
imp 1048 8075
all 8076
imp 956 322
all 8078
ind 1048
imp 7645 957
spec 959 5 2060
spec 8081 1 8082
mp 956 8083 2060
subst 1672 1 51 8084 3137
spec 97 51 2060
subst 322 51 1 8085 8086
intro 8087
gen 8088
mp 8079 8080 8089
= 5 3428
imp 8091 89
imp 2157 8092
imp 8093 89
imp 8094 89
all 8095
imp 8096 89
imp 7601 8097
imp 6831 89
imp 6641 8099
all 8100
spec 1045 17 2060
spec 8101 5 8102
spec 8098 1 8103
mp 984 8104 2060
mp 1036 2060 2060
intro 8106
intro 8107
mp 1038 2060 8108
intro 8109
dne 8110
subst 1729 5 1035 8111 3067
spec 329 1 2060
spec 328 117 8113
imp 2157 322
spec 8115 1 2060
mp 1034 2060 2060
intro 8117
intro 8118
mp 1038 2060 8119
intro 8120
dne 8121
mp 1034 8116 8122
mp 322 8114 8123
mp 437 8124 2060
subst 322 1035 5 8112 8125
mp 318 2060 8126
intro 8127
gen 8128
mp 1041 8105 8129
intro 8130
dne 8131
intro 8132
gen 8133
intro 8134
gen 8135
mp 8077 8090 8136
intro 8137
gen 8138
mp 1051 8073 8139
intro 8140
imp 7669 89
= 117 3888
imp 8143 89
imp 1431 8144
imp 8145 89
imp 8146 89
all 8147
imp 8148 89
* 640 17
s 8150
= 7 8151
imp 8152 89
all 8153
imp 8154 89
* 1 8151
+ 8156 5
= 117 8157
imp 8158 89
all 8159
imp 8160 89
imp 8161 89
imp 8155 8162
imp 8163 89
imp 8164 89
all 8165
= 272 264
imp 8167 89
all 8168
imp 8169 89
imp 8170 89
imp 262 8171
imp 8172 89
imp 8173 89
all 8174
imp 8175 89
all 8176
spec 413 5 2060
spec 8177 1 8178
spec 411 117 8179
= 132 4349
imp 8181 89
imp 5513 8182
imp 8183 89
imp 8184 89
all 8185
imp 8186 89
spec 8185 1 2060
= 132 245
imp 8189 89
all 8190
imp 8191 89
imp 8192 89
imp 243 8193
imp 8194 89
= 589 264
imp 8196 89
all 8197
imp 8198 89
imp 8199 89
imp 262 8200
imp 8201 89
= 589 1067
imp 8203 89
all 8204
imp 8205 89
imp 8206 89
imp 1066 8207
imp 8208 89
imp 8202 8209
imp 1135 8210
all 8211
all 8212
= 174 1157
imp 8214 89
all 8215
imp 8216 89
+ 1162 17
= 132 8218
imp 8219 89
all 8220
imp 8221 89
imp 8222 89
imp 8217 8223
imp 8224 89
imp 8225 89
imp 8213 8226
imp 8227 89
imp 8228 89
imp 8195 8229
imp 8230 89
imp 8231 89
all 8232
imp 8233 89
spec 1429 17 2060
* 51 17
s 8236
= 237 8237
imp 8238 89
all 8239
imp 8240 89
* 1 8237
+ 8242 51
= 117 8243
imp 8244 89
all 8245
imp 8246 89
imp 8247 89
imp 8241 8248
imp 8249 89
* 276 132
s 8251
= 991 8252
imp 8253 89
all 8254
imp 8255 89
* 1 8252
+ 8257 989
= 272 8258
imp 8259 89
all 8260
imp 8261 89
imp 8262 89
imp 8256 8263
imp 8264 89
imp 824 8265
imp 988 8266
all 8267
all 8268
imp 8269 8165
imp 8270 89
imp 8271 89
imp 8250 8272
imp 8273 89
spec 8232 5 2060
mp 8250 2060 2060
= 742 3378
imp 8277 89
all 8278
imp 8279 89
= 7 461
imp 8281 89
all 8282
imp 8283 89
* 1 461
+ 8285 5
= 589 8286
imp 8287 89
all 8288
imp 8289 89
imp 8290 89
imp 8284 8291
imp 8292 89
* 2760 272
s 8294
= 1062 8295
imp 8296 89
all 8297
imp 8298 89
* 1 8295
+ 8300 1060
= 589 8301
imp 8302 89
all 8303
imp 8304 89
imp 8305 89
imp 8299 8306
imp 8307 89
imp 8293 8308
imp 8280 8309
* 276 589
s 8311
= 1139 8312
imp 8313 89
all 8314
imp 8315 89
* 1 8312
+ 8317 1137
= 596 8318
imp 8319 89
all 8320
imp 8321 89
imp 8322 89
imp 8316 8323
imp 8324 89
imp 605 8325
imp 5637 8326
all 8327
spec 8328 5 2060
spec 8310 1 8329
= 2199 1404
imp 8331 89
all 8332
imp 8333 89
= 742 767
imp 8335 89
all 8336
imp 8337 89
= 2287 5
imp 8339 89
all 8340
imp 8341 89
= 742 5
imp 8343 89
all 8344
imp 8345 89
imp 8342 8346
imp 8338 8347
= 639 17
imp 8349 89
all 8350
imp 8351 89
= 639 5
imp 8353 89
all 8354
imp 8355 89
imp 113 8356
imp 8352 8357
all 8358
spec 130 6 2060
spec 8359 589 8360
spec 8348 866 8361
mp 988 8362 2060
spec 107 589 2060
mp 8334 8363 8364
mp 6835 8330 8365
mp 824 8366 2060
intro 8367
intro 8368
gen 8369
gen 8370
mp 8269 2060 8371
mp 8164 8372 2060
intro 8373
mp 8271 8276 8374
intro 8375
mp 8274 8275 8376
intro 8377
mp 8234 8235 8378
intro 8379
mp 1431 2060 8380
* 6839 17
s 8382
= 916 8383
imp 8384 89
all 8385
imp 8386 89
* 1 8383
+ 8388 914
= 117 8389
imp 8390 89
all 8391
imp 8392 89
imp 8393 89
imp 8387 8394
imp 8395 89
= 639 8383
imp 8397 89
all 8398
imp 8399 89
+ 8388 132
= 117 8401
imp 8402 89
all 8403
imp 8404 89
imp 8405 89
imp 8400 8406
imp 8407 89
* 5598 117
s 8409
= 1962 8410
imp 8411 89
all 8412
imp 8413 89
* 1 8410
+ 8415 272
= 132 8416
imp 8417 89
all 8418
imp 8419 89
imp 8420 89
imp 8414 8421
imp 8422 89
= 7 8410
imp 8424 89
all 8425
imp 8426 89
+ 8415 5
= 132 8428
imp 8429 89
all 8430
imp 8431 89
imp 8432 89
imp 8427 8433
imp 8434 89
imp 8435 2726
imp 8423 8436
* 5644 132
s 8438
= 174 8439
imp 8440 89
all 8441
imp 8442 89
* 1 8439
+ 8444 17
= 272 8445
imp 8446 89
all 8447
imp 8448 89
imp 8449 89
imp 8443 8450
imp 8451 89
= 7 8439
imp 8453 89
all 8454
imp 8455 89
+ 8444 5
= 272 8457
imp 8458 89
all 8459
imp 8460 89
imp 8461 89
imp 8456 8462
imp 8463 89
imp 8464 109
imp 8452 8465
all 8466
= 174 461
imp 8468 89
all 8469
imp 8470 89
+ 8285 17
= 589 8472
imp 8473 89
all 8474
imp 8475 89
imp 8476 89
imp 8471 8477
imp 8478 89
imp 8293 109
imp 8479 8480
all 8481
all 8482
= 596 539
imp 8484 89
all 8485
imp 8486 89
imp 8487 89
imp 537 8488
imp 8489 89
= 596 694
imp 8491 89
all 8492
imp 8493 89
imp 8494 89
imp 693 8495
imp 8496 89
imp 8497 109
imp 8490 8498
all 8499
all 8500
all 8501
spec 707 17 2060
spec 8502 5 8503
spec 8483 638 8504
spec 8467 117 8505
spec 8437 3888 8506
mp 8408 8507 2060
= 1962 640
imp 8509 89
all 8510
imp 8511 89
= 5689 866
imp 8513 89
all 8514
imp 8515 89
* 866 117
s 8517
= 7 8518
imp 8519 89
all 8520
imp 8521 89
* 1 8518
+ 8523 5
= 132 8524
imp 8525 89
all 8526
imp 8527 89
imp 8528 89
imp 8522 8529
imp 8530 89
= 837 8410
imp 8532 89
all 8533
imp 8534 89
+ 8415 835
= 132 8536
imp 8537 89
all 8538
imp 8539 89
imp 8540 89
imp 8535 8541
imp 8542 89
imp 8531 8543
imp 8516 8544
imp 6835 8266
all 8546
spec 8547 132 2060
spec 8545 1 8548
spec 97 638 2060
mp 8512 8549 8550
mp 8164 8551 2060
mp 8396 8508 8552
mp 8143 8381 8553
intro 8554
mp 8146 8188 8555
intro 8556
mp 8187 2060 8557
intro 8558
gen 8559
mp 8166 8180 8560
intro 8561
dne 8562
intro 8563
mp 972 2060 2060
intro 8565
intro 8566
mp 974 2060 8567
intro 8568
dne 8569
mp 972 8564 8570
intro 8571
mp 873 2060 2060
intro 8573
intro 8574
mp 974 2060 8575
intro 8576
dne 8577
mp 873 8572 8578
intro 8579
mp 975 2060 2060
intro 8581
intro 8582
mp 977 2060 8583
intro 8584
dne 8585
mp 975 8580 8586
intro 8587
mp 252 2060 2060
intro 8589
intro 8590
mp 977 2060 8591
intro 8592
dne 8593
mp 252 8588 8594
intro 8595
mp 978 8596 2060
mp 8149 2060 8597
intro 8598
gen 8599
mp 980 2060 8600
intro 8601
dne 8602
mp 8142 2060 8603
intro 8604
gen 8605
mp 983 2060 8606
intro 8607
dne 8608
intro 8609
gen 8610
gen 8611
gen 8612
mp 1046 8141 8613
intro 8614
= 5 51
= 639 8237
imp 8617 89
all 8618
imp 8619 89
+ 8242 132
= 117 8621
imp 8622 89
all 8623
imp 8624 89
imp 8625 89
imp 8620 8626
imp 8627 89
= 7 8237
imp 8629 89
all 8630
imp 8631 89
+ 8242 5
= 117 8633
imp 8634 89
all 8635
imp 8636 89
imp 8637 89
imp 8632 8638
imp 8639 89
imp 8640 3492
imp 8628 8641
* 51 117
s 8643
= 174 8644
imp 8645 89
all 8646
imp 8647 89
* 1 8644
+ 8649 17
= 132 8650
imp 8651 89
all 8652
imp 8653 89
imp 8654 89
imp 8648 8655
imp 8656 89
= 7 8644
imp 8658 89
all 8659
imp 8660 89
+ 8649 5
= 132 8662
imp 8663 89
all 8664
imp 8665 89
imp 8666 89
imp 8661 8667
imp 8668 89
imp 8669 109
imp 8657 8670
all 8671
= 589 539
imp 8673 89
all 8674
imp 8675 89
imp 8676 89
imp 537 8677
imp 8678 89
= 589 694
imp 8680 89
all 8681
imp 8682 89
imp 8683 89
imp 693 8684
imp 8685 89
imp 8686 109
imp 8679 8687
all 8688
all 8689
all 8690
spec 707 5 2060
spec 8691 1 8692
spec 705 0 8693
spec 8672 17 8694
spec 8642 51 8695
mp 944 8696 2060
mp 252 8697 2060
intro 8698
mp 944 2060 2060
intro 8700
intro 8701
mp 946 2060 8702
intro 8703
dne 8704
mp 944 8699 8705
intro 8706
mp 932 2060 2060
intro 8708
intro 8709
mp 946 2060 8710
intro 8711
dne 8712
mp 932 8707 8713
intro 8714
mp 947 2060 2060
intro 8716
intro 8717
mp 949 2060 8718
intro 8719
dne 8720
mp 947 8715 8721
intro 8722
mp 949 2060 8591
intro 8724
dne 8725
mp 252 8723 8726
intro 8727
mp 950 8728 2060
mp 3157 2060 8729
intro 8730
gen 8731
mp 952 2060 8732
intro 8733
dne 8734
mp 8616 2060 8735
intro 8736
gen 8737
mp 955 2060 8738
intro 8739
dne 8740
intro 8741
gen 8742
gen 8743
mp 960 8615 8744
intro 8745
imp 984 89
all 8747
imp 8748 89
imp 911 8749
all 8750
imp 956 89
all 8752
imp 8753 89
ind 911
spec 8752 51 2060
mp 307 8756 2117
intro 8757
mp 8754 8755 8758
imp 7601 89
all 8760
imp 8761 89
spec 8760 1183 2060
* 117 589
s 8764
+ 8765 1
= 8766 6841
imp 8767 89
all 8768
imp 8769 89
+ 6846 8764
= 17 8771
imp 8772 89
all 8773
imp 8774 89
imp 8775 89
imp 8770 8776
imp 8777 89
imp 8778 89
imp 7566 8779
imp 8780 89
imp 8781 89
imp 252 8782
imp 8783 89
imp 8784 89
all 8785
imp 8786 89
imp 8787 89
all 8788
imp 8789 89
imp 1034 8790
* 117 596
s 8792
+ 8793 1
= 8794 879
imp 8795 89
all 8796
imp 8797 89
+ 884 8792
= 17 8799
imp 8800 89
all 8801
imp 8802 89
imp 8803 89
imp 8798 8804
imp 8805 89
imp 8806 89
imp 6630 8807
imp 8808 89
imp 8809 89
imp 252 8810
imp 8811 89
imp 8812 89
all 8813
imp 8814 89
imp 8815 89
all 8816
imp 8817 89
imp 1283 8818
all 8819
spec 907 17 2060
spec 8820 5 8821
spec 8791 1 8822
mp 865 8823 2060
mp 904 8763 8824
intro 8825
mp 8762 2060 8826
intro 8827
gen 8828
mp 910 2060 8829
intro 8830
dne 8831
intro 8832
gen 8833
mp 8751 8759 8834
gen 8835
mp 913 8746 8836
intro 8837
* 132 589
s 8839
+ 8840 1
= 8841 6841
imp 8842 89
all 8843
imp 8844 89
+ 6846 8839
= 17 8846
imp 8847 89
all 8848
imp 8849 89
imp 8850 89
imp 8845 8851
imp 8852 89
imp 8853 89
imp 7566 8854
imp 8855 89
imp 8856 89
imp 252 8857
imp 8858 89
imp 8859 89
all 8860
imp 8861 89
imp 8862 89
all 8863
imp 8864 89
* 272 596
s 8866
+ 8867 1
= 8868 5600
imp 8869 89
all 8870
imp 8871 89
+ 5605 8866
= 17 8873
imp 8874 89
all 8875
imp 8876 89
imp 8877 89
imp 8872 8878
imp 8879 89
imp 8880 89
imp 7672 8881
imp 8882 89
imp 8883 89
imp 252 8884
imp 8885 89
imp 8886 89
all 8887
imp 8888 89
imp 8889 89
all 8890
imp 8891 89
= 7 458
imp 8893 89
all 8894
imp 8895 89
* 1 458
+ 8897 5
= 589 8898
imp 8899 89
all 8900
imp 8901 89
imp 8902 89
imp 8896 8903
imp 8904 89
imp 8905 271
imp 5592 8906
all 8907
all 8908
imp 8909 89
imp 8880 8910
imp 8911 89
imp 8912 89
all 8913
imp 8914 89
imp 8915 89
all 8916
imp 605 271
imp 5637 8918
all 8919
all 8920
imp 8921 89
imp 7772 8922
imp 8923 89
imp 8924 89
all 8925
imp 8926 89
imp 8927 89
all 8928
imp 8929 89
= 800 769
imp 8931 89
all 8932
imp 8933 89
imp 8934 89
imp 766 8935
imp 8936 89
imp 8937 271
imp 760 8938
all 8939
all 8940
imp 8941 89
imp 756 8942
imp 8943 89
imp 8944 89
all 8945
imp 8946 89
imp 8947 89
all 8948
imp 8949 89
all 8950
all 8951
spec 792 5 2060
spec 8952 1 8953
spec 790 376 8954
spec 8930 6152 8955
* 589 767
s 8957
+ 8958 1
= 8959 5646
imp 8960 89
all 8961
imp 8962 89
+ 5651 8957
= 17 8964
imp 8965 89
all 8966
imp 8967 89
imp 8968 89
imp 8963 8969
imp 8970 89
imp 8971 89
imp 7760 8972
imp 8973 89
imp 8974 89
imp 252 8975
imp 8976 89
imp 8977 89
all 8978
imp 8979 89
imp 8980 89
all 8981
imp 8982 89
imp 5697 1529
all 8984
all 8985
* 596 800
s 8987
+ 8988 1
= 8989 5703
imp 8990 89
all 8991
imp 8992 89
+ 5708 8987
= 17 8994
imp 8995 89
all 8996
imp 8997 89
imp 8998 89
imp 8993 8999
imp 9000 89
imp 9001 89
imp 8986 9002
imp 9003 89
imp 9004 89
imp 252 9005
imp 9006 89
imp 9007 89
all 9008
imp 9009 89
imp 9010 89
all 9011
imp 9012 89
= 117 245
imp 9014 89
all 9015
imp 9016 89
imp 9017 89
imp 243 9018
imp 9019 89
= 272 1144
imp 9021 89
all 9022
imp 9023 89
imp 9024 89
imp 1143 9025
imp 9026 89
imp 8173 9027
imp 5637 9028
all 9029
all 9030
= 117 8964
imp 9032 89
all 9033
imp 9034 89
imp 9035 89
imp 8963 9036
imp 9037 89
imp 9038 89
imp 9031 9039
imp 9040 89
imp 9041 89
imp 9020 9042
imp 9043 89
imp 9044 89
all 9045
imp 9046 89
spec 9011 5 2060
spec 9045 1 2060
= 237 8644
imp 9050 89
all 9051
imp 9052 89
+ 8649 51
= 132 9054
imp 9055 89
all 9056
imp 9057 89
imp 9058 89
imp 9053 9059
imp 9060 89
= 309 866
imp 9062 89
all 9063
imp 9064 89
= 309 1404
imp 9066 89
all 9067
imp 9068 89
* 51 132
s 9070
= 7 9071
imp 9072 89
all 9073
imp 9074 89
* 1 9071
+ 9076 5
= 272 9077
imp 9078 89
all 9079
imp 9080 89
imp 9081 89
imp 9075 9082
imp 9083 89
imp 9084 8640
imp 9069 9085
spec 8908 0 2060
spec 9086 51 9087
spec 313 272 2060
mp 9065 9088 9089
mp 9061 9090 2060
mp 252 2060 9091
= 5 596
imp 9093 89
* 276 272
s 9095
= 1062 9096
imp 9097 89
all 9098
imp 9099 89
* 1 9096
+ 9101 1060
= 589 9102
imp 9103 89
all 9104
imp 9105 89
imp 9106 89
imp 9100 9107
imp 9108 89
+ 276 1
= 9110 3378
imp 9111 89
all 9112
imp 9113 89
+ 2760 1
= 9115 3860
imp 9116 89
all 9117
imp 9118 89
* 2760 589
s 9120
= 7 9121
imp 9122 89
all 9123
imp 9124 89
* 1 9121
+ 9126 5
= 596 9127
imp 9128 89
all 9129
imp 9130 89
imp 9131 89
imp 9125 9132
imp 9133 89
* 2760 132
s 9135
= 7 9136
imp 9137 89
all 9138
imp 9139 89
* 1 9136
+ 9141 5
= 272 9142
imp 9143 89
all 9144
imp 9145 89
imp 9146 89
imp 9140 9147
imp 9148 89
imp 9134 9149
imp 9119 9150
* 1 767
imp 776 8905
imp 5697 9153
all 9154
spec 9155 6 2060
spec 9151 9152 9156
= 9115 6
imp 9158 89
all 9159
imp 9160 89
imp 8346 9161
spec 180 6 2060
spec 9162 596 9163
mp 1135 9164 2060
mp 9114 9157 9165
= 742 800
imp 9167 89
all 9168
imp 9169 89
* 376 589
s 9171
= 7 9172
imp 9173 89
all 9174
imp 9175 89
* 1 9172
+ 9177 5
= 596 9178
imp 9179 89
all 9180
imp 9181 89
imp 9182 89
imp 9176 9183
imp 9184 89
= 1139 9121
imp 9186 89
all 9187
imp 9188 89
+ 9126 1137
= 596 9190
imp 9191 89
all 9192
imp 9193 89
imp 9194 89
imp 9189 9195
imp 9196 89
imp 9185 9197
imp 9170 9198
* 276 596
s 9200
= 1516 9201
imp 9202 89
all 9203
imp 9204 89
* 1 9201
+ 9206 1514
= 767 9207
imp 9208 89
all 9209
imp 9210 89
imp 9211 89
imp 9205 9212
imp 9213 89
imp 776 9214
imp 3374 9215
all 9216
spec 9217 5 2060
spec 9199 1 9218
mp 1135 9219 2060
all 9155
imp 5755 810
all 9222
all 9223
= 742 3860
imp 9225 89
all 9226
imp 9227 89
imp 701 9185
imp 9228 9229
imp 9224 9230
= 174 4463
imp 9232 89
all 9233
imp 9234 89
* 173 800
s 9236
= 7 9237
imp 9238 89
all 9239
imp 9240 89
* 1 9237
+ 9242 5
= 1136 9243
imp 9244 89
all 9245
imp 9246 89
imp 9247 89
imp 9241 9248
imp 9249 89
imp 9250 776
imp 9235 9251
all 9252
all 9253
imp 8905 776
imp 5697 9255
imp 9254 9256
all 9257
* 173 1136
s 9259
= 7 9260
imp 9261 89
all 9262
imp 9263 89
* 1 9260
+ 9265 5
= 1513 9266
imp 9267 89
all 9268
imp 9269 89
imp 9270 89
imp 9264 9271
imp 9272 89
imp 9273 809
imp 588 9274
all 9275
all 9276
imp 605 809
imp 817 9278
imp 9277 9279
all 9280
all 9281
* 173 1513
s 9283
= 7 9284
imp 9285 89
all 9286
imp 9287 89
* 1 9284
+ 9289 5
= 2205 9290
imp 9291 89
all 9292
imp 9293 89
imp 9294 89
imp 9288 9295
imp 9296 89
= 1136 598
imp 9298 89
all 9299
imp 9300 89
imp 9301 89
imp 595 9302
imp 9303 89
imp 9297 9304
imp 588 9305
all 9306
all 9307
= 767 720
imp 9309 89
all 9310
imp 9311 89
imp 9312 89
imp 718 9313
imp 9314 89
imp 9315 9250
imp 817 9316
imp 9308 9317
all 9318
all 9319
all 9320
* 173 2205
s 9322
= 7 9323
imp 9324 89
all 9325
imp 9326 89
* 1 9323
+ 9328 5
= 2295 9329
imp 9330 89
all 9331
imp 9332 89
imp 9333 89
imp 9327 9334
imp 9335 89
imp 9336 605
imp 588 9337
all 9338
all 9339
imp 824 9273
imp 817 9341
imp 9340 9342
all 9343
all 9344
all 9345
all 9346
= 2404 802
imp 9348 89
all 9349
imp 9350 89
imp 9351 89
imp 799 9352
imp 9353 89
imp 9354 605
imp 588 9355
all 9356
all 9357
= 2205 598
imp 9359 89
all 9360
imp 9361 89
imp 9362 89
imp 595 9363
imp 9364 89
imp 824 9365
imp 817 9366
imp 9358 9367
all 9368
all 9369
all 9370
all 9371
all 9372
spec 833 272 2060
spec 9373 132 9374
spec 9347 117 9375
spec 9321 17 9376
spec 9282 1404 9377
spec 9258 5 9378
spec 9231 1 9379
mp 9221 9380 2060
mp 5592 9381 2060
mp 271 9382 2060
mp 8905 9220 9383
mp 9109 9166 9384
intro 9385
= 25 767
imp 9387 89
all 9388
imp 9389 89
imp 1621 89
imp 9391 8346
imp 126 9392
spec 215 5 2060
spec 9393 596 9394
= 742 6
imp 9396 89
all 9397
imp 9398 89
imp 9399 126
spec 345 5 2060
spec 9400 596 9401
mp 5592 9402 2060
mp 9390 9395 9403
mp 9094 9404 2060
mp 1135 9386 9405
mp 1074 2060 9406
intro 9407
* 17 1136
s 9409
+ 9410 1
s 6
* 9412 132
s 9413
= 9411 9414
imp 9415 89
all 9416
imp 9417 89
* 1 9414
+ 9419 9409
= 272 9420
imp 9421 89
all 9422
imp 9423 89
imp 9424 89
imp 9418 9425
imp 9426 89
subst 1729 5 596 2060 3067
* 5759 132
s 9429
= 1139 9430
imp 9431 89
all 9432
imp 9433 89
* 1 9430
+ 9435 1137
= 272 9436
imp 9437 89
all 9438
imp 9439 89
imp 9440 89
imp 9434 9441
imp 9442 89
* 3378 117
s 9444
= 7 9445
imp 9446 89
all 9447
imp 9448 89
* 1 9445
+ 9450 5
= 132 9451
imp 9452 89
all 9453
imp 9454 89
imp 9455 89
imp 9449 9456
imp 9457 89
= 5747 9445
imp 9459 89
all 9460
imp 9461 89
+ 9450 596
= 132 9463
imp 9464 89
all 9465
imp 9466 89
imp 9467 89
imp 9462 9468
imp 9469 89
+ 3378 1
* 3860 132
s 9472
= 9471 9473
imp 9474 89
all 9475
imp 9476 89
* 1 9473
+ 9478 767
= 272 9479
imp 9480 89
all 9481
imp 9482 89
imp 9483 89
imp 9477 9484
imp 9485 89
= 7 9473
imp 9487 89
all 9488
imp 9489 89
+ 9478 5
= 272 9491
imp 9492 89
all 9493
imp 9494 89
imp 9495 89
imp 9490 9496
imp 9497 89
imp 9498 4089
imp 9486 9499
* 3923 272
s 9501
= 174 9502
imp 9503 89
all 9504
imp 9505 89
* 1 9502
+ 9507 17
= 589 9508
imp 9509 89
all 9510
imp 9511 89
imp 9512 89
imp 9506 9513
imp 9514 89
= 7 9502
imp 9516 89
all 9517
imp 9518 89
+ 9507 5
= 589 9520
imp 9521 89
all 9522
imp 9523 89
imp 9524 89
imp 9519 9525
imp 9526 89
imp 9527 109
imp 9515 9528
all 9529
= 174 9172
imp 9531 89
all 9532
imp 9533 89
+ 9177 17
= 596 9535
imp 9536 89
all 9537
imp 9538 89
imp 9539 89
imp 9534 9540
imp 9541 89
imp 9185 109
imp 9542 9543
all 9544
all 9545
= 767 539
imp 9547 89
all 9548
imp 9549 89
imp 9550 89
imp 537 9551
imp 9552 89
= 767 694
imp 9554 89
all 9555
imp 9556 89
imp 9557 89
imp 693 9558
imp 9559 89
imp 9560 109
imp 9553 9561
all 9562
all 9563
all 9564
spec 707 117 2060
spec 9565 17 9566
spec 9546 596 9567
spec 9530 589 9568
spec 9500 1 9569
* 3378 272
s 9571
= 5747 9572
imp 9573 89
all 9574
imp 9575 89
* 1 9572
+ 9577 596
= 589 9578
imp 9579 89
all 9580
imp 9581 89
imp 9582 89
imp 9576 9583
imp 9584 89
= 9471 3378
imp 9586 89
all 9587
imp 9588 89
+ 3860 1
= 9590 3860
imp 9591 89
all 9592
imp 9593 89
* 3860 589
s 9595
= 7 9596
imp 9597 89
all 9598
imp 9599 89
* 1 9596
+ 9601 5
= 596 9602
imp 9603 89
all 9604
imp 9605 89
imp 9606 89
imp 9600 9607
imp 9608 89
imp 9609 9498
imp 9594 9610
spec 9155 596 2060
spec 9611 589 9612
spec 97 1404 2060
mp 9589 9613 9614
mp 9585 9615 2060
mp 9470 9570 9616
= 174 502
imp 9618 89
all 9619
imp 9620 89
* 1 502
+ 9622 17
= 272 9623
imp 9624 89
all 9625
imp 9626 89
imp 9627 89
imp 9621 9628
imp 9629 89
subst 9630 5 596 2060 2060
mp 9458 9617 9631
subst 9443 589 1 9632 2060
subst 9427 596 5 9428 9633
mp 1074 2060 9634
intro 9635
mp 9094 9408 9636
intro 9637
dne 9638
intro 9639
intro 9640
gen 9641
gen 9642
mp 7672 2060 9643
mp 8880 9644 2060
intro 9645
mp 8883 9092 9646
intro 9647
mp 8886 9049 9648
intro 9649
mp 9047 9048 9650
intro 9651
intro 9652
mp 8909 2060 2060
intro 9654
intro 9655
mp 8911 2060 9656
intro 9657
dne 9658
mp 8909 9653 9659
intro 9660
mp 8880 2060 2060
intro 9662
intro 9663
mp 8911 2060 9664
intro 9665
dne 9666
mp 8880 9661 9667
intro 9668
mp 8912 9669 2060
mp 9013 2060 9670
intro 9671
gen 9672
mp 8914 2060 9673
intro 9674
dne 9675
mp 8983 2060 9676
intro 9677
gen 9678
mp 8917 8956 9679
intro 9680
dne 9681
intro 9682
mp 756 2060 2060
intro 9684
intro 9685
mp 855 2060 9686
intro 9687
dne 9688
mp 756 9683 9689
intro 9690
mp 853 2060 2060
intro 9692
intro 9693
mp 855 2060 9694
intro 9695
dne 9696
mp 853 9691 9697
intro 9698
mp 856 2060 2060
intro 9700
intro 9701
mp 858 2060 9702
intro 9703
dne 9704
mp 856 9699 9705
intro 9706
mp 858 2060 8591
intro 9708
dne 9709
mp 252 9707 9710
intro 9711
mp 859 9712 2060
mp 8892 2060 9713
intro 9714
gen 9715
mp 861 2060 9716
intro 9717
dne 9718
mp 8865 2060 9719
intro 9720
gen 9721
mp 864 2060 9722
intro 9723
dne 9724
intro 9725
gen 9726
gen 9727
gen 9728
mp 908 8838 9729
intro 9730
* 376 596
s 9732
= 7 9733
imp 9734 89
all 9735
imp 9736 89
* 1 9733
+ 9738 5
= 767 9739
imp 9740 89
all 9741
imp 9742 89
imp 9743 89
imp 9737 9744
imp 9745 89
imp 9746 89
all 9747
imp 809 89
all 9749
imp 9750 89
= 1136 264
imp 9752 89
all 9753
imp 9754 89
imp 9755 89
imp 262 9756
imp 9757 89
imp 9758 89
all 9759
imp 9760 89
all 9761
spec 413 589 2060
spec 9762 272 9763
spec 9751 5 9764
= 174 9733
imp 9766 89
all 9767
imp 9768 89
+ 9738 17
= 767 9770
imp 9771 89
all 9772
imp 9773 89
imp 9774 89
imp 9769 9775
imp 9776 89
* 638 767
s 9778
= 7 9779
imp 9780 89
all 9781
imp 9782 89
* 1 9779
+ 9784 5
= 800 9785
imp 9786 89
all 9787
imp 9788 89
imp 9789 89
imp 9783 9790
imp 9791 89
* 638 589
s 9793
= 174 9794
imp 9795 89
all 9796
imp 9797 89
* 1 9794
+ 9799 17
= 596 9800
imp 9801 89
all 9802
imp 9803 89
imp 9804 89
imp 9798 9805
imp 9806 89
= 7 9794
imp 9808 89
all 9809
imp 9810 89
+ 9799 5
= 596 9812
imp 9813 89
all 9814
imp 9815 89
imp 9816 89
imp 9811 9817
imp 9818 89
imp 9819 109
imp 9807 9820
* 640 596
s 9822
= 174 9823
imp 9824 89
all 9825
imp 9826 89
* 1 9823
+ 9828 17
= 767 9829
imp 9830 89
all 9831
imp 9832 89
imp 9833 89
imp 9827 9834
imp 9835 89
= 7 9823
imp 9837 89
all 9838
imp 9839 89
+ 9828 5
= 767 9841
imp 9842 89
all 9843
imp 9844 89
imp 9845 89
imp 9840 9846
imp 9847 89
imp 9848 109
imp 9836 9849
all 9850
* 376 767
s 9852
= 174 9853
imp 9854 89
all 9855
imp 9856 89
* 1 9853
+ 9858 17
= 800 9859
imp 9860 89
all 9861
imp 9862 89
imp 9863 89
imp 9857 9864
imp 9865 89
= 7 9853
imp 9867 89
all 9868
imp 9869 89
+ 9858 5
= 800 9871
imp 9872 89
all 9873
imp 9874 89
imp 9875 89
imp 9870 9876
imp 9877 89
imp 9878 109
imp 9866 9879
all 9880
all 9881
= 1136 539
imp 9883 89
all 9884
imp 9885 89
imp 9886 89
imp 537 9887
imp 9888 89
= 1136 694
imp 9890 89
all 9891
imp 9892 89
imp 9893 89
imp 693 9894
imp 9895 89
imp 9896 109
imp 9889 9897
all 9898
all 9899
all 9900
spec 707 272 2060
spec 9901 132 9902
spec 9882 17 9903
spec 9851 1 9904
spec 9821 5 9905
= 742 132
imp 9907 89
all 9908
imp 9909 89
= 639 272
imp 9911 89
all 9912
imp 9913 89
imp 9792 9819
imp 9914 9915
imp 760 9251
all 9917
spec 9918 17 2060
spec 9916 1 9919
mp 9910 9920 2060
mp 9746 9921 2060
mp 8293 9906 9922
mp 8479 9923 2060
subst 9792 1 5 9924 2060
mp 9777 2060 9925
intro 9926
gen 9927
mp 9748 9765 9928
intro 9929
dne 9930
intro 9931
intro 9932
intro 9933
gen 9934
gen 9935
gen 9936
gen 9937
gen 9938
gen 9939
gen 9940
mp 834 9731 9941
intro 9942
imp 441 361
imp 322 9944
all 9945
+ 272 17
+ 9947 1
= 9948 5
imp 9949 89
all 9950
imp 9951 89
imp 9952 89
imp 9946 9953
imp 9954 89
imp 9955 89
imp 322 9956
imp 9957 89
imp 9958 89
all 9959
+ 589 117
+ 9961 1
= 9962 5
imp 9963 89
all 9964
imp 9965 89
imp 9966 89
imp 364 9967
imp 9968 89
imp 9969 89
imp 322 9970
imp 9971 89
imp 9972 89
all 9973
imp 9974 89
spec 374 118 2060
spec 9975 5 9976
imp 809 271
imp 988 9978
all 9979
all 9980
imp 9981 89
imp 1231 9982
imp 9983 89
imp 9984 89
all 9985
imp 9986 89
imp 9987 89
all 9988
imp 9989 89
imp 776 727
imp 760 9991
all 9992
all 9993
imp 9994 89
all 9995
imp 4821 361
imp 322 9997
all 9998
= 1505 5
imp 10000 89
all 10001
imp 10002 89
imp 809 727
imp 988 10004
all 10005
all 10006
imp 10007 89
all 10008
imp 10009 89
imp 10003 10010
imp 9999 10011
imp 322 10012
imp 9250 727
imp 588 10014
all 10015
all 10016
imp 10017 89
all 10018
imp 10019 89
imp 4923 10020
imp 364 10021
imp 322 10022
all 10023
= 1513 598
imp 10025 89
all 10026
imp 10027 89
imp 10028 89
imp 595 10029
imp 10030 89
imp 10031 727
imp 588 10032
all 10033
all 10034
imp 10035 89
all 10036
imp 10037 89
imp 8342 10038
imp 364 10039
imp 322 10040
all 10041
all 10042
spec 740 132 2060
spec 10043 117 10044
spec 10024 17 10045
spec 10013 1 10046
mp 322 10047 2060
mp 9946 10048 2060
= 1124 9947
imp 10050 89
all 10051
imp 10052 89
= 1505 9961
imp 10054 89
all 10055
imp 10056 89
imp 9966 10003
imp 10057 10058
imp 113 4923
imp 4887 10060
all 10061
spec 130 132 2060
spec 10062 7138 10063
spec 10059 1 10064
= 7138 7138
spec 10051 5 2060
refl 7138
law 10068
mp 10066 10067 10069
intro 10070
mp 10053 10065 10071
mp 9952 10072 2060
mp 2730 10049 10073
imp 9250 271
imp 1135 10075
all 10076
all 10077
imp 10078 89
imp 2605 10079
imp 10080 89
imp 10081 89
all 10082
imp 10083 89
imp 10084 89
all 10085
imp 10086 89
* 640 117
s 10088
= 639 10089
imp 10090 89
all 10091
imp 10092 89
* 1 10089
+ 10094 132
= 5 10095
imp 10096 89
all 10097
imp 10098 89
imp 10099 89
imp 10093 10100
imp 10101 89
= 132 8898
imp 10103 89
all 10104
imp 10105 89
imp 10106 89
imp 8896 10107
imp 10108 89
= 117 8898
imp 10110 89
all 10111
imp 10112 89
imp 10113 89
imp 8896 10114
imp 10115 89
imp 10109 10116
imp 988 10117
all 10118
all 10119
imp 10120 89
imp 10102 10121
imp 10122 89
imp 10123 89
all 10124
imp 4821 493
imp 322 10126
all 10127
= 8 589
imp 10129 89
all 10130
imp 10131 89
imp 10132 574
imp 322 10133
all 10134
* 866 132
s 10136
= 174 10137
imp 10138 89
all 10139
imp 10140 89
* 1 10137
+ 10142 17
= 5 10143
imp 10144 89
all 10145
imp 10146 89
imp 10147 89
imp 10141 10148
imp 10149 89
= 272 598
imp 10151 89
all 10152
imp 10153 89
imp 10154 89
imp 595 10155
imp 10156 89
imp 10157 612
imp 1135 10158
all 10159
all 10160
imp 10161 89
imp 10150 10162
imp 10163 89
imp 10164 89
all 10165
imp 10166 89
imp 357 10167
imp 10135 10168
imp 570 10169
imp 357 445
imp 322 10171
all 10172
= 5 8472
imp 10174 89
all 10175
imp 10176 89
imp 10177 89
imp 8471 10178
imp 10179 89
= 589 769
imp 10181 89
all 10182
imp 10183 89
imp 10184 89
imp 766 10185
imp 10186 89
= 117 769
imp 10188 89
all 10189
imp 10190 89
imp 10191 89
imp 766 10192
imp 10193 89
imp 10187 10194
imp 588 10195
all 10196
all 10197
imp 10198 89
imp 10180 10199
imp 10200 89
imp 10201 89
all 10202
imp 10203 89
imp 441 10204
imp 10173 10205
imp 437 10206
all 10207
spec 628 1 2060
spec 627 5 10209
spec 10208 117 10210
spec 10170 17 10211
mp 318 10212 2060
mp 10128 10213 2060
= 9962 17
imp 10215 89
all 10216
imp 10217 89
= 118 9961
imp 10219 89
all 10220
imp 10221 89
+ 596 132
= 133 10223
imp 10224 89
all 10225
imp 10226 89
+ 10223 1
= 10228 5
imp 10229 89
all 10230
imp 10231 89
imp 10232 712
imp 10227 10233
spec 3291 9947 3292
spec 10234 5 10235
+ 17 272
= 10237 9947
spec 10220 272 2060
spec 7086 272 7087
mp 10238 10239 10240
intro 10241
mp 10222 10236 10242
mp 10218 10243 2060
mp 122 10214 10244
= 5689 1406
imp 10246 89
all 10247
imp 10248 89
+ 1411 589
= 17 10250
imp 10251 89
all 10252
imp 10253 89
imp 10254 89
imp 10249 10255
imp 10256 89
imp 9273 271
imp 1400 10258
all 10259
all 10260
imp 10261 89
imp 10257 10262
imp 10263 89
imp 10264 89
all 10265
imp 10266 89
imp 10267 89
all 10268
imp 10269 89
spec 10268 1 2060
imp 809 10116
imp 988 10272
all 10273
all 10274
imp 10275 89
imp 10102 10276
imp 10277 89
spec 10082 17 2060
mp 10102 2060 2060
= 272 9178
imp 10281 89
all 10282
imp 10283 89
imp 10284 89
imp 9176 10285
imp 10286 89
= 132 9178
imp 10288 89
all 10289
imp 10290 89
imp 10291 89
imp 9176 10292
imp 10293 89
imp 10287 10294
imp 8338 10295
= 272 769
imp 10297 89
all 10298
imp 10299 89
imp 10300 89
imp 766 10301
imp 10302 89
imp 10187 10303
imp 1400 10304
all 10305
spec 10306 5 2060
spec 10296 1 10307
mp 988 10308 2060
* 376 800
s 10310
= 7 10311
imp 10312 89
all 10313
imp 10314 89
* 1 10311
+ 10316 5
= 1136 10317
imp 10318 89
all 10319
imp 10320 89
imp 10321 89
imp 10315 10322
imp 10323 89
imp 10324 10287
imp 8338 10325
imp 9273 10187
imp 1400 10327
all 10328
spec 10329 5 2060
spec 10326 1 10330
mp 988 10331 2060
mp 809 10332 2060
mp 10109 10309 10333
intro 10334
intro 10335
gen 10336
gen 10337
mp 10275 10280 10338
intro 10339
mp 10278 10279 10340
intro 10341
mp 10084 10271 10342
intro 10343
intro 10344
mp 10120 2060 2060
intro 10346
intro 10347
mp 10122 2060 10348
intro 10349
dne 10350
mp 10120 10345 10351
intro 10352
intro 10280
intro 10354
mp 10122 2060 10355
intro 10356
dne 10357
mp 10102 10353 10358
intro 10359
mp 10123 10360 2060
mp 10270 2060 10361
intro 10362
gen 10363
mp 10125 10245 10364
intro 10365
dne 10366
mp 10087 2060 10367
intro 10368
gen 10369
mp 9996 10074 10370
intro 10371
dne 10372
intro 10373
mp 9952 2060 2060
intro 10375
intro 10376
mp 9954 2060 10377
intro 10378
dne 10379
mp 9952 10374 10380
intro 10381
mp 9946 2060 2060
intro 10383
intro 10384
mp 9954 2060 10385
intro 10386
dne 10387
mp 9946 10382 10388
intro 10389
mp 9955 2060 2060
intro 10391
intro 10392
mp 9957 2060 10393
intro 10394
dne 10395
mp 9955 10390 10396
intro 10397
mp 322 2060 2060
intro 10399
intro 10400
mp 9957 2060 10401
intro 10402
dne 10403
mp 322 10398 10404
intro 10405
mp 9958 10406 2060
mp 9990 2060 10407
intro 10408
gen 10409
mp 9960 9977 10410
intro 10411
dne 10412
gen 10413
gen 10414
gen 10415
gen 10416
mp 793 9943 10417
intro 10418
= 174 132
imp 10420 89
all 10421
imp 10422 89
imp 776 10116
imp 10423 10424
all 10425
all 10426
imp 10427 89
all 10428
imp 10429 89
imp 357 10430
all 10431
= 25 17
imp 10433 89
all 10434
imp 10435 89
spec 10431 5 2060
spec 97 5 2060
mp 10436 10437 10438
intro 10439
= 174 638
imp 10441 89
all 10442
imp 10443 89
imp 10444 10424
all 10445
all 10446
imp 10447 89
all 10448
imp 10449 89
imp 500 10450
imp 10431 10451
all 10452
= 2 17
imp 10454 89
all 10455
imp 10456 89
imp 256 728
all 10458
all 10459
imp 10460 89
all 10461
imp 10462 89
imp 10457 10463
ind 10431
= 0 264
imp 10466 89
all 10467
imp 10468 89
imp 10469 89
imp 262 10470
imp 10471 89
imp 8905 10472
imp 256 10473
all 10474
all 10475
spec 10461 0 2060
= 174 17
imp 10478 89
all 10479
imp 10480 89
spec 186 5 2060
= 742 0
imp 10483 89
all 10484
imp 10485 89
imp 102 8346
imp 10486 10487
spec 8359 0 8360
spec 10488 5 10489
mp 256 10490 2060
spec 102 5 2060
mp 10457 10491 10492
mp 10481 10482 10493
intro 10494
dne 10495
intro 10496
intro 10497
gen 10498
gen 10499
mp 10476 10477 10500
intro 10501
intro 10502
mp 10464 10465 10503
mp 357 2060 2060
imp 809 612
imp 2756 10506
all 10507
all 10508
imp 10509 89
all 10510
imp 10511 89
imp 9185 89
all 10513
imp 776 89
all 10515
imp 10516 89
= 800 264
imp 10518 89
all 10519
imp 10520 89
imp 10521 89
imp 262 10522
imp 10523 89
imp 10524 89
all 10525
imp 10526 89
all 10527
spec 413 272 2060
spec 10528 132 10529
spec 10517 5 10530
imp 9250 10194
imp 870 10532
all 10533
all 10534
imp 10535 89
all 10536
imp 10537 89
* 638 272
s 10539
= 174 10540
imp 10541 89
all 10542
imp 10543 89
* 1 10540
+ 10545 17
= 5 10546
imp 10547 89
all 10548
imp 10549 89
imp 10550 89
imp 10544 10551
imp 10552 89
imp 10303 10194
imp 760 10554
all 10555
all 10556
imp 10557 89
imp 10553 10558
imp 10559 89
imp 10560 89
all 10561
imp 4821 4829
imp 322 10563
all 10564
* 640 589
s 10566
= 174 10567
imp 10568 89
all 10569
imp 10570 89
* 1 10567
+ 10572 17
= 5 10573
imp 10574 89
all 10575
imp 10576 89
imp 10577 89
imp 10571 10578
imp 10579 89
= 589 802
imp 10581 89
all 10582
imp 10583 89
imp 10584 89
imp 799 10585
imp 10586 89
= 117 802
imp 10588 89
all 10589
imp 10590 89
imp 10591 89
imp 799 10592
imp 10593 89
imp 10587 10594
imp 988 10595
all 10596
all 10597
imp 10598 89
imp 10580 10599
imp 10600 89
imp 10601 89
all 10602
imp 10603 89
imp 4821 10604
imp 10565 10605
imp 7903 10606
= 309 589
imp 10608 89
all 10609
imp 10610 89
imp 357 4842
imp 322 10612
all 10613
= 5 9770
imp 10615 89
all 10616
imp 10617 89
imp 10618 89
imp 9769 10619
imp 10620 89
= 596 9243
imp 10622 89
all 10623
imp 10624 89
imp 10625 89
imp 9241 10626
imp 10627 89
= 117 9243
imp 10629 89
all 10630
imp 10631 89
imp 10632 89
imp 9241 10633
imp 10634 89
imp 10628 10635
imp 588 10636
all 10637
all 10638
imp 10639 89
imp 10621 10640
imp 10641 89
imp 10642 89
all 10643
imp 10644 89
imp 10132 10645
imp 10614 10646
imp 10611 10647
all 10648
= 767 598
imp 10650 89
all 10651
imp 10652 89
imp 10653 89
imp 595 10654
imp 10655 89
imp 10656 612
imp 588 10657
all 10658
all 10659
imp 10660 89
imp 584 10661
imp 10662 89
imp 10663 89
all 10664
imp 10665 89
imp 357 10666
imp 577 10667
imp 570 10668
all 10669
all 10670
spec 628 5 2060
spec 10671 117 10672
spec 10649 17 10673
spec 10607 1 10674
mp 437 10675 2060
= 8 596
imp 10677 89
all 10678
imp 10679 89
imp 10680 4829
imp 322 10681
spec 10682 1 2060
mp 322 10683 2060
= 133 589
imp 10685 89
all 10686
imp 10687 89
= 25 272
imp 10689 89
all 10690
imp 10691 89
imp 2730 113
imp 10692 10693
spec 130 1 2060
spec 129 117 10695
spec 10694 272 10696
mp 441 10697 2060
mp 10688 10698 2060
mp 10132 10684 10699
intro 10700
intro 10701
gen 10702
mp 448 10676 10703
= 2199 132
imp 10705 89
all 10706
imp 10707 89
imp 8342 113
imp 9390 10709
spec 129 589 10695
spec 10710 117 10711
* 638 596
s 10713
= 7 10714
imp 10715 89
all 10716
imp 10717 89
* 1 10714
+ 10719 5
= 767 10720
imp 10721 89
all 10722
imp 10723 89
imp 10724 89
imp 10718 10725
imp 10726 89
= 8 767
imp 10728 89
all 10729
imp 10730 89
imp 10727 10731
= 8 800
imp 10733 89
all 10734
imp 10735 89
imp 809 10736
all 10737
= 8 1136
imp 10739 89
all 10740
imp 10741 89
imp 9758 10742
all 10743
all 10744
spec 633 589 2060
spec 10745 272 10746
spec 10738 17 10747
spec 10732 1 10748
mp 9185 10749 2060
mp 10680 10712 10750
mp 10708 10751 2060
mp 441 10704 10752
imp 9273 10594
imp 6835 10754
all 10755
all 10756
imp 10757 89
all 10758
imp 10759 89
spec 10758 1 2060
= 5 272
imp 10762 89
= 742 596
imp 10764 89
all 10765
imp 10766 89
= 589 9871
imp 10768 89
all 10769
imp 10770 89
imp 10771 89
imp 9870 10772
imp 10773 89
= 132 9871
imp 10775 89
all 10776
imp 10777 89
imp 10778 89
imp 9870 10779
imp 10780 89
imp 10774 10781
imp 10767 10782
= 272 9243
imp 10784 89
all 10785
imp 10786 89
imp 10787 89
imp 9241 10788
imp 10789 89
imp 10628 10790
imp 1135 10791
all 10792
spec 10793 5 2060
spec 10783 1 10794
mp 760 10795 2060
* 376 1136
s 10797
= 7 10798
imp 10799 89
all 10800
imp 10801 89
* 1 10798
+ 10803 5
= 1513 10804
imp 10805 89
all 10806
imp 10807 89
imp 10808 89
imp 10802 10809
imp 10810 89
imp 10811 10774
imp 10767 10812
imp 9297 10628
imp 1135 10814
all 10815
spec 10816 5 2060
spec 10813 1 10817
mp 760 10818 2060
mp 9250 10819 2060
mp 10303 10796 10820
intro 10821
= 25 589
imp 10823 89
all 10824
imp 10825 89
spec 9393 272 9394
spec 9400 272 9401
mp 870 10828 2060
mp 10826 10827 10829
mp 10763 10830 2060
mp 760 10822 10831
mp 10194 2060 10832
intro 10833
* 6 767
s 10835
= 174 10836
imp 10837 89
all 10838
imp 10839 89
* 1 10836
+ 10841 17
= 132 10842
imp 10843 89
all 10844
imp 10845 89
imp 10846 89
imp 10840 10847
imp 10848 89
subst 1729 5 272 2060 3067
* 866 800
s 10851
= 7 10852
imp 10853 89
all 10854
imp 10855 89
* 1 10852
+ 10857 5
= 1136 10858
imp 10859 89
all 10860
imp 10861 89
imp 10862 89
imp 10856 10863
imp 10864 89
* 1404 767
s 10866
= 7 10867
imp 10868 89
all 10869
imp 10870 89
* 1 10867
+ 10872 5
= 132 10873
imp 10874 89
all 10875
imp 10876 89
imp 10877 89
imp 10871 10878
imp 10879 89
= 639 10852
imp 10881 89
all 10882
imp 10883 89
+ 10857 132
= 1136 10885
imp 10886 89
all 10887
imp 10888 89
imp 10889 89
imp 10884 10890
imp 10891 89
* 1404 1136
s 10893
= 1962 10894
imp 10895 89
all 10896
imp 10897 89
* 1 10894
+ 10899 272
= 1513 10900
imp 10901 89
all 10902
imp 10903 89
imp 10904 89
imp 10898 10905
imp 10906 89
= 7 10894
imp 10908 89
all 10909
imp 10910 89
+ 10899 5
= 1513 10912
imp 10913 89
all 10914
imp 10915 89
imp 10916 89
imp 10911 10917
imp 10918 89
imp 10919 2726
imp 10907 10920
* 3378 1513
s 10922
= 174 10923
imp 10924 89
all 10925
imp 10926 89
* 1 10923
+ 10928 17
= 2205 10929
imp 10930 89
all 10931
imp 10932 89
imp 10933 89
imp 10927 10934
imp 10935 89
= 7 10923
imp 10937 89
all 10938
imp 10939 89
+ 10928 5
= 2205 10941
imp 10942 89
all 10943
imp 10944 89
imp 10945 89
imp 10940 10946
imp 10947 89
imp 10948 109
imp 10936 10949
all 10950
* 376 2205
s 10952
= 174 10953
imp 10954 89
all 10955
imp 10956 89
* 1 10953
+ 10958 17
= 2295 10959
imp 10960 89
all 10961
imp 10962 89
imp 10963 89
imp 10957 10964
imp 10965 89
= 7 10953
imp 10967 89
all 10968
imp 10969 89
+ 10958 5
= 2295 10971
imp 10972 89
all 10973
imp 10974 89
imp 10975 89
imp 10970 10976
imp 10977 89
imp 10978 109
imp 10966 10979
all 10980
all 10981
= 2404 539
imp 10983 89
all 10984
imp 10985 89
imp 10986 89
imp 537 10987
imp 10988 89
= 2404 694
imp 10990 89
all 10991
imp 10992 89
imp 10993 89
imp 693 10994
imp 10995 89
imp 10996 109
imp 10989 10997
all 10998
all 10999
all 11000
spec 707 800 2060
spec 11001 767 11002
spec 10982 272 11003
spec 10951 117 11004
spec 10921 1 11005
mp 10892 11006 2060
mp 10865 11007 2060
subst 10880 117 1 11008 2060
intro 11009
* 6 1136
s 11011
= 174 11012
imp 11013 89
all 11014
imp 11015 89
* 1 11012
+ 11017 17
= 1513 11018
imp 11019 89
all 11020
imp 11021 89
imp 11022 89
imp 11016 11023
imp 11024 89
= 1 589
refl 272
law 11027
subst 11026 272 5 10850 11028
subst 11025 5 272 11029 2060
mp 10865 11010 11030
subst 10849 272 5 10850 11031
mp 10194 2060 11032
intro 11033
mp 10763 10834 11034
intro 11035
dne 11036
intro 11037
intro 11038
gen 11039
gen 11040
mp 10535 10761 11041
intro 11042
intro 11043
mp 10557 2060 2060
intro 11045
intro 11046
mp 10559 2060 11047
intro 11048
dne 11049
mp 10557 11044 11050
intro 11051
mp 10553 2060 2060
intro 11053
intro 11054
mp 10559 2060 11055
intro 11056
dne 11057
mp 10553 11052 11058
intro 11059
mp 10560 11060 2060
mp 10760 2060 11061
intro 11062
gen 11063
mp 10562 10753 11064
intro 11065
dne 11066
mp 10538 2060 11067
intro 11068
gen 11069
mp 10514 10531 11070
intro 11071
dne 11072
mp 10512 2060 11073
intro 11074
gen 11075
mp 10429 10505 11076
intro 11077
dne 11078
intro 11079
= 25 173
imp 11081 89
all 11082
imp 11083 89
imp 191 113
imp 11084 11085
spec 129 198 10695
spec 11086 17 11087
spec 107 1 2060
mp 107 11088 11089
mp 500 11090 2060
mp 357 11080 11091
intro 11092
intro 11093
gen 11094
mp 10453 10504 11095
mp 10432 10440 11096
intro 11097
intro 11098
intro 11099
gen 11100
gen 11101
gen 11102
gen 11103
mp 741 10419 11104
intro 11105
+ 547 5
= 11107 272
imp 11108 89
all 11109
imp 11110 89
imp 11111 89
imp 693 11112
imp 11113 89
+ 547 17
= 11115 272
imp 11116 89
all 11117
imp 11118 89
imp 11119 89
imp 537 11120
imp 11121 89
= 742 10540
imp 11123 89
all 11124
imp 11125 89
* 10540 1
+ 11127 117
= 11128 589
imp 11129 89
all 11130
imp 11131 89
imp 11132 89
imp 11126 11133
imp 11134 89
= 7 10540
imp 11136 89
all 11137
imp 11138 89
+ 11127 5
= 11140 589
imp 11141 89
all 11142
imp 11143 89
imp 11144 89
imp 11139 11145
imp 11146 89
imp 11147 1621
imp 11135 11148
* 10567 1
+ 11150 17
= 11151 596
imp 11152 89
all 11153
imp 11154 89
imp 11155 89
imp 10571 11156
imp 11157 89
= 7 10567
imp 11159 89
all 11160
imp 11161 89
+ 11150 5
= 11163 596
imp 11164 89
all 11165
imp 11166 89
imp 11167 89
imp 11162 11168
imp 11169 89
imp 11170 109
imp 11158 11171
all 11172
= 664 767
imp 11174 89
all 11175
imp 11176 89
imp 11177 89
imp 663 11178
imp 11179 89
= 382 767
imp 11181 89
all 11182
imp 11183 89
imp 11184 89
imp 380 11185
imp 11186 89
imp 11187 109
imp 11180 11188
all 11189
all 11190
spec 683 132 2060
spec 11191 257 11192
spec 11173 5 11193
spec 11149 1 11194
+ 10545 5
= 589 11196
imp 11197 89
all 11198
imp 11199 89
imp 11200 89
imp 11139 11201
imp 11202 89
imp 11203 11147
* 591 1
+ 11205 5
= 11206 596
imp 11207 89
all 11208
imp 11209 89
imp 11210 89
imp 595 11211
imp 11212 89
imp 605 11213
all 11214
= 767 264
imp 11216 89
all 11217
imp 11218 89
imp 11219 89
imp 262 11220
imp 11221 89
= 396 767
imp 11223 89
all 11224
imp 11225 89
imp 11226 89
imp 262 11227
imp 11228 89
imp 11222 11229
all 11230
all 11231
spec 688 132 2060
spec 11232 117 11233
spec 11215 17 11234
spec 11204 5 11235
mp 546 11236 2060
mp 11122 11195 11237
spec 11204 1 11235
mp 701 11239 2060
mp 11114 11238 11240
intro 11241
intro 11242
gen 11243
gen 11244
gen 11245
gen 11246
gen 11247
mp 708 11106 11248
intro 11249
mp 262 2060 2060
intro 11251
intro 11252
mp 270 2060 11253
intro 11254
dne 11255
mp 262 2060 11256
mp 268 2060 2060
intro 11258
intro 11259
mp 270 2060 11260
intro 11261
dne 11262
spec 11117 1 2060
* 505 5
+ 11265 17
= 11266 1
subst 8025 132 264 2060 8027
= 11266 42
= 547 538
spec 66 258 2060
spec 11270 1 11271
refl 396
law 11273
subst 11269 395 263 11272 11274
subst 11267 264 132 11268 11275
mp 397 11264 11276
intro 11277
mp 11119 2060 11278
intro 11279
gen 11280
mp 267 11263 11281
intro 11282
dne 11283
mp 400 11257 11284
intro 11285
intro 11286
gen 11287
gen 11288
gen 11289
gen 11290
mp 689 11250 11291
intro 11292
imp 650 89
all 11294
+ 645 17
= 646 11296
+ 1 132
= 11298 7085
= 132 117
imp 11299 11300
= 7064 13
= 272 5
imp 11302 11303
all 11304
spec 46 117 2060
spec 11305 17 11306
spec 11301 645 11307
+ 8150 132
= 11309 1
= 589 1
* 640 1
+ 11312 117
+ 8150 117
= 11313 11314
= 742 640
imp 11316 89
all 11317
imp 11318 89
= 639 866
imp 11320 89
all 11321
imp 11322 89
+ 1008 117
= 11324 589
+ 11312 132
= 11326 589
imp 11327 209
imp 11325 11328
imp 11323 11329
= 1962 1404
imp 11331 89
all 11332
imp 11333 89
+ 1156 132
= 11335 596
* 866 1
+ 11337 272
= 11338 596
imp 11339 209
imp 11336 11340
imp 11334 11341
all 11342
= 5689 3378
imp 11344 89
all 11345
imp 11346 89
+ 1405 272
= 11348 767
* 1404 1
+ 11350 17
= 11351 767
imp 11352 209
imp 11349 11353
imp 11347 11354
all 11355
all 11356
= 639 3860
imp 11358 89
all 11359
imp 11360 89
+ 3379 117
= 11362 800
* 3378 1
+ 11364 17
= 11365 800
imp 11366 209
imp 11363 11367
imp 11361 11368
all 11369
all 11370
all 11371
= 646 1136
= 649 1136
imp 11374 209
imp 11373 11375
imp 644 11376
all 11377
all 11378
all 11379
all 11380
spec 658 272 2060
spec 11381 132 11382
spec 11372 17 11383
spec 11357 117 11384
spec 11343 1 11385
spec 11330 5 11386
mp 11319 11387 2060
mp 650 11388 2060
mp 647 11389 2060
mp 113 3199 11390
= 1962 866
imp 11392 89
all 11393
imp 11394 89
= 11309 589
= 11313 589
imp 11397 357
imp 11396 11398
imp 11395 11399
= 5689 1404
imp 11401 89
all 11402
imp 11403 89
+ 1156 272
= 11405 596
+ 11337 132
= 11407 596
imp 11408 209
imp 11406 11409
imp 11404 11410
all 11411
= 5747 3378
imp 11413 89
all 11414
imp 11415 89
+ 1405 589
= 11417 767
imp 11418 11353
imp 11416 11419
all 11420
all 11421
spec 11372 117 11383
spec 11422 17 11423
spec 11412 5 11424
spec 11400 1 11425
mp 644 11426 2060
mp 647 11427 2060
mp 650 11428 2060
mp 209 11391 11429
subst 1729 5 1 11430 3067
subst 1672 1 5 11431 3137
refl 11296
law 11433
subst 11315 5 1 11432 11434
= 1 11324
refl 649
law 11437
subst 11436 649 272 2060 11438
subst 11311 649 11296 11435 11439
subst 11310 272 11296 11440 2060
mp 11297 11308 11441
mp 7794 2060 11442
intro 11443
gen 11444
mp 11295 2060 11445
intro 11446
dne 11447
mp 37 2060 11448
intro 11449
gen 11450
mp 667 2060 11451
intro 11452
dne 11453
intro 11454
mp 675 2060 2060
intro 11456
intro 11457
mp 677 2060 11458
intro 11459
dne 11460
mp 675 11455 11461
intro 11462
mp 380 2060 2060
intro 11464
intro 11465
mp 677 2060 11466
intro 11467
dne 11468
mp 380 11463 11469
intro 11470
mp 678 11471 2060
intro 11472
mp 668 2060 2060
intro 11474
intro 11475
mp 670 2060 11476
intro 11477
dne 11478
mp 668 11473 11479
intro 11480
mp 663 2060 2060
intro 11482
intro 11483
mp 670 2060 11484
intro 11485
dne 11486
mp 663 11481 11487
intro 11488
mp 671 11489 2060
intro 11490
intro 11491
gen 11492
gen 11493
gen 11494
gen 11495
mp 684 11293 11496
intro 11497
s 11309
+ 11499 1
= 11500 11309
imp 11501 89
all 11502
imp 11503 89
spec 186 646 2060
+ 11324 1
= 11506 11309
imp 11507 89
all 11508
imp 11509 89
= 11500 11324
imp 11511 89
all 11512
imp 11513 89
+ 8517 272
s 11515
+ 11516 1
* 866 17
+ 11518 132
= 11517 11519
imp 11520 89
all 11521
imp 11522 89
+ 11519 1
= 11524 5
imp 11525 89
all 11526
imp 11527 89
= 11517 5
imp 11529 89
all 11530
imp 11531 89
imp 11528 11532
imp 11523 11533
* 1404 132
+ 11535 589
s 11536
+ 11537 1
= 11538 17
imp 11539 89
all 11540
imp 11541 89
= 11538 5
imp 11543 89
all 11544
imp 11545 89
imp 113 11546
imp 11542 11547
all 11548
s 646
spec 130 11550 2060
spec 11549 649 11551
spec 11534 646 11552
+ 8150 640
+ 11554 1
= 11555 11324
imp 11556 89
all 11557
imp 11558 89
= 11500 11554
imp 11560 89
all 11561
imp 11562 89
+ 8517 866
= 11517 11564
imp 11565 89
all 11566
imp 11567 89
+ 11564 1
= 11569 5
imp 11570 89
all 11571
imp 11572 89
imp 11573 11532
imp 11568 11574
+ 645 638
spec 11549 11576 11551
spec 11575 649 11577
+ 8150 638
+ 11579 1
= 11580 11554
imp 11581 89
all 11582
imp 11583 89
= 11500 11579
imp 11585 89
all 11586
imp 11587 89
+ 8517 640
= 11517 11589
imp 11590 89
all 11591
imp 11592 89
+ 11589 1
= 11594 5
imp 11595 89
all 11596
imp 11597 89
imp 11598 11532
imp 11593 11599
+ 645 376
spec 11549 11601 11551
spec 11600 11576 11602
= 11550 11601
= 11499 1
imp 11605 11532
spec 115 11550 2060
spec 11606 11601 11607
= 1 11579
addS 645 117
law 11610
refl 11601
law 11612
subst 11609 11601 11550 11611 11613
mp 11604 11608 11614
mp 11588 11603 11615
+ 8150 1
= 11617 8150
imp 11618 89
all 11619
imp 11620 89
+ 8517 1
= 11622 8517
imp 11623 89
all 11624
imp 11625 89
= 1962 5
imp 11627 89
all 11628
imp 11629 89
+ 8517 5
= 11594 11631
imp 11632 89
all 11633
imp 11634 89
imp 11630 11635
imp 11626 11636
+ 11535 1
= 11638 11535
imp 11639 89
all 11640
imp 11641 89
+ 11535 17
+ 11643 1
+ 11535 5
= 11644 11645
imp 11646 89
all 11647
imp 11648 89
imp 113 11649
imp 11642 11650
all 11651
+ 9571 1
= 11653 117
imp 11654 89
all 11655
imp 11656 89
+ 9571 17
+ 11658 1
= 11659 140
imp 11660 89
all 11661
imp 11662 89
imp 113 11663
imp 11657 11664
all 11665
all 11666
spec 149 645 2060
spec 11667 645 11668
spec 11652 376 11669
spec 11637 638 11670
spec 97 645 2060
mp 11621 11671 11672
mp 644 11673 2060
mp 11584 11616 11674
mp 11563 11578 11675
+ 1008 1
= 11677 11324
imp 11678 89
all 11679
imp 11680 89
= 11555 1008
imp 11682 89
all 11683
imp 11684 89
= 11569 11518
imp 11686 89
all 11687
imp 11688 89
+ 11518 1
= 11690 5
imp 11691 89
all 11692
imp 11693 89
imp 11694 11573
imp 11689 11695
+ 11535 1404
+ 11697 1
= 11698 17
imp 11699 89
all 11700
imp 11701 89
= 11698 5
imp 11703 89
all 11704
imp 11705 89
imp 113 11706
imp 11702 11707
all 11708
spec 130 11576 2060
spec 11709 648 11710
spec 11696 649 11711
* 640 173
+ 11713 1
= 11714 1008
imp 11715 89
all 11716
imp 11717 89
= 11555 11713
imp 11719 89
all 11720
imp 11721 89
* 866 376
= 11569 11723
imp 11724 89
all 11725
imp 11726 89
+ 11723 1
= 11728 5
imp 11729 89
all 11730
imp 11731 89
imp 11732 11573
imp 11727 11733
* 638 6
spec 11709 11735 11710
spec 11734 648 11736
= 11576 11735
= 11554 1
imp 11739 11573
spec 115 11576 2060
spec 11740 11735 11741
= 1 11713
mulS 638 5
law 11744
refl 11735
law 11746
subst 11743 11735 11576 11745 11747
mp 11738 11742 11748
mp 11722 11737 11749
= 11728 1156
imp 11751 89
all 11752
imp 11753 89
imp 8346 11754
imp 8516 11755
= 5747 1404
imp 11757 89
all 11758
imp 11759 89
* 1404 17
+ 11761 1
= 11762 1405
imp 11763 89
all 11764
imp 11765 89
imp 113 11766
imp 11760 11767
all 11768
= 9471 117
imp 11770 89
all 11771
imp 11772 89
* 3378 17
+ 11774 1
= 11775 153
imp 11776 89
all 11777
imp 11778 89
imp 113 11779
imp 11773 11780
all 11781
all 11782
spec 162 638 2060
spec 11783 638 11784
spec 11769 6 11785
spec 11756 1 11786
mp 8512 11787 8550
mp 191 11788 2060
mp 11718 11750 11789
mp 11685 11712 11790
= 649 649
spec 11679 17 2060
mp 11792 11793 11438
intro 11794
mp 11681 11791 11795
mp 11559 11676 11796
mp 11514 11553 11797
= 649 646
= 11324 1
imp 11800 11528
spec 115 649 2060
spec 11801 646 11802
= 1 11309
refl 646
law 11805
subst 11804 646 272 2060 11806
subst 11800 272 646 11807 2060
mp 11799 11803 11808
mp 11510 11798 11809
mp 11504 11505 11810
intro 11811
imp 209 89
spec 636 1 2060
spec 635 5 11814
mp 11813 11815 2060
mp 191 11812 11816
intro 11817
dne 11818
intro 11819
intro 11820
intro 11821
gen 11822
gen 11823
gen 11824
gen 11825
gen 11826
gen 11827
mp 659 11498 11828
intro 11829
imp 1672 89
spec 215 1 2060
spec 214 5 11832
imp 365 357
spec 211 5 2060
spec 11834 1 11835
mp 205 11836 2060
mp 209 11833 11837
imp 1621 126
spec 115 5 2060
spec 11839 1 11840
subst 1672 1 5 2060 3137
mp 109 11841 11842
mp 113 2060 11843
intro 11844
mp 11831 11838 11845
intro 11846
gen 11847
gen 11848
mp 637 11830 11849
intro 11850
+ 5 263
= 11852 132
spec 10690 263 2060
* 5 505
+ 17 11855
= 11856 1
= 25 42
spec 15 5 2060
spec 11858 263 11859
subst 11857 264 132 11268 11860
mp 11853 11854 11861
intro 11862
mp 10692 2060 11863
intro 11864
gen 11865
mp 267 11263 11866
intro 11867
dne 11868
intro 11869
gen 11870
gen 11871
gen 11872
gen 11873
mp 634 11851 11874
intro 11875
= 7 132
imp 11877 89
all 11878
imp 11879 89
* 6 272
s 11881
* 11882 1
* 10540 17
s 11884
= 11883 11885
imp 11886 89
all 11887
imp 11888 89
imp 11880 11889
all 11890
imp 11891 89
all 11892
imp 209 445
imp 322 11894
all 11895
* 6 589
s 11897
* 11898 1
* 9172 17
s 11900
= 11899 11901
imp 11902 89
all 11903
imp 11904 89
imp 500 11905
all 11906
imp 11907 89
all 11908
imp 11909 89
imp 11896 11910
imp 437 11911
spec 519 17 2060
spec 11912 5 11913
mp 570 11914 2060
mp 577 11915 2060
+ 10545 117
= 5 11917
imp 11918 89
all 11919
imp 11920 89
imp 11921 89
imp 11126 11922
imp 11923 89
imp 776 10194
imp 760 11925
all 11926
all 11927
imp 11928 89
imp 11924 11929
imp 11930 89
imp 11931 89
all 11932
imp 11933 89
s 11265
* 504 272
+ 11936 17
* 11935 11937
+ 272 11938
= 11939 539
imp 11940 89
all 11941
imp 11942 89
imp 11943 89
imp 537 11944
imp 11945 89
* 10567 117
s 11947
* 10566 596
+ 11949 132
* 11948 11950
+ 596 11951
= 11952 598
imp 11953 89
all 11954
imp 11955 89
imp 11956 89
imp 595 11957
imp 11958 89
imp 605 11959
imp 588 11960
all 11961
all 11962
imp 11963 89
imp 11946 11964
imp 11965 89
s 395
* 257 132
+ 11968 5
* 11967 11969
+ 132 11970
spec 11932 11971 2060
= 25 504
imp 11973 89
all 11974
imp 11975 89
imp 126 9399
spec 180 5 2060
spec 11977 257 11978
= 133 504
imp 11980 89
all 11981
imp 11982 89
imp 2730 126
imp 5028 11984
imp 113 712
imp 1437 11986
all 11987
spec 130 5 2060
spec 11988 117 11989
spec 11985 257 11990
mp 4817 11991 2060
+ 9070 1
= 11993 504
imp 11994 89
all 11995
imp 11996 89
= 133 9070
imp 11998 89
all 11999
imp 12000 89
* 51 272
= 1124 12002
imp 12003 89
all 12004
imp 12005 89
+ 12002 1
= 12007 5
imp 12008 89
all 12009
imp 12010 89
imp 12011 2730
imp 12006 12012
imp 113 10003
imp 4869 12014
all 12015
spec 130 117 2060
spec 12016 8643 12017
spec 12013 257 12018
= 117 8643
spec 2731 8643 2732
= 1 9070
spec 56 117 2060
refl 8643
law 12024
subst 12022 8643 117 12023 12025
mp 12020 12021 12026
mp 12001 12019 12027
= 133 132
imp 12029 89
all 12030
imp 12031 89
= 309 376
imp 12033 89
all 12034
imp 12035 89
= 309 638
imp 12037 89
all 12038
imp 12039 89
= 12007 645
imp 12041 89
all 12042
imp 12043 89
imp 2730 12044
imp 12040 12045
= 309 640
imp 12047 89
all 12048
imp 12049 89
+ 8236 1
= 12051 1008
imp 12052 89
all 12053
imp 12054 89
imp 113 12055
imp 12050 12056
all 12057
= 12051 153
imp 12059 89
all 12060
imp 12061 89
imp 113 12062
imp 570 12063
all 12064
all 12065
spec 162 51 2060
spec 12066 173 12067
spec 12058 117 12068
spec 12046 117 12069
spec 313 17 2060
mp 12036 12070 12071
spec 97 117 2060
mp 12032 12072 12073
mp 11997 12028 12074
mp 11983 11992 12075
mp 11976 11979 12076
mp 537 2060 12077
* 1 11969
+ 12079 132
* 12080 258
+ 12081 5
= 11971 12082
spec 11941 12080 2060
s 547
* 12085 11937
+ 272 12086
* 1 11937
+ 12088 272
* 12089 505
+ 12090 17
= 12087 12091
s 11127
* 10539 589
+ 12094 5
* 12093 12095
+ 589 12096
* 1 12095
+ 12098 589
* 12099 10540
+ 12100 5
= 12097 12101
all 12102
s 11150
* 10566 17
+ 12105 5
* 12104 12106
+ 17 12107
* 1 12106
+ 12109 17
* 12110 10567
+ 12111 5
= 12108 12112
all 12113
all 12114
spec 532 257 2060
spec 12115 132 12116
spec 12103 5 12117
spec 12092 1 12118
mp 12083 12084 12119
intro 12120
mp 11943 12078 12121
intro 12122
mp 11946 2060 12123
= 11205 11951
imp 12125 89
all 12126
imp 12127 89
* 9733 1
= 12129 5
imp 12130 89
all 12131
imp 12132 89
+ 767 5
= 12134 9770
imp 12135 89
all 12136
imp 12137 89
imp 12138 89
imp 9769 12139
imp 12140 89
imp 12133 12141
imp 9777 12142
+ 12094 117
* 11885 12144
= 174 9779
imp 12146 89
all 12147
imp 12148 89
+ 9784 17
= 800 12150
imp 12151 89
all 12152
imp 12153 89
imp 12154 89
imp 12149 12155
imp 12156 89
* 9779 1
= 12158 5
imp 12159 89
all 12160
imp 12161 89
+ 800 5
= 12163 12150
imp 12164 89
all 12165
imp 12166 89
imp 12167 89
imp 12149 12168
imp 12169 89
imp 12162 12170
imp 12157 12171
all 12172
= 174 10311
imp 12174 89
all 12175
imp 12176 89
+ 10316 17
= 1136 12178
imp 12179 89
all 12180
imp 12181 89
imp 12182 89
imp 12177 12183
imp 12184 89
* 10311 1
= 12186 5
imp 12187 89
all 12188
imp 12189 89
+ 1136 5
= 12191 12178
imp 12192 89
all 12193
imp 12194 89
imp 12195 89
imp 12177 12196
imp 12197 89
imp 12190 12198
imp 12185 12199
all 12200
all 12201
= 1513 539
imp 12203 89
all 12204
imp 12205 89
imp 12206 89
imp 537 12207
imp 12208 89
+ 1513 5
= 12210 539
imp 12211 89
all 12212
imp 12213 89
imp 12214 89
imp 537 12215
imp 12216 89
imp 551 12217
imp 12209 12218
all 12219
all 12220
all 12221
spec 565 589 2060
spec 12222 272 12223
spec 12202 5 12224
spec 12173 1 12225
spec 12143 12145 12226
mp 605 12227 2060
= 11205 11948
imp 12229 89
all 12230
imp 12231 89
* 866 596
s 12233
* 12234 132
s 12235
= 12129 12236
imp 12237 89
all 12238
imp 12239 89
* 12236 5
= 12129 12241
imp 12242 89
all 12243
imp 12244 89
imp 12240 12245
= 12158 17
imp 12247 89
all 12248
imp 12249 89
= 12158 69
imp 12251 89
all 12252
imp 12253 89
imp 12250 12254
all 12255
spec 342 11882 2060
spec 12256 11885 12257
spec 12246 12144 12258
= 7 589
imp 12260 89
all 12261
imp 12262 89
* 6 596
s 12264
* 12265 1
= 12266 12236
imp 12267 89
all 12268
imp 12269 89
imp 12263 12270
spec 12271 5 2060
mp 588 12272 2060
mp 12232 12259 12273
mp 12128 12228 12274
intro 12275
intro 12276
gen 12277
gen 12278
mp 11963 12124 12279
intro 12280
mp 11966 11972 12281
intro 12282
mp 11934 2060 12283
intro 12284
gen 12285
mp 11893 11916 12286
intro 12287
dne 12288
intro 12289
intro 12290
intro 12291
gen 12292
gen 12293
gen 12294
gen 12295
mp 629 11876 12296
intro 12297
mp 537 2060 2060
intro 12299
intro 12300
mp 545 2060 12301
intro 12302
dne 12303
mp 537 2060 12304
mp 543 2060 2060
intro 12306
intro 12307
mp 545 2060 12308
intro 12309
dne 12310
+ 589 17
= 12312 11917
imp 12313 89
all 12314
imp 12315 89
= 11127 17
imp 12317 89
all 12318
+ 596 117
+ 10572 132
= 12320 12321
imp 12322 89
all 12323
imp 12324 89
* 8 10540
+ 12326 117
= 12312 12327
spec 12323 8 2060
* 18 10567
+ 12330 132
= 7085 12331
* 5 10540
+ 12333 117
= 1 596
refl 589
law 12336
subst 12335 589 12334 2060 12337
* 17 10567
+ 12339 132
+ 12340 1
= 12341 12331
* 10567 5
= 1 12343
refl 11127
law 12345
subst 12344 11127 17 2060 12346
subst 2894 17 11127 12347 3164
+ 12340 12343
= 12349 1
* 1 6161
* 5 6161
+ 273 117
+ 12352 12353
+ 5 12354
+ 3888 12355
+ 12351 12356
+ 1 12357
= 1 12331
= 12331 1
+ 12352 273
+ 5 12361
+ 3888 12362
+ 12351 12363
+ 1 12364
+ 12365 117
* 272 589
* 5 12367
* 17 12367
+ 12369 7795
+ 17 12370
+ 914 12371
+ 12368 12372
+ 5 12373
+ 12374 132
= 12375 1
+ 12364 117
+ 1 12377
+ 12373 132
+ 5 12379
= 12380 8
= 12379 1
+ 12363 117
+ 12351 12383
+ 12372 132
+ 12368 12385
+ 12368 1
= 12386 12387
= 12385 1
+ 12362 117
+ 3888 12390
+ 12371 132
+ 914 12392
+ 914 1
= 12393 12394
= 12392 1
+ 12361 117
+ 5 12397
+ 12370 132
+ 17 12399
= 12400 25
+ 12370 1
+ 7795 1
+ 12369 12403
= 12402 12404
* 589 596
* 117 12406
+ 12407 5
+ 12408 1
+ 12407 8
= 12409 12410
all 12411
spec 23 12352 2060
spec 12412 273 12413
spec 12405 117 12414
refl 12398
law 12416
subst 12401 12397 12354 12415 12417
+ 12371 1
+ 17 12402
= 12419 12420
+ 117 8
= 164 12422
all 12423
spec 23 5 2060
spec 12424 12361 12425
spec 12421 117 12426
subst 12396 12398 12355 12418 12427
refl 12391
law 12429
subst 12395 12390 12355 12428 12430
+ 12372 1
+ 914 12419
= 12432 12433
+ 5518 5
+ 12435 1
+ 5518 8
= 12436 12437
all 12438
spec 23 3888 2060
spec 12439 12362 12440
spec 12434 117 12441
subst 12389 12391 12356 12431 12442
refl 12384
law 12444
subst 12388 12383 12356 12443 12445
+ 12373 1
+ 12368 12432
= 12447 12448
* 17 12406
+ 12450 5
+ 12451 1
+ 12450 8
= 12452 12453
all 12454
spec 23 12351 2060
spec 12455 12363 12456
spec 12449 117 12457
subst 12382 12384 12357 12446 12458
refl 12378
law 12460
subst 12381 12377 12357 12459 12461
+ 12374 1
+ 5 12447
= 12463 12464
spec 23 1 2060
spec 22 12364 12466
spec 12465 117 12467
subst 12376 12378 12358 12462 12468
= 12331 11298
= 12330 1
+ 6161 272
+ 51 12472
* 13 12473
+ 5 17
+ 12367 589
+ 51 12476
* 12475 12477
= 12478 1
+ 12351 3888
+ 1 12480
+ 12481 12362
+ 12368 914
+ 5 12483
+ 12484 12371
= 12485 1
+ 12480 12362
+ 1 12487
+ 12483 12371
+ 5 12489
= 12490 8
+ 12483 1
+ 12368 12394
= 12492 12493
spec 12455 3888 12456
spec 12494 12362 12495
refl 12488
law 12497
subst 12491 12487 12364 12496 12498
+ 12484 1
+ 5 12492
= 12500 12501
spec 22 12480 12466
spec 12502 12362 12503
subst 12486 12488 12365 12499 12504
* 1 12473
* 5 12473
+ 12506 12507
* 5 12477
* 17 12477
+ 12509 12510
= 12511 1
+ 12481 12507
+ 12484 12510
= 12514 12500
= 12510 1
* 5 12472
+ 1773 12517
* 17 51
* 17 12476
+ 12519 12520
= 12521 1
+ 5 12517
+ 17 12520
= 12524 25
+ 12367 1
* 17 12526
+ 12369 70
= 12527 12528
* 117 8
+ 153 331
= 12530 12531
all 12532
spec 74 5 2060
spec 12533 6161 12534
spec 12529 272 12535
refl 12523
law 12537
subst 12525 12517 12361 12536 12538
+ 1 12520
= 12521 12540
refl 12518
law 12542
subst 12541 1773 5 6797 12543
subst 12522 12523 12362 12539 12544
* 17 309
+ 12519 70
= 12546 12547
spec 12533 51 12534
spec 12548 12472 12549
subst 12516 12518 12362 12545 12550
refl 12513
law 12552
subst 12515 12507 12362 12551 12553
+ 1 12510
= 12511 12555
= 12509 1
* 1 12472
+ 52 12558
* 5 12476
+ 1773 12560
= 12561 1
+ 1 12558
+ 5 12560
= 12564 8
* 5 12526
+ 12368 59
= 12566 12567
spec 74 1 2060
spec 73 6161 12569
spec 12568 272 12570
refl 12563
law 12572
subst 12565 12558 12480 12571 12573
+ 1 12560
= 12561 12575
refl 12559
law 12577
subst 12576 52 1 3151 12578
subst 12562 12563 12481 12574 12579
* 5 309
+ 1773 59
= 12581 12582
spec 73 51 12569
spec 12583 12472 12584
subst 12557 12559 12481 12580 12585
refl 12508
law 12587
subst 12556 12506 12481 12586 12588
subst 12512 12513 12482 12554 12589
* 12475 1
+ 59 70
= 12591 12592
spec 80 1 2060
spec 79 5 12594
spec 12593 12473 12595
subst 12479 12508 12482 12590 12596
subst 12479 12482 12365 12505 12597
* 13 10540
* 12475 10567
= 12600 12591
= 10567 1
+ 12472 51
+ 12476 51
= 12604 1
+ 51 272
+ 6161 12606
+ 12367 309
+ 51 12526
= 12608 12609
+ 12406 8
+ 12406 1
+ 5 12612
= 12611 12613
all 12614
spec 34 6161 2060
spec 12615 51 12616
spec 12610 272 12617
+ 6161 7128
+ 589 51
+ 12367 12620
= 12621 12526
+ 1 589
= 1505 12623
spec 15 272 2060
spec 12624 51 12625
refl 12619
law 12627
subst 12622 7128 12606 12626 12628
+ 12476 1
+ 12367 1505
= 12630 12631
+ 12406 5
+ 12633 1
= 12634 12611
all 12635
spec 23 6161 2060
spec 12636 272 12637
spec 12632 51 12638
subst 12605 12619 12607 12629 12639
subst 12605 12607 12473 12618 12640
s 12472
= 1 12604
+ 12472 0
s 12644
+ 12476 0
s 12646
= 12647 198
add0 12472
law 12649
refl 12645
law 12651
subst 12648 12644 12472 12650 12652
addS 12472 0
law 12654
subst 12605 12645 12642 12653 12655
refl 12603
law 12657
subst 12643 12603 12642 12656 12658
= 10567 198
= 10566 1
* 7114 272
* 12606 589
= 12663 1
+ 272 6161
spec 12624 6161 12625
+ 12002 6161
* 51 589
+ 12668 12367
+ 1 12367
= 12669 12670
spec 56 272 2060
refl 12667
law 12673
subst 12671 12002 272 12672 12674
* 12606 1
+ 55 1196
= 12676 12677
+ 51 5
* 12679 1
+ 55 59
= 12680 12681
all 12682
spec 80 51 2060
spec 12683 132 12684
spec 12678 272 12685
subst 12664 12667 12665 12675 12686
subst 12664 12665 12472 12666 12687
= 10566 4349
= 640 1
= 1 7128
= 7128 1
+ 132 0
s 12693
= 6708 198
add0 132
law 12696
refl 12694
law 12698
subst 12695 12693 132 12697 12699
addS 132 0
law 12701
subst 12692 12694 638 12700 12702
refl 7126
law 12704
subst 12691 7126 638 12703 12705
subst 12690 7126 7114 7131 12706
refl 10539
law 12708
subst 12689 638 7114 12707 12709
subst 12661 12662 12472 12688 12710
refl 10540
law 12712
subst 12660 10539 12472 12711 12713
subst 12602 12642 12603 12659 12714
subst 12602 12603 12473 12641 12715
refl 12599
law 12717
subst 12601 10540 12473 12716 12718
= 12330 10572
spec 11858 1 11859
refl 12326
law 12722
subst 12720 8 13 12721 12723
subst 12471 12599 12474 12719 12724
subst 12471 12474 12365 12598 12725
refl 12327
law 12727
subst 12470 12326 12365 12726 12728
subst 12360 12366 12358 12469 12729
subst 12359 12327 12358 12730 12728
+ 12355 12481
+ 7795 132
+ 12369 12733
+ 17 12734
+ 12735 12484
= 12736 1
+ 3888 12354
+ 12351 12738
+ 1 12739
+ 5 12740
+ 914 12734
+ 12368 12742
+ 5 12743
+ 17 12744
= 12745 1
+ 5 12739
+ 1 12747
+ 17 12743
+ 5 12749
= 12750 8
= 12749 1
+ 5 12738
+ 12351 12753
+ 17 12742
+ 12368 12755
= 12756 12387
+ 17 12394
+ 914 25
= 12758 12759
+ 5 118
= 12422 12761
all 12762
spec 34 5 2060
spec 12763 3888 12764
spec 12760 12354 12765
refl 12754
law 12767
subst 12757 12753 12356 12766 12768
+ 17 12387
+ 12368 25
= 12770 12771
spec 12763 12351 12764
spec 12772 12738 12773
subst 12752 12754 12357 12769 12774
refl 12748
law 12776
subst 12751 12747 12357 12775 12777
spec 12763 1 12764
spec 32 12739 12779
subst 12746 12748 12358 12778 12780
+ 12354 12481
+ 5 12782
+ 12734 12484
+ 17 12784
= 12785 25
= 12784 1
+ 3888 12353
+ 12351 12788
+ 1 12789
+ 12352 12790
+ 914 12733
+ 12368 12792
+ 5 12793
+ 12369 12794
= 12795 1
+ 12352 12789
+ 1 12797
+ 12369 12793
+ 5 12799
= 12800 8
= 12799 1
+ 12352 12788
+ 12351 12803
+ 12369 12792
+ 12368 12805
= 12806 12387
+ 12369 12394
+ 12369 1
+ 914 12809
= 12808 12810
+ 12407 1
+ 5 12812
= 12410 12813
all 12814
spec 34 12352 2060
spec 12815 3888 12816
spec 12811 12353 12817
refl 12804
law 12819
subst 12807 12803 12738 12818 12820
+ 12369 12387
+ 12368 12809
= 12822 12823
spec 12815 12351 12816
spec 12824 12788 12825
subst 12802 12804 12739 12821 12826
refl 12798
law 12828
subst 12801 12797 12739 12827 12829
+ 12369 8
+ 5 12809
= 12831 12832
spec 12815 1 12816
spec 12833 12789 12834
subst 12796 12798 12740 12830 12835
+ 12353 12481
+ 12352 12837
+ 12733 12484
+ 12369 12839
= 12840 12809
= 12839 1
+ 3888 117
+ 12351 12843
+ 1 12844
+ 273 12845
+ 914 132
+ 12368 12847
+ 5 12848
+ 7795 12849
= 12850 1
+ 273 12844
+ 1 12852
+ 7795 12848
+ 5 12854
= 12855 8
= 12854 1
+ 273 12843
+ 12351 12858
+ 7795 12847
+ 12368 12860
= 12861 12387
+ 7795 12394
+ 914 12403
= 12863 12864
+ 8792 8
+ 8792 1
+ 5 12867
= 12866 12868
all 12869
spec 34 273 2060
spec 12870 3888 12871
spec 12865 117 12872
refl 12859
law 12874
subst 12862 12858 12788 12873 12875
+ 7795 12387
+ 12368 12403
= 12877 12878
spec 12870 12351 12871
spec 12879 12843 12880
subst 12857 12859 12789 12876 12881
refl 12853
law 12883
subst 12856 12852 12789 12882 12884
+ 7795 8
+ 5 12403
= 12886 12887
spec 12870 1 12871
spec 12888 12844 12889
subst 12851 12853 12790 12885 12890
+ 117 12481
+ 273 12892
+ 132 12484
+ 7795 12894
= 12895 12403
= 12894 1
+ 117 12480
+ 1 12898
+ 132 12483
+ 5 12900
= 12901 8
= 12900 1
+ 117 3888
+ 12351 12904
+ 132 914
+ 12368 12906
= 12907 12387
= 133 11298
spec 15 117 2060
spec 12909 3888 12910
refl 12905
law 12912
subst 12908 12904 12843 12911 12913
+ 132 12387
+ 12368 133
= 12915 12916
+ 272 8
+ 5 1124
= 12918 12919
all 12920
spec 34 117 2060
spec 12921 12351 12922
spec 12917 3888 12923
subst 12903 12905 12844 12914 12924
refl 12899
law 12926
subst 12902 12898 12844 12925 12927
spec 12921 1 12922
spec 7121 12480 12929
subst 12897 12899 12845 12928 12930
refl 12893
law 12932
subst 12896 12892 12845 12931 12933
+ 12733 1
+ 7795 133
= 12935 12936
+ 8792 5
+ 12938 1
= 12939 12866
all 12940
spec 23 273 2060
spec 12941 117 12942
spec 12937 12481 12943
subst 12842 12893 12846 12934 12944
subst 12842 12846 12790 12891 12945
refl 12838
law 12947
subst 12841 12837 12790 12946 12948
+ 12734 1
+ 12369 12935
= 12950 12951
spec 12412 12353 12413
spec 12952 12481 12953
subst 12787 12838 12791 12949 12954
subst 12787 12791 12740 12836 12955
refl 12783
law 12957
subst 12786 12782 12740 12956 12958
+ 12735 1
+ 17 12950
= 12960 12961
spec 12424 12354 12425
spec 12962 12481 12963
subst 12737 12783 12741 12959 12964
subst 12737 12741 12358 12781 12965
+ 12355 11127
+ 12735 12343
= 12968 12960
= 12343 1
* 12473 1
* 12477 5
= 12972 1
* 12472 1
+ 55 12974
* 12476 5
+ 238 12976
= 12977 1
+ 1 12974
+ 5 12976
= 12980 8
= 12976 1
+ 6207 1196
* 12367 5
+ 12984 7401
= 12985 1
+ 12351 1196
+ 12368 7401
= 12988 12387
= 1556 4349
spec 66 272 2060
spec 12990 1 12991
refl 12987
law 12993
subst 12989 1196 3888 12992 12994
+ 1 7401
= 12985 12996
= 12984 1
* 132 3888
* 272 914
= 13000 1
* 3428 272
* 273 1
* 5 1196
= 13003 13004
spec 85 132 6995
spec 13005 272 13006
* 1102 272
* 6190 589
= 13009 4349
spec 4785 1 4786
refl 13008
law 13012
subst 13010 1102 3428 13011 13013
= 1 13009
spec 7405 1 7406
spec 6193 272 13016
subst 13015 13008 12999 13017 13013
subst 13001 13008 13002 13014 13018
subst 13001 13002 12351 13007 13019
* 272 7401
= 13021 1196
refl 6208
law 13023
subst 13022 1196 3888 12992 13024
* 12367 1
* 272 1556
= 13026 13027
spec 7405 272 7406
spec 13028 1 13029
subst 12998 6208 12999 13025 13030
subst 12998 12999 12351 13020 13031
refl 12983
law 13033
subst 12997 6207 12351 13032 13034
subst 12986 12987 12480 12995 13035
* 12476 1
+ 13026 1556
= 13037 13038
* 12633 1
* 12406 1
+ 13041 59
= 13040 13042
all 13043
spec 80 6161 2060
spec 13044 272 13045
spec 13039 1 13046
subst 12982 12983 12480 13036 13047
refl 12979
law 13049
subst 12981 12974 12480 13048 13050
+ 1 12976
= 12977 13052
refl 12975
law 13054
subst 13053 55 1 2085 13055
subst 12978 12979 12481 13051 13056
* 12477 1
+ 55 13037
= 13058 13059
spec 12683 12472 12684
spec 13060 1 13061
subst 12973 12975 12481 13057 13062
= 12343 64
subst 13064 10540 12473 12716 12346
subst 12970 12971 12481 13063 13065
refl 12967
law 13067
subst 12969 11127 12481 13066 13068
+ 1 12343
= 12349 13070
= 12340 1
= 12340 11298
= 12339 1
= 12339 70
refl 12333
law 13076
subst 13075 10540 12473 12716 13077
subst 13074 12507 12362 12551 13078
refl 12334
law 13080
subst 13073 12333 12362 13079 13081
subst 13072 12390 12355 12428 13082
+ 12334 11127
refl 13084
law 13085
subst 13071 12334 12355 13083 13086
subst 12350 12967 12732 13069 13087
subst 12350 12732 12358 12966 13088
subst 12350 12358 12327 12731 13089
subst 12342 11127 17 12348 13090
subst 12332 12334 589 12338 13091
mp 12328 12329 13092
intro 13093
mp 12325 2060 13094
intro 13095
gen 13096
mp 12319 2060 13097
intro 13098
dne 13099
mp 12316 2060 13100
intro 13101
gen 13102
mp 542 12311 13103
intro 13104
dne 13105
mp 556 12305 13106
intro 13107
intro 13108
intro 13109
gen 13110
gen 13111
gen 13112
gen 13113
gen 13114
mp 566 12298 13115
intro 13116
+ 6150 17
* 743 13118
+ 117 13119
= 13120 1
* 1 6167
* 1 4098
* 117 117
* 17 13124
* 1 13125
+ 17 4098
+ 5 13127
+ 13126 13128
+ 13123 13129
+ 13122 13130
+ 64 13131
* 5 13118
+ 13133 117
* 13134 638
+ 13135 17
= 1 13136
= 13136 1
+ 13126 13127
+ 13123 13139
+ 13122 13140
+ 64 13141
+ 13142 5
* 5 6152
* 132 132
* 117 13145
* 5 13146
+ 117 2086
+ 13147 13148
+ 6158 13149
+ 13144 13150
+ 4090 13151
+ 13152 17
= 13153 1
+ 13141 5
+ 64 13155
+ 13151 17
+ 4090 13157
+ 4090 1
= 13158 13159
= 13157 1
+ 13140 5
+ 13122 13162
+ 13150 17
+ 13144 13164
+ 13144 1
= 13165 13166
= 13164 1
+ 13139 5
+ 13123 13169
+ 13149 17
+ 6158 13171
+ 6158 1
= 13172 13173
= 13171 1
+ 13127 5
+ 13126 13176
+ 13148 17
+ 13147 13178
+ 13147 1
= 13179 13180
= 13178 1
+ 5 4098
+ 17 13183
+ 117 25
+ 17 118
= 13185 13186
spec 7122 5 7123
spec 13187 4098 13188
+ 4098 5
+ 17 13190
+ 2086 17
+ 117 13192
= 13193 118
+ 2086 1
+ 1 2086
= 13195 13196
spec 15 4098 2060
spec 13197 5 13198
refl 13191
law 13200
subst 13194 13190 13183 13199 13201
+ 13148 1
+ 117 13195
= 13203 13204
spec 7141 4098 7142
spec 13205 5 13206
subst 13182 13191 13184 13202 13207
subst 13182 13184 13128 13189 13208
refl 13177
law 13210
subst 13181 13176 13128 13209 13211
+ 13149 1
+ 13147 13203
= 13213 13214
* 272 272
* 132 13216
* 17 13217
+ 13218 5
+ 13219 1
+ 13218 8
= 13220 13221
all 13222
spec 23 13126 2060
spec 13223 13127 13224
spec 13215 5 13225
subst 13175 13177 13129 13212 13226
refl 13170
law 13228
subst 13174 13169 13129 13227 13229
+ 13150 1
+ 6158 13213
= 13231 13232
* 17 6161
+ 13234 5
+ 13235 1
+ 13234 8
= 13236 13237
all 13238
spec 23 13123 2060
spec 13239 13139 13240
spec 13233 5 13241
subst 13168 13170 13130 13230 13242
refl 13163
law 13244
subst 13167 13162 13130 13243 13245
+ 13151 1
+ 13144 13231
= 13247 13248
* 17 874
+ 13250 5
+ 13251 1
+ 13250 8
= 13252 13253
all 13254
spec 23 13122 2060
spec 13255 13140 13256
spec 13249 5 13257
subst 13161 13163 13131 13246 13258
refl 13156
law 13260
subst 13160 13155 13131 13259 13261
+ 13152 1
+ 4090 13247
= 13263 13264
+ 13190 1
+ 4098 8
= 13266 13267
all 13268
spec 23 64 2060
spec 13269 13141 13270
spec 13265 5 13271
subst 13154 13156 13132 13262 13272
= 13136 42
= 13135 1
+ 13123 17
+ 64 13276
* 13277 7058
+ 6158 117
+ 4090 13279
* 13280 7114
= 13281 1
+ 64 13122
+ 13283 13140
+ 4090 13144
+ 13285 1
+ 4090 13166
= 13286 13287
spec 13269 13122 13270
spec 13288 13140 13289
* 64 7058
* 13276 7058
+ 13291 13292
* 4090 7114
* 13279 7114
+ 13294 13295
= 13296 1
+ 13283 13292
+ 13285 13295
= 13299 13286
= 13295 1
+ 13123 13126
+ 13302 13127
+ 6158 13147
+ 13304 1
+ 6158 13180
= 13305 13306
spec 13239 13126 13240
spec 13307 13127 13308
* 13123 7058
* 17 7058
+ 13310 13311
* 6158 7114
* 117 7114
+ 13313 13314
= 13315 1
+ 13302 13311
+ 13304 13314
= 13318 13305
= 13314 1
+ 12519 4098
+ 2837 2086
= 13322 13196
spec 53 17 2060
refl 13321
law 13325
subst 13323 12519 17 13324 13326
* 117 309
+ 2837 331
= 13328 13329
* 132 8
+ 3295 1102
= 13331 13332
all 13333
spec 74 17 2060
spec 13334 51 13335
spec 13330 117 13336
subst 13320 13321 13127 13327 13337
refl 13317
law 13339
subst 13319 13311 13127 13338 13340
+ 1 13314
= 13315 13342
= 13313 1
* 13123 51
* 13123 117
+ 13345 13346
* 6158 51
* 6158 132
+ 13348 13349
= 13350 1
+ 13123 13346
+ 6158 13349
= 13353 13173
= 13349 1
* 4098 117
* 1 13356
* 2086 132
* 5 13358
= 13359 59
* 2086 1
* 117 1102
= 13361 13362
all 7006
spec 86 17 2060
spec 13364 117 13365
spec 13363 117 13366
refl 13357
law 13368
subst 13360 13356 13125 13367 13369
* 6158 1
* 5 13361
= 13371 13372
spec 85 4098 6995
spec 13373 117 13374
subst 13355 13357 13126 13370 13375
refl 13352
law 13377
subst 13354 13346 13126 13376 13378
+ 1 13349
= 13350 13380
spec 53 13123 2060
refl 13347
law 13383
subst 13381 13345 13123 13382 13384
subst 13351 13352 13302 13379 13385
* 6158 309
+ 13348 13371
= 13387 13388
* 13234 8
* 13234 5
* 13234 1
+ 13391 13392
= 13390 13393
all 13394
spec 74 13123 2060
spec 13395 51 13396
spec 13389 117 13397
subst 13344 13347 13302 13386 13398
refl 13312
law 13400
subst 13343 13310 13302 13399 13401
subst 13316 13317 13303 13341 13402
* 13279 1
+ 13371 331
= 13404 13405
* 13235 1
+ 13392 59
= 13407 13408
all 13409
spec 80 13123 2060
spec 13410 17 13411
spec 13406 7058 13412
subst 13301 13312 13303 13403 13413
subst 13301 13303 13140 13309 13414
refl 13298
law 13416
subst 13300 13292 13140 13415 13417
+ 1 13295
= 13296 13419
= 13294 1
* 64 51
* 64 117
+ 13422 13423
* 4090 51
* 4090 132
+ 13425 13426
= 13427 1
+ 64 13423
+ 4090 13426
= 13430 13159
* 4090 1
* 5 70
= 13432 13433
spec 85 5 6995
spec 13434 117 13435
refl 13429
law 13437
subst 13431 13423 13122 13436 13438
+ 1 13426
= 13427 13440
spec 53 64 2060
refl 13424
law 13443
subst 13441 13422 64 13442 13444
subst 13428 13429 13283 13439 13445
* 4090 309
+ 13425 13432
= 13447 13448
* 4098 8
* 4098 5
* 4098 1
+ 13451 13452
= 13450 13453
all 13454
spec 74 64 2060
spec 13455 51 13456
spec 13449 117 13457
subst 13421 13424 13283 13446 13458
refl 13293
law 13460
subst 13420 13291 13283 13459 13461
subst 13297 13298 13284 13418 13462
* 13280 1
+ 13432 13404
= 13464 13465
* 13190 1
+ 13452 59
= 13467 13468
all 13469
spec 80 64 2060
spec 13470 13276 13471
spec 13466 7058 13472
subst 13282 13293 13284 13463 13473
subst 13282 13284 13142 13290 13474
* 13277 376
* 13280 638
= 13477 13464
= 638 1
spec 12909 51 12910
= 1 7126
= 7126 1
= 12694 198
add0 117
law 13484
refl 7093
law 13486
subst 13483 6814 117 13485 13487
addS 117 0
law 13489
subst 13482 7093 376 13488 13490
refl 7089
law 13492
subst 13481 7089 376 13491 13493
subst 13479 7089 7058 13480 13494
refl 13476
law 13496
subst 13478 376 7058 13495 13497
* 1 638
= 13135 13499
= 13134 1
+ 64 13123
+ 13502 17
+ 4090 6158
+ 13504 1
+ 4090 13173
= 13505 13506
spec 13269 13123 13270
spec 13507 17 13508
= 13134 7085
= 13133 1
* 1 13183
* 5 25
+ 4090 59
= 13513 13514
spec 73 5 12569
spec 13515 4098 13516
= 13133 59
= 13118 1
= 13118 42
spec 6181 17 6182
refl 522
law 13522
subst 13520 426 4098 13521 13523
subst 13519 13190 13183 13199 13524
refl 525
law 13526
subst 13518 522 13183 13525 13527
subst 13511 13512 13502 13517 13528
refl 526
law 13530
subst 13510 525 13502 13529 13531
subst 13501 13503 13277 13509 13532
refl 527
law 13534
subst 13500 526 13277 13533 13535
subst 13275 13476 13278 13498 13536
subst 13275 13278 13142 13475 13537
refl 528
law 13539
subst 13274 527 13142 13538 13540
subst 13138 13143 13132 13273 13541
subst 13137 528 13132 13542 13540
+ 13126 13183
+ 13123 13544
+ 13122 13545
+ 64 13546
+ 17 13547
+ 17 2086
+ 13147 13549
+ 6158 13550
+ 13144 13551
+ 4090 13552
+ 117 13553
= 13554 1
+ 17 13546
+ 64 13556
+ 117 13552
+ 4090 13558
= 13559 13159
= 13558 1
+ 17 13545
+ 13122 13562
+ 117 13551
+ 13144 13564
= 13565 13166
= 13564 1
+ 17 13544
+ 13123 13568
+ 117 13550
+ 6158 13570
= 13571 13173
= 13570 1
+ 13126 13184
+ 117 13549
+ 13147 13575
= 13576 13180
refl 13574
law 13578
subst 13577 13184 13128 13189 13579
+ 117 13180
+ 13147 118
= 13581 13582
spec 7122 13126 7123
spec 13583 13183 13584
subst 13573 13574 13129 13580 13585
refl 13569
law 13587
subst 13572 13568 13129 13586 13588
+ 117 13173
+ 6158 118
= 13590 13591
spec 7122 13123 7123
spec 13592 13544 13593
subst 13567 13569 13130 13589 13594
refl 13563
law 13596
subst 13566 13562 13130 13595 13597
+ 117 13166
+ 13144 118
= 13599 13600
spec 7122 13122 7123
spec 13601 13545 13602
subst 13561 13563 13131 13598 13603
refl 13557
law 13605
subst 13560 13556 13131 13604 13606
+ 117 13159
+ 4090 118
= 13608 13609
spec 7122 64 7123
spec 13610 13546 13611
subst 13555 13557 13132 13607 13612
= 13120 118
= 13119 1
+ 1 1035
+ 51 13616
* 13617 13183
+ 5 4086
+ 51 13619
* 13620 13549
= 13621 1
+ 13122 13302
+ 64 13623
+ 13183 13624
+ 13144 13304
+ 4090 13626
+ 13549 13627
= 13628 1
+ 13126 4098
+ 13123 13630
+ 13122 13631
+ 64 13632
+ 5 13633
+ 13147 2086
+ 6158 13635
+ 13144 13636
+ 4090 13637
+ 17 13638
= 13639 1
+ 5 13632
+ 64 13641
+ 17 13637
+ 4090 13643
= 13644 13159
= 13643 1
+ 5 13631
+ 13122 13647
+ 17 13636
+ 13144 13649
= 13650 13166
= 13649 1
+ 5 13630
+ 13123 13653
+ 17 13635
+ 6158 13655
= 13656 13173
+ 17 13180
+ 13147 25
= 13658 13659
spec 12763 13126 12764
spec 13660 4098 13661
refl 13654
law 13663
subst 13657 13653 13544 13662 13664
+ 17 13173
+ 6158 25
= 13666 13667
spec 12763 13123 12764
spec 13668 13630 13669
subst 13652 13654 13545 13665 13670
refl 13648
law 13672
subst 13651 13647 13545 13671 13673
+ 17 13166
+ 13144 25
= 13675 13676
spec 12763 13122 12764
spec 13677 13631 13678
subst 13646 13648 13546 13674 13679
refl 13642
law 13681
subst 13645 13641 13546 13680 13682
+ 17 13159
+ 4090 25
= 13684 13685
spec 12763 64 12764
spec 13686 13632 13687
subst 13640 13642 13547 13683 13688
+ 4098 13624
+ 5 13690
+ 2086 13627
+ 17 13692
= 13693 25
= 13692 1
+ 4098 13623
+ 64 13696
+ 2086 13626
+ 4090 13698
= 13699 13159
= 13698 1
+ 4098 13302
+ 13122 13702
+ 2086 13304
+ 13144 13704
= 13705 13166
= 13704 1
+ 4098 13126
+ 13123 13708
+ 2086 13147
+ 6158 13710
= 13711 13173
spec 13197 13126 13198
refl 13709
law 13714
subst 13712 13708 13630 13713 13715
+ 2086 13173
+ 6158 13195
= 13717 13718
+ 6161 8
+ 6161 1
+ 5 13721
= 13720 13722
all 13723
spec 34 4098 2060
spec 13724 13123 13725
spec 13719 13126 13726
subst 13707 13709 13631 13716 13727
refl 13703
law 13729
subst 13706 13702 13631 13728 13730
+ 2086 13166
+ 13144 13195
= 13732 13733
spec 13724 13122 13725
spec 13734 13302 13735
subst 13701 13703 13632 13731 13736
refl 13697
law 13738
subst 13700 13696 13632 13737 13739
+ 2086 13159
+ 4090 13195
= 13741 13742
spec 13724 64 13725
spec 13743 13623 13744
subst 13695 13697 13633 13740 13745
refl 13691
law 13747
subst 13694 13690 13633 13746 13748
+ 13549 1
+ 17 13195
= 13750 13751
spec 12424 4098 12425
spec 13752 13624 13753
subst 13629 13691 13634 13749 13754
subst 13629 13634 13547 13689 13755
* 51 13183
* 13616 13183
+ 13757 13758
* 51 13549
* 13619 13549
+ 13760 13761
= 13762 1
+ 13183 13758
+ 13549 13761
= 13765 13750
= 13761 1
+ 13122 13126
+ 13502 13768
+ 13144 13147
+ 13504 13770
= 13771 1
+ 13123 13768
+ 64 13773
+ 6158 13770
+ 4090 13775
= 13776 13159
+ 6158 13166
+ 13144 13173
= 13778 13779
+ 13234 1
+ 5 13781
= 13237 13782
all 13783
spec 34 13123 2060
spec 13784 13122 13785
spec 13780 13126 13786
refl 13774
law 13788
subst 13777 13773 13623 13787 13789
spec 13507 13768 13508
subst 13772 13774 13624 13790 13791
* 1035 13183
+ 13512 13793
* 5 13549
* 4086 13549
+ 13795 13796
= 13797 1
+ 13502 13793
+ 13504 13796
= 13800 13505
= 13796 1
* 1035 5
* 1035 4098
+ 13803 13804
* 4086 17
* 4086 2086
+ 13806 13807
= 13808 1
+ 13122 13804
+ 13144 13807
= 13811 13166
= 13807 1
* 117 4098
* 1 13814
* 132 2086
* 5 13816
= 13817 59
= 13816 1
* 426 117
* 6150 132
= 13821 3428
refl 13820
law 13823
subst 13822 426 4098 13521 13824
= 1 13821
* 6150 1
* 132 331
= 13827 13828
spec 6194 17 6195
spec 13829 117 13830
subst 13826 13820 13814 13831 13824
subst 13819 13820 13356 13825 13832
subst 13819 13356 13125 13367 13833
refl 13815
law 13835
subst 13818 13814 13125 13834 13836
spec 6994 4098 6996
subst 13813 13815 13126 13837 13838
refl 13810
law 13840
subst 13812 13804 13126 13839 13841
+ 1 13807
= 13808 13843
= 13806 1
* 1 153
* 5 151
= 13847 59
refl 13846
law 13849
subst 13848 153 6167 6183 13850
spec 6994 5 6996
subst 13845 13846 13122 13851 13852
refl 13805
law 13854
subst 13844 13803 13122 13853 13855
subst 13809 13810 13768 13842 13856
* 4086 25
+ 13806 6992
= 13858 13859
* 4087 8
* 4087 5
* 4087 1
+ 13862 13863
= 13861 13864
all 13865
spec 74 1035 2060
spec 13866 5 13867
spec 13860 4098 13868
subst 13802 13805 13768 13857 13869
refl 13799
law 13871
subst 13801 13793 13768 13870 13872
+ 1 13796
= 13797 13874
refl 13794
law 13876
subst 13875 13512 13502 13517 13877
subst 13798 13799 13769 13873 13878
* 13619 1
+ 59 6992
= 13880 13881
spec 79 1035 12594
spec 13882 13183 13883
subst 13767 13794 13769 13879 13884
subst 13767 13769 13624 13792 13885
refl 13764
law 13887
subst 13766 13758 13624 13886 13888
+ 1 13761
= 13762 13890
= 13760 1
* 51 4098
+ 238 13893
* 51 2086
+ 8236 13895
= 13896 1
+ 5 13893
+ 17 13895
= 13899 25
spec 56 4098 2060
refl 13898
law 13902
subst 13900 13893 4098 13901 13903
+ 1 13895
= 13896 13905
spec 56 5 2060
refl 13894
law 13908
subst 13906 238 5 13907 13909
subst 13897 13898 13183 13904 13910
* 51 25
+ 8236 55
= 13912 13913
* 51 8
+ 238 55
= 13915 13916
all 13917
spec 74 51 2060
spec 13918 5 13919
spec 13914 4098 13920
subst 13892 13894 13183 13911 13921
refl 13759
law 13923
subst 13891 13757 13183 13922 13924
subst 13763 13764 13625 13889 13925
* 13620 1
+ 55 13880
= 13927 13928
spec 12683 13616 12684
spec 13929 13183 13930
subst 13622 13759 13625 13926 13931
subst 13622 13625 13547 13756 13932
* 13617 522
* 13620 13118
= 13935 13927
refl 13934
law 13937
subst 13936 522 13183 13525 13938
* 1 13118
= 13119 13940
= 743 1
+ 13616 51
+ 13619 51
= 13944 1
+ 51 1035
+ 1 13946
+ 5 309
+ 51 8
= 13948 13949
spec 34 1 2060
spec 33 51 13951
spec 13950 1035 13952
+ 1035 51
+ 1 13954
+ 4086 51
+ 5 13956
= 13957 8
+ 4086 1
+ 1 4086
= 13959 13960
spec 15 1035 2060
spec 13961 51 13962
refl 13955
law 13964
subst 13958 13954 13946 13963 13965
+ 13619 1
+ 5 13959
= 13967 13968
spec 22 1035 12466
spec 13969 51 13970
subst 13945 13955 13947 13966 13971
subst 13945 13947 13617 13953 13972
s 13616
= 1 13944
+ 13616 0
s 13976
+ 13619 0
s 13978
= 13979 198
add0 13616
law 13981
refl 13977
law 13983
subst 13980 13976 13616 13982 13984
addS 13616 0
law 13986
subst 13945 13977 13974 13985 13987
refl 13943
law 13989
subst 13975 13943 13974 13988 13990
= 743 198
= 645 1
* 7058 1
* 7114 5
= 13995 1
+ 55 331
+ 238 3295
= 13998 1
+ 1 331
+ 5 3295
= 14001 8
refl 14000
law 14003
subst 14002 331 1035 6999 14004
+ 1 3295
= 13998 14006
refl 13997
law 14008
subst 14007 55 1 2085 14009
subst 13999 14000 13616 14005 14010
* 7114 1
+ 55 1102
= 14012 14013
spec 12683 117 12684
spec 14014 1 14015
subst 13996 13997 13616 14011 14016
= 645 64
refl 381
law 14019
subst 14018 376 7058 13495 14020
subst 13993 13994 13616 14017 14021
refl 521
law 14023
subst 13992 381 13616 14022 14024
subst 13942 13974 13943 13991 14025
subst 13942 13943 13617 13973 14026
refl 523
law 14028
subst 13941 521 13617 14027 14029
subst 13615 13934 13618 13939 14030
subst 13615 13618 13547 13933 14031
refl 524
law 14033
subst 13614 523 13547 14032 14034
subst 13121 13548 13132 13613 14035
subst 13121 13132 528 13543 14036
gen 14037
gen 14038
gen 14039
gen 14040
mp 533 13117 14041
intro 14042
imp 500 11889
all 14044
imp 14045 89
all 14046
imp 14047 89
imp 209 14048
all 14049
spec 14049 1 2060
spec 97 1 2060
mp 97 14051 14052
intro 14053
imp 380 11889
all 14055
imp 14056 89
all 14057
imp 14058 89
imp 456 14059
imp 14049 14060
all 14061
= 7 0
imp 14063 89
all 14064
imp 14065 89
imp 14066 511
all 14067
imp 14068 89
all 14069
imp 14070 89
imp 102 14071
ind 14049
* 6 117
s 14074
* 14075 1
* 258 0
s 14077
= 14076 14078
imp 14079 89
all 14080
imp 14081 89
imp 14066 14082
all 14083
spec 14069 0 2060
spec 186 1 2060
imp 102 191
imp 256 14087
= 742 17
imp 14089 89
all 14090
imp 14091 89
imp 113 8346
imp 14092 14093
all 14094
spec 130 198 2060
spec 14095 0 14096
spec 14088 1 14097
mp 14066 14098 2060
mp 102 14099 3304
mp 185 14086 14100
intro 14101
dne 14102
intro 14103
gen 14104
mp 14084 14085 14105
intro 14106
intro 14107
mp 14072 14073 14108
spec 11086 5 11087
mp 107 14110 11089
mp 456 14111 2060
mp 209 2060 14112
= 7 638
imp 14114 89
all 14115
imp 14116 89
* 10567 17
s 14118
= 11899 14119
imp 14120 89
all 14121
imp 14122 89
imp 14117 14123
all 14124
imp 14125 89
all 14126
imp 14127 89
* 461 5
= 14129 12093
imp 14130 89
all 14131
imp 14132 89
imp 14133 89
all 14134
= 118 117
imp 14136 89
all 14137
imp 14138 89
* 591 5
= 14140 12104
imp 14141 89
all 14142
imp 14143 89
imp 14144 89
all 14145
imp 14146 89
imp 11880 14147
imp 12032 14148
imp 10565 14149
imp 7903 14150
imp 10132 4842
imp 322 14152
all 14153
* 762 5
s 12129
= 14155 14156
imp 14157 89
all 14158
imp 14159 89
imp 14160 89
all 14161
imp 14162 89
imp 456 14163
imp 10692 14164
imp 14154 14165
imp 10611 14166
all 14167
= 309 596
imp 14169 89
all 14170
imp 14171 89
imp 441 4863
imp 322 14173
all 14174
* 795 5
* 9853 1
s 14177
= 14176 14178
imp 14179 89
all 14180
imp 14181 89
imp 14182 89
all 14183
imp 14184 89
imp 456 14185
imp 452 14186
imp 14175 14187
imp 14172 14188
all 14189
all 14190
spec 477 117 2060
spec 14191 17 14192
spec 14168 17 14193
spec 14151 5 14194
mp 437 14195 2060
mp 448 14196 2060
spec 97 17 2060
mp 14139 14197 14198
mp 817 14199 2060
= 7 640
imp 14201 89
all 14202
imp 14203 89
* 12234 17
s 14205
= 12266 14206
imp 14207 89
all 14208
imp 14209 89
imp 14204 14210
all 14211
imp 14212 89
all 14213
imp 14214 89
= 7 866
imp 14216 89
all 14217
imp 14218 89
* 10836 1
* 10867 17
s 14221
= 14220 14222
imp 14223 89
all 14224
imp 14225 89
imp 14219 14226
all 14227
imp 14228 89
all 14229
imp 14230 89
* 132 14206
+ 14232 17
* 12234 14233
s 14234
= 12266 14235
imp 14236 89
all 14237
imp 14238 89
imp 14204 14239
all 14240
* 17 12093
+ 14242 1
spec 14229 14243 2060
* 795 1
= 14245 5
imp 14246 89
all 14247
imp 14248 89
s 12343
* 11948 14250
* 117 14250
+ 14252 5
* 10567 14253
s 14254
= 1 14235
* 12234 1
s 14257
* 132 14258
+ 14259 1
* 12234 14260
s 14261
* 12236 14258
= 14262 14263
* 10867 1
s 14265
* 5 14266
+ 14267 1
* 10867 14268
s 14269
* 10867 5
s 14271
* 14272 14266
= 14270 14273
all 14274
spec 488 10567 2060
spec 14275 117 14276
spec 14264 5 14277
refl 14255
law 14279
subst 14256 14255 14251 14278 14280
imp 2694 89
* 12236 14206
= 12266 14283
imp 14284 89
all 14285
imp 14286 89
* 10867 272
s 14288
= 14245 14289
imp 14290 89
all 14291
imp 14292 89
* 14289 5
= 14245 14294
imp 14295 89
all 14296
imp 14297 89
imp 14293 14298
= 12186 17
imp 14300 89
all 14301
imp 14302 89
= 12186 69
imp 14304 89
all 14305
imp 14306 89
imp 14303 14307
all 14308
* 198 589
s 14310
spec 342 14311 2060
spec 14309 11948 14312
spec 14299 14250 14313
= 7 272
imp 14315 89
all 14316
imp 14317 89
= 14220 14289
imp 14319 89
all 14320
imp 14321 89
imp 12263 14322
spec 14323 1 2060
spec 214 132 11832
spec 345 1 2060
spec 344 132 14326
mp 14204 14327 2060
mp 4821 14325 14328
mp 14282 14329 2060
mp 14318 14324 14330
mp 12270 14314 14331
mp 14287 2060 14332
intro 14333
* 10867 117
s 14335
* 14289 14336
= 14220 14337
imp 14338 89
all 14339
imp 14340 89
subst 1672 1 132 2060 3137
* 866 767
s 14343
* 14344 1
= 14345 5
imp 14346 89
all 14347
imp 14348 89
* 14250 11948
= 1 14283
* 12236 1
* 1 12236
= 14352 14353
spec 66 11948 2060
spec 14354 14250 14355
refl 14251
law 14357
subst 14351 14251 14350 14356 14358
* 9823 1
= 14360 14206
imp 14361 89
all 14362
imp 14363 89
= 14345 14336
imp 14365 89
all 14366
imp 14367 89
* 14336 5
= 14345 14369
imp 14370 89
all 14371
imp 14372 89
imp 14368 14373
* 1404 800
s 14375
* 14376 1
= 14377 17
imp 14378 89
all 14379
imp 14380 89
= 14377 69
imp 14382 89
all 14383
imp 14384 89
imp 14381 14385
all 14386
spec 342 9794 2060
spec 14387 14250 14388
spec 14374 11948 14389
* 9794 17
= 14391 14250
spec 14362 17 2060
mp 14392 14393 2060
intro 14394
mp 14364 14390 14395
subst 14349 14350 14251 14359 14396
subst 14341 132 1 14342 14397
mp 14287 2060 14398
intro 14399
mp 14282 14334 14400
intro 14401
dne 14402
subst 14249 14251 14255 14281 14403
intro 14404
gen 14405
mp 14241 14244 14406
intro 14407
mp 14231 2060 14408
intro 14409
gen 14410
mp 14132 2060 14411
intro 14412
dne 14413
mp 14215 2060 14414
intro 14415
gen 14416
mp 14135 14200 14417
intro 14418
dne 14419
mp 14128 2060 14420
intro 14421
gen 14422
mp 14047 14113 14423
intro 14424
dne 14425
intro 14426
intro 14427
gen 14428
mp 14062 14109 14429
mp 14050 14054 14430
intro 14431
intro 14432
gen 14433
gen 14434
mp 520 14043 14435
intro 14436
s 153
* 17 14438
+ 14439 5
* 117 14440
s 14441
= 14442 1
* 17 17
* 5 14444
* 1 14445
+ 1183 4090
+ 14446 14447
+ 51 14448
s 426
* 14450 14438
= 1 14451
= 14451 1
+ 51 4090
+ 51 1183
* 14454 14455
+ 51 4098
+ 51 6167
* 14457 14458
= 14459 1
+ 14446 4090
+ 14455 14461
* 5 13125
+ 14463 4098
+ 14458 14464
= 14465 1
+ 1183 14461
+ 51 14467
+ 6167 14464
+ 51 14469
= 14470 309
+ 14463 1
+ 6167 14472
+ 6167 1
+ 14463 14474
= 14473 14475
+ 6152 8
+ 6152 1
+ 5 14478
= 14477 14479
all 14480
spec 34 1183 2060
spec 14481 14446 14482
spec 14476 4090 14483
refl 14468
law 14485
subst 14471 14467 14448 14484 14486
+ 14458 1
+ 51 14474
= 14488 14489
+ 12679 1
= 14491 13949
all 14492
spec 23 51 2060
spec 14493 1183 14494
spec 14490 14461 14495
subst 14466 14468 14449 14487 14496
* 51 14455
* 4090 14455
+ 14498 14499
* 51 14458
* 4098 14458
+ 14501 14502
= 14503 1
+ 14455 14499
+ 14458 14502
= 14506 14488
= 14502 1
+ 4090 14446
+ 4098 1
+ 1 4098
= 14510 14511
spec 15 4090 2060
spec 14512 14446 14513
* 4090 1183
+ 13425 14515
* 4098 51
* 4098 6167
+ 14517 14518
= 14519 1
+ 4090 14515
+ 4098 14518
= 14522 14510
= 14518 1
* 1 14444
* 5 14525
* 5 13124
* 17 14527
= 14528 1
* 64 14444
spec 13434 14444 13435
* 59 14444
* 69 13124
* 1 13124
= 14533 14534
= 70 1183
spec 66 5 2060
spec 14536 1 14537
refl 14532
law 14539
subst 14535 59 64 14538 14540
= 1 14533
spec 6175 1 6176
spec 84 14444 14543
subst 14542 14532 14526 14544 14540
subst 14529 14532 14530 14541 14545
subst 14529 14530 14446 14531 14546
* 17 1183
* 5 14548
* 117 6167
* 17 14550
= 14551 70
= 14550 1
* 1183 17
* 6167 1
* 5 331
= 14555 14556
spec 85 17 6995
spec 14557 17 14558
* 70 17
* 153 117
= 14561 1035
spec 4092 1 4093
refl 14560
law 14564
subst 14562 70 1183 14563 14565
= 1 14561
spec 13364 1 13365
spec 6174 17 14568
subst 14567 14560 14548 14569 14565
subst 14553 14560 14554 14566 14570
subst 14553 14554 14525 14559 14571
refl 14549
law 14573
subst 14552 14548 14525 14572 14574
* 17 331
= 13452 14576
spec 6175 17 6176
spec 14577 1183 14578
subst 14524 14549 14526 14575 14579
subst 14524 14526 14446 14547 14580
refl 14521
law 14582
subst 14523 14515 14446 14581 14583
+ 1 14518
= 14519 14585
spec 53 4090 2060
refl 14516
law 14588
subst 14586 13425 4090 14587 14589
subst 14520 14521 14509 14584 14590
* 4098 309
+ 14517 13452
= 14592 14593
* 2086 8
+ 6160 13361
= 14595 14596
all 14597
spec 74 4090 2060
spec 14598 51 14599
spec 14594 1183 14600
subst 14508 14516 14509 14591 14601
subst 14508 14509 14461 14514 14602
refl 14505
law 14604
subst 14507 14499 14461 14603 14605
+ 1 14502
= 14503 14607
= 14501 1
* 51 1183
+ 2821 14610
* 51 6167
+ 2821 14612
= 14613 1
+ 51 14610
+ 51 14612
= 14616 309
spec 56 1183 2060
refl 14615
law 14619
subst 14617 14610 1183 14618 14620
+ 1 14612
= 14613 14622
refl 14611
law 14624
subst 14623 2821 51 2822 14625
subst 14614 14615 14455 14621 14626
* 51 309
+ 2821 55
= 14628 14629
spec 13918 51 13919
spec 14630 1183 14631
subst 14609 14611 14455 14627 14632
refl 14500
law 14634
subst 14608 14498 14455 14633 14635
subst 14504 14505 14462 14606 14636
* 14457 1
+ 55 13452
= 14638 14639
spec 12683 4090 12684
spec 14640 14455 14641
subst 14460 14500 14462 14637 14642
subst 14460 14462 14449 14497 14643
* 14454 479
* 14457 14438
= 14646 14638
= 14438 1
+ 1183 51
+ 1 6167
= 14474 14650
spec 15 1183 2060
spec 14651 51 14652
s 1183
+ 6167 51
= 1 14655
= 14655 1
+ 1183 0
s 14658
+ 6167 0
s 14660
= 14661 198
add0 1183
law 14663
refl 14659
law 14665
subst 14662 14658 1183 14664 14666
addS 1183 0
law 14668
subst 14657 14659 14654 14667 14669
refl 14649
law 14671
subst 14656 14649 14654 14670 14672
= 14438 198
refl 479
law 14675
subst 14674 70 1183 14563 14676
subst 14648 14654 14649 14673 14677
subst 14648 14649 14455 14653 14678
refl 14645
law 14680
subst 14647 479 14455 14679 14681
* 1 14438
= 14451 14683
= 14450 1
+ 4090 51
spec 14512 51 14513
s 4090
+ 4098 51
= 1 14689
= 14689 1
+ 4090 0
s 14692
+ 4098 0
s 14694
= 14695 198
add0 4090
law 14697
refl 14693
law 14699
subst 14696 14692 4090 14698 14700
addS 4090 0
law 14702
subst 14691 14693 14688 14701 14703
refl 14686
law 14705
subst 14690 14686 14688 14704 14706
= 14450 198
refl 484
law 14709
subst 14708 69 4090 4094 14710
subst 14685 14688 14686 14707 14711
subst 14685 14686 14454 14687 14712
refl 485
law 14714
subst 14684 484 14454 14713 14715
subst 14453 14645 14456 14682 14716
subst 14453 14456 14449 14644 14717
subst 14452 485 14449 14718 14715
+ 14448 51
+ 6167 4098
+ 14463 14721
+ 14722 51
= 14723 1
+ 51 14447
+ 14446 14725
+ 14463 309
+ 51 14472
= 14727 14728
* 17 13146
+ 14730 8
+ 14730 1
+ 5 14732
= 14731 14733
all 14734
spec 34 14446 2060
spec 14735 51 14736
spec 14729 14447 14737
+ 14447 51
+ 14446 14739
+ 14721 51
+ 14463 14741
= 14742 14472
= 14741 1
+ 1183 14454
+ 6167 309
= 14746 14489
spec 14481 51 14482
spec 14747 4090 14748
+ 1183 14686
+ 6167 14689
= 14751 14474
refl 14750
law 14753
subst 14752 14686 14454 14687 14754
+ 14721 1
+ 6167 14510
= 14756 14757
+ 6152 5
+ 14759 1
= 14760 14477
all 14761
spec 23 1183 2060
spec 14762 4090 14763
spec 14758 51 14764
subst 14744 14750 14745 14755 14765
subst 14744 14745 14725 14749 14766
refl 14740
law 14768
subst 14743 14739 14725 14767 14769
+ 14722 1
+ 14463 14756
= 14771 14772
+ 14730 5
+ 14774 1
= 14775 14731
all 14776
spec 23 14446 2060
spec 14777 14447 14778
spec 14773 51 14779
subst 14724 14740 14726 14770 14780
subst 14724 14726 14449 14738 14781
s 14448
= 1 14723
+ 14448 0
s 14785
+ 14722 0
s 14787
= 14788 198
add0 14448
law 14790
refl 14786
law 14792
subst 14789 14785 14448 14791 14793
addS 14448 0
law 14795
subst 14724 14786 14783 14794 14796
refl 14720
law 14798
subst 14784 14720 14783 14797 14799
= 14442 198
= 14441 1
* 1 4090
+ 14803 5
+ 1 14804
* 17 14805
* 5 4098
+ 14807 17
+ 5 14808
* 117 14809
= 14810 1
* 17 14804
+ 70 14812
* 117 14808
+ 153 14814
= 14815 1
+ 1183 14812
+ 6167 14814
= 14818 14474
= 14814 1
* 17 14803
+ 14821 69
* 117 14807
+ 14823 426
= 14824 1
+ 14446 69
+ 14463 426
= 14827 14472
refl 14826
law 14829
subst 14828 69 4090 4094 14830
+ 1 426
= 14824 14832
= 14823 1
* 17 4090
* 1 14835
* 5 13814
= 14837 59
= 13814 1
* 4090 17
spec 14577 17 14578
* 69 17
= 13820 1035
refl 14842
law 14844
subst 14843 69 4090 4094 14845
= 1 13820
* 117 70
= 1366 14848
spec 13364 5 13365
spec 14849 17 14850
subst 14847 14842 14835 14851 14845
subst 14839 14842 14840 14846 14852
subst 14839 14840 14445 14841 14853
refl 14836
law 14855
subst 14838 14835 14445 14854 14856
* 1183 4090
spec 14557 4090 14558
* 70 4090
* 153 4098
= 14861 13123
refl 14860
law 14863
subst 14862 70 1183 14563 14864
= 1 14861
spec 6174 4090 14568
subst 14866 14860 14821 14867 14864
subst 14834 14860 14858 14865 14868
subst 14834 14858 14836 14859 14869
subst 14834 14836 14446 14857 14870
refl 14822
law 14872
subst 14833 14821 14446 14871 14873
subst 14825 14826 14461 14831 14874
+ 14807 1
* 117 14876
+ 14823 331
= 14877 14878
spec 13334 14803 13335
spec 14879 5 14880
subst 14820 14822 14461 14875 14881
refl 14817
law 14883
subst 14819 14812 14461 14882 14884
+ 1 14814
= 14815 14886
refl 14813
law 14888
subst 14887 70 1183 14563 14889
subst 14816 14817 14467 14885 14890
spec 13334 1 13335
spec 12532 14804 14892
subst 14811 14813 14467 14891 14893
subst 14811 14467 14448 14484 14894
= 14441 331
= 14440 1
+ 14804 1
+ 14808 5
= 14899 1
+ 14803 13
+ 14807 8
+ 5 14876
= 14902 14903
* 17 2086
+ 14905 8
+ 14905 1
+ 5 14907
= 14906 14908
all 14909
spec 34 14803 2060
spec 14910 1 14911
spec 14904 5 14912
+ 14803 8
+ 14807 18
= 14915 14876
refl 14914
law 14917
subst 14916 8 13 12721 14918
+ 14808 1
+ 14807 25
= 14920 14921
+ 14905 5
+ 14923 1
= 14924 14906
all 14925
spec 23 14803 2060
spec 14926 5 14927
spec 14922 1 14928
subst 14900 14914 14901 14919 14929
subst 14900 14901 14805 14913 14930
= 14440 13
= 14439 1
* 5 14455
* 17 14458
= 14935 1
+ 5 14803
spec 11858 14803 11859
* 5 1183
+ 1773 14939
* 17 6167
+ 12519 14941
= 14942 1
+ 5 14939
+ 17 14941
= 14945 25
= 14941 1
* 64 17
spec 13434 17 13435
* 59 17
* 69 117
= 14951 1035
refl 14950
law 14953
subst 14952 59 64 14538 14954
= 1 14951
spec 84 17 14543
subst 14956 14950 14939 14957 14954
subst 14947 14950 14948 14955 14958
subst 14947 14948 14803 14949 14959
refl 14944
law 14961
subst 14946 14939 14803 14960 14962
+ 1 14941
= 14942 14964
refl 14940
law 14966
subst 14965 1773 5 6797 14967
subst 14943 14944 14937 14963 14968
spec 12548 1183 12549
subst 14936 14940 14937 14969 14970
subst 14936 14937 14804 14938 14971
= 14439 70
refl 480
law 14974
subst 14973 479 14455 14679 14975
subst 14933 14934 14804 14972 14976
refl 481
law 14978
subst 14932 480 14804 14977 14979
subst 14897 14898 14805 14931 14980
refl 482
law 14982
subst 14896 481 14805 14981 14983
subst 14802 14806 14448 14895 14984
refl 483
law 14986
subst 14801 482 14448 14985 14987
subst 14443 14783 14720 14800 14988
subst 14443 14720 14449 14782 14989
subst 14443 14449 485 14719 14990
gen 14991
gen 14992
gen 14993
mp 489 14437 14994
intro 14995
* 9172 5
* 9794 1
s 14998
= 14997 14999
imp 15000 89
all 15001
imp 15002 89
imp 15003 89
all 15004
imp 15005 89
= 58 272
imp 15007 89
all 15008
spec 10564 198 2060
spec 313 1 2060
mp 313 15010 15011
= 118 132
imp 15013 89
all 15014
imp 15015 89
imp 712 191
imp 10423 15017
spec 14095 17 14096
spec 15018 117 15019
+ 198 5
= 15021 17
spec 498 5 2060
+ 6 17
= 15024 1
+ 51 13
+ 173 5
= 1 15027
= 15027 1
+ 7056 5
= 15030 1
+ 51 18
= 15032 309
refl 13949
law 15034
subst 15033 8 13 12721 15035
+ 7056 1
+ 51 25
= 15037 15038
spec 14493 5 14494
spec 15039 1 15040
subst 15031 13949 15026 15036 15041
= 15027 13
= 173 1
+ 5 51
spec 11858 51 11859
= 1 7084
= 7084 1
+ 5 0
s 15049
= 7092 198
add0 5
law 15052
refl 15050
law 15054
subst 15051 15049 5 15053 15055
addS 5 0
law 15057
subst 15048 15050 6 15056 15058
refl 15045
law 15060
subst 15047 15045 6 15059 15061
subst 15044 15045 12679 15046 15062
refl 7
law 15064
subst 15043 6 12679 15063 15065
subst 15029 14491 15026 15042 15066
subst 15028 7 15026 15067 15065
+ 309 5
spec 14493 1 14494
spec 14492 5 15070
= 15024 42
= 6 1
+ 1 51
spec 15 1 2060
spec 14 51 15075
= 1 15045
= 15045 1
+ 1 0
s 15079
= 15050 198
add0 1
law 15082
refl 15080
law 15084
subst 15081 15079 1 15083 15085
addS 1 0
law 15087
subst 15078 15080 198 15086 15088
refl 15074
law 15090
subst 15077 15074 198 15089 15091
subst 15073 15074 309 15076 15092
refl 15021
law 15094
subst 15072 198 309 15093 15095
subst 15025 15069 15026 15071 15096
subst 15025 15026 7 15068 15097
subst 15025 7 17 2060 15098
mp 15022 15023 15099
intro 15100
mp 500 15020 15101
mp 15016 15102 2060
mp 11880 15012 15103
* 10714 5
s 14360
= 15105 15106
imp 15107 89
all 15108
imp 15109 89
imp 15110 89
all 15111
imp 15112 89
* 9172 1
* 9171 9171
* 9171 15115
s 15116
= 15114 15117
imp 15118 89
all 15119
= 309 9171
imp 15121 89
all 15122
imp 15123 89
spec 424 457 2060
= 309 645
imp 15126 89
all 15127
imp 15128 89
imp 322 15129
imp 12040 15130
spec 329 173 2060
spec 15131 272 15132
mp 12036 15133 12071
mp 10611 15134 2060
mp 15124 15125 15135
* 640 767
s 15137
* 15138 5
s 14345
= 15139 15140
imp 15141 89
all 15142
imp 15143 89
imp 15144 89
all 15145
imp 15146 89
* 638 17
* 638 10713
* 15148 15149
+ 15150 5
* 10714 15151
= 15152 15106
imp 15153 89
all 15154
imp 15155 89
* 376 9171
* 1792 15157
+ 15158 1
spec 15145 15159 2060
* 9172 15159
* 9794 15158
s 15162
= 15161 15163
spec 15154 15158 2060
= 15152 1
* 9172 15158
+ 15167 15114
* 10714 15150
+ 15169 15105
= 15170 1
+ 15167 15117
* 10713 10713
* 10713 15173
s 15174
+ 15169 15175
= 15176 1
* 590 15158
s 15178
+ 15167 15179
* 9732 15150
s 15181
+ 15169 15182
= 15183 1
+ 9172 590
* 15185 15158
s 15186
+ 10714 9732
* 15188 15150
s 15189
* 1 15150
s 15191
= 15190 15192
= 1 9823
= 9823 1
+ 376 173
* 15196 589
s 15197
+ 638 376
* 15199 596
s 15200
= 15201 1
+ 9171 590
s 15203
= 1 15188
+ 10714 1
+ 10713 1
s 15207
= 15206 15208
spec 11 9171 2060
spec 15209 590 15210
refl 15185
law 15212
subst 15205 15185 15204 15211 15213
= 15201 198
* 15199 1
+ 648 381
= 15216 15217
+ 640 5
* 15219 1
+ 11312 59
= 15220 15221
all 15222
spec 80 376 2060
spec 15223 173 15224
spec 15218 589 15225
refl 15198
law 15227
subst 15215 15197 15203 15226 15228
subst 15202 15204 15185 15214 15229
s 4426
= 9823 15231
+ 376 17
s 15233
= 1 15199
addS 376 17
law 15236
refl 15196
law 15238
subst 15235 15196 15234 15237 15239
= 640 198
+ 638 117
= 1 15242
refl 15233
law 15244
subst 15243 15233 132 2060 15245
refl 638
law 15247
subst 15241 132 15233 15246 15248
subst 12690 15234 15196 15240 15249
refl 9794
law 15251
subst 15232 638 15196 15250 15252
subst 15195 15198 15185 15230 15253
subst 15194 9794 15185 15254 15252
refl 15187
law 15256
subst 15193 15185 9794 15255 15257
+ 15167 15178
s 15259
+ 15169 15181
s 15261
= 15262 198
= 1 15189
* 15188 1
* 10714 1
* 9732 1
+ 15266 15267
= 15265 15268
+ 15138 5
* 15270 1
* 15138 1
+ 15272 59
= 15271 15273
all 15274
spec 80 9172 2060
spec 15275 590 15276
spec 15269 15158 15277
refl 15186
law 15279
subst 15264 15186 15259 15278 15280
refl 15260
law 15282
subst 15263 15259 15186 15281 15283
addS 15167 15178
law 15285
subst 15184 15260 15187 15284 15286
subst 15184 15187 15163 15258 15287
+ 15169 198
= 15176 15289
= 1 15181
= 15181 1
* 173 1792
* 589 15157
* 15293 15294
* 596 15149
* 1 15296
= 15297 15174
* 376 15148
= 1 15299
= 15299 1
* 173 5
* 376 15302
* 376 17
* 638 15304
= 15305 648
refl 15303
law 15307
subst 15306 15302 589 2060 15308
+ 14807 6167
+ 4090 15310
+ 5 15311
= 1 15305
= 15305 1
+ 5 4090
* 7058 15315
* 7114 13127
= 15317 1
+ 15315 15310
+ 13127 1
+ 17 14510
= 15320 15321
spec 12424 4090 12425
spec 15322 15310 15323
* 51 15315
* 117 15315
+ 15325 15326
* 51 13127
* 132 13127
+ 15328 15329
= 15330 1
+ 15315 15326
+ 13127 15329
= 15333 15320
= 15329 1
+ 6167 14807
+ 1 6152
= 14478 15337
spec 15 6167 2060
spec 15338 14807 15339
* 117 4090
+ 153 15341
* 132 4098
+ 151 15343
= 15344 1
+ 6167 15341
+ 6152 15343
= 15347 14478
= 15343 1
* 5 426
* 17 6150
= 15351 70
refl 15350
law 15353
subst 15352 426 4098 13521 15354
* 6167 17
spec 6171 17 6177
* 153 17
* 151 117
= 15359 1035
refl 15358
law 15361
subst 15360 153 6167 6183 15362
= 1 15359
spec 6189 17 6196
subst 15364 15358 15341 15365 15362
subst 15349 15358 15356 15363 15366
subst 15349 15356 15350 15357 15367
subst 15349 15350 14807 15355 15368
refl 15346
law 15370
subst 15348 15341 14807 15369 15371
+ 1 15343
= 15344 15373
refl 15342
law 15375
subst 15374 153 6167 6183 15376
subst 15345 15346 15336 15372 15377
* 132 25
+ 151 1102
= 15379 15380
* 272 8
+ 6190 1196
= 15382 15383
all 15384
spec 74 117 2060
spec 15385 5 15386
spec 15381 4090 15387
subst 15335 15342 15336 15378 15388
subst 15335 15336 15310 15340 15389
refl 15332
law 15391
subst 15334 15326 15310 15390 15392
+ 1 15329
= 15330 15394
= 15328 1
* 51 4090
+ 238 15397
+ 8236 13893
= 15399 1
+ 5 15397
+ 17 13893
= 15402 25
spec 56 4090 2060
refl 15401
law 15405
subst 15403 15397 4090 15404 15406
+ 1 13893
= 15399 15408
refl 15398
law 15410
subst 15409 238 5 13907 15411
subst 15400 15401 15315 15407 15412
spec 13914 4090 13920
subst 15396 15398 15315 15413 15414
refl 15327
law 15416
subst 15395 15325 15315 15415 15417
subst 15331 15332 15319 15393 15418
spec 14014 15315 14015
subst 15318 15327 15319 15419 15420
subst 15318 15319 15312 15324 15421
* 7058 15302
* 7114 15304
= 15424 14012
= 15304 1
* 7056 5
* 7058 17
= 15428 1
+ 238 69
+ 8236 426
= 15431 1
+ 5 69
+ 17 426
= 15434 25
refl 15433
law 15436
subst 15435 69 4090 4094 15437
= 15431 14832
refl 15430
law 15440
subst 15439 238 5 13907 15441
subst 15432 15433 15315 15438 15442
= 13994 13997
spec 12683 17 12684
spec 15444 5 15445
subst 15429 15430 15315 15443 15446
= 15304 1183
refl 15302
law 15449
subst 15448 173 7056 7104 15450
subst 15426 15427 15315 15447 15451
refl 15423
law 15453
subst 15425 15302 15315 15452 15454
* 1 15304
= 15305 15456
subst 15457 376 7058 13495 15308
subst 15314 15423 15316 15455 15458
subst 15314 15316 15312 15422 15459
subst 15313 15303 15312 15460 15308
+ 5 6167
* 7056 15462
+ 17 6152
* 7058 15464
= 15465 1
+ 4090 14807
+ 15462 15467
+ 4098 14905
+ 15464 15469
= 15470 1
+ 6167 15467
+ 5 15472
+ 6152 15469
+ 17 15474
= 15475 25
= 15474 1
+ 4090 15336
+ 6152 14905
+ 4098 15479
= 15480 14510
refl 15478
law 15482
subst 15481 15336 15310 15340 15483
+ 6152 14510
+ 4098 14478
= 15485 15486
+ 874 8
+ 874 1
+ 5 15489
= 15488 15490
all 15491
spec 34 6167 2060
spec 15492 4090 15493
spec 15487 14807 15494
subst 15477 15478 15311 15484 15495
refl 15473
law 15497
subst 15476 15472 15311 15496 15498
+ 15464 1
+ 17 14478
= 15500 15501
spec 12424 6167 12425
spec 15502 15467 15503
subst 15471 15473 15312 15499 15504
* 51 15462
* 17 15462
+ 15506 15507
* 51 15464
* 117 15464
+ 15509 15510
= 15511 1
+ 15462 15507
+ 15464 15510
= 15514 15500
= 15510 1
+ 69 14941
* 117 6152
+ 426 15518
= 15519 1
+ 4090 14941
+ 4098 15518
= 15522 14510
= 15518 1
* 4090 117
spec 14577 117 14578
* 426 132
= 15527 3428
refl 14951
law 15529
subst 15528 69 4090 4094 15530
= 1 15527
spec 14849 117 14850
subst 15532 14951 14941 15533 15530
subst 15524 14951 15525 15531 15534
subst 15524 15525 14807 15526 15535
refl 15521
law 15537
subst 15523 14941 14807 15536 15538
+ 1 15518
= 15519 15540
refl 15517
law 15542
subst 15541 69 4090 4094 15543
subst 15520 15521 15467 15539 15544
* 117 25
+ 426 331
= 15546 15547
spec 13334 5 13335
spec 15548 6167 15549
subst 15516 15517 15467 15545 15550
refl 15513
law 15552
subst 15515 15507 15467 15551 15553
+ 1 15510
= 15511 15555
= 15509 1
+ 238 14612
* 51 6152
+ 8236 15559
= 15560 1
+ 5 14612
+ 17 15559
= 15563 25
spec 56 6167 2060
refl 15562
law 15566
subst 15564 14612 6167 15565 15567
+ 1 15559
= 15560 15569
refl 15558
law 15571
subst 15570 238 5 13907 15572
subst 15561 15562 15462 15568 15573
spec 13914 6167 13920
subst 15557 15558 15462 15574 15575
refl 15508
law 15577
subst 15556 15506 15462 15576 15578
subst 15512 15513 15468 15554 15579
spec 15444 15462 15445
subst 15466 15508 15468 15580 15581
subst 15466 15468 15312 15505 15582
* 7056 1792
* 7058 15148
= 15585 13994
= 15148 1
* 7058 5
* 7114 17
= 15589 1
+ 238 153
+ 8236 151
= 15592 1
+ 5 153
+ 17 151
= 15595 25
refl 15594
law 15597
subst 15596 153 6167 6183 15598
+ 1 151
= 15592 15600
refl 15591
law 15602
subst 15601 238 5 13907 15603
subst 15593 15594 15462 15599 15604
spec 14014 5 14015
subst 15590 15591 15462 15605 15606
= 15148 1183
refl 1792
law 15609
subst 15608 376 7058 13495 15610
subst 15587 15588 15462 15607 15611
refl 15584
law 15613
subst 15586 1792 15462 15612 15614
* 1 15148
= 15299 15616
refl 15293
law 15618
subst 15617 173 7056 7104 15619
subst 15301 15584 15463 15615 15620
subst 15301 15463 15312 15583 15621
subst 15301 15312 15303 15461 15622
subst 15301 15303 9171 15309 15623
subst 15300 15293 9171 15624 15619
* 10713 1
= 15626 15174
= 1 15296
= 15296 1
* 589 376
* 15630 9171
* 596 638
* 15632 10713
* 1 10713
= 15633 15634
= 2245 4426
spec 66 589 2060
spec 15636 376 15637
refl 15631
law 15639
subst 15635 15630 9171 15638 15640
= 1 15633
* 15632 1
* 596 648
= 15643 15644
* 767 5
* 15646 1
* 767 59
= 15647 15648
all 15649
spec 86 589 2060
spec 15650 376 15651
spec 15645 9171 15652
subst 15642 15631 15294 15653 15640
subst 15629 15631 15115 15641 15654
refl 15294
law 15656
subst 15628 15294 15115 15655 15657
refl 15116
law 15659
subst 15627 15115 15294 15658 15660
subst 15298 9171 15293 15625 15661
* 15148 1
* 9732 15663
* 15299 2245
= 15664 15665
* 9778 59
* 645 2338
= 15667 15668
all 15669
* 8150 59
* 1008 70
= 15671 15672
all 15673
all 15674
spec 432 173 2060
spec 15675 589 15676
spec 15670 1792 15677
spec 15666 15157 15678
subst 15292 15295 15116 15662 15679
refl 15178
law 15681
subst 15291 15178 15116 15680 15682
refl 15172
law 15684
subst 15290 15116 15178 15683 15685
subst 15177 15180 15163 15288 15686
+ 15169 1
= 15170 15688
refl 15168
law 15690
subst 15689 15114 15117 2060 15691
subst 15171 15172 15163 15687 15692
+ 15150 1
* 10714 15694
+ 15169 15266
= 15695 15696
* 15138 8
+ 15139 15272
= 15698 15699
all 15700
spec 74 9172 2060
spec 15701 15158 15702
spec 15697 1 15703
subst 15166 15168 15163 15693 15704
mp 15164 15165 15705
intro 15706
mp 15156 15160 15707
intro 15708
mp 15147 2060 15709
intro 15710
gen 15711
mp 15120 15136 15712
intro 15713
dne 15714
mp 15113 2060 15715
intro 15716
gen 15717
mp 15009 15104 15718
intro 15719
dne 15720
mp 15006 2060 15721
intro 15722
gen 15723
mp 455 2060 15724
intro 15725
dne 15726
intro 15727
intro 15728
intro 15729
intro 15730
gen 15731
gen 15732
gen 15733
gen 15734
mp 478 14996 15735
intro 15736
* 6150 69
= 15738 1
* 117 83
* 117 69
* 132 15741
= 15742 1
* 117 13433
* 151 153
= 1 15745
spec 6189 70 6196
refl 428
law 15748
subst 15746 428 15744 15747 15749
= 15742 1102
= 15741 1
* 17 153
= 1 15753
= 15753 1
= 15753 70
refl 13433
law 15757
subst 15756 70 1183 14563 15758
subst 15755 14939 14803 14960 15759
subst 15754 13433 14803 15760 15758
* 17 64
= 15341 1
* 1 69
= 15350 59
refl 15764
law 15766
subst 15765 69 4090 4094 15767
* 1183 5
spec 14557 5 14558
* 70 5
= 15358 1183
refl 15771
law 15773
subst 15772 70 1183 14563 15774
= 1 15358
spec 6174 5 14568
subst 15776 15771 15762 15777 15774
subst 15763 15771 15769 15775 15778
subst 15763 15769 15764 15770 15779
subst 15763 15764 14803 15768 15780
= 15741 331
refl 83
law 15783
subst 15782 59 64 14538 15784
subst 15752 15762 14803 15781 15785
subst 15752 14803 13433 15761 15786
refl 15740
law 15788
subst 15751 83 13433 15787 15789
subst 15743 15744 428 15750 15790
spec 13829 59 13830
subst 15739 15740 428 15791 15792
gen 15793
gen 15794
gen 15795
gen 15796
mp 433 15737 15797
intro 15798
spec 415 1 2060
mp 322 15800 2060
* 173 1
* 17 14444
s 15803
= 15802 15804
imp 15805 89
all 15806
imp 15807 89
s 59
* 6 15809
= 15810 419
spec 15806 15809 2060
s 64
* 198 15813
* 1 1
* 1 15815
s 15816
= 15814 15817
subst 1729 5 198 2060 3067
* 6 5
s 15820
* 9412 15821
= 15822 1
+ 15815 15816
+ 15815 15824
+ 15815 15825
+ 1 15826
+ 1 15827
+ 1 15828
+ 51 15829
+ 51 15830
* 198 198
* 198 15832
s 15833
* 6 6
* 6 15835
s 15836
= 1 15837
= 15837 1
+ 15830 51
+ 417 418
+ 417 15841
+ 417 15842
+ 5 15843
+ 5 15844
+ 5 15845
+ 51 15846
+ 15847 51
= 15848 1
+ 15829 51
+ 51 15850
+ 15846 51
+ 51 15852
= 15853 309
= 15852 1
+ 51 15828
+ 1 15856
spec 13950 15828 13952
+ 15828 51
+ 1 15859
+ 15845 51
+ 5 15861
= 15862 8
= 15861 1
+ 51 15827
+ 1 15865
spec 13950 15827 13952
+ 15827 51
+ 1 15868
+ 15844 51
+ 5 15870
= 15871 8
= 15870 1
+ 51 15826
+ 1 15874
spec 13950 15826 13952
+ 15826 51
+ 1 15877
+ 15843 51
+ 5 15879
= 15880 8
= 15879 1
+ 51 15825
+ 15815 15883
+ 417 309
+ 417 1
+ 51 15886
= 15885 15887
+ 14444 8
+ 14444 1
+ 5 15890
= 15889 15891
all 15892
spec 34 15815 2060
spec 15893 51 15894
spec 15888 15825 15895
+ 15825 51
+ 15815 15897
+ 15842 51
+ 417 15899
= 15900 15886
= 15899 1
+ 51 15824
+ 15815 15903
spec 15888 15824 15895
+ 15824 51
+ 15815 15906
+ 15841 51
+ 417 15908
= 15909 15886
= 15908 1
+ 51 15816
+ 15815 15912
spec 15888 15816 15895
+ 15816 51
+ 15815 15915
+ 418 51
+ 417 15917
= 15918 15886
+ 418 1
+ 1 418
= 15920 15921
spec 15 15816 2060
spec 15922 51 15923
refl 15916
law 15925
subst 15919 15915 15912 15924 15926
+ 15841 1
+ 417 15920
= 15928 15929
+ 14444 5
+ 15931 1
= 15932 15889
all 15933
spec 23 15815 2060
spec 15934 15816 15935
spec 15930 51 15936
subst 15911 15916 15913 15927 15937
subst 15911 15913 15903 15914 15938
refl 15907
law 15940
subst 15910 15906 15903 15939 15941
+ 15842 1
+ 417 15928
= 15943 15944
spec 15934 15824 15935
spec 15945 51 15946
subst 15902 15907 15904 15942 15947
subst 15902 15904 15883 15905 15948
refl 15898
law 15950
subst 15901 15897 15883 15949 15951
+ 15843 1
+ 417 15943
= 15953 15954
spec 15934 15825 15935
spec 15955 51 15956
subst 15882 15898 15884 15952 15957
subst 15882 15884 15874 15896 15958
refl 15878
law 15960
subst 15881 15877 15874 15959 15961
+ 15844 1
+ 5 15953
= 15963 15964
spec 22 15826 12466
spec 15965 51 15966
subst 15873 15878 15875 15962 15967
subst 15873 15875 15865 15876 15968
refl 15869
law 15970
subst 15872 15868 15865 15969 15971
+ 15845 1
+ 5 15963
= 15973 15974
spec 22 15827 12466
spec 15975 51 15976
subst 15864 15869 15866 15972 15977
subst 15864 15866 15856 15867 15978
refl 15860
law 15980
subst 15863 15859 15856 15979 15981
+ 15846 1
+ 5 15973
= 15983 15984
spec 22 15828 12466
spec 15985 51 15986
subst 15855 15860 15857 15982 15987
subst 15855 15857 15830 15858 15988
refl 15851
law 15990
subst 15854 15850 15830 15989 15991
+ 15847 1
+ 51 15983
= 15993 15994
spec 14493 15829 14494
spec 15995 51 15996
subst 15849 15851 15831 15992 15997
s 15830
= 1 15848
+ 15830 0
s 16001
+ 15847 0
s 16003
= 16004 198
add0 15830
law 16006
refl 16002
law 16008
subst 16005 16001 15830 16007 16009
addS 15830 0
law 16011
subst 15849 16002 15999 16010 16012
refl 15840
law 16014
subst 16000 15840 15999 16013 16015
= 15837 198
= 15836 1
+ 1 15815
+ 1 16019
+ 51 16020
* 309 16021
+ 5 417
+ 5 16023
+ 51 16024
* 12679 16025
= 16026 1
+ 1 15825
+ 16021 16028
+ 5 15842
+ 16025 16030
= 16031 1
+ 16020 16028
+ 51 16033
+ 16024 16030
+ 51 16035
= 16036 309
= 16035 1
+ 16019 16028
+ 1 16039
+ 16023 16030
+ 5 16041
= 16042 8
= 16041 1
+ 15815 16028
+ 1 16045
+ 417 16030
+ 5 16047
= 16048 8
+ 417 8
+ 5 15886
= 16050 16051
spec 15893 1 15894
spec 16052 15825 16053
refl 16046
law 16055
subst 16049 16045 15827 16054 16056
+ 16023 1
= 16058 16051
spec 22 15815 12466
spec 16059 16028 16060
subst 16044 16046 15828 16057 16061
refl 16040
law 16063
subst 16043 16039 15828 16062 16064
+ 16024 1
+ 5 16058
= 16066 16067
spec 22 16019 12466
spec 16068 16028 16069
subst 16038 16040 15829 16065 16070
refl 16034
law 16072
subst 16037 16033 15829 16071 16073
+ 16025 1
+ 51 16066
= 16075 16076
spec 14493 16020 14494
spec 16077 16028 16078
subst 16032 16034 15830 16074 16079
* 51 16021
* 1 16021
+ 16081 16082
* 51 16025
* 5 16025
+ 16084 16085
= 16086 1
+ 16021 16082
+ 16025 16085
= 16089 16075
= 16085 1
* 1 16020
+ 52 16092
* 5 16024
+ 1773 16094
= 16095 1
+ 1 16092
+ 5 16094
= 16098 8
= 16094 1
* 1 16019
+ 15815 16101
* 5 16023
+ 417 16103
= 16104 15886
* 5 8
+ 417 59
= 16106 16107
spec 73 1 12569
spec 16108 15815 16109
refl 16102
law 16111
subst 16105 16101 15824 16110 16112
spec 16108 16019 16109
subst 16100 16102 15825 16113 16114
refl 16097
law 16116
subst 16099 16092 15825 16115 16117
+ 1 16094
= 16095 16119
refl 16093
law 16121
subst 16120 52 1 3151 16122
subst 16096 16097 16028 16118 16123
spec 12583 16020 12584
subst 16091 16093 16028 16124 16125
refl 16088
law 16127
subst 16090 16082 16028 16126 16128
+ 1 16085
= 16086 16130
= 16084 1
* 51 16020
+ 2821 16133
* 51 16024
+ 2821 16135
= 16136 1
+ 51 16133
+ 51 16135
= 16139 309
= 16135 1
* 51 16019
+ 55 16142
* 51 16023
+ 238 16144
= 16145 1
+ 1 16142
+ 5 16144
= 16148 8
= 16144 1
* 51 15815
+ 55 16151
* 51 417
+ 238 16153
= 16154 1
+ 1 16151
+ 5 16153
= 16157 8
spec 56 15815 2060
refl 16156
law 16160
subst 16158 16151 15815 16159 16161
+ 1 16153
= 16154 16163
refl 16152
law 16165
subst 16164 55 1 2085 16166
subst 16155 16156 16019 16162 16167
spec 13918 1 13919
spec 13917 15815 16169
subst 16150 16152 16019 16168 16170
refl 16147
law 16172
subst 16149 16142 16019 16171 16173
+ 1 16144
= 16145 16175
refl 16143
law 16177
subst 16176 55 1 2085 16178
subst 16146 16147 16020 16174 16179
spec 13917 16019 16169
subst 16141 16143 16020 16180 16181
refl 16138
law 16183
subst 16140 16133 16020 16182 16184
+ 1 16135
= 16136 16186
refl 16134
law 16188
subst 16187 2821 51 2822 16189
subst 16137 16138 16021 16185 16190
spec 14630 16020 14631
subst 16132 16134 16021 16191 16192
refl 16083
law 16194
subst 16131 16081 16021 16193 16195
subst 16087 16088 16029 16129 16196
spec 12683 1 12684
spec 12682 16021 16198
subst 16027 16083 16029 16197 16199
subst 16027 16029 15830 16080 16200
* 309 15832
* 12679 15835
= 16203 12680
= 15835 1
* 309 309
* 12679 12679
= 16207 1
+ 309 16019
spec 14492 16019 15070
* 1 309
+ 14628 16211
* 51 12679
* 5 12679
+ 16213 16214
= 16215 1
+ 309 16211
+ 12679 16214
= 16218 14491
= 16214 1
+ 52 15815
+ 1773 417
+ 1 417
= 16222 16223
refl 16221
law 16225
subst 16224 52 1 3151 16226
spec 12583 1 12584
subst 16220 16221 16019 16227 16228
refl 16217
law 16230
subst 16219 16211 16019 16229 16231
+ 1 16214
= 16215 16233
= 16213 1
+ 2821 238
= 16236 1
+ 51 55
+ 51 238
= 16239 309
refl 16238
law 16241
subst 16240 55 1 2085 16242
+ 1 238
= 16236 16244
refl 14629
law 16246
subst 16245 2821 51 2822 16247
subst 16237 16238 309 16243 16248
spec 14630 1 14631
subst 16235 14629 309 16249 16250
refl 16212
law 16252
subst 16234 14628 309 16251 16253
subst 16216 16217 16209 16232 16254
spec 12682 309 16198
subst 16208 16212 16209 16255 16256
subst 16208 16209 16021 16210 16257
* 309 198
* 12679 6
= 16260 12680
refl 16259
law 16262
subst 16261 198 309 15093 16263
* 1 6
= 15835 16265
refl 15832
law 16267
subst 16266 198 309 15093 16268
subst 16205 16259 16206 16264 16269
subst 16205 16206 16021 16258 16270
refl 16202
law 16272
subst 16204 15832 16021 16271 16273
* 1 15835
= 15836 16275
refl 15833
law 16277
subst 16276 198 309 15093 16278
subst 16018 16202 16022 16274 16279
subst 16018 16022 15830 16201 16280
refl 15834
law 16282
subst 16017 15833 15830 16281 16283
subst 15839 15999 15840 16016 16284
subst 15839 15840 15831 15998 16285
subst 15838 15834 15831 16286 16283
+ 51 309
+ 51 16019
* 16288 16289
+ 51 12679
+ 51 16023
* 16291 16292
= 16293 1
+ 1 16028
+ 51 16295
+ 16289 16296
+ 5 16030
+ 51 16298
+ 16292 16299
= 16300 1
+ 16019 16296
+ 51 16302
+ 16023 16299
+ 51 16304
= 16305 309
= 16304 1
+ 15815 16296
+ 1 16308
+ 417 16299
+ 5 16310
= 16311 8
= 16310 1
+ 15815 16295
+ 51 16314
+ 417 16298
+ 51 16316
= 16317 309
= 16316 1
spec 16052 16028 16053
subst 16319 16046 15828 16057 16320
refl 16315
law 16322
subst 16318 16314 15828 16321 16323
spec 15888 16295 15895
subst 16313 16315 15856 16324 16325
refl 16309
law 16327
subst 16312 16308 15856 16326 16328
spec 16059 16296 16060
subst 16307 16309 15857 16329 16330
subst 16307 15857 15830 15858 16331
refl 16303
law 16333
subst 16306 16302 15830 16332 16334
+ 16292 1
+ 51 16058
= 16336 16337
spec 14493 16019 14494
spec 16338 16296 16339
subst 16301 16303 15831 16335 16340
* 51 16289
* 309 16289
+ 16342 16343
* 51 16292
* 12679 16292
+ 16345 16346
= 16347 1
+ 16289 16343
+ 16292 16346
= 16350 16336
= 16346 1
+ 1 15824
+ 16289 16353
+ 5 15841
+ 16292 16355
= 16356 1
+ 16019 16353
+ 51 16358
+ 16023 16355
+ 51 16360
= 16361 309
= 16360 1
+ 15815 16353
+ 1 16364
+ 417 16355
+ 5 16366
= 16367 8
spec 16052 15824 16053
refl 16365
law 16370
subst 16368 16364 16028 16369 16371
spec 16059 16353 16060
subst 16363 16365 16295 16372 16373
refl 16359
law 16375
subst 16362 16358 16295 16374 16376
spec 16338 16353 16339
subst 16357 16359 16296 16377 16378
* 1 16289
+ 16342 16380
* 5 16292
+ 16345 16382
= 16383 1
+ 16289 16380
+ 16292 16382
= 16386 16336
= 16382 1
+ 52 16101
+ 1773 16103
= 16390 1
+ 1 16101
+ 5 16103
= 16393 8
refl 16392
law 16395
subst 16394 16101 15824 16110 16396
+ 1 16103
= 16390 16398
refl 16389
law 16400
subst 16399 52 1 3151 16401
subst 16391 16392 16353 16397 16402
spec 12583 16019 12584
subst 16388 16389 16353 16403 16404
refl 16385
law 16406
subst 16387 16380 16353 16405 16407
+ 1 16382
= 16383 16409
= 16345 1
+ 2821 16142
+ 2821 16144
= 16413 1
+ 51 16142
+ 51 16144
= 16416 309
refl 16415
law 16418
subst 16417 16142 16019 16171 16419
= 16413 16175
refl 16412
law 16422
subst 16421 2821 51 2822 16423
subst 16414 16415 16289 16420 16424
spec 14630 16019 14631
subst 16411 16412 16289 16425 16426
refl 16381
law 16428
subst 16410 16342 16289 16427 16429
subst 16384 16385 16354 16408 16430
spec 12682 16289 16198
subst 16352 16381 16354 16431 16432
subst 16352 16354 16296 16379 16433
refl 16349
law 16435
subst 16351 16343 16296 16434 16436
+ 1 16346
= 16347 16438
refl 16344
law 16440
subst 16439 16342 16289 16427 16441
subst 16348 16349 16297 16437 16442
* 16291 1
+ 55 12680
= 16444 16445
spec 12683 309 12684
spec 16446 16289 16447
subst 16294 16344 16297 16443 16448
subst 16294 16297 15831 16341 16449
* 198 1
s 16451
* 16288 16452
* 16291 15821
= 16454 16444
= 15821 1
+ 16019 51
+ 16023 51
= 16458 1
+ 51 15815
+ 1 16460
spec 13950 15815 13952
+ 15815 51
+ 1 16463
+ 417 51
+ 5 16465
= 16466 8
= 15886 16223
spec 15 15815 2060
spec 16468 51 16469
refl 16464
law 16471
subst 16467 16463 16460 16470 16472
spec 16059 51 16060
subst 16459 16464 16461 16473 16474
subst 16459 16461 16289 16462 16475
s 16019
= 1 16458
+ 16019 0
s 16479
+ 16023 0
s 16481
= 16482 198
add0 16019
law 16484
refl 16480
law 16486
subst 16483 16479 16019 16485 16487
addS 16019 0
law 16489
subst 16459 16480 16477 16488 16490
refl 16457
law 16492
subst 16478 16457 16477 16491 16493
= 15821 198
= 15820 1
* 309 1
* 12679 5
= 16498 1
+ 55 15815
+ 238 417
= 16501 16223
refl 16500
law 16503
subst 16502 55 1 2085 16504
spec 12682 1 16198
subst 16499 16500 16019 16505 16506
= 15820 64
refl 16451
law 16509
subst 16508 198 309 15093 16510
subst 16496 16497 16019 16507 16511
refl 16452
law 16513
subst 16495 16451 16019 16512 16514
subst 16456 16477 16457 16494 16515
subst 16456 16457 16289 16476 16516
refl 16453
law 16518
subst 16455 16452 16289 16517 16519
* 1 15821
= 15822 16521
s 198
= 9412 1
+ 309 51
+ 12679 51
= 16526 1
+ 51 15074
+ 51 15045
= 16529 309
refl 16528
law 16531
subst 16530 15074 309 15076 16532
spec 14492 51 15070
subst 16527 16528 16288 16533 16534
s 309
= 1 16526
+ 309 0
s 16538
+ 12679 0
s 16540
= 16541 198
add0 309
law 16543
refl 16539
law 16545
subst 16542 16538 309 16544 16546
addS 309 0
law 16548
subst 16527 16539 16536 16547 16549
refl 16525
law 16551
subst 16537 16525 16536 16550 16552
= 9412 198
refl 16523
law 16555
subst 16554 198 309 15093 16556
subst 16524 16536 16525 16553 16557
subst 16524 16525 16288 16535 16558
* 16523 16452
refl 16560
law 16561
subst 16522 16523 16288 16559 16562
subst 15823 16453 16290 16520 16563
subst 15823 16290 15831 16450 16564
subst 15823 15831 15834 16287 16565
subst 15818 198 5 15819 16566
mp 15811 15812 16567
intro 16568
mp 15808 2060 16569
intro 16570
gen 16571
mp 201 15801 16572
intro 16573
dne 16574
intro 16575
gen 16576
mp 425 15799 16577
intro 16578
mp 322 3111 2060
mp 2542 16580 3138
intro 16581
mp 197 3827 16582
intro 16583
gen 16584
mp 416 16579 16585
intro 16586
imp 403 89
all 16588
= 11107 17
imp 16590 89
all 16591
imp 16592 89
imp 16593 89
imp 693 16594
imp 16595 89
imp 16596 89
all 16597
imp 16598 89
* 198 5
spec 393 16600 2060
spec 16599 17 16601
imp 701 89
all 16603
imp 16604 89
spec 16603 1 2060
imp 11114 701
* 458 1
+ 16608 5
= 16609 589
imp 16610 89
all 16611
imp 16612 89
imp 16613 89
imp 8896 16614
imp 16615 89
imp 16616 8905
all 16617
= 396 596
imp 16619 89
all 16620
imp 16621 89
imp 16622 89
imp 262 16623
imp 16624 89
= 596 264
imp 16626 89
all 16627
imp 16628 89
imp 16629 89
imp 262 16630
imp 16631 89
imp 16625 16632
all 16633
all 16634
spec 407 117 2060
spec 16635 17 16636
spec 16618 5 16637
spec 16607 1 16638
mp 403 16639 2060
mp 271 16606 16640
intro 16641
mp 16605 2060 16642
intro 16643
gen 16644
mp 16589 16602 16645
intro 16646
dne 16647
gen 16648
gen 16649
gen 16650
mp 414 16587 16651
intro 16652
mp 402 2060 11253
intro 16654
dne 16655
mp 262 2060 16656
mp 400 2060 2060
intro 16658
intro 16659
mp 402 2060 16660
intro 16661
dne 16662
spec 541 1 2060
= 1 11266
subst 16665 396 132 2060 11274
subst 5547 396 264 11275 16666
mp 265 16664 16667
intro 16668
mp 543 2060 16669
intro 16670
gen 16671
mp 399 16663 16672
intro 16673
dne 16674
mp 268 16657 16675
intro 16676
intro 16677
gen 16678
gen 16679
gen 16680
gen 16681
mp 408 16653 16682
intro 16683
= 382 173
imp 16685 89
all 16686
imp 16687 89
imp 16688 89
imp 380 16689
imp 16690 89
imp 16691 89
all 16692
imp 16693 89
imp 392 16694
all 16695
= 7 173
imp 16697 89
all 16698
imp 16699 89
+ 15802 5
= 16701 0
imp 16702 89
all 16703
imp 16704 89
imp 16705 89
imp 16700 16706
imp 16707 89
imp 16708 89
all 16709
imp 16710 89
ind 392
+ 58 0
= 16713 0
imp 16714 89
all 16715
imp 16716 89
imp 16717 89
imp 313 16718
imp 16719 89
spec 16709 0 2060
mp 313 2060 15011
* 198 0
+ 16723 0
= 16724 0
spec 16715 0 2060
* 6 0
+ 16727 0
= 16728 1
mul0 198
law 16730
add0 16723
law 16732
subst 16729 16723 0 16731 16733
mp 16725 16726 16734
intro 16735
mp 16717 16722 16736
intro 16737
mp 16720 16721 16738
intro 16739
mp 16711 16712 16740
+ 648 5
= 16742 376
imp 16743 89
all 16744
imp 16745 89
imp 16746 89
imp 14117 16747
imp 16748 89
imp 16749 89
all 16750
imp 16751 89
mp 386 2060 2060
intro 16753
intro 16754
mp 388 2060 16755
intro 16756
dne 16757
+ 11312 5
= 16759 638
imp 16760 89
all 16761
imp 16762 89
imp 16763 89
imp 14204 16764
imp 16765 89
imp 16766 89
all 16767
imp 16768 89
= 6 376
imp 16770 89
= 9110 638
imp 16772 89
all 16773
imp 16774 89
+ 648 173
= 16776 376
imp 16777 89
all 16778
imp 16779 89
imp 16780 89
imp 16775 16781
imp 16782 89
spec 16767 6 2060
imp 15044 89
= 9115 5
imp 16786 89
all 16787
imp 16788 89
imp 16785 16789
imp 8346 16790
spec 215 6 2060
spec 16791 376 16792
mp 10444 16793 2060
mp 16771 16794 2060
mp 16775 2060 16795
+ 381 6
= 16797 173
spec 16778 1 2060
+ 645 173
= 16800 1
s 382
s 11296
= 16803 198
refl 16802
law 16805
subst 16804 382 17 2060 16806
addS 381 5
law 16808
subst 16801 16802 173 16807 16809
mp 16798 16799 16810
intro 16811
mp 16780 16796 16812
intro 16813
mp 16783 16784 16814
intro 16815
mp 16769 2060 16816
intro 16817
+ 648 0
= 16819 376
imp 16820 89
all 16821
imp 16822 89
imp 16823 89
imp 12040 16824
imp 16825 89
spec 16767 0 2060
spec 313 117 2060
mp 12040 2060 16828
* 376 198
+ 16830 0
= 16831 173
spec 16821 198 2060
+ 11735 0
= 16834 1
+ 381 376
= 11576 1
+ 64 1
+ 64 173
= 16838 16839
= 1 638
= 1 173
refl 6
law 16843
subst 16842 6 376 2060 16844
refl 376
law 16846
subst 16841 376 6 16845 16847
+ 58 6
refl 16849
law 16850
subst 16840 6 376 16848 16851
subst 16837 16797 173 16810 16852
mulS 376 1
law 16854
add0 16830
law 16856
subst 16835 16830 16836 16855 16857
subst 16835 16836 173 16853 16858
mp 16832 16833 16859
intro 16860
mp 16823 16829 16861
intro 16862
mp 16826 16827 16863
intro 16864
mp 16769 2060 16865
intro 16866
mp 16771 16818 16867
intro 16868
dne 16869
mp 16769 2060 16870
intro 16871
gen 16872
mp 385 16758 16873
intro 16874
dne 16875
intro 16876
mp 388 2060 11466
intro 16878
dne 16879
mp 380 16877 16880
mp 16752 2060 16881
intro 16882
gen 16883
mp 391 2060 16884
intro 16885
dne 16886
intro 16887
gen 16888
mp 16696 16741 16889
gen 16890
mp 394 16684 16891
intro 16892
= 8 376
imp 16894 89
all 16895
imp 16896 89
imp 16897 361
imp 322 16898
all 16899
imp 16900 365
imp 16901 89
imp 16902 89
imp 322 16903
imp 16904 89
imp 16905 89
all 16906
imp 16907 89
imp 373 16908
all 16909
imp 221 89
all 16911
imp 16912 89
imp 16913 361
imp 322 16914
all 16915
imp 16916 205
imp 16917 89
imp 16918 89
imp 322 16919
imp 16920 89
imp 16921 89
all 16922
imp 16923 89
ind 373
= 59 173
imp 16926 89
all 16927
imp 16928 89
imp 16913 16929
imp 322 16930
all 16931
imp 107 89
imp 16932 16933
imp 16934 89
imp 16935 89
imp 313 16936
imp 16937 89
spec 16922 198 2060
= 309 0
imp 16940 89
all 16941
imp 16942 89
spec 186 0 2060
spec 3124 1 3125
spec 3123 0 16945
mp 322 16946 2060
mp 16913 16947 2060
mp 16943 16944 16948
intro 16949
dne 16950
intro 16951
intro 16952
gen 16953
mp 16932 2060 16954
mp 107 16955 11089
intro 16956
mp 16935 16722 16957
intro 16958
mp 16938 16939 16959
intro 16960
mp 16924 16925 16961
= 8 638
imp 16963 89
all 16964
imp 16965 89
imp 16966 361
imp 322 16967
all 16968
imp 712 89
imp 16969 16970
imp 16971 89
imp 16972 89
imp 322 16973
imp 16974 89
imp 16975 89
all 16976
imp 16977 89
* 5 173
= 309 16979
imp 16980 89
all 16981
imp 16982 89
* 17 376
= 59 16984
imp 16985 89
all 16986
imp 16987 89
imp 16897 16988
imp 322 16989
all 16990
= 118 16979
imp 16992 89
all 16993
imp 16994 89
imp 16995 89
imp 16991 16996
imp 16997 89
imp 16998 89
imp 16983 16999
imp 17000 89
spec 16976 16265 2060
= 309 173
imp 17003 89
all 17004
imp 17005 89
spec 328 6 8113
mp 322 17007 2060
spec 313 5 2060
mp 17006 17008 17009
mp 16983 2060 17010
imp 16842 89
= 70 117
imp 17013 89
all 17014
imp 17015 89
= 70 153
imp 17017 89
all 17018
imp 17019 89
imp 17016 17020
spec 342 1 2060
spec 341 5 17022
spec 17021 173 17023
imp 441 493
imp 322 17025
spec 17026 1 2060
mp 322 17027 2060
spec 344 17 14326
spec 214 173 11832
mp 16897 17030 2060
mp 17012 17031 2060
mp 380 17029 17032
mp 357 17028 17033
mp 361 17024 17034
mp 16988 2060 17035
intro 17036
= 64 16979
spec 16986 5 2060
= 1183 16984
subst 1672 1 173 2060 3137
* 1 376
= 381 17042
spec 66 173 2060
spec 17043 5 17044
subst 17040 173 1 17041 17045
mp 17038 17039 17046
intro 17047
mp 16988 2060 17048
intro 17049
mp 17012 17037 17050
intro 17051
dne 17052
intro 17053
intro 17054
gen 17055
mp 16991 2060 17056
= 8 16979
imp 17058 89
all 17059
imp 17060 89
spec 3291 1 3292
spec 11987 16265 17062
mp 126 17063 2060
spec 352 1 2060
spec 351 6 17065
mp 17006 17066 17009
mp 17061 17064 17067
mp 16995 17057 17068
intro 17069
mp 16998 17011 17070
intro 17071
mp 17001 17002 17072
intro 17073
intro 17074
mp 126 2060 2060
intro 17076
intro 17077
mp 366 2060 17078
intro 17079
dne 17080
mp 126 17075 17081
intro 17082
mp 364 2060 2060
intro 17084
intro 17085
mp 366 2060 17086
intro 17087
dne 17088
mp 364 17083 17089
intro 17090
mp 367 2060 2060
intro 17092
intro 17093
mp 369 2060 17094
intro 17095
dne 17096
mp 367 17091 17097
intro 17098
mp 369 2060 10401
intro 17100
dne 17101
mp 322 17099 17102
intro 17103
mp 370 17104 2060
mp 16978 2060 17105
intro 17106
gen 17107
mp 372 2060 17108
intro 17109
dne 17110
intro 17111
gen 17112
mp 16910 16962 17113
gen 17114
mp 375 16893 17115
intro 17116
+ 12519 1
= 17118 69
imp 17119 89
all 17120
imp 17121 89
= 25 12519
imp 17123 89
all 17124
imp 17125 89
= 118 2837
imp 17127 89
all 17128
imp 17129 89
+ 2837 1
= 17131 5
imp 17132 89
all 17133
imp 17134 89
imp 17135 126
imp 17130 17136
spec 11988 1773 11989
spec 17137 59 17138
= 5 1773
spec 11839 1773 11840
= 1 12519
refl 1773
law 17143
subst 17142 1773 5 6797 17144
mp 17140 17141 17145
mp 17126 17139 17146
= 17131 153
imp 17148 89
all 17149
imp 17150 89
imp 322 17151
imp 14139 17152
= 152 3295
imp 17154 89
all 17155
imp 17156 89
imp 113 17157
imp 12032 17158
all 17159
+ 4084 1
= 17161 153
imp 17162 89
all 17163
imp 17164 89
imp 113 17165
imp 4848 17166
all 17167
all 17168
spec 162 5 2060
spec 17169 5 17170
spec 17160 51 17171
spec 17153 1 17172
mp 10436 17173 10438
mp 322 17174 2060
mp 17122 17147 17175
intro 17176
gen 17177
gen 17178
mp 353 17117 17179
intro 17180
+ 7084 1
= 17182 15045
imp 17183 89
all 17184
imp 17185 89
= 7139 18
imp 17187 89
all 17188
imp 17189 89
imp 17190 1437
all 17191
spec 171 5 2060
spec 17192 1 17193
spec 169 51 17194
= 174 15045
imp 17196 89
all 17197
imp 17198 89
= 17182 173
imp 17200 89
all 17201
imp 17202 89
+ 7089 1
= 17204 376
imp 17205 89
all 17206
imp 17207 89
= 17204 5
imp 17209 89
all 17210
imp 17211 89
imp 8346 17212
imp 17208 17213
+ 7126 1
= 17215 17
imp 17216 89
all 17217
imp 17218 89
= 17215 5
imp 17220 89
all 17221
imp 17222 89
imp 113 17223
imp 17219 17224
all 17225
spec 130 15045 2060
spec 17226 6 17227
spec 17214 15074 17228
= 15045 6
imp 15048 17212
spec 115 15045 2060
spec 17231 6 17232
subst 16842 6 12679 15063 16844
subst 15048 12679 6 17234 15046
mp 17230 17233 17235
mp 17203 17229 17236
= 7 15045
imp 17238 89
all 17239
imp 17240 89
= 742 173
imp 17242 89
all 17243
imp 17244 89
imp 191 8346
imp 17245 17246
spec 8359 198 8360
spec 17247 15074 17248
mp 178 17249 2060
= 198 15074
imp 15073 191
spec 115 198 2060
spec 17252 15074 17253
subst 15077 15074 309 15076 15091
subst 15073 309 15074 17255 15093
mp 17251 17254 17256
mp 17241 17250 17257
mp 17199 17237 17258
mp 17186 17195 17259
intro 17260
gen 17261
gen 17262
mp 346 17181 17263
intro 17264
= 1102 426
imp 17266 89
all 17267
imp 17268 89
* 117 64
= 17270 69
spec 17267 64 2060
* 132 4090
= 17273 1
* 331 5
* 3295 17
= 17276 1183
refl 17275
law 17278
subst 17277 331 17 2060 17279
= 1 17276
spec 7006 5 7007
subst 17281 17275 17270 17282 17279
subst 17274 17275 69 17280 17283
mp 17271 17272 17284
intro 17285
mp 17269 2060 17286
intro 17287
gen 17288
mp 334 2060 17289
intro 17290
dne 17291
intro 17292
gen 17293
gen 17294
gen 17295
mp 343 17265 17296
intro 17297
+ 2821 1
= 17299 69
imp 17300 89
all 17301
imp 17302 89
= 309 2821
imp 17304 89
all 17305
imp 17306 89
= 17299 5
imp 17308 89
all 17309
imp 17310 89
imp 17311 322
imp 17307 17312
spec 3124 2821 3125
spec 17313 59 17314
= 51 2821
imp 2526 322
spec 115 51 2060
spec 17317 2821 17318
= 1 2821
refl 2821
law 17321
subst 17320 2821 51 2822 17322
mp 17316 17319 17323
mp 17307 17315 17324
= 17299 153
imp 17326 89
all 17327
imp 17328 89
imp 322 17329
imp 570 17330
= 12051 3295
imp 17332 89
all 17333
imp 17334 89
imp 113 17335
imp 437 17336
all 17337
spec 12066 5 12067
spec 17338 51 17339
spec 17331 1 17340
mp 318 17341 2060
mp 322 17342 2060
mp 17303 17325 17343
intro 17344
intro 17345
gen 17346
gen 17347
mp 330 17298 17348
intro 17349
imp 102 313
spec 180 0 2060
spec 17351 1 17352
mp 102 17353 3304
gen 17354
mp 314 17350 17355
intro 17356
= 51 245
imp 17358 89
all 17359
imp 17360 89
imp 17361 89
imp 243 17362
imp 17363 89
= 51 264
imp 17365 89
all 17366
imp 17367 89
imp 17368 89
imp 262 17369
imp 17370 89
s 4086
+ 17372 1
= 17373 278
imp 17374 89
all 17375
imp 17376 89
+ 283 4086
= 51 17378
imp 17379 89
all 17380
imp 17381 89
imp 17382 89
imp 17377 17383
imp 17384 89
imp 17371 17385
imp 256 17386
all 17387
all 17388
imp 17364 89
imp 17389 17390
imp 17391 89
imp 17392 89
imp 17364 17393
imp 17394 89
imp 17395 89
all 17396
imp 17397 89
spec 305 51 2060
s 2821
= 237 17400
imp 17401 89
all 17402
imp 17403 89
* 1 17400
+ 17405 51
= 51 17406
imp 17407 89
all 17408
imp 17409 89
imp 17410 89
imp 17404 17411
imp 17412 89
* 173 51
s 17414
= 7 17415
imp 17416 89
all 17417
imp 17418 89
* 1 17415
+ 17420 5
= 51 17421
imp 17422 89
all 17423
imp 17424 89
imp 17425 89
imp 17419 17426
imp 17427 89
s 6167
+ 17429 1
* 276 51
s 17431
= 17430 17432
imp 17433 89
all 17434
imp 17435 89
* 1 17432
+ 17437 6167
= 51 17438
imp 17439 89
all 17440
imp 17441 89
imp 17442 89
imp 17436 17443
imp 17444 89
imp 17428 17445
imp 256 17446
all 17447
all 17448
imp 17413 89
imp 17449 17450
imp 17451 89
imp 17452 89
imp 17413 17453
imp 17454 89
spec 17396 51 2060
+ 236 0
= 17457 17400
spec 17402 0 2060
= 17457 1
+ 51 51
= 1 17400
= 17400 1
= 1 17461
= 17461 1
+ 51 0
s 17466
= 17467 198
add0 51
law 17469
refl 17467
law 17471
subst 17468 17466 51 17470 17472
addS 51 0
law 17474
subst 17465 17467 236 17473 17475
refl 17461
law 17477
subst 17464 17461 236 17476 17478
= 17400 198
refl 17400
law 17481
subst 17480 2821 51 2822 17482
subst 17463 236 17461 17479 17483
subst 17462 17400 17461 17484 17482
+ 17461 0
add0 17461
law 17487
= 17457 15079
refl 17457
law 17490
subst 17489 236 17461 17479 17491
subst 17460 17486 17461 17488 17492
subst 17460 17461 17400 17485 17493
mp 17458 17459 17494
intro 17495
mp 17404 2060 17496
* 0 17400
+ 17498 51
= 51 17499
spec 17408 0 2060
= 1 17499
= 17499 1
+ 0 51
spec 3 51 2060
= 17499 15074
= 17498 1
* 0 17461
spec 49 17461 2060
= 17498 48
refl 17498
law 17511
subst 17510 17400 17461 17484 17512
subst 17507 17508 0 17509 17513
refl 17499
law 17515
subst 17506 17498 0 17514 17516
subst 17503 17504 51 17505 17517
subst 17502 17499 51 17518 17516
mp 17500 17501 17519
intro 17520
mp 17410 17497 17521
intro 17522
mp 17413 2060 17523
mp 17449 2060 10500
mp 17413 17525 17523
intro 17526
mp 17452 17524 17527
intro 17528
mp 17455 17456 17529
intro 17530
mp 17398 17399 17531
intro 17532
gen 17533
mp 308 17357 17534
intro 17535
imp 122 89
= 226 225
= 225 4071
= 17 117
imp 17539 17540
imp 15016 17541
= 4071 226
imp 17543 1612
imp 1437 17544
all 17545
spec 231 5 2060
spec 17546 17 17547
spec 17542 1 17548
imp 16970 441
spec 211 17 2060
spec 17550 5 17551
mp 17537 17552 2060
mp 452 17549 17553
* 117 6
= 1 17555
refl 225
law 17557
subst 17556 225 226 2060 17558
mp 17538 17554 17559
subst 1729 5 17 17560 3067
mp 37 2060 17561
intro 17562
= 4071 225
imp 17564 7794
imp 137 17565
= 4068 226
= 132 5
imp 17567 17568
imp 3288 17569
all 17570
spec 231 17 2060
spec 17571 5 17572
spec 17566 1 17573
mp 122 17574 2060
mp 227 17575 2060
mp 37 2060 17576
intro 17577
mp 17537 17563 17578
intro 17579
dne 17580
intro 17581
gen 17582
gen 17583
gen 17584
mp 235 17536 17585
intro 17586
= 16265 0
= 132 133
= 1 12693
refl 6814
law 17591
subst 17590 6814 117 13485 17592
subst 17589 0 1 3138 17593
subst 2726 118 17 2060 17594
intro 17595
= 16838 0
= 13159 0
imp 17598 196
spec 223 64 2060
spec 17599 1 17600
+ 4090 5
= 17602 1
= 1 16979
mulS 1 5
law 17605
refl 16265
law 17607
subst 17604 16265 16838 17606 17608
subst 17603 16265 0 2060 17609
mp 17597 17601 17610
mp 196 17596 17611
intro 17612
+ 17555 16265
+ 17555 0
= 17614 17615
+ 1 16979
= 17617 15079
= 16979 0
imp 17618 17619
+ 1 16984
= 17621 13
= 16984 5
imp 17622 17623
all 17624
spec 46 16265 2060
spec 17625 0 17626
spec 17620 17555 17627
* 132 173
+ 17629 16979
= 17630 1
* 118 6
* 7138 173
= 17633 1
* 17 6
* 117 173
= 17636 1
+ 17629 0
= 1 17638
add0 17555
law 17640
refl 17615
law 17642
subst 17639 17615 17555 17641 17643
= 1 17629
refl 17555
law 17646
subst 17645 17555 17635 2060 17647
subst 17637 17555 17615 17644 17648
* 1 173
= 17633 17650
refl 17632
law 17652
subst 17651 118 17 2060 17653
subst 17634 17635 17615 17649 17654
+ 6167 117
+ 64 17656
+ 1 17657
= 1 17633
* 7085 12679
+ 5 132
* 17661 7056
= 17662 1
+ 1 64
+ 17664 17656
+ 15315 1
+ 5 13159
= 17666 17667
spec 22 64 12466
spec 17668 17656 17669
* 1 12679
* 117 12679
+ 17671 17672
* 5 7056
* 132 7056
+ 17674 17675
= 17676 1
+ 17664 17672
+ 15315 17675
= 17679 17666
= 17675 1
+ 117 6167
spec 12909 6167 12910
+ 2837 153
* 132 51
+ 17685 151
= 17686 1
+ 117 153
+ 132 151
= 17689 133
refl 17688
law 17691
subst 17690 153 6167 6183 17692
= 17686 15600
spec 53 117 2060
refl 17684
law 17696
subst 17694 2837 117 17695 17697
subst 17687 17688 17682 17693 17698
* 132 309
+ 17685 1102
= 17700 17701
spec 15385 51 15386
spec 17702 5 17703
subst 17681 17684 17682 17699 17704
subst 17681 17682 17656 17683 17705
refl 17678
law 17707
subst 17680 17672 17656 17706 17708
+ 1 17675
= 17676 17710
= 17674 1
+ 52 64
+ 1773 4090
+ 1 4090
= 17714 17715
refl 17713
law 17717
subst 17716 52 1 3151 17718
spec 12583 5 12584
subst 17712 17713 17664 17719 17720
refl 17673
law 17722
subst 17711 17671 17664 17721 17723
subst 17677 17678 17665 17709 17724
* 17661 1
+ 59 1102
= 17726 17727
spec 79 117 12594
spec 17728 12679 17729
subst 17663 17673 17665 17725 17730
subst 17663 17665 17658 17670 17731
* 7085 6
* 17661 173
= 17734 17726
refl 17733
law 17736
subst 17735 6 12679 15063 17737
spec 12909 1 12910
subst 17651 118 7085 17739 17653
subst 17634 17733 17660 17738 17740
subst 17634 17660 17658 17732 17741
subst 17659 17632 17658 17742 17653
+ 17656 17664
+ 6152 132
+ 17745 15315
= 17746 1
+ 64 117
+ 1 17748
+ 6167 17749
+ 4090 132
+ 5 17751
+ 6152 17752
= 17753 1
+ 6167 17748
+ 1 17755
+ 6152 17751
+ 5 17757
= 17758 8
+ 6152 13159
+ 4090 14478
= 17760 17761
spec 15492 64 15493
spec 17762 117 17763
refl 17756
law 17765
subst 17759 17755 17657 17764 17766
spec 15492 1 15493
spec 14480 17748 17768
subst 17754 17756 17658 17767 17769
+ 117 17664
+ 6167 17771
+ 132 15315
+ 6152 17773
= 17774 14478
= 17773 1
+ 117 64
+ 1 17777
+ 132 4090
+ 5 17779
= 17780 8
spec 12909 64 12910
refl 17778
law 17783
subst 17781 17777 17748 17782 17784
spec 7121 64 12929
subst 17776 17778 17749 17785 17786
refl 17772
law 17788
subst 17775 17771 17749 17787 17789
+ 17745 1
+ 6152 133
= 17791 17792
+ 874 5
+ 17794 1
= 17795 15488
all 17796
spec 23 6167 2060
spec 17797 117 17798
spec 17793 17664 17799
subst 17747 17772 17750 17790 17800
subst 17747 17750 17658 17770 17801
+ 17656 16265
+ 17745 16979
= 17804 17791
= 16979 1
= 16979 59
subst 17807 6 12679 15063 17608
subst 17806 17671 17664 17721 17808
refl 17803
law 17810
subst 17805 16265 17664 17809 17811
= 17630 17617
= 17629 1
= 17629 1102
subst 17815 6 12679 15063 17647
subst 17814 17672 17656 17706 17816
refl 17614
law 17818
subst 17813 17555 17656 17817 17819
subst 17631 17803 17744 17812 17820
subst 17631 17744 17658 17802 17821
subst 17631 17658 17632 17743 17822
subst 17631 17632 17615 17655 17823
mp 17616 17628 17824
mp 17588 17613 17825
mp 7794 2060 17826
intro 17827
gen 17828
mp 121 2060 17829
intro 17830
dne 17831
intro 17832
intro 17833
gen 17834
gen 17835
gen 17836
mp 232 17587 17837
intro 17838
+ 5 198
= 17840 0
= 198 0
imp 17841 17842
imp 222 17843
all 17844
= 15079 0
imp 17846 1475
ind 222
intro 2551
mp 17847 17848 17849
= 9 0
nz 8
law 17852
s 18
= 17854 1
+ 17 6
= 1 17856
addS 5 1
law 17858
refl 17840
law 17860
subst 17857 17840 9 17859 17861
subst 17855 17840 0 2060 17862
mp 17851 17853 17863
intro 17864
dne 17865
intro 17866
intro 17867
gen 17868
mp 17845 17850 17869
gen 17870
mp 224 17839 17871
intro 17872
spec 8359 1 8360
spec 14094 5 17874
spec 9393 1 9394
mp 113 17876 2060
mp 192 17877 2060
mp 191 17875 17878
mp 209 17879 2060
mp 10481 10482 17880
intro 17881
dne 17882
intro 17883
intro 17884
gen 17885
gen 17886
mp 220 17873 17887
intro 17888
mp 197 3827 2060
= 639 117
imp 17891 89
all 17892
imp 17893 89
spec 17892 1 2060
+ 638 5
= 17896 1
= 1 138
refl 140
law 17899
subst 17898 140 17 2060 17900
subst 2894 17 140 17901 3164
= 17896 133
+ 51 7085
+ 117 198
+ 132 6
= 1 17906
= 17906 1
+ 132 12679
= 17909 1
+ 51 7138
= 17911 309
refl 7117
law 17913
subst 17912 118 7085 17739 17914
+ 132 309
+ 51 133
= 17916 17917
spec 12921 51 12922
spec 17918 1 17919
subst 17910 7117 17904 17915 17920
= 17906 133
refl 17905
law 17923
subst 17922 198 309 15093 17924
subst 17908 7116 17904 17921 17925
subst 17907 17905 17904 17926 17924
+ 7058 1
+ 7114 5
= 17929 1
+ 7114 1
= 17931 17917
spec 14493 117 14494
spec 17932 1 17933
subst 17930 7117 17904 17915 17934
= 17896 13
refl 742
law 17937
subst 17936 376 7058 13495 17938
subst 17897 17928 17904 17935 17939
subst 17897 17904 17905 17927 17940
subst 17903 198 5 15819 17941
subst 17897 140 17 17902 17942
mp 14089 17895 17943
intro 17944
mp 17894 2060 17945
intro 17946
gen 17947
mp 201 17890 17948
intro 17949
dne 17950
mp 14092 2060 17951
intro 17952
= 117 118
subst 17954 0 1 3138 6820
subst 3492 25 5 2060 17955
mp 37 2060 17956
intro 17957
dne 17958
mp 14092 2060 17959
intro 17960
mp 197 17953 17961
intro 17962
dne 17963
mp 14092 2060 17964
intro 17965
gen 17966
mp 112 2060 17967
intro 17968
dne 17969
intro 17970
intro 17971
gen 17972
gen 17973
mp 216 17889 17974
intro 17975
imp 191 89
= 8 173
imp 17978 89
all 17979
imp 17980 89
imp 17977 17981
all 17982
imp 211 17983
all 17984
imp 102 89
imp 17986 16913
all 17987
ind 211
mp 102 2060 3304
intro 17990
dne 17991
intro 17992
gen 17993
mp 17988 17989 17994
= 25 376
imp 17996 89
all 17997
imp 17998 89
spec 180 1 2060
spec 179 17 18000
spec 17550 1 2060
= 639 6
imp 18003 89
all 18004
imp 18005 89
imp 712 18006
spec 180 17 2060
spec 18007 1 18008
mp 126 18009 2060
subst 8356 198 5 15819 18010
mp 14092 2060 18011
intro 18012
mp 365 18002 18013
mp 357 18001 18014
subst 16966 198 5 15819 18015
mp 17999 2060 18016
intro 18017
gen 18018
mp 201 17890 18019
intro 18020
dne 18021
mp 17981 2060 18022
intro 18023
spec 102 6 2060
subst 16897 0 1 3138 18025
mp 17981 2060 18026
intro 18027
mp 197 18024 18028
intro 18029
dne 18030
intro 18031
gen 18032
intro 18033
gen 18034
mp 17985 17995 18035
mp 212 17976 18036
intro 18037
imp 17842 89
= 6 198
imp 18040 89
all 18041
imp 18042 89
imp 18039 18043
imp 203 18044
all 18045
= 0 198
imp 18047 89
all 18048
imp 18049 89
imp 1488 18050
ind 203
dne 5272
intro 18053
mp 18051 18052 18054
= 198 198
spec 18041 1 2060
refl 198
law 18058
mp 18056 18057 18059
intro 18060
intro 18061
intro 18062
gen 18063
mp 18046 18055 18064
mp 204 18038 18065
intro 18066
mp 191 17875 2060
spec 115 1 2060
spec 114 5 18069
subst 1729 5 1 2060 3067
mp 1672 18070 18071
mp 209 18068 18072
mp 10481 10482 18073
intro 18074
intro 18075
gen 18076
gen 18077
mp 195 18067 18078
intro 18079
nz 1
law 18081
= 17840 15049
+ 1 6
= 18084 15079
= 6 0
imp 18085 18086
+ 1 173
= 18088 13
= 173 5
imp 18089 18090
all 18091
spec 46 198 2060
spec 18092 0 18093
spec 18087 5 18094
= 17856 1
= 1 6813
refl 15049
law 18098
subst 18097 15049 5 15053 18099
subst 15029 5 15049 18100 2060
+ 17 12679
= 18102 1
+ 17 309
= 18104 15038
spec 12763 51 12764
spec 18105 1 18106
subst 18103 13949 15026 15036 18107
= 17856 25
subst 18109 198 309 15093 17861
subst 18096 13948 15026 18108 18110
subst 18096 15026 7 15068 18111
subst 18096 7 15049 18101 18112
mp 18083 18095 18113
mp 17842 18082 18114
mp 89 2060 18115
intro 18116
gen 18117
mp 184 2060 18118
intro 18119
dne 18120
intro 18121
gen 18122
mp 187 18080 18123
intro 18124
spec 17243 1 2060
+ 376 5
= 18127 198
= 1 140
refl 25
law 18130
subst 18129 25 5 2060 18131
subst 1729 5 25 18132 3067
= 18127 1
+ 51 42
s 25
s 140
= 1 18137
= 18137 1
+ 42 51
+ 5 117
+ 18141 51
= 18142 1
+ 1 7056
spec 13950 17 13952
+ 1 7084
+ 5 7089
= 18147 8
refl 18146
law 18149
subst 18148 7084 7056 7088 18150
+ 18141 1
= 18152 12761
spec 22 17 12466
spec 18153 51 18154
subst 18143 18146 18144 18151 18155
subst 18143 18144 18135 18145 18156
s 42
= 1 18142
+ 42 0
s 18160
+ 18141 0
s 18162
= 18163 198
add0 42
law 18165
refl 18161
law 18167
subst 18164 18160 42 18166 18168
addS 42 0
law 18170
subst 18143 18161 18158 18169 18171
refl 18140
law 18173
subst 18159 18140 18158 18172 18174
= 18137 198
spec 7086 1 7087
refl 18136
law 18178
subst 18176 25 42 18177 18179
subst 18139 18158 18140 18175 18180
subst 18139 18140 18135 18157 18181
subst 18138 18136 18135 18182 18179
+ 7058 5
= 18184 1
+ 51 140
= 18186 309
refl 15038
law 18188
subst 18187 25 42 18177 18189
= 17928 7117
spec 14493 17 14494
spec 18191 1 18192
subst 18185 15038 18135 18190 18193
= 18127 13
refl 174
law 18196
subst 18195 173 7056 7104 18197
subst 18134 15037 18135 18194 18198
subst 18134 18135 18136 18183 18199
subst 18128 25 5 18133 18200
mp 175 18126 18201
intro 18202
mp 17245 2060 18203
intro 18204
gen 18205
mp 112 2060 18206
intro 18207
dne 18208
intro 18209
gen 18210
gen 18211
mp 181 18125 18212
intro 18213
spec 135 1 2060
+ 118 5
= 18216 18
= 7139 118
= 7138 117
imp 18218 18219
= 9948 8
= 9947 5
imp 18221 18222
all 18223
spec 40 118 2060
spec 18224 17 18225
spec 18220 5 18226
+ 7138 17
= 18228 1
+ 1 18141
+ 138 5
= 1 18231
= 18231 1
+ 7051 5
= 18234 1
+ 5 7085
spec 32 117 12779
+ 17 7138
= 18238 25
refl 12761
law 18240
subst 18239 118 7085 17739 18241
+ 7051 1
+ 17 133
= 18243 18244
spec 12424 117 12425
spec 18245 1 18246
subst 18235 12761 18236 18242 18247
subst 18235 18236 18230 18237 18248
= 18231 13
spec 12909 5 12910
refl 164
law 18252
subst 18250 140 18141 18251 18253
subst 18233 18152 18230 18249 18254
subst 18232 164 18230 18255 18253
+ 7085 5
+ 17661 17
= 18258 1
+ 1 140
+ 5 138
= 18261 8
refl 18260
law 18263
subst 18262 140 18141 18251 18264
+ 17661 1
= 18266 7120
spec 22 117 12466
spec 18267 5 18268
subst 18259 18260 18230 18265 18269
= 18228 42
refl 18216
law 18272
subst 18271 118 7085 17739 18273
subst 18229 18257 18230 18270 18274
subst 18229 18230 164 18256 18275
subst 18229 164 18 2060 18276
mp 18217 18227 18277
mp 119 18215 18278
intro 18279
mp 137 2060 18280
intro 18281
gen 18282
mp 167 2060 18283
intro 18284
dne 18285
intro 18286
gen 18287
gen 18288
gen 18289
mp 172 18214 18290
intro 18291
+ 1292 1
= 18293 151
imp 18294 89
all 18295
imp 18296 89
+ 6910 1
= 18298 1292
imp 18299 89
all 18300
imp 18301 89
+ 6167 1102
+ 1292 18303
= 18304 151
spec 18300 18303 2060
+ 6152 64
+ 6910 18307
= 18308 1035
= 1 12312
refl 552
law 18311
subst 18310 552 132 2060 18312
subst 8025 132 552 18313 8027
* 12312 5
+ 6152 18315
+ 6910 18316
* 12312 1
= 18317 18318
= 1 7138
refl 118
law 18321
subst 18320 118 17 2060 18322
subst 2894 17 118 18323 3164
= 18317 1
+ 6167 874
+ 3888 18326
+ 64 18327
* 552 118
* 12312 7138
= 1 18330
= 18330 1
+ 5 272
* 18333 7085
+ 17 589
* 18335 17661
= 18336 1
+ 64 6167
+ 3888 874
+ 18338 18339
+ 4090 6152
+ 914 8839
+ 18341 18342
= 18343 1
+ 6167 18339
+ 64 18345
+ 6152 18342
+ 4090 18347
= 18348 13159
+ 6152 12394
+ 914 14478
= 18350 18351
spec 15492 3888 15493
spec 18352 874 18353
refl 18346
law 18355
subst 18349 18345 18327 18354 18356
+ 18341 1
= 18358 17761
spec 13269 6167 13270
spec 18359 18339 18360
subst 18344 18346 18328 18357 18361
* 5 7085
* 272 7085
+ 18363 18364
* 17 17661
* 589 17661
+ 18366 18367
= 18368 1
+ 18338 18364
+ 18341 18367
= 18371 18358
= 18367 1
+ 1196 1292
+ 7401 6910
= 18375 1
+ 3888 1292
+ 914 6910
= 18378 12394
spec 12990 117 12991
refl 18377
law 18381
subst 18379 1292 874 18380 18382
+ 1 6910
= 18375 18384
refl 18374
law 18386
subst 18385 1196 3888 12992 18387
subst 18376 18377 18339 18383 18388
* 589 8
+ 7401 1556
= 18390 18391
* 596 8
* 596 5
+ 18394 2245
= 18393 18395
all 18396
spec 74 272 2060
spec 18397 1 18398
spec 18392 117 18399
subst 18373 18374 18339 18389 18400
refl 18370
law 18402
subst 18372 18364 18339 18401 18403
+ 1 18367
= 18368 18405
= 18366 1
+ 59 6167
+ 69 6152
= 18409 15337
refl 18408
law 18411
subst 18410 59 64 14538 18412
spec 12533 1 12534
spec 72 117 18414
subst 18407 18408 18338 18413 18415
refl 18365
law 18417
subst 18406 18363 18338 18416 18418
subst 18369 18370 18340 18404 18419
* 18335 1
+ 70 1556
= 18421 18422
* 140 1
+ 331 59
= 18424 18425
all 18426
spec 80 5 2060
spec 18427 272 18428
spec 18423 7085 18429
subst 18337 18365 18340 18420 18430
subst 18337 18340 18328 18362 18431
* 18333 118
* 18335 7138
= 18434 18421
refl 18433
law 18436
subst 18435 118 7085 17739 18437
* 1 7138
= 18330 18439
spec 12624 5 12625
refl 18329
law 18442
subst 18440 552 18333 18441 18443
subst 18332 18433 18334 18438 18444
subst 18332 18334 18328 18432 18445
subst 18331 18329 18328 18446 18443
+ 3888 6167
+ 64 18448
+ 874 18449
+ 914 6152
+ 4090 18451
+ 8839 18452
= 18453 1
+ 874 18448
+ 64 18455
+ 8839 18451
+ 4090 18457
= 18458 13159
= 18457 1
+ 874 6167
+ 3888 18461
+ 8839 6152
+ 914 18463
= 18464 12394
+ 8839 1
+ 1 8839
= 18466 18467
spec 15 874 2060
spec 18468 6167 18469
refl 18462
law 18471
subst 18465 18461 18326 18470 18472
+ 8839 12394
+ 914 18466
= 18474 18475
+ 8866 8
+ 8866 1
+ 5 18478
= 18477 18479
all 18480
spec 34 874 2060
spec 18481 3888 18482
spec 18476 6167 18483
subst 18460 18462 18327 18473 18484
refl 18456
law 18486
subst 18459 18455 18327 18485 18487
+ 8839 13159
+ 4090 18466
= 18489 18490
spec 18481 64 18482
spec 18491 18448 18492
subst 18454 18456 18328 18488 18493
* 552 1
+ 6167 18495
+ 874 18496
+ 8839 18316
= 18498 18466
= 18316 1
+ 64 3888
+ 6167 18501
+ 4090 914
+ 6152 18503
= 18504 1
+ 6167 3888
+ 64 18506
+ 6152 914
+ 4090 18508
= 18509 13159
spec 15338 3888 15339
refl 18507
law 18512
subst 18510 18506 18448 18511 18513
spec 17762 3888 17763
subst 18505 18507 18449 18514 18515
= 18316 14478
= 18315 1
* 18333 1
* 18335 5
= 18520 1
+ 59 1196
+ 69 7401
= 18523 1
+ 64 1196
+ 4090 7401
= 18526 13159
refl 18525
law 18528
subst 18527 1196 3888 12992 18529
= 18523 12996
refl 18522
law 18532
subst 18531 59 64 14538 18533
subst 18524 18525 18501 18530 18534
spec 18423 1 18429
subst 18521 18522 18501 18535 18536
= 18315 64
refl 18495
law 18539
subst 18538 552 18333 18441 18540
subst 18518 18519 18501 18537 18541
refl 18496
law 18543
subst 18517 18495 18501 18542 18544
subst 18500 18502 18449 18516 18545
refl 18497
law 18547
subst 18499 18496 18449 18546 18548
+ 1 18316
= 18317 18550
+ 1292 18496
refl 18552
law 18553
subst 18551 1292 874 18380 18554
subst 18325 18497 18450 18549 18555
subst 18325 18450 18328 18494 18556
subst 18325 18328 18329 18447 18557
subst 18319 118 17 18324 18558
subst 18309 552 132 18314 18559
mp 18305 18306 18560
intro 18561
mp 18302 2060 18562
intro 18563
gen 18564
mp 121 2060 18565
intro 18566
dne 18567
mp 18297 2060 18568
intro 18569
gen 18570
mp 136 2060 18571
intro 18572
dne 18573
intro 18574
intro 18575
gen 18576
gen 18577
gen 18578
gen 18579
mp 163 18292 18580
intro 18581
+ 7048 1
= 18583 138
imp 18584 89
all 18585
imp 18586 89
+ 1295 1
= 18588 7048
imp 18589 89
all 18590
imp 18591 89
+ 7048 8
= 18593 138
spec 18590 8 2060
+ 1295 18
= 18596 7085
+ 12312 1
= 18596 18598
= 18596 1
+ 5 7111
+ 1 18601
+ 552 118
+ 12312 7138
= 1 18604
= 18604 1
+ 18333 7085
+ 18335 17661
= 18608 1
+ 1 7111
+ 5 18610
spec 32 7111 12779
+ 272 7085
+ 5 18613
+ 589 17661
+ 17 18615
= 18616 25
= 18615 1
+ 1 7048
+ 5 1295
= 18620 8
spec 12624 117 12625
refl 18619
law 18623
subst 18621 7048 7111 18622 18624
+ 596 8
+ 5 2199
= 18626 18627
all 18628
spec 34 272 2060
spec 18629 1 18630
spec 7076 117 18631
subst 18618 18619 18610 18625 18632
refl 18614
law 18634
subst 18617 18613 18610 18633 18635
+ 18335 1
+ 17 1505
= 18637 18638
spec 12424 272 12425
spec 18639 7085 18640
subst 18609 18614 18611 18636 18641
subst 18609 18611 18602 18612 18642
+ 18333 118
+ 18335 7138
= 18645 18637
refl 18644
law 18647
subst 18646 118 7085 17739 18648
+ 1 7138
= 18604 18650
refl 18603
law 18652
subst 18651 552 18333 18441 18653
subst 18606 18644 18607 18649 18654
subst 18606 18607 18602 18643 18655
subst 18605 18603 18602 18656 18653
+ 7111 13
+ 132 589
+ 18659 12475
= 18660 1
+ 1 18333
+ 117 18662
+ 5 18335
+ 132 18664
= 18665 1
+ 117 18333
+ 1 18667
+ 132 18335
+ 5 18669
= 18670 8
+ 132 25
= 18672 18244
spec 12921 5 12922
spec 18673 272 18674
refl 18668
law 18676
subst 18671 18667 18601 18675 18677
spec 7121 18333 12929
subst 18666 18668 18602 18678 18679
+ 272 13
+ 117 18681
+ 589 12475
+ 132 18683
= 18684 133
= 18683 1
+ 1 552
+ 5 12312
= 18688 8
refl 18687
law 18690
subst 18689 552 18333 18441 18691
spec 7076 5 18631
subst 18686 18687 18662 18692 18693
refl 18682
law 18695
subst 18685 18681 18662 18694 18696
+ 18659 1
+ 132 1505
= 18698 18699
+ 552 1
= 18701 12918
all 18702
spec 23 117 2060
spec 18703 272 18704
spec 18700 13 18705
subst 18661 18682 18663 18697 18706
subst 18661 18663 18602 18680 18707
+ 7111 8
+ 18659 18
= 18710 18698
refl 18709
law 18712
subst 18711 8 13 12721 18713
+ 1 18
= 18596 18715
refl 18593
law 18717
subst 18716 7048 7111 18622 18718
subst 18600 18709 18658 18714 18719
subst 18600 18658 18602 18708 18720
subst 18600 18602 18603 18657 18721
subst 18599 118 17 18324 18722
subst 18597 552 132 18314 18723
mp 18594 18595 18724
intro 18725
mp 18592 2060 18726
intro 18727
gen 18728
mp 121 2060 18729
intro 18730
dne 18731
mp 18587 2060 18732
intro 18733
gen 18734
mp 136 2060 18735
intro 18736
dne 18737
intro 18738
intro 18739
gen 18740
gen 18741
gen 18742
gen 18743
mp 150 18582 18744
intro 18745
= 7119 17
spec 4846 8 2060
+ 272 18
= 18749 1
= 18749 13
= 1 9947
subst 18752 7138 117 2060 10069
subst 2694 117 7138 18753 2696
+ 1 17661
+ 9947 5
= 1 18756
= 18756 1
+ 10237 5
= 18759 1
+ 5 11298
spec 32 132 12779
+ 17 552
= 18763 25
spec 7065 1 7066
refl 7120
law 18766
subst 18764 133 11298 18765 18767
+ 10237 1
+ 17 1124
= 18769 18770
spec 12424 132 12425
spec 18771 1 18772
subst 18760 7120 18761 18768 18773
subst 18760 18761 18755 18762 18774
= 18756 13
spec 7065 5 7066
refl 7139
law 18778
subst 18776 7138 17661 18777 18779
subst 18758 18266 18755 18775 18780
subst 18757 7139 18755 18781 18779
+ 132 13
+ 272 12475
= 18784 1
+ 5 9947
= 18786 8
refl 18650
law 18788
subst 18787 7138 17661 18777 18789
spec 7077 1 7078
spec 12920 5 18791
subst 18785 18650 18755 18790 18792
= 18749 1124
refl 7119
law 18795
subst 18794 8 13 12721 18796
subst 18750 18783 18755 18793 18797
subst 18750 18755 7139 18782 18798
subst 18751 7138 117 18754 18799
subst 18750 118 17 18324 18800
mp 18747 18748 18801
intro 18802
mp 4848 2060 18803
intro 18804
gen 18805
mp 121 2060 18806
intro 18807
dne 18808
mp 1437 2060 18809
intro 18810
gen 18811
mp 121 2060 18812
intro 18813
dne 18814
intro 18815
intro 18816
gen 18817
gen 18818
gen 18819
mp 131 18746 18820
intro 18821
= 15049 1
spec 111 0 2060
= 6813 1
subst 18825 5 1 2060 15053
mp 18823 18824 18826
intro 18827
intro 18828
gen 18829
gen 18830
mp 116 18822 18831
intro 18832
= 15074 198
spec 105 51 2060
= 1 6
subst 18836 198 309 15093 18059
subst 15078 309 198 18837 15076
mp 18834 18835 18838
intro 18839
gen 18840
mp 108 18833 18841
intro 18842
spec 100 1 2060
spec 3 1 2060
mp 3 18844 18845
intro 18846
gen 18847
mp 103 18843 18848
intro 18849
= 15079 1
spec 95 0 2060
mp 18851 18852 15083
intro 18853
gen 18854
mp 98 18850 18855
intro 18856
spec 90 1 2060
mp 56 18858 2085
intro 18859
gen 18860
mp 93 18857 18861
intro 18862
* 69 198
* 17 226
= 18864 18865
imp 84 18866
all 18867
* 59 0
* 1 0
* 5 18870
= 18869 18871
ind 84
* 69 0
= 18874 1
* 5 0
= 3319 70
= 1 18876
mul0 1
law 18879
refl 18870
law 18881
subst 18878 18870 0 18880 18882
refl 18876
law 18884
subst 18877 0 18870 18883 18885
= 1 3319
mul0 5
law 18888
subst 18887 18876 0 18889 18885
subst 2542 18876 18871 18886 18890
mul0 59
law 18892
subst 18875 0 18871 18891 18893
mp 18872 18873 18894
* 426 6
= 18896 1
+ 82 69
* 426 5
+ 18899 426
= 18900 1
+ 83 69
+ 15741 426
= 18903 1
+ 59 5
* 17 18905
+ 69 17
* 117 18907
= 18908 331
= 1 17635
mulS 5 1
law 18911
refl 226
law 18913
subst 18910 226 18905 18912 18914
refl 18906
law 18916
subst 18909 18905 226 18915 18917
= 1 18908
+ 69 1
* 117 18920
+ 15741 331
= 18921 18922
spec 13334 59 13335
spec 18923 5 18924
subst 18919 18906 18902 18925 18917
subst 18904 18906 18865 18918 18926
= 18900 14832
refl 18898
law 18929
subst 18928 82 83 2060 18930
subst 18901 18902 18865 18927 18931
mulS 69 1
law 18933
subst 18897 18898 18865 18932 18934
intro 18935
gen 18936
mp 18868 18895 18937
gen 18938
gen 18939
mp 87 18863 18940
intro 18941
+ 117 17
* 18943 5
= 18944 1
* 1 18
* 5 18943
= 18947 1
+ 1183 64
+ 6167 4090
= 18950 1
+ 70 64
+ 153 4090
= 18953 3266
spec 66 1 2060
spec 65 5 18955
refl 18952
law 18957
subst 18954 64 59 18956 18958
= 18950 17715
spec 65 17 18955
refl 18949
law 18962
subst 18960 1183 70 18961 18963
subst 18951 18952 77 18959 18964
* 5 118
+ 6167 59
= 18966 18967
spec 73 17 12569
spec 18968 5 18969
subst 18948 18949 77 18965 18970
* 18943 1
* 1 18943
= 18972 18973
spec 66 18 2060
spec 18974 1 18975
subst 18945 18946 77 18971 18976
gen 18977
gen 18978
gen 18979
mp 81 18942 18980
intro 18981
* 17 17840
+ 69 225
= 18983 18984
imp 72 18985
all 18986
* 5 15079
+ 59 18876
= 18988 18989
ind 72
* 17 15049
= 18992 1
= 69 1
+ 59 0
+ 69 0
= 18996 18920
refl 18995
law 18998
subst 18997 0 18876 18890 18999
= 1 18996
add0 59
law 19002
subst 19001 18995 59 19003 18999
subst 18994 18995 18989 19000 19004
= 18992 70
refl 18988
law 19007
subst 19006 15079 1 15083 19008
subst 18993 59 18989 19005 19009
mp 18990 18991 19010
* 117 17856
= 19012 1
* 17 9
* 117 17854
= 19015 1
+ 68 17
* 117 18
+ 19018 117
= 19019 1
+ 71 17
+ 426 153
+ 19022 117
= 19023 1
+ 70 17
+ 69 19025
+ 153 117
+ 426 19027
+ 426 1
= 19028 19029
mulS 17 1
law 19031
subst 17556 225 19025 19032 17558
refl 19026
law 19034
subst 19030 19025 225 19033 19035
+ 19022 1
+ 426 3266
= 19037 19038
+ 6150 5
+ 19040 1
+ 6150 8
= 19041 19042
all 19043
spec 23 69 2060
spec 19044 70 19045
spec 19039 17 19046
subst 19024 19026 18984 19036 19047
= 19019 7085
refl 19017
law 19050
subst 19049 68 71 2060 19051
subst 19020 19021 18984 19048 19052
mulS 17 8
law 19054
subst 19016 19017 18984 19053 19055
= 19012 331
refl 18983
law 19058
subst 19057 17840 9 17859 19059
subst 19013 19014 18984 19056 19060
intro 19061
gen 19062
mp 18987 19011 19063
gen 19064
gen 19065
mp 75 18982 19066
intro 19067
= 226 16600
imp 65 19069
all 19070
= 18870 48
ind 65
= 18876 1
subst 3251 48 0 3249 3253
subst 19074 0 48 19075 18880
mp 19072 19073 19076
= 17635 1
= 18907 1
+ 64 5
* 6 17
= 1 19081
spec 62 1 2060
spec 61 5 19083
refl 16600
law 19085
subst 19082 16600 19080 19084 19086
= 18907 42
refl 18905
law 19089
subst 19088 59 64 2060 19090
subst 19079 19080 16600 19087 19091
subst 19078 18905 16600 19092 18912
intro 19093
gen 19094
mp 19071 19077 19095
gen 19096
mp 67 19068 19097
intro 19098
* 6 198
+ 226 198
= 19100 19101
imp 61 19102
all 19103
+ 18870 0
= 16723 19105
ind 61
= 16727 1
+ 18876 0
= 1 19109
add0 18870
law 19111
refl 19105
law 19113
subst 19110 19105 18870 19112 19114
subst 2542 18870 19105 19115 18883
subst 19108 0 19105 19116 16731
mp 19106 19107 19117
* 173 6
= 19119 1
+ 15302 173
= 19121 1
+ 60 6
+ 69 5
+ 19124 173
= 19125 1
+ 60 5
s 19127
+ 19124 17
s 19129
= 19130 1
+ 18905 1
s 19132
+ 18907 5
s 19134
= 19135 1
+ 18905 198
+ 18907 6
= 19138 18084
refl 19137
law 19140
subst 19139 18905 226 18915 19141
= 1 19138
addS 18905 1
law 19144
subst 19143 19137 19133 19145 19141
subst 19136 19137 19101 19142 19146
= 19130 198
+ 19124 1
+ 18920 5
= 19149 19150
+ 522 1
+ 19029 5
= 19152 19153
all 19154
spec 29 59 2060
spec 19155 1 19156
spec 19151 5 19157
refl 19128
law 19159
subst 19148 19127 19132 19158 19160
subst 19131 19133 19101 19147 19161
addS 60 5
law 19163
subst 19126 19128 19101 19162 19164
= 19121 18088
subst 19166 58 60 2060 16851
subst 19122 19123 19101 19165 19167
mulS 6 1
law 19169
subst 19120 16849 19101 19168 19170
intro 19171
gen 19172
mp 19104 19118 19173
gen 19174
mp 63 19099 19175
intro 19176
* 51 198
= 19178 198
imp 56 19179
all 19180
* 51 0
= 19182 0
ind 56
mul0 51
law 19185
mp 19183 19184 19186
* 51 6
= 19188 1
+ 55 51
+ 238 51
= 19191 1
+ 55 0
s 19193
+ 238 0
s 19195
= 19196 1
s 55
= 239 198
refl 19198
law 19200
subst 19199 55 1 2060 19201
= 19196 198
add0 55
law 19204
refl 19194
law 19206
subst 19203 19193 55 19205 19207
subst 19197 19198 198 19202 19208
addS 55 0
law 19210
subst 19192 19194 198 19209 19211
mulS 51 1
law 19213
subst 19189 19190 198 19212 19214
intro 19215
gen 19216
mp 19181 19187 19217
mp 57 19177 19218
intro 19219
= 1773 1
+ 18870 1
+ 18876 5
= 19223 1
= 19223 13
refl 19222
law 19226
subst 19225 18870 0 18880 19227
subst 19224 2 1 18845 19228
mulS 1 0
law 19230
subst 19221 19222 1 19229 19231
gen 19232
mp 54 19220 19233
intro 19234
* 0 198
= 19236 0
imp 49 19237
all 19238
* 0 0
= 19240 0
ind 49
mul0 0
law 19243
mp 19241 19242 19244
* 0 6
= 19246 1
+ 48 0
+ 3250 0
= 19249 1
add0 48
law 19251
subst 19250 48 0 2060 19252
mulS 0 1
law 19254
subst 19247 19248 0 19253 19255
intro 19256
gen 19257
mp 19239 19245 19258
mp 50 19235 19259
intro 19260
= 118 25
imp 19262 7794
= 133 8
imp 19264 17568
all 19265
spec 40 17 2060
spec 19266 5 19267
spec 19263 1 19268
= 140 1
= 18141 1
spec 14 5 15075
subst 19271 13 8 19272 2060
subst 19270 42 8 19273 18177
mp 36 19269 19274
intro 19275
gen 19276
gen 19277
gen 19278
mp 47 19261 19279
intro 19280
+ 17 198
= 19282 17840
imp 19283 37
imp 38 19284
all 19285
= 15049 15079
imp 19287 109
ind 38
subst 18825 15079 1 15083 2060
subst 1621 15049 1 19290 18100
intro 19291
mp 19288 19289 19292
= 18136 9
inj 25 8
law 19295
+ 117 6
= 19297 1
subst 19298 17840 9 17859 2060
= 1 19297
addS 17 1
law 19301
refl 19282
law 19303
subst 19300 19282 18136 19302 19304
subst 18139 19282 9 19299 19305
mp 19294 19296 19306
mp 36 2060 19307
intro 19308
intro 19309
gen 19310
mp 19286 19293 19311
gen 19312
gen 19313
mp 41 19281 19314
intro 19315
+ 117 18
= 19317 1
+ 18943 5
= 19319 1
+ 12475 1
+ 17 117
+ 19322 1
= 19323 13186
spec 12424 17 12425
spec 19324 1 19325
= 19319 13
spec 7086 5 7087
refl 19
law 19329
subst 19327 18 12475 19328 19330
subst 19320 19321 31 19326 19331
= 1 19319
+ 18943 1
= 19334 13185
spec 7141 5 7142
spec 19335 1 19336
subst 19333 19 20 19337 19330
subst 19318 19 31 19332 19338
gen 19339
gen 19340
gen 19341
mp 35 19316 19342
intro 19343
+ 17 13
+ 140 17
= 1 19346
spec 7141 1 7142
spec 12423 5 19348
refl 26
law 19350
subst 19347 26 19345 19349 19351
= 19317 118
refl 20
law 19354
subst 19353 8 13 12721 19355
subst 19318 19345 26 19352 19356
subst 19320 20 26 19357 19337
gen 19358
gen 19359
gen 19360
mp 30 19344 19361
intro 19362
+ 18 198
+ 17 17840
= 19364 19365
imp 21 19366
all 19367
+ 8 0
+ 5 15079
= 19369 19370
ind 21
+ 18 0
= 19373 1
= 18 25
= 1 15049
refl 15079
law 19377
subst 19376 15079 1 15083 19378
refl 8
law 19380
subst 19375 1 15079 19379 19381
add0 8
law 19383
subst 19374 8 19370 19382 19384
mp 19371 19372 19385
+ 18943 6
= 19387 1
s 19
s 19319
= 19390 1
s 20
s 19317
= 19393 1
+ 17 9
+ 117 17854
= 19396 118
refl 19395
law 19398
subst 19397 9 17840 17862 19399
= 1 19396
addS 17 8
law 19402
subst 19401 19395 19392 19403 19399
subst 19394 19395 19365 19400 19404
= 19390 198
refl 19389
law 19407
subst 19406 19 20 2060 19408
subst 19391 19392 19365 19405 19409
addS 18 1
law 19411
subst 19388 19389 19365 19410 19412
intro 19413
gen 19414
mp 19368 19386 19415
gen 19416
gen 19417
mp 24 19363 19418
intro 19419
= 17840 15021
imp 14 19421
all 19422
= 15079 2
ind 14
+ 0 5
= 1 19426
refl 2
law 19428
subst 19427 2 1 18845 19429
subst 18823 1 2 19430 15083
mp 19424 19425 19431
s 13
= 1 15024
spec 11 1 2060
spec 10 5 19435
subst 19434 15021 19433 19436 15095
= 17854 198
refl 9
law 19439
subst 19438 8 13 2060 19440
subst 17855 19433 15021 19437 19441
subst 18096 9 15021 19442 17859
intro 19443
gen 19444
mp 19423 19432 19445
gen 19446
mp 16 19420 19447
intro 19448
+ 6 198
s 17840
= 19450 19451
imp 10 19452
all 19453
+ 198 0
= 19455 15080
ind 10
+ 6 0
= 19458 1
subst 18040 1 15079 19379 18059
add0 198
law 19461
subst 19459 198 15080 19460 19462
mp 19456 19457 19463
+ 173 6
= 19465 1
s 7
s 15027
= 19468 1
s 9
s 17854
= 19471 198
refl 19470
law 19473
subst 19472 9 17840 17862 19474
= 19468 198
refl 19467
law 19477
subst 19476 7 9 2060 19478
subst 19469 19470 19451 19475 19479
addS 6 1
law 19481
subst 19466 19467 19451 19480 19482
intro 19483
gen 19484
mp 19454 19464 19485
gen 19486
mp 12 19449 19487
intro 19488
+ 0 198
= 19490 198
imp 3 19491
all 19492
+ 0 0
= 19494 0
ind 3
add0 0
law 19497
mp 19495 19496 19498
+ 0 6
= 19500 1
s 2
s 19426
= 19503 198
refl 19502
law 19505
subst 19504 2 1 2060 19506
addS 0 1
law 19508
subst 19501 19502 198 19507 19509
intro 19510
gen 19511
mp 19493 19499 19512
mp 4 19489 19513"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 14
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 9 result9
    (link Peanis.Theory.pa target part9.rest 14 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((n0 = 0) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → (((((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n3 * n1) = n0) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((n0 = 0) → False) → (((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = (Nat.succ 0)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((n0 = 0) → False) → (∀ n1 : Nat, ((∃ n2 : Nat, (((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n0 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ ((n3 * n1) = n0))) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → (((n0 = 0) → False) → ((∃ n3 : Nat, ((n0 * n3) = n1)) → False))))))) → (n1 = (Nat.succ 0)))))) :=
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
