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
all 195"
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
= 5 1
= 25 5
imp 115 89
all 116
imp 117 89
imp 114 118
all 119
all 120
v n3
+ 122 1
= 123 17
imp 124 89
all 125
imp 126 89
= 123 5
imp 128 89
all 129
imp 130 89
imp 118 131
imp 127 132
all 133
all 134
all 135
v n4
+ 137 1
= 138 122
imp 139 89
all 140
imp 141 89
+ 137 17
+ 143 1
+ 122 5
= 144 145
imp 146 89
all 147
imp 148 89
imp 118 149
imp 142 150
all 151
all 152
all 153
all 154
* 137 17
+ 156 1
* 122 5
= 157 158
imp 159 89
all 160
imp 161 89
imp 118 162
imp 142 163
all 164
all 165
all 166
all 167
+ 145 1
= 169 18
imp 170 89
all 171
imp 172 89
imp 173 127
all 174
all 175
all 176
s 17
+ 178 1
= 179 6
imp 180 89
all 181
imp 182 89
imp 118 183
all 184
all 185
= 7 5
imp 187 89
all 188
imp 189 89
imp 190 89
all 191
= 179 5
imp 193 89
all 194
imp 195 89
imp 114 89
imp 196 197
all 198
all 199
= 1 0
imp 201 89
s 1
= 5 203
imp 204 89
all 205
imp 206 89
imp 202 207
all 208
imp 118 89
= 8 17
imp 211 89
all 212
imp 213 89
imp 210 214
all 215
all 216
imp 197 196
imp 118 218
all 219
all 220
imp 214 114
imp 118 222
all 223
all 224
= 8 0
imp 226 201
all 227
all 228
* 17 203
* 5 203
= 230 231
imp 232 37
imp 127 233
all 234
all 235
all 236
all 233
all 238
all 239
imp 226 89
all 241
imp 242 89
imp 243 201
all 244
= 59 17
imp 246 89
all 247
imp 248 89
imp 249 249
imp 102 250
all 251
imp 252 89
imp 92 253
imp 254 89
imp 255 89
imp 102 256
imp 257 89
all 258
+ 51 1
= 260 5
imp 261 89
all 262
imp 263 89
imp 264 207
all 265
= 260 6
imp 267 89
all 268
imp 269 89
all 270
s 122
= 7 272
imp 273 89
all 274
imp 275 89
* 272 1
+ 277 5
= 278 17
imp 279 89
all 280
imp 281 89
imp 282 89
imp 276 283
imp 284 89
imp 285 89
all 286
imp 287 89
all 288
all 289
= 7 122
imp 291 89
all 292
imp 293 89
+ 69 1
= 295 122
imp 296 89
imp 294 297
imp 298 89
imp 299 89
all 300
imp 301 89
imp 302 89
all 303
imp 304 89
imp 264 305
all 306
all 307
= 17 0
= 1 122
imp 309 310
= 260 122
imp 312 89
all 313
imp 314 89
* 122 1
+ 316 5
= 317 137
imp 318 89
all 319
imp 320 89
imp 321 89
imp 294 322
imp 323 89
imp 315 324
imp 325 89
imp 311 326
imp 327 89
imp 299 328
all 329
all 330
all 331
all 332
= 5 0
= 1 17
imp 334 335
= 260 17
imp 337 89
all 338
imp 339 89
= 7 17
imp 341 89
all 342
imp 343 89
+ 70 5
= 345 122
imp 346 89
all 347
imp 348 89
imp 349 89
imp 344 350
imp 351 89
imp 340 352
imp 353 89
imp 336 354
imp 355 89
imp 356 89
all 357
imp 358 89
all 359
all 360
imp 183 118
all 362
all 363
= 59 122
imp 365 89
all 366
imp 367 89
= 59 137
imp 369 89
all 370
imp 371 89
imp 368 249
imp 372 373
all 374
imp 375 89
imp 249 376
imp 377 89
imp 378 89
imp 368 379
imp 380 89
imp 372 249
imp 368 382
all 383
imp 384 89
imp 368 385
imp 386 89
imp 387 89
imp 249 388
imp 389 89
imp 381 390
all 391
all 392
all 393
= 316 17
imp 395 89
all 396
imp 397 89
= 316 18
imp 399 89
all 400
imp 401 89
= 316 5
imp 403 89
all 404
imp 405 89
imp 402 406
imp 398 407
all 408
all 409
all 410
imp 402 398
imp 406 412
all 413
all 414
all 415
+ 17 158
+ 0 316
= 417 418
imp 419 89
all 420
imp 421 89
imp 422 89
all 423
imp 424 89
= 70 5
imp 426 89
all 427
imp 428 89
imp 425 429
all 430
all 431
v n5
* 433 5
+ 137 434
* 433 1
+ 122 436
= 435 437
imp 438 89
all 439
imp 440 89
imp 441 89
all 442
imp 443 89
+ 122 434
+ 17 436
= 445 446
imp 447 89
all 448
imp 449 89
imp 450 89
all 451
imp 452 89
= 435 446
imp 454 89
all 455
imp 456 89
imp 457 89
all 458
imp 459 89
imp 453 460
imp 444 461
all 462
all 463
all 464
all 465
* 137 5
+ 122 467
* 137 1
+ 17 469
= 468 470
imp 471 89
all 472
imp 473 89
imp 474 89
all 475
imp 476 89
+ 17 467
+ 122 469
= 478 479
imp 480 89
all 481
imp 482 89
imp 483 89
all 484
imp 485 89
imp 477 486
all 487
all 488
all 489
= 469 122
imp 491 89
all 492
imp 493 89
imp 477 453
imp 494 495
all 496
all 497
all 498
all 499
imp 429 425
all 501
all 502
= 59 433
imp 504 89
all 505
imp 506 89
imp 507 249
imp 372 508
all 509
imp 510 89
imp 372 511
imp 512 89
imp 513 89
imp 368 514
imp 515 89
imp 368 508
all 517
imp 518 89
imp 372 519
imp 520 89
imp 521 89
imp 249 522
imp 523 89
imp 516 524
imp 444 525
all 526
all 527
all 528
all 529
imp 309 334
= 7 137
imp 532 89
all 533
imp 534 89
* 122 17
+ 536 1
= 537 137
imp 538 89
imp 535 539
imp 540 89
imp 541 89
all 542
imp 543 89
imp 315 544
imp 545 89
imp 531 546
imp 547 89
imp 299 548
all 549
all 550
all 551
all 552
imp 334 201
imp 340 302
imp 555 89
imp 554 556
imp 557 89
imp 558 89
all 559
imp 560 89
all 561
all 562
imp 210 344
all 564
all 565
s 137
+ 567 1
s 433
= 568 569
imp 570 89
all 571
imp 572 89
* 567 5
+ 574 122
= 575 433
* 567 1
+ 577 17
= 578 433
imp 579 214
imp 576 580
imp 573 581
all 582
all 583
all 584
all 585
all 586
all 587
+ 272 1
= 589 433
imp 590 89
all 591
imp 592 89
* 137 122
+ 594 17
= 595 433
imp 596 89
imp 593 597
imp 598 89
= 7 433
imp 600 89
all 601
imp 602 89
+ 467 1
= 604 433
imp 605 89
imp 603 606
imp 607 89
= 122 5
= 17 1
imp 610 89
imp 609 611
imp 612 89
imp 608 613
imp 599 614
all 615
all 616
all 617
all 618
all 619
all 620
imp 328 299
imp 548 622
imp 315 623
all 624
all 625
all 626
all 627
imp 328 296
imp 548 629
all 630
all 631
all 632
all 633
+ 137 316
= 417 635
imp 636 89
all 637
imp 638 89
imp 639 89
all 640
imp 641 89
imp 356 642
all 643
all 644
all 645
= 122 0
= 5 17
imp 647 648
= 260 137
imp 650 89
all 651
imp 652 89
= 179 137
imp 654 89
all 655
imp 656 89
+ 469 17
= 658 122
imp 659 89
all 660
imp 661 89
imp 662 89
imp 657 663
imp 664 89
imp 653 665
imp 666 89
imp 649 667
imp 668 89
imp 507 382
all 670
imp 671 89
imp 368 672
imp 673 89
imp 674 89
imp 372 675
imp 676 89
imp 524 677
imp 669 678
all 679
all 680
all 681
all 682
= 25 122
imp 684 89
all 685
imp 686 89
imp 381 89
all 688
imp 689 89
imp 687 690
all 691
all 692
all 693
all 690
all 695
imp 429 406
imp 398 697
all 698
all 699
all 700
* 536 1
= 702 158
imp 703 89
all 704
imp 705 89
imp 429 706
all 707
all 708
all 709
imp 309 89
imp 706 429
imp 711 712
all 713
all 714
all 715
= 316 433
imp 717 89
all 718
imp 719 89
= 316 137
imp 721 89
all 722
imp 723 89
v n6
= 59 725
imp 726 89
all 727
imp 728 89
imp 507 372
imp 729 730
all 731
imp 732 89
imp 724 733
imp 734 89
imp 735 89
imp 720 736
imp 737 89
* 17 433
= 59 739
imp 740 89
all 741
imp 742 89
* 17 137
= 59 744
imp 745 89
all 746
imp 747 89
* 17 122
= 59 749
imp 750 89
all 751
imp 752 89
imp 748 753
imp 743 754
imp 738 755
all 756
all 757
all 758
all 759
all 760
imp 114 429
all 762
all 763
= 1 51
imp 249 765
imp 368 766
all 767
= 55 17
imp 769 89
all 770
imp 771 89
= 59 51
imp 773 89
all 774
imp 775 89
imp 249 776
imp 368 777
all 778
imp 779 89
imp 97 780
imp 781 89
imp 782 89
imp 772 783
imp 784 89
imp 768 785
all 786
all 787
= 316 69
imp 789 89
all 790
imp 791 89
imp 398 792
all 793
all 794
all 795
imp 368 765
imp 249 797
all 798
= 59 536
imp 800 89
all 801
imp 802 89
imp 803 368
imp 368 803
imp 805 89
imp 804 806
imp 807 89
imp 799 808
all 809
all 810
all 811
imp 372 765
imp 249 813
all 814
imp 803 249
imp 249 803
imp 817 89
imp 816 818
imp 819 89
imp 815 820
all 821
all 822
all 823
imp 372 766
all 825
imp 768 826
imp 398 827
all 828
all 829
all 830
imp 768 799
all 832
all 833
= 25 69
imp 835 89
all 836
imp 837 89
imp 264 838
all 839
all 840
imp 202 118
imp 429 842
all 843
all 844
= 48 5
imp 846 89
all 847
imp 848 89
imp 849 201
all 850
imp 249 114
imp 429 852
all 853
all 854
imp 776 765
all 856
= 260 69
imp 858 89
all 859
imp 860 89
imp 264 861
imp 340 862
all 863
all 864
imp 406 402
imp 398 866
all 867
all 868
all 869
= 70 137
imp 871 89
all 872
imp 873 89
= 70 122
imp 875 89
all 876
imp 877 89
imp 372 368
imp 507 879
all 880
imp 881 89
imp 878 882
imp 883 89
imp 884 89
imp 874 885
imp 886 89
* 5 17
* 888 1
* 5 137
= 889 890
imp 891 89
all 892
imp 893 89
* 5 122
= 889 895
imp 896 89
all 897
imp 898 89
all 755
imp 900 89
imp 899 901
imp 902 89
imp 903 89
imp 894 904
imp 905 89
imp 887 906
all 907
all 908
all 909
all 910
= 59 594
imp 912 89
all 913
imp 914 89
imp 915 766
all 916
imp 768 917
imp 826 918
all 919
all 920
all 921
= 69 137
imp 875 768
imp 923 924
imp 315 925
imp 738 926
all 927
all 928
all 929
all 930
all 931
imp 334 89
imp 933 201
imp 99 934
all 935
all 936
= 69 0
+ 122 17
= 59 939
imp 940 89
all 941
imp 942 89
imp 249 89
imp 368 944
imp 945 89
imp 943 946
imp 938 947
all 948
all 949
all 950
* 725 433
= 952 0
= 594 0
+ 725 137
+ 955 5
+ 433 122
+ 957 17
= 956 958
+ 433 137
= 59 960
imp 961 89
all 962
imp 963 89
v n7
+ 965 725
= 59 966
imp 967 89
all 968
imp 969 89
imp 943 970
imp 964 971
imp 959 972
imp 938 973
imp 954 974
imp 953 975
all 976
all 977
all 978
all 979
all 980
all 981
all 982
v n8
* 984 965
= 985 0
* 984 5
* 725 17
+ 987 988
+ 989 122
* 965 5
* 433 17
+ 991 992
+ 993 137
= 990 994
* 966 122
= 59 996
imp 997 89
all 998
imp 999 89
v n9
+ 1001 984
* 1002 17
= 59 1003
imp 1004 89
all 1005
imp 1006 89
imp 964 1007
imp 1000 1008
imp 995 1009
imp 954 1010
imp 953 1011
imp 986 1012
all 1013
all 1014
all 1015
all 1016
all 1017
all 1018
all 1019
all 1020
all 1021
v n10
* 1023 1001
= 1024 0
* 1023 1
+ 1026 987
+ 1027 433
* 1001 1
+ 1029 991
+ 1030 725
= 1028 1031
v n12
v n11
+ 1033 1034
= 59 1035
imp 1036 89
all 1037
imp 1038 89
imp 729 765
imp 1039 1040
all 1041
+ 1023 1001
= 59 1043
imp 1044 89
all 1045
imp 1046 89
imp 507 765
imp 1047 1048
all 1049
+ 984 965
= 59 1051
imp 1052 89
all 1053
imp 1054 89
imp 1055 797
all 1056
imp 875 1057
imp 923 1058
imp 315 1059
imp 738 1060
imp 1050 1061
imp 1042 1062
imp 1032 1063
imp 953 1064
imp 986 1065
imp 1025 1066
all 1067
all 1068
all 1069
all 1070
all 1071
all 1072
all 1073
all 1074
all 1075
all 1076
all 1077
imp 964 1000
imp 1007 1079
imp 995 1080
imp 954 1081
imp 953 1082
imp 986 1083
all 1084
all 1085
all 1086
all 1087
all 1088
all 1089
all 1090
all 1091
all 1092
imp 1055 766
all 1094
imp 875 1095
imp 923 1096
imp 315 1097
imp 738 1098
imp 1050 1099
imp 1042 1100
imp 1032 1101
imp 953 1102
imp 986 1103
imp 1025 1104
all 1105
all 1106
all 1107
all 1108
all 1109
all 1110
all 1111
all 1112
all 1113
all 1114
all 1115
* 467 1
* 137 1051
= 1117 1118
imp 1119 89
all 1120
imp 1121 89
* 122 433
* 137 1123
= 1117 1124
imp 1125 89
all 1126
imp 1127 89
* 433 1002
= 59 1129
imp 1130 89
all 1131
imp 1132 89
* 137 725
* 433 1134
= 59 1135
imp 1136 89
all 1137
imp 1138 89
= 59 992
imp 1140 89
all 1141
imp 1142 89
imp 1139 1143
imp 1133 1144
all 1145
imp 1146 89
imp 1128 1147
imp 1148 89
imp 1149 89
imp 1122 1150
imp 1151 89
= 59 1123
imp 1153 89
all 1154
imp 1155 89
= 59 1002
imp 1157 89
all 1158
imp 1159 89
= 59 1134
imp 1161 89
all 1162
imp 1163 89
imp 1164 249
imp 1160 1165
all 1166
imp 1167 89
imp 1156 1168
imp 1169 89
imp 1170 89
imp 1055 1171
imp 1172 89
hyp
imp 1160 508
all 1175
imp 1176 89
imp 372 1177
imp 1178 89
imp 1179 89
imp 1055 1180
mp 1055 1174 1174
intro 1182
intro 1183
mp 1181 1174 1184
intro 1185
dne 1186
mp 1055 1174 1187
* 122 69
* 137 536
= 1190 1
* 17 158
* 122 156
= 1193 316
refl 1192
law 1195
subst 1194 158 137 1174 1196
* 5 749
= 1 1193
= 1193 1
* 17 895
* 122 744
= 1202 1
* 888 122
* 749 1
* 17 316
= 1205 1206
* 158 1
* 122 59
= 1208 1209
all 1210
spec 86 5 1174
spec 1211 17 1212
spec 1207 122 1213
* 69 122
* 536 137
* 1 137
= 1216 1217
* 1 122
= 316 1219
spec 66 17 1174
spec 1220 5 1221
refl 1215
law 1223
subst 1218 69 888 1222 1224
= 1 1216
* 122 70
= 702 1227
* 137 59
= 1117 1229
all 1230
spec 86 17 1174
spec 1231 5 1232
spec 1228 122 1233
subst 1226 1215 1201 1234 1224
subst 1203 1215 1204 1225 1235
subst 1203 1204 1198 1214 1236
= 469 1217
spec 66 122 1174
spec 1238 5 1239
subst 1194 158 895 1240 1196
subst 1200 1201 1198 1237 1241
subst 1199 1192 1198 1242 1196
* 122 888
* 137 749
= 1245 1
* 5 536
* 17 594
= 1248 70
spec 1238 17 1239
refl 1247
law 1251
subst 1249 536 749 1250 1252
* 895 17
* 744 1
* 17 469
= 1255 1256
spec 1211 122 1212
spec 1257 17 1258
* 158 17
* 156 122
= 1261 1219
refl 1260
law 1263
subst 1262 158 895 1240 1264
= 1 1261
* 156 1
* 137 70
= 1267 1268
* 434 1
* 433 59
= 1270 1271
all 1272
spec 86 122 1174
spec 1273 5 1274
spec 1269 17 1275
subst 1266 1260 1244 1276 1264
subst 1246 1260 1254 1265 1277
subst 1246 1254 1247 1259 1278
subst 1246 1247 1198 1253 1279
= 1190 469
refl 1189
law 1282
subst 1281 69 888 1222 1283
subst 1191 1244 1198 1280 1284
subst 1191 1198 1192 1243 1285
subst 1191 1192 744 1197 1286
= 70 433
imp 1288 89
all 1289
imp 1290 89
= 70 434
imp 1292 89
all 1293
imp 1294 89
imp 1291 1295
spec 795 1 1174
spec 794 122 1297
spec 1296 69 1298
mp 1179 1174 1174
intro 1300
intro 1301
mp 1181 1174 1302
intro 1303
dne 1304
mp 372 1174 1174
intro 1306
intro 1307
mp 1178 1305 1308
intro 1309
dne 1310
mp 372 1299 1311
subst 429 1189 744 1287 1312
mp 1156 1174 1313
imp 729 368
imp 1047 1315
all 1316
imp 1317 89
imp 1291 1318
= 70 1002
imp 1320 89
all 1321
imp 1322 89
imp 1319 89
imp 1324 89
imp 1323 1325
mp 1324 1174 1174
intro 1327
intro 1328
mp 1326 1174 1329
intro 1330
dne 1331
mp 1317 1174 1174
intro 1333
intro 1334
mp 1319 1332 1335
intro 1336
dne 1337
spec 1316 1 1338
mp 1160 1339 1174
* 433 594
= 59 1341
imp 1342 89
all 1343
imp 1344 89
imp 1345 507
imp 507 1345
imp 1347 89
imp 1346 1348
* 433 137
= 59 1350
imp 1351 89
all 1352
imp 1353 89
imp 1354 765
imp 249 1355
all 1356
= 59 952
imp 1358 89
all 1359
imp 1360 89
imp 1361 765
imp 249 1362
all 1363
* 725 1350
= 59 1365
imp 1366 89
all 1367
imp 1368 89
imp 1369 729
imp 729 1369
imp 1371 89
imp 1370 1372
imp 1373 89
imp 1364 1374
* 965 17
= 59 1376
imp 1377 89
all 1378
imp 1379 89
= 59 965
imp 1381 89
all 1382
imp 1383 89
imp 1380 1384
imp 1384 1380
imp 1386 89
imp 1385 1387
imp 1388 89
imp 799 1389
all 1390
spec 811 137 1174
spec 1391 536 1392
spec 1375 1 1393
imp 1047 1355
all 1395
= 70 1043
imp 1397 89
all 1398
imp 1399 89
+ 1034 1023
= 59 1401
imp 1402 89
all 1403
imp 1404 89
imp 1405 766
all 1406
imp 1407 768
imp 1400 1408
spec 830 1 1174
spec 829 1051 1410
spec 1409 536 1411
mp 1160 1412 1174
imp 1047 765
imp 1354 1414
all 1415
imp 1361 766
all 1417
imp 1418 1364
spec 833 536 1174
spec 1419 1051 1420
imp 372 1414
all 1422
imp 507 1414
all 1424
imp 729 766
all 1426
imp 507 766
all 1428
imp 1429 1418
imp 1427 1430
imp 1384 766
all 1432
* 965 122
= 59 1434
imp 1435 89
all 1436
imp 1437 89
imp 1438 766
all 1439
imp 768 1440
imp 1433 1441
all 1442
spec 921 122 1174
spec 1443 17 1444
spec 1431 1051 1445
imp 1405 765
imp 249 1447
all 1448
imp 1407 1449
spec 833 1051 1174
spec 1450 122 1451
= 156 433
= 594 725
= 260 433
imp 1455 89
all 1456
imp 1457 89
= 436 965
imp 1459 89
all 1460
imp 1461 89
= 436 725
imp 1463 89
all 1464
imp 1465 89
= 59 984
imp 1467 89
all 1468
imp 1469 89
imp 1384 729
imp 1470 1471
all 1472
imp 1473 89
imp 1466 1474
imp 1475 89
imp 1476 89
imp 1462 1477
imp 1478 89
imp 1384 765
imp 1039 1480
all 1481
v n14
v n13
+ 1483 1484
= 59 1485
imp 1486 89
all 1487
imp 1488 89
imp 1470 765
imp 1489 1490
all 1491
* 1033 17
* 1023 122
+ 1493 1494
+ 1495 965
* 1034 17
* 1001 122
+ 1497 1498
+ 1499 984
= 1496 1500
* 1033 1034
= 1502 0
* 1484 1033
= 1504 0
* 1034 1023
= 1506 0
* 1001 984
= 1508 0
* 1484 1
* 1034 137
+ 1510 1511
+ 1512 984
* 1033 1
* 1023 137
+ 1514 1515
+ 1516 1001
= 1513 1517
v n15
+ 1519 1483
= 59 1520
imp 1521 89
all 1522
imp 1523 89
= 59 1001
imp 1525 89
all 1526
imp 1527 89
imp 1528 765
imp 1524 1529
all 1530
+ 1484 1033
= 59 1532
imp 1533 89
all 1534
imp 1535 89
imp 1536 1490
all 1537
* 725 1
= 1539 984
imp 1540 89
all 1541
imp 1542 89
= 1539 965
imp 1544 89
all 1545
imp 1546 89
imp 1470 1384
imp 1528 1548
all 1549
imp 1550 89
imp 1547 1551
imp 1552 89
imp 1553 89
imp 1543 1554
imp 1555 89
= 260 725
imp 1557 89
all 1558
imp 1559 89
= 1350 965
imp 1405 1040
all 1562
imp 1463 1563
imp 1561 1564
imp 1560 1565
imp 1556 1566
imp 1538 1567
imp 1531 1568
imp 1518 1569
imp 1509 1570
imp 1507 1571
imp 1505 1572
* 1483 1484
= 1574 0
* 1483 1
* 1033 5
+ 1576 1577
+ 1578 1001
* 1034 5
+ 1510 1580
+ 1581 1023
= 1579 1582
v n16
+ 1584 1519
= 59 1585
imp 1586 89
all 1587
imp 1588 89
= 59 1023
imp 1590 89
all 1591
imp 1592 89
imp 1593 765
imp 1589 1594
all 1595
imp 1489 1529
all 1597
* 965 1
= 1599 1001
imp 1600 89
all 1601
imp 1602 89
= 1599 984
imp 1604 89
all 1605
imp 1606 89
imp 1528 1470
imp 1593 1608
all 1609
imp 1610 89
imp 1607 1611
imp 1612 89
imp 1613 89
imp 1603 1614
imp 1615 89
= 260 965
imp 1617 89
all 1618
imp 1619 89
* 725 5
= 1621 984
imp 1039 797
all 1623
imp 1544 1624
imp 1622 1625
imp 1620 1626
imp 1616 1627
imp 1598 1628
imp 1596 1629
imp 1583 1630
imp 1025 1631
imp 1503 1632
imp 1575 1633
all 1634
* 1519 1483
= 1636 0
* 1519 1
* 1484 5
+ 1638 1639
+ 1640 1023
+ 1578 1034
= 1641 1642
v n17
+ 1644 1584
= 59 1645
imp 1646 89
all 1647
imp 1648 89
= 59 1034
imp 1650 89
all 1651
imp 1652 89
imp 1653 765
imp 1649 1654
all 1655
imp 1524 1594
all 1657
= 316 1023
imp 1659 89
all 1660
imp 1661 89
= 316 1001
imp 1663 89
all 1664
imp 1665 89
imp 1593 372
imp 1653 1667
all 1668
imp 1669 89
imp 1666 1670
imp 1671 89
imp 1672 89
imp 1662 1673
imp 1674 89
= 69 1001
= 70 984
imp 1536 797
all 1678
imp 1677 1679
imp 1676 1680
imp 315 1681
imp 1675 1682
imp 1658 1683
imp 1656 1684
imp 1643 1685
imp 1507 1686
imp 1505 1687
imp 1637 1688
all 1689
all 1690
* 1584 1519
= 1692 0
* 1584 1
* 1483 5
+ 1694 1695
+ 1696 1034
+ 1640 1033
= 1697 1698
v n18
+ 1700 1644
= 59 1701
imp 1702 89
all 1703
imp 1704 89
= 59 1033
imp 1706 89
all 1707
imp 1708 89
imp 1709 765
imp 1705 1710
all 1711
imp 1589 1048
all 1713
= 316 1034
imp 1715 89
all 1716
imp 1717 89
imp 1709 730
all 1719
imp 1720 89
imp 724 1721
imp 1722 89
imp 1723 89
imp 1718 1724
imp 1725 89
= 69 1023
imp 1489 797
all 1728
imp 875 1729
imp 1727 1730
imp 315 1731
imp 1726 1732
imp 1714 1733
imp 1712 1734
imp 1699 1735
imp 1503 1736
imp 1575 1737
imp 1693 1738
all 1739
all 1740
all 1741
* 1644 1584
= 1743 0
* 1644 1
* 1519 5
+ 1745 1746
+ 1747 1033
+ 1696 1484
= 1748 1749
v n19
+ 1751 1700
= 59 1752
imp 1753 89
all 1754
imp 1755 89
imp 1756 1040
all 1757
imp 1649 1048
all 1759
imp 1524 797
all 1761
imp 875 1762
imp 923 1763
imp 315 1764
imp 738 1765
imp 1760 1766
imp 1758 1767
imp 1750 1768
imp 1505 1769
imp 1637 1770
imp 1744 1771
all 1772
all 1773
all 1774
all 1775
* 1700 1644
= 1777 0
* 1483 433
= 1779 0
* 1700 1
* 1584 5
+ 1781 1782
+ 1783 433
+ 1747 1483
= 1784 1785
v n20
+ 1787 1751
= 59 1788
imp 1789 89
all 1790
imp 1791 89
imp 1792 1040
all 1793
imp 1705 1048
all 1795
+ 1584 965
= 59 1797
imp 1798 89
all 1799
imp 1800 89
imp 1801 797
all 1802
imp 875 1803
imp 923 1804
imp 315 1805
imp 738 1806
imp 1796 1807
imp 1794 1808
imp 1786 1809
imp 1780 1810
imp 1693 1811
imp 1778 1812
all 1813
all 1814
all 1815
all 1816
all 1817
* 1751 1700
= 1819 0
* 1751 1
* 1644 5
+ 1821 1822
+ 1823 433
+ 1783 725
= 1824 1825
v n21
+ 1827 1787
= 59 1828
imp 1829 89
all 1830
imp 1831 89
imp 1832 1040
all 1833
imp 1756 1048
all 1835
imp 1836 1061
imp 1834 1837
imp 1826 1838
imp 953 1839
imp 1744 1840
imp 1820 1841
all 1842
all 1843
all 1844
all 1845
all 1846
all 1847
* 1787 1751
= 1849 0
* 1700 965
= 1851 0
* 1787 1
* 1700 5
+ 1853 1854
+ 1855 433
+ 1821 991
+ 1857 725
= 1856 1858
v n22
+ 1860 1827
= 59 1861
imp 1862 89
all 1863
imp 1864 89
imp 1865 1040
all 1866
+ 1787 1001
= 59 1868
imp 1869 89
all 1870
imp 1871 89
imp 1872 1048
all 1873
imp 1874 1061
imp 1867 1875
imp 1859 1876
imp 953 1877
imp 1852 1878
imp 1850 1879
all 1880
all 1881
all 1882
all 1883
all 1884
all 1885
all 1886
* 1827 1787
= 1888 0
* 1827 1
+ 1890 987
+ 1891 433
+ 1853 991
+ 1893 725
= 1892 1894
v n23
+ 1896 1860
= 59 1897
imp 1898 89
all 1899
imp 1900 89
imp 1901 1040
all 1902
imp 1903 1062
imp 1895 1904
imp 953 1905
imp 986 1906
imp 1889 1907
all 1908
all 1909
all 1910
all 1911
all 1912
all 1913
all 1914
all 1915
* 1860 1001
= 1917 0
* 1860 1
+ 1919 987
+ 1920 433
= 1921 1031
v n24
+ 1923 1034
= 59 1924
imp 1925 89
all 1926
imp 1927 89
imp 1928 1040
all 1929
imp 1930 1062
imp 1922 1931
imp 953 1932
imp 986 1933
imp 1918 1934
all 1935
all 1936
all 1937
all 1938
all 1939
all 1940
all 1941
all 1942
all 1943
spec 1077 1033 1174
spec 1944 1034 1945
spec 1916 1023 1946
spec 1887 1001 1947
spec 1848 984 1948
spec 1818 965 1949
spec 1776 725 1950
spec 1742 433 1951
spec 1691 137 1952
spec 1635 122 1953
spec 1573 17 1954
mp 1503 1955 1174
mp 1025 1956 1174
mp 986 1957 1174
mp 1501 1958 1174
mp 1492 1959 1174
mp 1482 1960 1174
mp 1479 1961 1174
mp 1458 1962 1174
mp 1454 1963 1174
mp 1453 1964 1174
mp 1050 1452 1965
mp 1425 1446 1966
imp 1047 813
all 1968
spec 1450 17 1451
imp 1463 1407
imp 1561 1971
imp 1560 1972
imp 1556 1973
imp 1538 1974
imp 1531 1975
imp 1518 1976
imp 1509 1977
imp 1507 1978
imp 1505 1979
imp 1039 766
all 1981
imp 1544 1982
imp 1622 1983
imp 1620 1984
imp 1616 1985
imp 1598 1986
imp 1596 1987
imp 1583 1988
imp 1025 1989
imp 1503 1990
imp 1575 1991
all 1992
imp 1536 766
all 1994
imp 1677 1995
imp 1676 1996
imp 315 1997
imp 1675 1998
imp 1658 1999
imp 1656 2000
imp 1643 2001
imp 1507 2002
imp 1505 2003
imp 1637 2004
all 2005
all 2006
imp 1489 766
all 2008
imp 875 2009
imp 1727 2010
imp 315 2011
imp 1726 2012
imp 1714 2013
imp 1712 2014
imp 1699 2015
imp 1503 2016
imp 1575 2017
imp 1693 2018
all 2019
all 2020
all 2021
imp 1524 766
all 2023
imp 875 2024
imp 923 2025
imp 315 2026
imp 738 2027
imp 1760 2028
imp 1758 2029
imp 1750 2030
imp 1505 2031
imp 1637 2032
imp 1744 2033
all 2034
all 2035
all 2036
all 2037
imp 1801 766
all 2039
imp 875 2040
imp 923 2041
imp 315 2042
imp 738 2043
imp 1796 2044
imp 1794 2045
imp 1786 2046
imp 1780 2047
imp 1693 2048
imp 1778 2049
all 2050
all 2051
all 2052
all 2053
all 2054
imp 1836 1099
imp 1834 2056
imp 1826 2057
imp 953 2058
imp 1744 2059
imp 1820 2060
all 2061
all 2062
all 2063
all 2064
all 2065
all 2066
imp 1874 1099
imp 1867 2068
imp 1859 2069
imp 953 2070
imp 1852 2071
imp 1850 2072
all 2073
all 2074
all 2075
all 2076
all 2077
all 2078
all 2079
imp 1903 1100
imp 1895 2081
imp 953 2082
imp 986 2083
imp 1889 2084
all 2085
all 2086
all 2087
all 2088
all 2089
all 2090
all 2091
all 2092
imp 1930 1100
imp 1922 2094
imp 953 2095
imp 986 2096
imp 1918 2097
all 2098
all 2099
all 2100
all 2101
all 2102
all 2103
all 2104
all 2105
all 2106
spec 1115 1033 1174
spec 2107 1034 2108
spec 2093 1023 2109
spec 2080 1001 2110
spec 2067 984 2111
spec 2055 965 2112
spec 2038 725 2113
spec 2022 433 2114
spec 2007 137 2115
spec 1993 122 2116
spec 1980 17 2117
mp 1503 2118 1174
mp 1025 2119 1174
mp 986 2120 1174
mp 1501 2121 1174
mp 1492 2122 1174
mp 1482 2123 1174
mp 1479 2124 1174
mp 1458 2125 1174
mp 1454 2126 1174
mp 1453 2127 1174
mp 1969 1970 2128
mp 1423 1967 2129
mp 1416 1421 2130
mp 1396 1413 2131
mp 1357 1394 2132
mp 1346 1174 1174
intro 2134
intro 2135
mp 1349 2133 2136
intro 2137
dne 2138
= 1 1341
= 1341 1
* 433 122
* 137 2142
= 2143 469
refl 1193
law 2145
subst 2144 156 433 1174 2146
* 122 137
* 17 2148
= 1 2143
= 2143 1
= 1124 1
* 749 137
* 2148 1
* 122 469
= 2154 2155
spec 1231 122 1232
spec 2156 137 2157
* 594 433
* 1 433
= 2159 2160
refl 1216
law 2162
subst 2161 536 749 1250 2163
= 1 2159
* 594 1
* 137 316
= 2166 2167
spec 1273 17 1274
spec 2168 137 2169
subst 2165 1216 1202 2170 2163
subst 2152 1216 2153 2164 2171
subst 2152 2153 2149 2158 2172
= 436 2160
spec 66 137 1174
spec 2174 17 2175
subst 2144 156 744 2176 2146
subst 2151 1202 2149 2173 2177
subst 2150 1193 2149 2178 2146
* 433 2148
= 2180 1
* 122 1350
= 2182 316
spec 2174 122 2175
refl 1248
law 2185
subst 2183 594 2148 2184 2186
* 744 122
* 1123 1
* 122 436
= 2189 2190
spec 1231 137 1232
spec 2191 122 2192
* 2142 137
= 2194 1217
refl 1261
law 2196
subst 2195 156 744 2176 2197
= 1 2194
* 2142 1
* 433 316
= 2200 2201
* 1621 1
* 725 59
= 2203 2204
all 2205
spec 86 137 1174
spec 2206 17 2207
spec 2202 122 2208
subst 2199 1261 1245 2209 2197
subst 2181 1261 2188 2198 2210
subst 2181 2188 1248 2193 2211
subst 2181 1248 2149 2187 2212
= 1341 436
refl 1190
law 2215
subst 2214 536 749 1250 2216
subst 2141 1245 2149 2213 2217
subst 2141 2149 1193 2179 2218
subst 2141 1193 1123 2147 2219
subst 2140 1190 1123 2220 2216
subst 429 1123 1190 2221 1174
mp 1345 2139 2222
mp 507 1340 2223
intro 2224
intro 2225
gen 2226
mp 1167 1314 2227
intro 2228
mp 1170 1188 2229
intro 2230
mp 1173 1174 2231
= 70 1134
imp 2233 89
all 2234
imp 2235 89
* 433 965
= 59 2237
imp 2238 89
all 2239
imp 2240 89
imp 2241 368
imp 1047 2242
all 2243
imp 2244 89
imp 2236 2245
imp 2246 89
imp 2247 89
imp 1323 2248
imp 2249 89
* 5 1002
= 889 2251
imp 2252 89
all 2253
imp 2254 89
* 5 1134
= 889 2256
imp 2257 89
all 2258
imp 2259 89
* 17 1043
= 59 2261
imp 2262 89
all 2263
imp 2264 89
* 17 2237
= 59 2266
imp 2267 89
all 2268
imp 2269 89
imp 2270 753
imp 2265 2271
all 2272
imp 2273 89
imp 2260 2274
imp 2275 89
imp 2276 89
imp 2255 2277
imp 2278 89
imp 2250 2279
= 70 2237
imp 2281 89
all 2282
imp 2283 89
* 725 984
= 59 2285
imp 2286 89
all 2287
imp 2288 89
imp 2289 368
imp 1405 2290
all 2291
imp 2292 89
imp 2284 2293
imp 2294 89
imp 2295 89
imp 1400 2296
imp 2297 89
* 5 1043
= 889 2299
imp 2300 89
all 2301
imp 2302 89
* 5 2237
= 889 2304
imp 2305 89
all 2306
imp 2307 89
* 17 1401
= 59 2309
imp 2310 89
all 2311
imp 2312 89
* 17 2285
= 59 2314
imp 2315 89
all 2316
imp 2317 89
imp 2318 753
imp 2313 2319
all 2320
imp 2321 89
imp 2308 2322
imp 2323 89
imp 2324 89
imp 2303 2325
imp 2326 89
imp 2298 2327
all 2328
= 70 1401
imp 2330 89
all 2331
imp 2332 89
imp 1039 879
all 2334
imp 2335 89
imp 878 2336
imp 2337 89
imp 2338 89
imp 2333 2339
imp 2340 89
* 5 1401
= 889 2342
imp 2343 89
all 2344
imp 2345 89
* 17 1035
= 59 2347
imp 2348 89
all 2349
imp 2350 89
imp 2351 754
all 2352
imp 2353 89
imp 899 2354
imp 2355 89
imp 2356 89
imp 2346 2357
imp 2358 89
imp 2341 2359
all 2360
all 2361
spec 910 966 1174
spec 2362 744 2363
spec 2329 1 2364
spec 2280 122 2365
mp 1173 2366 2231
mp 1152 2232 2367
intro 2368
intro 2369
intro 2370
intro 2371
intro 2372
intro 2373
intro 2374
intro 2375
intro 2376
intro 2377
intro 2378
intro 2379
gen 2380
gen 2381
gen 2382
gen 2383
gen 2384
gen 2385
gen 2386
gen 2387
gen 2388
gen 2389
gen 2390
gen 2391
intro 2392
spec 1562 1 1174
* 1043 122
= 59 2395
imp 2396 89
all 2397
imp 2398 89
imp 2399 1047
imp 1047 2399
imp 2401 89
imp 2400 2402
imp 249 1048
all 2404
* 1401 137
= 59 2406
imp 2407 89
all 2408
imp 2409 89
imp 2410 1405
imp 1405 2410
imp 2412 89
imp 2411 2413
imp 2414 89
imp 2405 2415
* 1035 17
= 59 2417
imp 2418 89
all 2419
imp 2420 89
imp 2421 1039
imp 1039 2421
imp 2423 89
imp 2422 2424
imp 2425 89
imp 799 2426
all 2427
spec 811 1002 1174
spec 2428 17 2429
spec 2416 1 2430
imp 368 813
all 2432
imp 826 768
imp 878 2434
spec 829 5 1410
spec 2435 17 2436
mp 249 2437 1174
imp 372 797
all 2439
imp 1429 2405
spec 833 17 1174
spec 2441 5 2442
= 158 137
= 536 433
= 469 725
imp 2446 89
all 2447
imp 2448 89
= 469 433
imp 2450 89
all 2451
imp 2452 89
imp 729 507
imp 1384 2454
all 2455
imp 2456 89
imp 2453 2457
imp 2458 89
imp 2459 89
imp 2449 2460
imp 2461 89
imp 2450 1429
imp 1454 2463
imp 1458 2464
imp 1479 2465
= 434 965
imp 1463 768
imp 2467 2468
imp 1560 2469
imp 1556 2470
all 2471
= 316 984
imp 2473 89
all 2474
imp 2475 89
imp 1528 372
imp 1593 2477
all 2478
imp 2479 89
imp 2476 2480
imp 2481 89
imp 2482 89
imp 1666 2483
imp 2484 89
= 69 984
= 70 965
imp 2487 768
imp 2486 2488
imp 315 2489
imp 2485 2490
all 2491
all 2492
imp 1653 730
all 2494
imp 2495 89
imp 724 2496
imp 2497 89
imp 2498 89
imp 1662 2499
imp 2500 89
imp 1676 924
imp 315 2502
imp 2501 2503
all 2504
all 2505
all 2506
spec 931 433 1174
spec 2507 137 2508
spec 2493 122 2509
spec 2472 17 2510
spec 2466 5 2511
mp 2462 2512 1174
mp 653 2513 1174
mp 2445 2514 1174
mp 2444 2515 1174
mp 2440 2443 2516
mp 2433 2438 2517
mp 815 2431 2518
mp 2400 1174 1174
intro 2520
intro 2521
mp 2403 2519 2522
intro 2523
dne 2524
* 1001 17
+ 1580 2526
+ 2527 725
* 1023 5
* 984 17
+ 2529 2530
+ 2531 965
= 2528 2532
* 965 725
= 2534 0
* 1532 122
= 59 2536
imp 2537 89
all 2538
imp 2539 89
imp 1160 2410
imp 2540 2541
imp 1501 2542
imp 986 2543
imp 1025 2544
imp 1503 2545
+ 1639 1511
+ 2547 984
+ 1577 1515
+ 2549 1001
= 2548 2550
* 1485 17
= 59 2552
imp 2553 89
all 2554
imp 2555 89
* 1035 433
= 59 2557
imp 2558 89
all 2559
imp 2560 89
imp 1047 2561
imp 2556 2562
imp 2551 2563
imp 1509 2564
imp 1507 2565
imp 1505 2566
all 2567
+ 1695 1493
+ 2569 1001
+ 1639 1497
+ 2571 1023
= 2570 2572
* 1520 17
= 59 2574
imp 2575 89
all 2576
imp 2577 89
imp 1405 2540
imp 2578 2579
imp 2573 2580
imp 1025 2581
imp 1503 2582
imp 1575 2583
all 2584
all 2585
* 1034 122
= 2587 0
* 1484 17
+ 1746 2589
+ 2590 122
+ 2569 1034
= 2591 2592
* 1585 17
= 59 2594
imp 2595 89
all 2596
imp 2597 89
+ 1033 137
= 59 2599
imp 2600 89
all 2601
imp 2602 89
* 1485 122
= 59 2604
imp 2605 89
all 2606
imp 2607 89
imp 2603 2608
imp 2598 2609
imp 2593 2610
imp 2588 2611
imp 1505 2612
imp 1637 2613
all 2614
all 2615
all 2616
* 1483 17
+ 1782 2618
+ 2619 122
+ 2590 137
= 2620 2621
* 1645 17
= 59 2623
imp 2624 89
all 2625
imp 2626 89
* 1520 122
= 59 2628
imp 2629 89
all 2630
imp 2631 89
imp 964 2632
imp 2627 2633
imp 2622 2634
imp 954 2635
imp 1575 2636
imp 1693 2637
all 2638
all 2639
all 2640
all 2641
* 1519 433
= 2643 0
* 1519 17
+ 1822 2645
+ 2646 122
+ 1782 992
+ 2648 137
= 2647 2649
* 1701 17
= 59 2651
imp 2652 89
all 2653
imp 2654 89
+ 1584 725
* 2656 122
= 59 2657
imp 2658 89
all 2659
imp 2660 89
imp 964 2661
imp 2655 2662
imp 2650 2663
imp 954 2664
imp 2644 2665
imp 1744 2666
all 2667
all 2668
all 2669
all 2670
all 2671
+ 1854 988
+ 2673 122
+ 1822 992
+ 2675 137
= 2674 2676
* 1752 17
= 59 2678
imp 2679 89
all 2680
imp 2681 89
imp 2682 1079
imp 2677 2683
imp 954 2684
imp 953 2685
imp 1778 2686
all 2687
all 2688
all 2689
all 2690
all 2691
all 2692
* 1751 965
= 2694 0
* 1751 5
+ 2696 988
+ 2697 122
= 2698 994
+ 1787 984
* 2700 17
= 59 2701
imp 2702 89
all 2703
imp 2704 89
imp 2705 1079
imp 2699 2706
imp 954 2707
imp 953 2708
imp 2695 2709
all 2710
all 2711
all 2712
all 2713
all 2714
all 2715
all 2716
spec 1092 1034 1174
spec 2717 1023 2718
spec 2693 1001 2719
spec 2672 984 2720
spec 2642 965 2721
spec 2617 725 2722
spec 2586 17 2723
spec 2568 5 2724
spec 2546 1 2725
mp 1507 2726 1174
mp 1509 2727 1174
mp 2535 2728 1174
mp 2533 2729 1174
* 1401 5
= 2347 1
* 5 1023
* 5 1034
+ 2733 2734
= 1 2417
= 2417 1
+ 1023 1034
* 2738 5
+ 1034 1033
* 2740 17
= 2741 1
+ 2529 1580
+ 1497 1493
= 2744 1
+ 2733 1580
* 17 1034
+ 2747 1493
+ 2747 1
= 2748 2749
* 1 1033
= 1514 2751
spec 66 1034 1174
spec 2752 5 2753
refl 2746
law 2755
subst 2750 1580 2734 2754 2756
+ 1 1493
= 2744 2758
* 1034 1
* 1 1034
= 2760 2761
spec 66 1023 1174
spec 2762 5 2763
refl 2743
law 2765
subst 2759 2529 2733 2764 2766
subst 2745 2746 2735 2757 2767
* 2740 1
+ 2760 1514
= 2769 2770
+ 1033 5
* 2772 1
+ 1514 59
= 2773 2774
all 2775
spec 80 1023 1174
spec 2776 1034 2777
spec 2771 5 2778
subst 2742 2743 2735 2768 2779
* 1 17
= 2417 2781
+ 1033 1
+ 1 1033
= 2783 2784
spec 15 1034 1174
spec 2785 1023 2786
refl 2731
law 2788
subst 2782 1401 2738 2787 2789
subst 2737 2739 2735 2780 2790
subst 2736 2731 2735 2791 2789
* 5 2738
+ 1034 1
* 17 2794
+ 2747 70
= 2795 2796
* 122 8
+ 158 316
= 2798 2799
all 2800
spec 74 5 1174
spec 2801 1023 2802
spec 2797 1034 2803
= 2347 70
refl 2342
law 2806
subst 2805 1401 2738 2787 2807
subst 2732 2793 2735 2804 2808
subst 2732 2735 2731 2792 2809
= 70 158
imp 2811 89
all 2812
imp 2813 89
imp 878 2814
spec 794 5 1297
spec 2815 1401 2816
mp 249 2817 1174
subst 429 2342 2731 2810 2818
mp 2421 2730 2819
mp 1055 2820 1174
mp 2399 2525 2821
mp 1047 2394 2822
= 1 156
refl 158
law 2825
subst 2824 158 895 1240 2826
spec 2815 122 2816
mp 249 2828 1174
subst 429 895 158 2827 2829
subst 429 158 137 1174 2830
mp 507 2823 2831
intro 2832
intro 2833
gen 2834
intro 2835
intro 2836
intro 2837
intro 2838
intro 2839
intro 2840
intro 2841
intro 2842
intro 2843
intro 2844
gen 2845
gen 2846
gen 2847
gen 2848
gen 2849
gen 2850
gen 2851
gen 2852
gen 2853
gen 2854
gen 2855
mp 1116 2393 2856
intro 2857
+ 988 992
+ 725 433
* 2860 17
* 725 122
+ 1434 2862
= 2863 1
* 17 725
+ 739 2865
= 1 996
= 996 1
+ 433 725
* 2869 17
+ 725 965
* 2871 122
= 2872 1
+ 992 988
+ 2862 1434
= 2875 1
+ 739 988
* 122 725
+ 2878 1434
+ 2878 1
= 2879 2880
* 1 965
= 1599 2882
spec 66 725 1174
spec 2883 17 2884
refl 2877
law 2886
subst 2881 988 2865 2885 2887
+ 1 1434
= 2875 2889
* 1 725
= 1539 2891
spec 66 433 1174
spec 2892 17 2893
refl 2874
law 2895
subst 2890 992 739 2894 2896
subst 2876 2877 2866 2888 2897
* 2871 1
+ 1539 1599
= 2899 2900
+ 965 5
* 2902 1
+ 1599 59
= 2903 2904
all 2905
spec 80 433 1174
spec 2906 725 2907
spec 2901 17 2908
subst 2873 2874 2866 2898 2909
= 996 1219
+ 965 1
+ 1 965
= 2912 2913
spec 15 725 1174
spec 2914 433 2915
refl 2861
law 2917
subst 2911 2860 2869 2916 2918
subst 2868 2870 2866 2910 2919
subst 2867 2861 2866 2920 2918
+ 2865 739
* 122 965
+ 2923 1
+ 1 2923
= 2924 2925
spec 15 2865 1174
spec 2926 739 2927
+ 2865 992
+ 2923 2862
= 2930 2924
refl 2929
law 2932
subst 2931 992 739 2894 2933
+ 1 2862
= 2863 2935
refl 2859
law 2937
subst 2936 988 2865 2885 2938
subst 2864 2929 2922 2934 2939
subst 2864 2922 2866 2928 2940
subst 2864 2866 2861 2921 2941
+ 2526 2530
= 59 2943
imp 2944 89
all 2945
imp 2946 89
+ 988 987
+ 2948 122
+ 992 991
+ 2950 137
= 2949 2951
* 987 991
= 2953 0
* 988 992
= 2955 0
* 1434 2862
= 2957 0
* 2526 2530
= 2959 0
= 1350 0
+ 1434 2526
+ 2962 137
+ 2862 2530
+ 2964 433
= 2963 2965
+ 1494 1498
= 59 2967
imp 2968 89
all 2969
imp 2970 89
= 59 2860
imp 2972 89
all 2973
imp 2974 89
* 984 137
* 965 137
+ 2976 2977
= 59 2978
imp 2979 89
all 2980
imp 2981 89
imp 2975 2982
imp 2971 2983
imp 2966 2984
imp 2961 2985
imp 2960 2986
imp 2958 2987
* 2976 2977
= 2989 0
* 1494 1498
= 2991 0
= 1621 0
+ 2976 1494
+ 2994 5
+ 2977 1498
+ 2996 725
= 2995 2997
+ 1511 1515
= 59 2999
imp 3000 89
all 3001
imp 3002 89
+ 965 17
= 59 3004
imp 3005 89
all 3006
imp 3007 89
* 1001 433
* 984 433
+ 3009 3010
= 59 3011
imp 3012 89
all 3013
imp 3014 89
imp 3008 3015
imp 3003 3016
imp 2998 3017
imp 2993 3018
imp 2992 3019
imp 2990 3020
all 3021
* 3009 3010
= 3023 0
* 1511 1515
= 3025 0
+ 3009 1511
+ 3027 5
+ 3010 1515
+ 3029 17
= 3028 3030
* 1033 433
* 1034 433
+ 3032 3033
= 59 3034
imp 3035 89
all 3036
imp 3037 89
* 1023 725
* 1001 725
+ 3039 3040
= 59 3041
imp 3042 89
all 3043
imp 3044 89
imp 943 3045
imp 3038 3046
imp 3031 3047
imp 938 3048
imp 3026 3049
imp 3024 3050
all 3051
all 3052
* 3039 3040
= 3054 0
* 3032 122
= 3056 0
+ 3039 3032
+ 3058 5
+ 3040 122
+ 3060 17
= 3059 3061
* 1484 725
+ 3063 137
= 59 3064
imp 3065 89
all 3066
imp 3067 89
* 1034 965
* 1023 965
+ 3069 3070
= 59 3071
imp 3072 89
all 3073
imp 3074 89
imp 943 3075
imp 3068 3076
imp 3062 3077
imp 938 3078
imp 3057 3079
imp 3055 3080
all 3081
all 3082
all 3083
* 3069 3070
= 3085 0
+ 3069 137
+ 3087 5
+ 3070 122
+ 3089 17
= 3088 3090
* 1033 984
* 1034 984
+ 3092 3093
= 59 3094
imp 3095 89
all 3096
imp 3097 89
imp 943 3098
imp 964 3099
imp 3091 3100
imp 938 3101
imp 954 3102
imp 3086 3103
all 3104
all 3105
all 3106
all 3107
* 3092 433
= 3109 0
+ 3092 137
+ 3111 5
= 3112 958
* 1484 1001
+ 3114 725
= 59 3115
imp 3116 89
all 3117
imp 3118 89
imp 943 3119
imp 964 3120
imp 3113 3121
imp 938 3122
imp 954 3123
imp 3110 3124
all 3125
all 3126
all 3127
all 3128
all 3129
spec 982 988 1174
spec 3130 992 3131
spec 3108 987 3132
spec 3084 991 3133
spec 3053 137 3134
spec 3022 122 3135
spec 2988 1 3136
= 2957 1
* 17 17
* 952 3139
* 122 122
* 2534 3141
= 3142 1
* 0 3139
spec 49 3139 1174
* 1 3141
= 3142 3146
refl 3140
law 3148
subst 3147 952 0 1174 3149
subst 3143 3144 0 3145 3150
* 433 725
* 17 3152
* 17 3153
= 1 3142
* 3152 3139
* 725 965
* 3157 3141
= 3158 1
* 17 2865
* 433 3160
* 122 2923
* 725 3162
= 3163 1
* 433 2865
* 17 3165
* 725 2923
* 122 3167
= 3168 316
= 3167 1
* 739 725
* 2878 1
* 122 1539
= 3172 3173
spec 1231 433 1232
spec 3174 725 3175
* 992 725
* 2862 965
= 3178 2882
refl 3177
law 3180
subst 3179 992 739 2894 3181
= 1 3178
* 2862 1
* 725 316
= 3184 3185
* 991 1
* 965 59
= 3187 3188
all 3189
spec 86 433 1174
spec 3190 17 3191
spec 3186 725 3192
subst 3183 3177 3165 3193 3181
subst 3170 3177 3171 3182 3194
subst 3170 3171 3153 3176 3195
refl 3166
law 3197
subst 3169 3165 3153 3196 3198
* 739 2865
spec 3174 2865 3175
* 992 2865
* 2862 2923
* 1 2923
= 3203 3204
refl 3202
law 3206
subst 3205 992 739 2894 3207
= 1 3203
spec 3186 2865 3192
subst 3209 3202 3161 3210 3207
subst 3164 3202 3200 3208 3211
subst 3164 3200 3166 3201 3212
subst 3164 3166 3154 3199 3213
* 725 3139
* 433 3215
* 965 3141
* 725 3217
= 3218 1539
= 3217 1
* 17 988
* 122 1434
= 3222 316
refl 3221
law 3224
subst 3223 988 2865 2885 3225
* 2865 17
* 2923 1
* 122 1599
= 3228 3229
spec 1231 725 1232
spec 3230 17 3231
* 988 17
* 1434 122
= 3234 1219
refl 3233
law 3236
subst 3235 988 2865 2885 3237
= 1 3234
* 1434 1
* 965 316
= 3240 3241
* 987 1
* 984 59
= 3243 3244
all 3245
spec 86 725 1174
spec 3246 17 3247
spec 3242 17 3248
subst 3239 3233 3215 3249 3237
subst 3220 3233 3227 3238 3250
subst 3220 3227 3221 3232 3251
subst 3220 3221 3160 3226 3252
refl 3216
law 3254
subst 3219 3215 3160 3253 3255
* 3157 1
* 725 1599
= 3257 3258
spec 3190 725 3191
spec 3259 3139 3260
subst 3159 3216 3161 3256 3261
subst 3159 3161 3154 3214 3262
spec 2883 433 2884
subst 3147 952 3152 3264 3149
subst 3143 3156 3154 3263 3265
subst 3155 3140 3154 3266 3149
* 2865 739
* 2923 2878
= 3269 1
* 725 739
* 17 3271
* 965 2878
* 122 3273
= 3274 316
= 3273 1
* 17 952
* 122 2534
= 3278 316
refl 3277
law 3280
subst 3279 952 3152 3264 3281
* 2865 433
spec 3230 433 3231
* 988 433
* 1434 725
= 3286 2891
refl 3285
law 3288
subst 3287 988 2865 2885 3289
= 1 3286
spec 3242 433 3248
subst 3291 3285 3271 3292 3289
subst 3276 3285 3283 3290 3293
subst 3276 3283 3277 3284 3294
subst 3276 3277 3153 3282 3295
refl 3272
law 3297
subst 3275 3271 3153 3296 3298
spec 3230 739 3231
subst 3270 3272 3154 3299 3300
* 2865 992
* 2923 2862
= 3303 3228
refl 3302
law 3305
subst 3304 992 739 2894 3306
* 1 2862
= 2957 3308
refl 2955
law 3310
subst 3309 988 2865 2885 3311
subst 3138 3302 3268 3307 3312
subst 3138 3268 3154 3301 3313
subst 3138 3154 3140 3267 3314
subst 3138 3140 0 3151 3315
mp 2956 3137 3316
= 2959 1
* 5 5
* 985 3319
* 1508 3139
= 3321 1
* 0 3319
spec 49 3319 1174
* 1 3139
= 3321 3325
refl 3320
law 3327
subst 3326 985 0 1174 3328
subst 3322 3323 0 3324 3329
* 965 984
* 5 3331
* 5 3332
= 1 3321
* 3331 3319
* 984 1001
* 3336 3139
= 3337 1
* 5 984
* 5 3339
* 965 3340
* 17 1001
* 17 3342
* 984 3343
= 3344 1
* 965 3339
* 5 3346
* 984 3342
* 17 3348
= 3349 70
= 3348 1
* 5 965
* 3352 984
* 17 984
* 3354 1
* 984 1
* 17 3356
= 3355 3357
spec 1211 965 1212
spec 3358 984 3359
* 991 984
* 2530 1001
* 1 1001
= 3362 3363
* 1 984
= 3356 3365
spec 66 965 1174
spec 3366 5 3367
refl 3361
law 3369
subst 3364 991 3352 3368 3370
= 1 3362
* 2530 1
* 984 70
= 3373 3374
* 1001 5
* 3376 1
* 1001 59
= 3377 3378
all 3379
spec 86 965 1174
spec 3380 5 3381
spec 3375 984 3382
subst 3372 3361 3346 3383 3370
subst 3351 3361 3353 3371 3384
subst 3351 3353 3332 3360 3385
refl 3347
law 3387
subst 3350 3346 3332 3386 3388
* 3352 3339
spec 3358 3339 3359
* 991 3339
* 2530 3342
* 1 3342
= 3393 3394
refl 3392
law 3396
subst 3395 991 3352 3368 3397
= 1 3393
spec 3375 3339 3382
subst 3399 3392 3341 3400 3397
subst 3345 3392 3390 3398 3401
subst 3345 3390 3347 3391 3402
subst 3345 3347 3333 3389 3403
* 984 3319
* 965 3405
* 1001 3139
* 984 3407
= 3408 3356
= 3407 1
* 5 987
* 17 2526
= 3412 70
= 1029 3363
spec 66 984 1174
spec 3414 5 3415
refl 3411
law 3417
subst 3413 987 3339 3416 3418
* 3339 5
* 3342 1
* 17 1029
= 3421 3422
spec 1211 984 1212
spec 3423 5 3424
* 987 5
* 2526 17
= 3427 2781
refl 3426
law 3429
subst 3428 987 3339 3416 3430
= 1 3427
* 2526 1
* 1001 70
= 3433 3434
* 2529 1
* 1023 59
= 3436 3437
all 3438
spec 86 984 1174
spec 3439 5 3440
spec 3435 5 3441
subst 3432 3426 3405 3442 3430
subst 3410 3426 3420 3431 3443
subst 3410 3420 3411 3425 3444
subst 3410 3411 3340 3419 3445
refl 3406
law 3447
subst 3409 3405 3340 3446 3448
* 3336 1
* 984 1029
= 3450 3451
spec 3380 984 3381
spec 3452 3319 3453
subst 3338 3406 3341 3449 3454
subst 3338 3341 3333 3404 3455
spec 3414 965 3415
subst 3326 985 3331 3457 3328
subst 3322 3335 3333 3456 3458
subst 3334 3320 3333 3459 3328
* 3339 3352
* 3342 3354
= 3462 1
* 984 3352
* 5 3464
* 1001 3354
* 17 3466
= 3467 70
= 3466 1
* 5 985
* 17 1508
= 3471 70
refl 3470
law 3473
subst 3472 985 3331 3457 3474
* 3339 965
spec 3423 965 3424
* 987 965
* 2526 984
= 3479 3365
refl 3478
law 3481
subst 3480 987 3339 3416 3482
= 1 3479
spec 3435 965 3441
subst 3484 3478 3464 3485 3482
subst 3469 3478 3476 3483 3486
subst 3469 3476 3470 3477 3487
subst 3469 3470 3332 3475 3488
refl 3465
law 3490
subst 3468 3464 3332 3489 3491
spec 3423 3352 3424
subst 3463 3465 3333 3492 3493
* 3339 991
* 3342 2530
= 3496 3421
refl 3495
law 3498
subst 3497 991 3352 3368 3499
* 1 2530
= 2959 3501
refl 2953
law 3503
subst 3502 987 3339 3416 3504
subst 3318 3495 3461 3500 3505
subst 3318 3461 3333 3494 3506
subst 3318 3333 3320 3460 3507
subst 3318 3320 0 3330 3508
mp 2954 3317 3509
mp 954 3510 1174
= 2963 1
+ 2526 1434
+ 3513 137
= 3514 1
+ 2530 2862
+ 3516 433
= 3517 1
+ 739 137
+ 3352 3519
= 1 2965
= 2965 1
+ 3352 739
+ 3523 137
+ 3354 2878
+ 3525 1
+ 3354 2880
= 3526 3527
* 122 1001
+ 3529 5
+ 3530 1
+ 3529 8
= 3531 3532
all 3533
spec 23 3352 1174
spec 3534 739 3535
spec 3528 137 3536
+ 1 433
= 2965 3538
= 2964 1
+ 739 3352
+ 1 2878
= 2880 3542
spec 15 739 1174
spec 3543 3352 3544
+ 739 991
+ 2878 2530
= 3547 2880
refl 3546
law 3549
subst 3548 991 3352 3368 3550
+ 1 2530
= 2964 3552
refl 2950
law 3554
subst 3553 992 739 2894 3555
subst 3540 3546 3541 3551 3556
subst 3540 3541 3523 3545 3557
refl 2951
law 3559
subst 3539 2950 3523 3558 3560
subst 3522 3524 3520 3537 3561
subst 3521 2951 3520 3562 3560
= 3517 3538
= 3516 1
+ 3352 992
+ 3354 2862
+ 3354 1
= 3567 3568
refl 3566
law 3570
subst 3569 992 739 2894 3571
= 3516 2935
refl 993
law 3574
subst 3573 991 3352 3368 3575
subst 3565 3566 3523 3572 3576
refl 994
law 3578
subst 3564 993 3523 3577 3579
subst 3518 3524 3520 3537 3580
subst 3518 3520 2951 3563 3581
subst 3515 994 2951 3582 1174
+ 2865 122
+ 3339 3584
= 1 3514
+ 3339 2865
+ 3587 122
+ 3342 2923
+ 3589 1
+ 3342 2924
= 3590 3591
* 122 1023
+ 3593 5
+ 3594 1
+ 3593 8
= 3595 3596
all 3597
spec 23 3339 1174
spec 3598 2865 3599
spec 3592 122 3600
+ 1 137
= 3514 3602
= 3513 1
+ 3339 988
+ 3342 1434
+ 3342 1
= 3606 3607
refl 3605
law 3609
subst 3608 988 2865 2885 3610
= 3513 2889
refl 989
law 3613
subst 3612 987 3339 3416 3614
subst 3604 3605 3587 3611 3615
refl 990
law 3617
subst 3603 989 3587 3616 3618
subst 3515 3588 3585 3601 3619
subst 3586 990 3585 3620 3618
= 2963 3602
= 2962 1
+ 2865 3339
spec 2926 3339 2927
+ 2865 987
+ 2923 2526
= 3627 2924
refl 3626
law 3629
subst 3628 987 3339 3416 3630
+ 1 2526
= 2962 3632
refl 2948
law 3634
subst 3633 988 2865 2885 3635
subst 3623 3626 3624 3631 3636
subst 3623 3624 3587 3625 3637
refl 2949
law 3639
subst 3622 2948 3587 3638 3640
subst 3512 3588 3585 3601 3641
subst 3512 3585 990 3621 3642
subst 3512 990 2951 3583 3643
mp 2952 3511 3644
* 1051 5
+ 987 991
= 1003 1
+ 3352 3339
= 1 2943
= 2943 1
+ 3339 3352
+ 1 3342
= 3607 3653
spec 15 3339 1174
spec 3654 3352 3655
+ 3339 991
+ 3342 2530
= 3658 3607
refl 3657
law 3660
subst 3659 991 3352 3368 3661
= 2943 3552
refl 3647
law 3664
subst 3663 987 3339 3416 3665
subst 3651 3657 3652 3662 3666
subst 3651 3652 3649 3656 3667
subst 3650 3647 3649 3668 3665
+ 965 984
* 3670 5
+ 984 1001
* 3672 17
= 3673 1
+ 991 987
+ 2530 2526
= 3676 1
+ 3352 987
+ 3354 2526
= 3679 3568
refl 3678
law 3681
subst 3680 987 3339 3416 3682
= 3676 3632
refl 3675
law 3685
subst 3684 991 3352 3368 3686
subst 3677 3678 3649 3683 3687
* 3672 1
+ 3356 1029
= 3689 3690
+ 1001 5
* 3692 1
+ 1029 59
= 3693 3694
all 3695
spec 80 965 1174
spec 3696 984 3697
spec 3691 5 3698
subst 3674 3675 3649 3688 3699
= 1003 2781
+ 1001 1
+ 1 1001
= 3702 3703
spec 15 984 1174
spec 3704 965 3705
refl 3646
law 3707
subst 3701 1051 3670 3706 3708
subst 3648 3671 3649 3700 3709
subst 3648 3649 3647 3669 3710
subst 429 3646 3647 3711 1174
mp 2947 3645 3712
mp 964 3713 1174
subst 429 2859 2861 2942 3714
intro 3715
intro 3716
intro 3717
intro 3718
intro 3719
intro 3720
gen 3721
gen 3722
gen 3723
gen 3724
gen 3725
gen 3726
gen 3727
gen 3728
gen 3729
mp 1093 2858 3730
intro 3731
imp 1536 1480
spec 3733 1 1174
imp 2540 1536
imp 1536 2540
imp 3736 89
imp 3735 3737
imp 3738 89
imp 815 3739
imp 2556 1489
imp 1489 2556
imp 3742 89
imp 3741 3743
imp 3744 89
imp 799 3745
all 3746
spec 811 1401 1174
spec 3747 5 3748
spec 3740 1 3749
imp 1429 768
imp 874 3751
spec 829 17 1410
spec 3752 5 3753
mp 368 3754 1174
mp 2440 3755 2516
mp 799 3750 3756
mp 2422 1174 1174
intro 3758
intro 3759
mp 2425 3757 3760
intro 3761
dne 3762
imp 1160 2540
imp 2410 3764
imp 1501 3765
imp 986 3766
imp 1025 3767
imp 1503 3768
imp 1047 2556
imp 2561 3770
imp 2551 3771
imp 1509 3772
imp 1507 3773
imp 1505 3774
all 3775
imp 1405 2578
imp 2540 3777
imp 2573 3778
imp 1025 3779
imp 1503 3780
imp 1575 3781
all 3782
all 3783
imp 2603 2598
imp 2608 3785
imp 2593 3786
imp 2588 3787
imp 1505 3788
imp 1637 3789
all 3790
all 3791
all 3792
imp 964 2627
imp 2632 3794
imp 2622 3795
imp 954 3796
imp 1575 3797
imp 1693 3798
all 3799
all 3800
all 3801
all 3802
imp 964 2655
imp 2661 3804
imp 2650 3805
imp 954 3806
imp 2644 3807
imp 1744 3808
all 3809
all 3810
all 3811
all 3812
all 3813
imp 964 2682
imp 1000 3815
imp 2677 3816
imp 954 3817
imp 953 3818
imp 1778 3819
all 3820
all 3821
all 3822
all 3823
all 3824
all 3825
imp 964 2705
imp 1000 3827
imp 2699 3828
imp 954 3829
imp 953 3830
imp 2695 3831
all 3832
all 3833
all 3834
all 3835
all 3836
all 3837
all 3838
spec 1021 1034 1174
spec 3839 1023 3840
spec 3826 1001 3841
spec 3814 984 3842
spec 3803 965 3843
spec 3793 725 3844
spec 3784 17 3845
spec 3776 5 3846
spec 3769 1 3847
mp 1507 3848 1174
mp 1509 3849 1174
mp 2535 3850 1174
mp 2533 3851 1174
* 17 1002
* 122 1043
= 3854 1
+ 3354 3342
= 1 2395
= 2395 1
+ 1001 1023
* 3859 122
= 3860 1
+ 1498 1494
= 3862 1
+ 3529 1494
+ 3529 1
= 3864 3865
* 1 1023
= 1026 3867
spec 66 1001 1174
spec 3868 17 3869
refl 3679
law 3871
subst 3866 2526 3342 3870 3872
+ 1 1494
= 3862 3874
spec 3414 17 3415
refl 3676
law 3877
subst 3875 2530 3354 3876 3878
subst 3863 3679 3856 3873 3879
* 3859 1
+ 1029 1026
= 3881 3882
+ 1023 5
* 3884 1
+ 1026 59
= 3885 3886
all 3887
spec 80 984 1174
spec 3888 1001 3889
spec 3883 17 3890
subst 3861 3676 3856 3880 3891
= 2395 1219
+ 1023 1
+ 1 1023
= 3894 3895
spec 15 1001 1174
spec 3896 984 3897
refl 1003
law 3899
subst 3893 1002 3672 3898 3900
subst 3858 3673 3856 3892 3901
subst 3857 1003 3856 3902 3900
* 17 3672
* 122 3702
+ 3529 316
= 3905 3906
* 137 8
+ 467 469
= 3908 3909
all 3910
spec 74 17 1174
spec 3911 984 3912
spec 3907 1001 3913
= 3854 316
refl 3853
law 3916
subst 3915 1002 3672 3898 3917
subst 3855 3904 3856 3914 3918
subst 3855 3856 1003 3903 3919
= 70 467
imp 3921 89
all 3922
imp 3923 89
imp 874 3924
spec 794 17 1297
spec 3925 1002 3926
mp 368 3927 1174
subst 429 3853 1003 3920 3928
mp 2399 3852 3929
mp 1055 3930 1174
mp 2421 3763 3931
mp 1039 3734 3932
= 1 594
refl 536
law 3935
subst 3934 536 749 1250 3936
spec 3925 122 3926
mp 368 3938 1174
subst 429 749 536 3937 3939
subst 429 536 433 1174 3940
mp 729 3933 3941
intro 3942
intro 3943
gen 3944
intro 3945
intro 3946
intro 3947
intro 3948
intro 3949
intro 3950
intro 3951
intro 3952
intro 3953
intro 3954
gen 3955
gen 3956
gen 3957
gen 3958
gen 3959
gen 3960
gen 3961
gen 3962
gen 3963
gen 3964
gen 3965
mp 1078 3732 3966
intro 3967
= 1 1003
subst 3969 3646 3649 3710 3708
subst 3651 3649 3646 3970 3668
= 59 2863
imp 3972 89
all 3973
imp 3974 89
= 3514 3517
imp 2975 2971
imp 2982 3977
imp 3976 3978
imp 2961 3979
imp 2958 3980
imp 2960 3981
+ 1494 2976
+ 3983 5
+ 1498 2977
+ 3985 725
= 3984 3986
imp 3008 3003
imp 3015 3988
imp 3987 3989
imp 2993 3990
imp 2990 3991
imp 2992 3992
all 3993
+ 1511 3009
+ 3995 5
+ 1515 3010
+ 3997 17
= 3996 3998
imp 943 3038
imp 3045 4000
imp 3999 4001
imp 938 4002
imp 3024 4003
imp 3026 4004
all 4005
all 4006
* 3032 3033
= 4008 0
* 3039 122
= 4010 0
+ 3032 3039
+ 4012 5
+ 3033 122
+ 4014 17
= 4013 4015
= 59 3087
imp 4017 89
all 4018
imp 4019 89
* 1033 725
+ 3063 4021
= 59 4022
imp 4023 89
all 4024
imp 4025 89
imp 943 4026
imp 4020 4027
imp 4016 4028
imp 938 4029
imp 4011 4030
imp 4009 4031
all 4032
all 4033
all 4034
* 3063 4021
= 4036 0
+ 3064 5
+ 4021 122
+ 4039 17
= 4038 4040
* 1483 965
* 1484 965
+ 4042 4043
= 59 4044
imp 4045 89
all 4046
imp 4047 89
imp 943 4048
imp 964 4049
imp 4041 4050
imp 938 4051
imp 954 4052
imp 4037 4053
all 4054
all 4055
all 4056
all 4057
* 4042 433
= 4059 0
+ 4042 137
+ 4061 5
= 4062 958
* 1519 984
+ 4064 725
= 59 4065
imp 4066 89
all 4067
imp 4068 89
imp 943 4069
imp 964 4070
imp 4063 4071
imp 938 4072
imp 954 4073
imp 4060 4074
all 4075
all 4076
all 4077
all 4078
all 4079
spec 982 987 1174
spec 4080 991 4081
spec 4058 988 4082
spec 4035 992 4083
spec 4007 137 4084
spec 3994 122 4085
spec 3982 1 4086
mp 2954 4087 3509
mp 2956 4088 3316
mp 954 4089 1174
mp 995 4090 1174
= 1 2863
subst 4092 2859 2866 2941 2938
subst 2868 2866 2859 4093 2920
subst 429 2861 2859 4094 1174
mp 3975 4091 4095
mp 964 4096 1174
subst 429 3647 3646 3971 4097
intro 4098
intro 4099
intro 4100
intro 4101
intro 4102
intro 4103
gen 4104
gen 4105
gen 4106
gen 4107
gen 4108
gen 4109
gen 4110
gen 4111
gen 4112
mp 1022 3968 4113
intro 4114
= 725 0
imp 4116 89
= 433 0
+ 955 122
= 59 4119
imp 4120 89
all 4121
imp 4122 89
+ 965 433
+ 4124 17
= 59 4125
imp 4126 89
all 4127
imp 4128 89
imp 1677 89
all 4130
imp 4131 89
+ 984 5
= 70 4133
imp 4134 89
all 4135
imp 4136 89
imp 429 4137
imp 4132 4138
spec 869 1 1174
spec 868 725 4140
spec 4139 433 4141
= 59 4124
imp 4143 89
all 4144
imp 4145 89
imp 4137 4132
imp 429 4147
spec 415 1 1174
spec 414 725 4149
spec 4148 137 4150
imp 372 89
imp 507 4152
imp 507 89
imp 729 4154
imp 4155 89
imp 2975 4156
imp 2961 4157
imp 1384 944
imp 4159 89
imp 3008 4160
imp 2993 4161
all 4162
spec 950 137 1174
spec 4163 122 4164
spec 4158 1 4165
mp 954 4166 1174
mp 964 4167 1174
mp 507 1174 1174
intro 4169
intro 4170
mp 4153 4168 4171
intro 4172
dne 4173
mp 507 4151 4174
+ 984 725
+ 4176 5
= 70 4177
imp 4178 89
all 4179
imp 4180 89
= 70 4176
imp 4182 89
all 4183
imp 4184 89
imp 4181 4185
imp 429 4186
spec 414 955 4149
spec 4187 5 4188
= 536 0
+ 137 122
= 59 4191
imp 4192 89
all 4193
imp 4194 89
imp 368 89
imp 372 4196
imp 4197 89
imp 4195 4198
imp 4190 4199
= 467 0
+ 433 17
= 59 4202
imp 4203 89
all 4204
imp 4205 89
imp 507 944
imp 4207 89
imp 4206 4208
imp 4201 4209
all 4210
spec 950 17 1174
spec 4211 5 4212
spec 4200 1 4213
mp 938 4214 1174
mp 943 4215 1174
mp 249 1174 1174
intro 4217
intro 4218
mp 945 4216 4219
intro 4220
dne 4221
mp 249 4189 4222
mp 4129 4223 1174
mp 4146 4175 4224
mp 1384 4142 4225
mp 729 4226 1174
intro 4227
= 1 4125
refl 956
law 4230
subst 4229 956 958 1174 4231
subst 429 958 956 4232 1174
mp 4129 4228 4233
intro 4234
= 59 955
imp 4236 89
all 4237
imp 4238 89
= 70 4124
imp 4240 89
all 4241
imp 4242 89
+ 4124 5
= 70 4244
imp 4245 89
all 4246
imp 4247 89
imp 429 4248
imp 4243 4249
spec 868 957 4140
spec 4250 17 4251
imp 2487 89
all 4253
imp 4254 89
= 70 2902
imp 4256 89
all 4257
imp 4258 89
imp 429 4259
imp 4255 4260
spec 868 433 4140
spec 4261 122 4262
mp 729 4263 1174
mp 4153 4168 1308
intro 4265
dne 4266
mp 372 4264 4267
mp 4239 4252 4268
mp 368 1174 1174
intro 4270
intro 4271
mp 945 4216 4272
intro 4273
dne 4274
mp 368 4269 4275
mp 4123 4235 4276
intro 4277
= 1 725
refl 433
law 4280
subst 4279 433 0 1174 4281
spec 102 1 1174
subst 429 0 433 4282 4283
mp 729 4278 4284
intro 4285
= 1599 0
= 965 0
imp 4288 89
imp 4289 201
imp 4287 4290
spec 936 725 1174
spec 4291 433 4292
mp 953 4293 1174
mp 4117 4294 1174
mp 4118 4286 4295
mp 970 1174 4296
intro 4297
mp 1384 4142 1174
imp 4259 4255
imp 429 4300
spec 414 433 4149
spec 4301 122 4302
mp 372 4303 4267
imp 4248 4243
imp 429 4305
spec 414 957 4149
spec 4306 17 4307
mp 368 4308 4275
mp 4123 4309 1174
mp 4239 4304 4310
mp 729 4299 4311
intro 4312
subst 429 956 958 1174 1174
mp 4123 4313 4314
intro 4315
imp 429 4181
imp 4185 4317
spec 868 955 4140
spec 4318 5 4319
spec 4139 137 4141
mp 1384 4321 1174
mp 507 4322 4174
mp 4146 4320 4323
mp 249 4324 4222
mp 4129 4316 4325
intro 4326
= 1 965
refl 725
law 4329
subst 4328 725 0 1174 4330
subst 429 0 725 4331 4283
mp 1384 4327 4332
mp 970 1174 4333
intro 4334
mp 4117 4298 4335
intro 4336
dne 4337
intro 4338
intro 4339
intro 4340
intro 4341
intro 4342
intro 4343
gen 4344
gen 4345
gen 4346
gen 4347
gen 4348
gen 4349
gen 4350
mp 983 4115 4351
intro 4352
= 939 1
+ 17 0
add0 17
law 4356
= 939 123
refl 18
law 4359
subst 4358 5 0 1174 4360
subst 4354 4355 17 4357 4361
subst 429 18 17 4362 1174
mp 368 1174 4363
refl 5
law 4365
subst 335 5 0 1174 4366
subst 429 0 5 4367 4283
mp 249 4364 4368
intro 4369
intro 4370
= 316 0
imp 647 89
imp 4373 201
imp 4372 4374
spec 936 17 1174
spec 4375 5 4376
mp 938 4377 1174
mp 711 4378 1174
mp 334 4371 4379
mp 946 1174 4380
intro 4381
refl 17
law 4383
subst 310 17 0 1174 4384
subst 429 0 17 4385 4283
mp 368 1174 4386
+ 0 5
spec 3 5 1174
= 939 42
subst 4390 17 0 1174 4360
subst 4354 4388 5 4389 4391
subst 429 18 5 4392 1174
mp 249 4387 4393
intro 4394
mp 946 1174 4395
intro 4396
mp 711 4382 4397
intro 4398
dne 4399
intro 4400
intro 4401
gen 4402
gen 4403
gen 4404
mp 951 4353 4405
intro 4406
= 0 59
= 0 1
imp 4409 89
imp 264 4410
spec 199 0 1174
spec 4411 59 4412
= 260 158
imp 4414 89
all 4415
imp 4416 89
imp 264 4417
imp 315 4418
spec 864 5 1174
spec 4419 1 4420
= 0 5
imp 4422 89
= 2 17
imp 4424 89
all 4425
imp 4426 89
imp 4410 264
imp 112 4428
spec 220 0 1174
spec 4429 5 4430
spec 112 5 1174
mp 4427 4431 4432
refl 0
law 4434
subst 201 0 5 1174 4435
mp 334 1174 4436
intro 4437
mp 4423 4433 4438
mp 340 4421 4439
spec 4429 1 4430
spec 112 1 1174
mp 112 4441 4442
subst 201 0 1 1174 4435
mp 201 1174 4444
intro 4445
mp 4410 4443 4446
mp 264 4440 4447
mp 861 4413 4448
= 1 69
refl 59
law 4451
subst 4450 59 0 1174 4452
mp 4408 4449 4453
intro 4454
dne 4455
mp 201 1174 4456
intro 4457
mp 201 1174 1174
intro 4459
mp 202 4458 4460
intro 4461
dne 4462
intro 4463
intro 4464
gen 4465
gen 4466
mp 937 4407 4467
intro 4468
spec 856 1 1174
* 137 51
= 1117 4471
imp 4472 89
all 4473
imp 4474 89
= 137 0
imp 4476 89
* 992 1
= 4478 434
imp 4479 89
all 4480
imp 4481 89
imp 4482 429
imp 4477 4483
imp 4118 89
* 988 1
= 4486 1621
imp 4487 89
all 4488
imp 4489 89
imp 4490 429
imp 4485 4491
all 4492
spec 715 122 1174
spec 4493 1 4494
spec 4484 51 4495
= 0 122
spec 4411 122 4412
mp 653 4498 1174
= 1 137
refl 122
law 4501
subst 4500 122 0 1174 4502
mp 4497 4499 4503
intro 4504
mp 4373 4496 4505
= 4478 5
imp 4507 89
all 4508
imp 4509 89
* 122 51
= 1 4471
spec 53 122 1174
refl 4511
law 4514
subst 4512 4511 122 4513 4515
= 1117 433
imp 4517 89
all 4518
imp 4519 89
= 1117 725
imp 4521 89
all 4522
imp 4523 89
mp 2459 1174 1174
intro 4525
intro 4526
mp 2461 1174 4527
intro 4528
dne 4529
mp 2456 1174 1174
intro 4531
intro 4532
mp 2458 4530 4533
intro 4534
dne 4535
spec 2455 316 4536
imp 429 4482
imp 429 4490
all 4539
spec 709 122 1174
spec 4540 1 4541
spec 4538 17 4542
mp 368 4543 1174
subst 4510 536 433 1174 4544
mp 4524 4537 4545
spec 4538 5 4542
mp 249 4547 1174
subst 4510 158 137 1174 4548
mp 4520 4546 4549
subst 4510 122 4511 4516 4550
mp 4475 4506 4551
mp 776 4470 4552
intro 4553
intro 4554
gen 4555
intro 4556
intro 4557
intro 4558
intro 4559
gen 4560
gen 4561
gen 4562
gen 4563
gen 4564
mp 932 4469 4565
intro 4566
spec 2439 1 1174
imp 915 368
imp 368 915
imp 4570 89
imp 4569 4571
imp 249 1040
all 4573
imp 1354 372
imp 372 1354
imp 4576 89
imp 4575 4577
imp 4578 89
imp 4574 4579
imp 249 1480
all 4581
= 59 988
imp 4583 89
all 4584
imp 4585 89
imp 4586 249
imp 249 4586
imp 4588 89
imp 4587 4589
imp 4590 89
imp 4582 4591
all 4592
spec 823 122 1174
spec 4593 17 4594
spec 4580 1 4595
imp 368 1048
all 4597
spec 2435 122 2436
mp 249 4599 1174
imp 507 797
all 4601
imp 1427 4574
spec 833 122 1174
spec 4603 5 4604
mp 4602 4605 1174
mp 4598 4600 4606
mp 2405 4596 4607
mp 4569 1174 1174
intro 4609
intro 4610
mp 4572 4608 4611
intro 4612
dne 4613
mp 915 4614 1174
mp 368 4568 4615
mp 249 4616 1174
intro 4617
intro 4618
gen 4619
intro 4620
intro 4621
gen 4622
gen 4623
gen 4624
mp 922 4567 4625
intro 4626
= 1205 69
imp 4628 89
all 4629
imp 4630 89
imp 406 4631
spec 709 1 1174
spec 708 5 4633
spec 4632 122 4634
mp 874 1174 1174
intro 4636
intro 4637
mp 886 1174 4638
intro 4639
dne 4640
mp 874 4635 4641
mp 894 1174 4642
spec 4632 17 4634
mp 884 1174 1174
intro 4645
intro 4646
mp 886 1174 4647
intro 4648
dne 4649
mp 878 1174 1174
intro 4651
intro 4652
mp 883 4650 4653
intro 4654
dne 4655
mp 878 4644 4656
mp 899 1174 4657
= 59 2878
imp 4659 89
all 4660
imp 4661 89
= 59 2148
imp 4663 89
all 4664
imp 4665 89
imp 1156 4666
imp 4662 4667
imp 2462 4668
* 17 965
= 59 4670
imp 4671 89
all 4672
imp 4673 89
= 59 2865
imp 4675 89
all 4676
imp 4677 89
imp 4678 743
imp 4674 4679
imp 1479 4680
all 4681
= 316 965
imp 4683 89
all 4684
imp 4685 89
imp 1470 372
imp 1528 4687
all 4688
imp 4689 89
imp 4686 4690
imp 4691 89
imp 4692 89
imp 2476 4693
imp 4694 89
= 59 3354
imp 4696 89
all 4697
imp 4698 89
imp 4674 753
imp 4699 4700
imp 4695 4701
all 4702
all 4703
imp 1593 730
all 4705
imp 4706 89
imp 724 4707
imp 4708 89
imp 4709 89
imp 1666 4710
imp 4711 89
= 59 3342
imp 4713 89
all 4714
imp 4715 89
imp 4716 754
imp 4712 4717
all 4718
all 4719
all 4720
spec 760 137 1174
spec 4721 122 4722
spec 4704 17 4723
spec 4682 5 4724
spec 4669 1 4725
mp 738 4726 1174
mp 743 4727 1174
mp 748 4728 1174
intro 4729
intro 4730
gen 4731
mp 900 4658 4732
intro 4733
mp 903 4643 4734
intro 4735
intro 4736
gen 4737
gen 4738
gen 4739
gen 4740
mp 911 4627 4741
intro 4742
= 469 939
imp 4744 89
all 4745
imp 4746 89
= 469 17
imp 4748 89
all 4749
= 436 4191
imp 4751 89
all 4752
imp 4753 89
= 3908 939
spec 4752 8 1174
* 433 18
= 4757 1
+ 992 434
= 4759 1
= 435 138
refl 479
law 4762
subst 4761 469 17 1174 4763
+ 1 434
= 4759 4765
refl 3909
law 4767
subst 4766 467 122 1174 4768
subst 4760 479 939 4764 4769
* 433 25
+ 992 436
= 4771 4772
* 725 8
+ 1621 1539
= 4774 4775
all 4776
spec 74 137 1174
spec 4777 5 4778
spec 4773 1 4779
subst 4758 3909 939 4770 4780
mp 4755 4756 4781
intro 4782
mp 4754 1174 4783
intro 4784
gen 4785
mp 4750 1174 4786
intro 4787
dne 4788
mp 4747 1174 4789
intro 4790
gen 4791
mp 397 1174 4792
intro 4793
dne 4794
intro 4795
intro 4796
gen 4797
gen 4798
gen 4799
mp 870 4743 4800
intro 4801
* 51 51
+ 4803 1
= 4804 69
imp 4805 89
all 4806
imp 4807 89
= 260 4803
imp 4809 89
all 4810
imp 4811 89
= 4804 5
imp 4813 89
all 4814
imp 4815 89
imp 4816 264
imp 4812 4817
imp 118 264
imp 340 4819
all 4820
spec 135 51 1174
spec 4821 4803 4822
spec 4818 59 4823
= 51 4803
= 51 1
imp 4826 264
spec 120 51 1174
spec 4827 4803 4828
= 1 4803
spec 56 51 1174
refl 4803
law 4832
subst 4830 4803 51 4831 4833
mp 4825 4829 4834
mp 4812 4824 4835
= 4804 158
imp 4837 89
all 4838
imp 4839 89
imp 264 4840
imp 315 4841
* 51 17
+ 4843 1
= 4844 467
imp 4845 89
all 4846
imp 4847 89
imp 118 4848
imp 653 4849
all 4850
= 4844 158
imp 4852 89
all 4853
imp 4854 89
imp 118 4855
imp 315 4856
all 4857
all 4858
spec 167 51 1174
spec 4859 5 4860
spec 4851 51 4861
spec 4842 1 4862
mp 340 4863 1174
mp 264 4864 1174
mp 4808 4836 4865
intro 4866
intro 4867
gen 4868
gen 4869
mp 865 4802 4870
intro 4871
spec 854 1 1174
spec 853 51 4873
mp 776 4874 1174
spec 97 1 1174
mp 97 4875 4876
intro 4877
gen 4878
mp 857 4872 4879
intro 4880
= 8 122
imp 4882 89
all 4883
imp 4884 89
imp 4885 610
imp 131 4886
spec 224 5 1174
spec 4887 1 4888
imp 202 131
imp 406 4890
spec 844 5 1174
spec 4891 1 4892
mp 429 4893 1174
mp 202 4894 1174
mp 118 4889 4895
spec 844 1 1174
spec 843 5 4897
mp 249 4898 1174
mp 933 4899 1174
mp 214 4896 4900
mp 114 1174 4901
intro 4902
= 1 5
subst 114 0 5 4367 1174
intro 4905
= 48 17
imp 4907 89
all 4908
imp 4909 89
spec 850 5 1174
subst 368 1 0 1174 1174
mp 4910 4911 4912
mp 334 4906 4913
refl 1
law 4915
subst 4904 1 5 4914 4916
mp 114 1174 4917
intro 4918
mp 202 4903 4919
intro 4920
dne 4921
mp 114 1174 4922
intro 4923
subst 4904 1 0 1174 4916
subst 610 0 1 4925 1174
intro 4926
spec 850 1 1174
subst 249 5 0 1174 1174
mp 849 4928 4929
mp 201 4927 4930
mp 114 1174 4931
intro 4932
mp 933 4924 4933
intro 4934
dne 4935
intro 4936
intro 4937
gen 4938
gen 4939
mp 855 4881 4940
intro 4941
spec 49 1 1174
* 0 5
= 1 4944
refl 48
law 4946
subst 4945 48 5 1174 4947
subst 610 48 0 4943 4948
mp 334 1174 4949
intro 4950
gen 4951
mp 848 1174 4952
intro 4953
dne 4954
intro 4955
gen 4956
mp 851 4942 4957
intro 4958
+ 158 1
= 4960 17
imp 4961 89
all 4962
imp 4963 89
= 123 158
imp 4965 89
all 4966
imp 4967 89
= 138 156
imp 4969 89
all 4970
imp 4971 89
= 157 5
imp 4973 89
all 4974
imp 4975 89
= 138 5
imp 4977 89
all 4978
imp 4979 89
imp 4976 4980
imp 4972 4981
+ 433 1
= 4983 17
imp 4984 89
all 4985
imp 4986 89
= 4983 5
imp 4988 89
all 4989
imp 4990 89
imp 118 4991
imp 4987 4992
all 4993
spec 135 17 1174
spec 4994 70 4995
spec 4982 5 4996
= 138 467
imp 4998 89
all 4999
imp 5000 89
imp 264 5001
spec 840 17 1174
spec 5002 1 5003
mp 264 5004 4447
mp 4968 4997 5005
= 158 1
imp 5007 4976
spec 120 70 1174
spec 5008 5 5009
mp 426 5010 1174
mp 4964 5006 5011
intro 5012
* 17 0
mul0 17
law 5015
= 158 316
refl 70
law 5018
subst 5017 1 0 1174 5019
subst 5007 5014 0 5016 5020
= 1 158
subst 5022 70 5 1174 5019
subst 610 70 0 5021 5023
mp 334 1174 5024
intro 5025
mp 202 5013 5026
mp 127 1174 5027
intro 5028
gen 5029
mp 428 1174 5030
intro 5031
dne 5032
intro 5033
intro 5034
gen 5035
gen 5036
mp 845 4959 5037
intro 5038
* 17 51
+ 5040 1
= 5041 69
imp 5042 89
all 5043
imp 5044 89
= 25 5040
imp 5046 89
all 5047
imp 5048 89
= 123 4511
imp 5050 89
all 5051
imp 5052 89
+ 4511 1
= 5054 5
imp 5055 89
all 5056
imp 5057 89
imp 5058 131
imp 5053 5059
= 138 17
imp 5061 89
all 5062
imp 5063 89
imp 118 4980
imp 5064 5065
all 5066
* 5 51
spec 135 5 1174
spec 5067 5068 5069
spec 5060 59 5070
= 5 5068
imp 610 131
spec 120 5 1174
spec 5073 5068 5074
= 1 5040
spec 53 5 1174
refl 5068
law 5078
subst 5076 5068 5 5077 5079
mp 5072 5075 5080
mp 5049 5071 5081
= 25 17
imp 5083 89
all 5084
imp 5085 89
= 123 122
imp 5087 89
all 5088
imp 5089 89
= 5054 158
imp 5091 89
all 5092
imp 5093 89
imp 264 5094
imp 5090 5095
= 138 137
imp 5097 89
all 5098
imp 5099 89
= 157 467
imp 5101 89
all 5102
imp 5103 89
imp 118 5104
imp 5100 5105
all 5106
= 4983 122
imp 5108 89
all 5109
imp 5110 89
+ 992 1
= 5112 158
imp 5113 89
all 5114
imp 5115 89
imp 118 5116
imp 5111 5117
all 5118
all 5119
spec 167 5 1174
spec 5120 5 5121
spec 5107 51 5122
spec 5096 1 5123
spec 107 5 1174
mp 5086 5124 5125
mp 264 5126 1174
mp 5045 5082 5127
intro 5128
gen 5129
gen 5130
mp 841 5039 5131
intro 5132
mp 368 4568 1174
mp 249 5134 1174
intro 5135
intro 5136
gen 5137
intro 5138
gen 5139
gen 5140
mp 834 5133 5141
intro 5142
= 436 5
imp 5144 89
all 5145
imp 5146 89
imp 5147 429
imp 1291 5148
spec 700 1 1174
spec 699 122 5150
spec 5149 17 5151
mp 372 5152 1174
mp 494 5153 1174
mp 368 4568 5154
mp 249 5155 1174
intro 5156
intro 5157
gen 5158
intro 5159
intro 5160
gen 5161
gen 5162
gen 5163
mp 831 5143 5164
intro 5165
imp 753 249
imp 249 753
imp 5168 89
imp 5167 5169
imp 4666 368
imp 368 4666
imp 5172 89
imp 5171 5173
imp 5174 89
imp 2405 5175
= 59 156
imp 5177 89
all 5178
imp 5179 89
imp 5180 372
imp 372 5180
imp 5182 89
imp 5181 5183
imp 5184 89
imp 799 5185
all 5186
spec 811 5 1174
spec 5187 17 5188
spec 5176 1 5189
mp 815 5190 1174
mp 5167 1174 1174
intro 5192
intro 5193
mp 5170 5191 5194
intro 5195
dne 5196
subst 429 69 888 1222 1174
mp 753 5197 5198
intro 5199
mp 816 1174 5200
= 1 536
refl 69
law 5203
subst 5202 69 888 1222 5204
spec 2815 17 2816
mp 249 5206 1174
subst 429 888 69 5205 5207
intro 5208
mp 817 5201 5209
intro 5210
intro 5211
gen 5212
gen 5213
gen 5214
mp 824 5166 5215
intro 5216
spec 53 17 1174
= 59 158
imp 5219 89
all 5220
imp 5221 89
imp 368 776
imp 249 5223
all 5224
imp 5225 89
imp 772 5226
imp 5227 89
imp 5228 89
imp 97 5229
imp 5230 89
= 55 122
imp 5232 89
all 5233
imp 5234 89
imp 372 776
imp 368 5236
all 5237
imp 5238 89
imp 5235 5239
imp 5240 89
imp 5241 89
imp 772 5242
imp 5243 89
= 59 4471
imp 5245 89
all 5246
imp 5247 89
imp 915 5248
imp 5180 5249
imp 5244 5250
= 55 137
imp 5252 89
all 5253
imp 5254 89
imp 507 776
imp 372 5256
all 5257
imp 5258 89
imp 5255 5259
imp 5260 89
imp 5261 89
imp 5235 5262
imp 5263 89
= 59 5040
imp 5265 89
all 5266
imp 5267 89
imp 748 5268
imp 753 5269
imp 5264 5270
all 5271
imp 729 372
imp 507 5273
all 5274
imp 5275 89
imp 720 5276
imp 5277 89
imp 5278 89
imp 724 5279
imp 5280 89
imp 743 753
imp 748 5282
imp 5281 5283
all 5284
all 5285
spec 760 1 1174
spec 759 5 5287
spec 5286 51 5288
spec 5272 17 5289
spec 5251 1 5290
spec 787 1 1174
spec 786 5 5292
mp 799 5293 1174
mp 5231 5291 5294
= 2781 70
spec 5220 17 1174
spec 1220 1 1221
subst 5022 70 2781 5298 5019
mp 5296 5297 5299
intro 5300
mp 5222 5295 5301
mp 803 5302 1174
subst 429 5040 17 5218 5303
intro 5304
mp 804 1174 5305
spec 3925 5 3926
mp 368 5307 1174
intro 5308
mp 805 5306 5309
intro 5310
intro 5311
gen 5312
gen 5313
gen 5314
mp 812 5217 5315
intro 5316
= 469 536
imp 5318 89
all 5319
imp 5320 89
* 122 64
= 5322 69
spec 5319 64 1174
* 137 888
= 5325 1
* 316 5
* 467 17
= 5328 2781
refl 5327
law 5330
subst 5329 316 17 1174 5331
= 1 5328
spec 1273 1 1274
spec 1230 5 5334
subst 5333 5327 5322 5335 5331
subst 5326 5327 69 5332 5336
mp 5323 5324 5337
intro 5338
mp 5321 1174 5339
intro 5340
gen 5341
mp 397 1174 5342
intro 5343
dne 5344
intro 5345
gen 5346
gen 5347
gen 5348
mp 796 5317 5349
intro 5350
spec 97 5 1174
mp 772 1174 5352
mp 97 1174 4876
spec 763 1 1174
spec 762 51 5355
mp 765 5356 5135
intro 5357
intro 5358
gen 5359
mp 779 5354 5360
intro 5361
mp 782 5353 5362
intro 5363
intro 5364
gen 5365
gen 5366
mp 788 5351 5367
intro 5368
spec 92 5 1174
subst 406 5 1 1174 5370
intro 5371
gen 5372
gen 5373
mp 764 5369 5374
intro 5375
* 137 965
= 59 5377
imp 5378 89
all 5379
imp 5380 89
imp 5381 1165
all 5382
imp 5383 89
imp 1156 5384
imp 5385 89
imp 5386 89
imp 4662 5387
imp 5388 89
imp 5389 89
all 5390
* 433 984
= 59 5392
imp 5393 89
all 5394
imp 5395 89
imp 5396 373
all 5397
imp 5398 89
imp 249 5399
imp 5400 89
imp 5401 89
imp 5381 5402
imp 5403 89
imp 5404 89
all 5405
imp 5406 89
spec 695 890 1174
spec 5407 895 5408
= 70 2148
imp 5410 89
all 5411
imp 5412 89
= 316 1123
imp 5414 89
all 5415
imp 5416 89
= 316 2878
imp 5418 89
all 5419
imp 5420 89
mp 5386 1174 1174
intro 5422
intro 5423
mp 5388 1174 5424
intro 5425
dne 5426
mp 5383 1174 1174
intro 5428
intro 5429
mp 5385 5427 5430
intro 5431
dne 5432
spec 5382 17 5433
= 739 739
spec 5419 433 1174
refl 739
law 5437
mp 5435 5436 5438
intro 5439
mp 5421 5434 5440
= 744 744
spec 5415 137 1174
refl 744
law 5444
mp 5442 5443 5445
intro 5446
mp 5417 5441 5447
* 137 433
= 316 5449
imp 5450 89
all 5451
imp 5452 89
= 70 5449
imp 5454 89
all 5455
imp 5456 89
= 469 5
imp 5458 89
all 5459
imp 5460 89
imp 406 5461
imp 494 5462
= 436 17
imp 5464 89
all 5465
imp 5466 89
imp 429 5147
imp 5467 5468
all 5469
spec 700 17 1174
spec 5470 5 5471
spec 5463 2148 5472
= 316 1134
imp 5474 89
all 5475
imp 5476 89
= 316 5377
imp 5478 89
all 5479
imp 5480 89
imp 5396 2242
all 5482
imp 5483 89
imp 2236 5484
= 70 5377
imp 5486 89
all 5487
imp 5488 89
imp 5485 89
imp 5490 89
imp 5489 5491
mp 5490 1174 1174
intro 5493
intro 5494
mp 5492 1174 5495
intro 5496
dne 5497
mp 5483 1174 1174
intro 5499
intro 5500
mp 5485 5498 5501
intro 5502
dne 5503
spec 5482 17 5504
mp 5481 5505 1174
mp 5477 5506 1174
mp 398 5473 5507
= 59 3152
imp 5509 89
all 5510
imp 5511 89
spec 4538 137 4542
mp 1476 1174 1174
intro 5514
intro 5515
mp 1478 1174 5516
intro 5517
dne 5518
mp 1473 1174 1174
intro 5520
intro 5521
mp 1475 5519 5522
intro 5523
dne 5524
spec 1472 1 5525
= 1117 5377
imp 5527 89
all 5528
imp 5529 89
spec 4484 725 4495
mp 4373 5531 1174
= 1 467
refl 316
law 5534
subst 5533 316 5 1174 5535
mp 5489 1174 1174
intro 5537
intro 5538
mp 5492 1174 5539
intro 5540
dne 5541
subst 5396 5 316 5536 5542
mp 5530 5532 5543
mp 1384 5526 5544
= 1117 1134
imp 5546 89
all 5547
imp 5548 89
spec 4484 433 4495
mp 4373 5550 1174
mp 2236 1174 1174
intro 5552
intro 5553
mp 5485 5498 5554
intro 5555
dne 5556
subst 2241 5 316 5536 5557
mp 5549 5551 5558
mp 729 5545 5559
mp 507 5513 5560
subst 5512 316 5 1174 5561
mp 5457 5508 5562
mp 5453 1174 5563
intro 5564
gen 5565
mp 405 5448 5566
intro 5567
dne 5568
mp 5413 1174 5569
intro 5570
gen 5571
mp 5391 5409 5572
intro 5573
dne 5574
mp 753 1174 5575
intro 5576
= 1 749
= 1219 0
spec 49 17 1174
subst 5579 0 5 4367 5580
refl 888
law 5582
subst 5578 888 0 5581 5583
subst 429 0 888 5584 4283
mp 753 1174 5585
intro 5586
mp 933 5577 5587
intro 5588
dne 5589
intro 5590
intro 5591
intro 5592
gen 5593
gen 5594
gen 5595
gen 5596
gen 5597
mp 761 5376 5598
intro 5599
spec 396 1 1174
= 137 203
imp 5602 89
all 5603
spec 208 122 1174
mp 4373 5605 1174
= 158 17
* 158 203
= 5608 230
* 156 203
* 122 203
= 5610 5611
= 156 122
imp 5612 5613
* 2142 203
= 5615 231
= 2142 5
imp 5616 5617
all 5618
spec 239 158 1174
spec 5619 17 5620
spec 5614 1 5621
= 1267 316
* 156 433
= 5624 1
* 594 5
* 1350 17
= 5627 1
subst 5628 156 744 2176 1174
* 5 2148
= 1 5627
* 2148 5
* 5449 17
= 5633 1
* 122 890
* 137 739
= 5636 1
* 895 137
spec 1257 137 1258
* 158 137
= 5624 2160
refl 5640
law 5642
subst 5641 158 895 1240 5643
= 1 5624
spec 1269 137 1275
subst 5645 5640 5635 5646 5643
subst 5637 5640 5638 5644 5647
subst 5637 5638 5630 5639 5648
* 122 467
* 137 992
= 5651 469
spec 2174 5 2175
refl 5650
law 5654
subst 5652 467 890 5653 5655
* 5449 1
* 137 436
= 5657 5658
spec 1273 137 1274
spec 5659 5 5660
subst 5634 5650 5635 5656 5661
subst 5634 5635 5630 5649 5662
= 5627 2781
refl 5626
law 5665
subst 5664 594 2148 2184 5666
subst 5628 5632 5630 5663 5667
subst 5631 5626 5630 5668 5666
subst 5625 5638 5630 5639 5644
subst 5625 5630 5626 5669 5670
subst 5625 5626 744 5629 5671
subst 5623 137 203 1174 5672
mp 5609 5622 5673
mp 5607 1174 5674
intro 5675
gen 5676
mp 5604 5606 5677
intro 5678
dne 5679
mp 426 5601 5680
intro 5681
mp 398 1174 5682
intro 5683
gen 5684
mp 705 1174 5685
intro 5686
dne 5687
intro 5688
intro 5689
gen 5690
gen 5691
gen 5692
mp 716 5600 5693
intro 5694
= 2166 156
imp 5696 89
all 5697
imp 5698 89
spec 5697 1 1174
= 5626 1
* 137 158
= 5702 469
refl 1227
law 5704
subst 5703 70 5 1174 5705
* 1 749
= 1 5702
= 5702 1
* 122 2781
* 137 895
= 5711 1
* 1 536
* 5 594
= 5714 59
refl 5713
law 5716
subst 5715 536 749 1250 5717
* 1219 17
* 890 1
* 5 469
= 5720 5721
spec 86 1 1174
spec 85 122 5723
spec 5722 17 5724
* 316 17
* 467 122
= 5727 1219
spec 1238 1 1239
refl 5726
law 5730
subst 5728 316 1219 5729 5731
= 1 5727
spec 1230 17 5334
subst 5733 5726 5710 5734 5731
subst 5712 5726 5719 5732 5735
subst 5712 5719 5713 5725 5736
subst 5712 5713 5707 5718 5737
subst 5703 70 2781 5298 5705
subst 5709 5710 5707 5738 5739
subst 5708 1227 5707 5740 5705
= 5632 1
* 17 1219
= 5635 1
* 2781 122
* 895 1
* 5 316
= 5746 5747
spec 85 17 5723
spec 5748 122 5749
* 70 122
= 5640 1217
refl 5751
law 5753
subst 5752 70 2781 5298 5754
= 1 5640
spec 1231 1 1232
spec 1210 122 5757
subst 5756 5751 5743 5758 5754
subst 5744 5751 5745 5755 5759
subst 5744 5745 5707 5750 5760
= 5650 316
refl 1206
law 5763
subst 5762 316 1219 5729 5764
spec 2156 1 2157
subst 5742 1206 5743 5765 5766
subst 5742 5743 5707 5761 5767
= 5626 64
refl 702
law 5770
subst 5769 536 749 1250 5771
subst 5701 1205 5707 5768 5772
subst 5701 5707 1227 5741 5773
subst 5701 1227 158 5706 5774
mp 703 5700 5775
intro 5776
mp 5699 1174 5777
intro 5778
gen 5779
mp 428 1174 5780
intro 5781
dne 5782
intro 5783
gen 5784
gen 5785
gen 5786
mp 710 5695 5787
intro 5788
imp 4750 89
= 436 122
imp 5791 89
all 5792
imp 5793 89
= 1229 17
spec 5792 59 1174
* 433 69
= 5797 1
* 992 5
= 5799 1
= 5799 64
refl 1117
law 5802
subst 5801 467 122 1174 5803
subst 5800 316 17 1174 5804
= 1 5799
* 433 70
= 4478 5807
spec 2206 5 2207
spec 5808 1 5809
subst 5806 1117 1229 5810 5803
subst 5798 1117 17 5805 5811
mp 5795 5796 5812
intro 5813
mp 5794 1174 5814
intro 5815
gen 5816
mp 397 1174 5817
intro 5818
dne 5819
mp 5790 1174 5820
intro 5821
gen 5822
mp 397 1174 5823
intro 5824
dne 5825
intro 5826
intro 5827
gen 5828
gen 5829
gen 5830
mp 701 5789 5831
intro 5832
imp 507 373
all 5834
imp 5835 89
imp 249 5836
imp 5837 89
imp 5838 89
imp 372 5839
imp 5840 89
imp 5841 89
all 5842
imp 5843 89
imp 5090 5844
= 25 137
imp 5846 89
all 5847
imp 5848 89
imp 5849 690
all 5850
spec 693 5 1174
spec 5851 5 5852
spec 5845 1 5853
mp 5086 5854 5125
gen 5855
gen 5856
mp 696 5833 5857
intro 5858
= 25 272
imp 5860 89
all 5861
imp 5862 89
imp 5863 690
all 5864
all 5865
imp 693 5866
all 5867
= 25 0
imp 5869 89
all 5870
imp 5871 89
imp 5872 690
all 5873
all 5874
ind 693
imp 368 250
all 5877
imp 5878 89
imp 92 5879
imp 5880 89
imp 5881 89
imp 249 5882
imp 5883 89
spec 688 1 1174
= 70 17
imp 5886 89
all 5887
imp 5888 89
imp 368 368
imp 249 5890
all 5891
imp 5892 89
imp 5889 5893
imp 5894 89
imp 5895 89
imp 429 5896
imp 5897 89
spec 244 5 1174
mp 5872 5899 1174
subst 335 5 0 5900 4366
spec 258 1 1174
subst 5898 0 5 5901 5902
mp 5884 5885 5903
intro 5904
intro 5905
gen 5906
gen 5907
mp 5875 5876 5908
imp 309 4904
= 317 17
imp 5911 89
all 5912
imp 5913 89
imp 5914 89
imp 294 5915
imp 5916 89
imp 315 5917
imp 5918 89
imp 5910 5919
imp 5920 89
imp 5921 89
all 5922
spec 360 1 1174
spec 359 5 5924
imp 677 89
all 5926
imp 5927 89
imp 524 89
all 5929
= 8 137
imp 5931 89
all 5932
imp 5933 89
= 25 433
imp 5935 89
all 5936
imp 5937 89
imp 5938 690
= 25 725
imp 5940 89
all 5941
imp 5942 89
imp 5943 690
all 5944
spec 5945 1 1174
spec 5939 17 5946
= 7 567
imp 5948 89
all 5949
imp 5950 89
spec 363 1 1174
spec 362 122 5952
= 123 567
imp 5954 89
all 5955
imp 5956 89
imp 4980 196
imp 657 5958
= 589 17
imp 5960 89
all 5961
imp 5962 89
= 589 5
imp 5964 89
all 5965
imp 5966 89
imp 118 5967
imp 5963 5968
all 5969
spec 135 203 1174
spec 5970 17 5971
spec 5959 272 5972
mp 5918 1174 1174
intro 5974
intro 5975
mp 5920 1174 5976
intro 5977
dne 5978
= 0 17
imp 5980 89
= 2 122
imp 5982 89
all 5983
imp 5984 89
spec 4429 17 4430
spec 112 17 1174
mp 5985 5986 5987
subst 201 0 17 1174 4435
mp 309 1174 5989
intro 5990
mp 5981 5988 5991
mp 315 5979 5992
mp 294 1174 1174
intro 5994
intro 5995
mp 5916 5993 5996
intro 5997
dne 5998
mp 294 5973 5999
mp 5957 6000 1174
mp 5951 5953 6001
mp 5934 5947 6002
imp 729 508
all 6004
imp 6005 89
imp 372 6006
imp 6007 89
imp 6008 89
imp 507 6009
imp 6010 89
imp 6011 89
all 6012
imp 6013 89
spec 6012 1 1174
= 17 122
imp 4476 6016
+ 436 122
= 6018 137
imp 6019 89
all 6020
imp 6021 89
imp 6022 89
imp 593 6023
imp 6024 89
imp 1458 6025
imp 6026 89
imp 6017 6027
imp 6028 89
imp 729 249
imp 372 6030
all 6031
imp 6032 89
imp 507 6033
imp 6034 89
imp 6035 89
imp 368 6036
imp 6037 89
imp 6038 6011
imp 6029 6039
= 5 137
imp 4118 6041
= 179 725
imp 6043 89
all 6044
imp 6045 89
+ 1539 17
= 6047 433
imp 6048 89
all 6049
imp 6050 89
imp 6051 89
imp 6046 6052
imp 6053 89
imp 1560 6054
imp 6055 89
imp 6042 6056
imp 6057 89
imp 1384 249
imp 368 6059
all 6060
imp 6061 89
imp 729 6062
imp 6063 89
imp 6064 89
imp 249 6065
imp 6066 89
imp 1384 6030
all 6068
imp 6069 89
imp 507 6070
imp 6071 89
imp 6072 89
imp 729 6073
imp 6074 89
imp 6067 6075
imp 6058 6076
all 6077
imp 4116 648
= 179 965
imp 6080 89
all 6081
imp 6082 89
+ 1599 17
= 6084 122
imp 6085 89
all 6086
imp 6087 89
imp 6088 89
imp 6083 6089
imp 6090 89
imp 1620 6091
imp 6092 89
imp 6079 6093
imp 6094 89
imp 1470 249
imp 368 6096
all 6097
imp 6098 89
imp 1384 6099
imp 6100 89
imp 6101 89
imp 249 6102
imp 6103 89
imp 1470 382
all 6105
imp 6106 89
imp 368 6107
imp 6108 89
imp 6109 89
imp 1384 6110
imp 6111 89
imp 6104 6112
imp 6095 6113
all 6114
all 6115
spec 682 122 1174
spec 6116 17 6117
spec 6078 5 6118
spec 6040 1 6119
mp 669 6120 1174
mp 524 6121 1174
mp 677 6015 6122
intro 6123
mp 6014 1174 6124
intro 6125
gen 6126
mp 5930 6003 6127
intro 6128
dne 6129
mp 5928 1174 6130
intro 6131
gen 6132
mp 5923 5925 6133
intro 6134
dne 6135
mp 690 1174 6136
intro 6137
subst 5898 0 5 4367 5902
mp 5884 5885 6139
intro 6140
mp 690 1174 6141
intro 6142
mp 933 6138 6143
intro 6144
dne 6145
intro 6146
gen 6147
gen 6148
intro 6149
gen 6150
mp 5868 5909 6151
mp 694 5859 6152
intro 6153
imp 507 6030
all 6155
imp 6156 89
imp 507 6157
imp 6158 89
imp 6159 89
imp 372 6160
imp 6161 89
imp 6162 6011
imp 729 373
all 6164
imp 6165 89
imp 249 6166
imp 6167 89
imp 6168 89
imp 507 6169
imp 6170 89
imp 368 6030
all 6172
imp 6173 89
imp 507 6174
imp 6175 89
imp 6176 89
imp 249 6177
imp 6178 89
imp 6171 6179
all 6180
spec 393 17 1174
spec 6181 122 6182
spec 6163 1 6183
+ 137 436
= 445 6185
imp 6186 89
all 6187
imp 6188 89
imp 6189 89
all 6190
imp 6191 89
+ 137 1621
+ 433 1539
= 6193 6194
imp 6195 89
all 6196
imp 6197 89
imp 6198 89
all 6199
imp 6200 89
imp 6038 6162
imp 6201 6202
+ 433 991
+ 122 1599
= 6204 6205
imp 6206 89
all 6207
imp 6208 89
imp 6209 89
all 6210
imp 6211 89
imp 507 6059
all 6213
imp 6214 89
imp 729 6215
imp 6216 89
imp 6217 89
imp 372 6218
imp 6219 89
imp 6220 6067
imp 6212 6221
all 6222
+ 137 987
+ 122 3356
= 6224 6225
imp 6226 89
all 6227
imp 6228 89
imp 6229 89
all 6230
imp 6231 89
imp 372 6096
all 6233
imp 6234 89
imp 1384 6235
imp 6236 89
imp 6237 89
imp 368 6238
imp 6239 89
imp 6240 6104
imp 6232 6241
all 6242
all 6243
spec 529 122 1174
spec 6244 5 6245
spec 6223 17 6246
spec 6203 1 6247
imp 4476 310
+ 436 5
= 6250 137
imp 6251 89
all 6252
imp 6253 89
imp 6254 89
imp 603 6255
imp 6256 89
imp 1458 6257
imp 6258 89
imp 6249 6259
imp 6260 89
+ 17 1621
= 6262 6194
imp 6263 89
all 6264
imp 6265 89
imp 6266 89
all 6267
imp 6268 89
imp 6261 6269
imp 334 4500
= 345 433
imp 6272 89
all 6273
imp 6274 89
imp 6275 89
imp 344 6276
imp 6277 89
imp 340 6278
imp 6279 89
imp 6271 6280
imp 6281 89
+ 725 316
= 417 6283
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
all 6288
imp 6289 89
imp 6282 6290
all 6291
spec 645 17 1174
spec 6292 122 6293
spec 6270 5 6294
mp 669 6295 1174
mp 6192 6248 6296
mp 524 6297 1174
mp 516 6184 6298
intro 6299
intro 6300
gen 6301
gen 6302
gen 6303
gen 6304
mp 683 6154 6305
intro 6306
imp 309 201
= 4960 137
imp 6309 89
imp 535 6310
imp 6311 89
imp 6312 89
all 6313
imp 6314 89
imp 315 6315
imp 6316 89
imp 6308 6317
imp 6318 89
imp 6319 89
all 6320
= 295 433
imp 6322 89
imp 294 6323
imp 6324 89
imp 6325 89
all 6326
imp 6327 89
imp 340 6328
imp 6329 89
imp 554 6330
imp 6331 89
imp 6332 89
all 6333
imp 6334 89
spec 562 17 1174
spec 6335 5 6336
+ 433 469
= 468 6338
imp 6339 89
all 6340
imp 6341 89
imp 6342 89
all 6343
imp 6344 89
spec 6343 1 1174
+ 5 70
+ 122 5014
= 6347 6348
spec 637 0 1174
= 417 1
+ 158 17
= 6352 1
* 122 0
+ 137 6354
= 1 6355
= 6355 1
+ 122 0
add0 122
law 6359
= 6355 138
refl 6348
law 6362
subst 6361 5014 0 5016 6363
subst 6357 6358 122 6360 6364
subst 6356 6348 122 6365 6363
= 5 122
imp 309 6367
= 179 122
imp 6369 89
all 6370
imp 6371 89
+ 316 17
= 6373 137
imp 6374 89
all 6375
imp 6376 89
imp 6377 89
imp 6372 6378
imp 6379 89
imp 315 6380
imp 6381 89
imp 6368 6382
imp 6383 89
imp 647 334
= 157 433
imp 6386 89
imp 603 6387
imp 6388 89
imp 6389 89
all 6390
imp 6391 89
imp 653 6392
imp 6393 89
imp 6385 6394
imp 6395 89
imp 647 4500
+ 469 5
= 6398 433
imp 6399 89
all 6400
imp 6401 89
imp 6402 89
imp 535 6403
imp 6404 89
imp 653 6405
imp 6406 89
imp 6397 6407
imp 6408 89
imp 6409 6309
imp 6396 6410
imp 4476 334
= 7 725
imp 6413 89
all 6414
imp 6415 89
= 5112 725
imp 6417 89
imp 6416 6418
imp 6419 89
imp 6420 89
all 6421
imp 6422 89
imp 1458 6423
imp 6424 89
imp 6412 6425
imp 6426 89
= 1 433
imp 4476 6428
= 6250 725
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
imp 603 6434
imp 6435 89
imp 1458 6436
imp 6437 89
imp 6429 6438
imp 6439 89
imp 6440 605
imp 6427 6441
all 6442
= 537 965
imp 6444 89
imp 535 6445
imp 6446 89
imp 6447 89
all 6448
imp 6449 89
imp 315 6450
imp 6451 89
imp 531 6452
imp 6453 89
imp 309 4279
= 317 965
imp 6456 89
all 6457
imp 6458 89
imp 6459 89
imp 294 6460
imp 6461 89
imp 315 6462
imp 6463 89
imp 6455 6464
imp 6465 89
= 295 725
imp 6466 6467
imp 6454 6468
all 6469
all 6470
spec 633 122 1174
spec 6471 17 6472
spec 6443 1 6473
spec 6411 5 6474
mp 6319 6475 1174
mp 6384 6476 1174
subst 6353 122 6348 6366 6477
+ 2781 5
= 1 6352
= 6352 42
refl 345
law 6482
subst 6481 70 2781 5298 6483
subst 6480 345 6479 6484 6483
+ 5 2781
= 25 42
spec 15 5 1174
spec 6487 2781 6488
= 417 25
refl 6347
law 6491
subst 6490 70 2781 5298 6492
subst 6351 6486 6479 6489 6493
subst 6351 6479 345 6485 6494
subst 6351 345 6348 6478 6495
mp 6349 6350 6496
intro 6497
mp 639 6346 6498
intro 6499
mp 6345 1174 6500
intro 6501
gen 6502
mp 6321 6337 6503
intro 6504
dne 6505
intro 6506
gen 6507
gen 6508
gen 6509
mp 646 6307 6510
intro 6511
imp 647 309
+ 594 1
= 6514 433
imp 6515 89
imp 603 6516
imp 6517 89
imp 6518 89
all 6519
imp 6520 89
imp 653 6521
imp 6522 89
imp 6513 6523
imp 6524 89
imp 6409 541
imp 6525 6526
imp 653 6527
imp 6440 608
imp 6427 6529
imp 1458 6530
all 6531
imp 6467 89
imp 294 6533
imp 6534 89
imp 6466 6535
imp 6454 6536
imp 315 6537
all 6538
all 6539
spec 627 122 1174
spec 6540 17 6541
spec 6532 5 6542
spec 6528 1 6543
mp 315 6544 5992
mp 548 6545 1174
mp 328 6546 1174
mp 296 1174 1174
intro 6548
intro 6549
mp 298 6547 6550
intro 6551
dne 6552
mp 296 1174 6553
intro 6554
+ 536 5
= 6556 1
mp 311 1174 1174
intro 6558
intro 6559
mp 327 1174 6560
intro 6561
dne 6562
mp 309 6563 1174
spec 3 1 1174
= 6556 13
= 536 1
spec 49 5 1174
= 536 2781
subst 6569 17 0 1174 5204
subst 6567 4944 0 6568 6570
refl 295
law 6572
subst 6566 69 0 6571 6573
subst 6557 2 1 6565 6574
subst 6557 1 122 6564 6575
mp 296 1174 6576
intro 6577
mp 711 6555 6578
intro 6579
dne 6580
intro 6581
intro 6582
gen 6583
gen 6584
gen 6585
gen 6586
mp 634 6512 6587
intro 6588
mp 545 1174 1174
intro 6590
intro 6591
mp 547 1174 6592
intro 6593
dne 6594
mp 315 6595 1174
= 6556 137
imp 6597 89
imp 657 6598
imp 6599 89
= 658 433
imp 6601 89
all 6602
imp 6603 89
imp 6604 89
imp 657 6605
imp 6606 89
imp 593 6602
imp 6608 89
+ 1350 1
= 6610 725
imp 6611 89
imp 6416 6612
imp 6613 89
= 122 1
imp 648 89
imp 6615 6616
= 179 433
imp 6618 89
all 6619
imp 6620 89
+ 594 5
= 6622 433
imp 6623 89
imp 6621 6624
imp 6625 89
= 589 725
imp 6627 89
all 6628
imp 6629 89
+ 1350 17
= 6631 725
imp 6632 89
imp 6630 6633
imp 6634 89
+ 434 1
= 6636 725
imp 6637 89
imp 6416 6638
imp 6639 89
= 137 5
imp 6641 611
imp 6642 89
imp 6640 6643
imp 6635 6644
= 568 965
imp 6646 89
all 6647
imp 6648 89
+ 952 122
= 6650 965
imp 6651 89
imp 6649 6652
imp 6653 89
= 7 965
imp 6655 89
all 6656
imp 6657 89
+ 1621 1
= 6659 965
imp 6660 89
imp 6658 6661
imp 6662 89
= 433 5
imp 6615 89
imp 6664 6665
imp 6666 89
imp 6663 6667
imp 6654 6668
all 6669
= 589 984
imp 6671 89
all 6672
imp 6673 89
+ 2534 17
= 6675 984
imp 6676 89
imp 6674 6677
imp 6678 89
= 7 984
imp 6680 89
all 6681
imp 6682 89
+ 991 1
= 6684 984
imp 6685 89
imp 6683 6686
imp 6687 89
= 725 5
imp 6689 611
imp 6690 89
imp 6688 6691
imp 6679 6692
all 6693
all 6694
= 589 1001
imp 6696 89
all 6697
imp 6698 89
* 984 122
+ 6700 17
= 6701 1001
imp 6702 89
imp 6699 6703
imp 6704 89
= 7 1001
imp 6706 89
all 6707
imp 6708 89
+ 987 1
= 6710 1001
imp 6711 89
imp 6709 6712
imp 6713 89
imp 6714 613
imp 6705 6715
all 6716
all 6717
all 6718
= 595 1023
imp 6720 89
imp 593 6721
imp 6722 89
= 604 1023
imp 6724 89
imp 603 6725
imp 6726 89
imp 6727 613
imp 6723 6728
all 6729
all 6730
all 6731
all 6732
spec 620 433 1174
spec 6733 137 6734
spec 6719 122 6735
spec 6695 5 6736
spec 6670 1 6737
spec 6645 17 6738
mp 6626 6739 1174
mp 6609 6740 1174
mp 648 1174 1174
intro 6742
intro 6743
mp 6617 6741 6744
intro 6745
dne 6746
subst 6614 5 17 6747 1174
intro 6748
mp 593 1174 1174
mp 6601 6750 1174
intro 6751
mp 6609 6749 6752
mp 599 1174 6753
intro 6754
gen 6755
mp 6603 1174 6756
intro 6757
dne 6758
intro 6759
mp 6604 1174 1174
intro 6761
intro 6762
mp 6606 1174 6763
intro 6764
dne 6765
mp 6604 6760 6766
intro 6767
mp 657 1174 1174
intro 6769
intro 6770
mp 6606 1174 6771
intro 6772
dne 6773
mp 657 6768 6774
intro 6775
imp 647 6041
imp 653 6607
imp 6778 89
imp 6777 6779
mp 6778 1174 1174
intro 6781
intro 6782
mp 6780 1174 6783
intro 6784
dne 6785
mp 653 6786 1174
mp 6607 6776 6787
intro 6788
mp 538 1174 1174
intro 6790
intro 6791
mp 540 1174 6792
intro 6793
dne 6794
mp 538 6789 6795
intro 6796
mp 535 1174 1174
intro 6798
intro 6799
mp 540 1174 6800
intro 6801
dne 6802
mp 535 6797 6803
intro 6804
mp 541 6805 1174
mp 6600 1174 6806
intro 6807
gen 6808
mp 543 6596 6809
intro 6810
dne 6811
intro 6812
intro 6813
intro 6814
gen 6815
gen 6816
gen 6817
gen 6818
mp 628 6589 6819
intro 6820
= 433 203
imp 6822 89
all 6823
spec 265 137 1174
= 260 272
imp 6826 89
all 6827
imp 6828 89
= 260 567
imp 6830 89
all 6831
imp 6832 89
= 568 5
imp 6834 89
all 6835
imp 6836 89
imp 6837 264
imp 6833 6838
spec 4821 178 4822
spec 6839 137 6840
imp 112 270
spec 185 0 1174
spec 6842 17 6843
mp 5985 6844 5987
mp 6829 6841 6845
intro 6750
intro 6847
mp 598 1174 6848
intro 6849
dne 6850
mp 593 6846 6851
mp 1458 6825 6852
= 137 17
imp 609 89
imp 6854 6855
imp 6856 89
= 568 6
imp 6858 89
all 6859
imp 6860 89
* 203 137
+ 6862 122
= 6863 725
imp 6864 89
imp 6861 6865
imp 6866 89
* 203 17
+ 6868 5
= 6869 725
imp 6870 89
imp 183 6871
imp 6872 89
= 123 433
imp 6874 89
all 6875
imp 6876 89
+ 725 1
= 6878 5
imp 6879 89
all 6880
imp 6881 89
= 8 725
imp 6883 89
all 6884
imp 6885 89
= 433 1
imp 6886 6887
imp 6882 6888
spec 224 137 1174
spec 6889 17 6890
= 589 178
imp 6892 89
all 6893
imp 6894 89
* 6 122
+ 6896 17
= 6897 965
+ 58 137
= 6899 965
imp 6900 5934
imp 6898 6901
imp 6895 6902
= 568 272
imp 6904 89
all 6905
imp 6906 89
* 178 5
+ 6908 122
= 6909 984
* 178 1
+ 6911 433
= 6912 984
imp 6913 214
imp 6910 6914
imp 6907 6915
all 6916
+ 569 1
= 6918 567
imp 6919 89
all 6920
imp 6921 89
* 272 5
+ 6923 137
= 6924 1001
+ 277 17
= 6926 1001
imp 6927 214
imp 6925 6928
imp 6922 6929
all 6930
all 6931
= 575 1023
= 578 1023
imp 6934 214
imp 6933 6935
imp 573 6936
all 6937
all 6938
all 6939
= 575 1034
= 578 1034
imp 6942 214
imp 6941 6943
imp 573 6944
all 6945
all 6946
all 6947
all 6948
spec 587 725 1174
spec 6949 1 6950
spec 6940 5 6951
spec 6932 122 6952
spec 6917 17 6953
spec 6903 137 6954
mp 183 6955 1174
mp 6870 6956 1174
mp 6864 6957 1174
mp 5111 6891 6958
= 6918 178
imp 6960 89
all 6961
imp 6962 89
* 6 433
+ 6964 137
= 6965 965
+ 58 17
= 6967 965
imp 6968 6886
imp 6966 6969
imp 6963 6970
s 725
+ 6972 1
= 6973 272
imp 6974 89
all 6975
imp 6976 89
+ 6908 433
= 6978 984
+ 6911 122
= 6980 984
imp 6981 214
imp 6979 6982
imp 6977 6983
all 6984
s 965
+ 6986 1
= 6987 567
imp 6988 89
all 6989
imp 6990 89
+ 6923 725
= 6992 1001
imp 6993 6928
imp 6991 6994
all 6995
all 6996
spec 6940 122 6951
spec 6997 5 6998
spec 6985 137 6999
spec 6971 17 7000
mp 6861 7001 1174
mp 6864 7002 1174
mp 6870 7003 1174
mp 6877 6959 7004
mp 6854 1174 7005
+ 6862 5
= 6863 7007
= 3602 42
imp 7009 6854
= 3538 13
imp 7011 6664
all 7012
spec 46 122 1174
spec 7013 5 7014
spec 7010 6862 7015
= 6965 1
= 965 1
= 6897 6967
refl 137
law 7020
subst 6428 137 17 7005 7021
refl 6869
law 7023
subst 7019 17 137 7022 7024
= 1 6897
subst 7026 6869 725 1174 7024
subst 7018 6869 7007 7025 7027
subst 7017 725 7007 7028 1174
mp 7008 7016 7029
mp 609 7006 7030
intro 7031
intro 7032
mp 6870 1174 1174
intro 7034
intro 7035
mp 6872 1174 7036
intro 7037
dne 7038
mp 6870 7033 7039
intro 7040
mp 183 1174 1174
intro 7042
intro 7043
mp 6872 1174 7044
intro 7045
dne 7046
mp 183 7041 7047
intro 7048
+ 1219 17
= 7050 965
imp 7051 89
imp 5967 7052
imp 7053 89
subst 7054 433 203 1174 1174
mp 6873 7049 7055
intro 7056
mp 6864 1174 1174
intro 7058
intro 7059
mp 6866 1174 7060
intro 7061
dne 7062
mp 6864 7057 7063
intro 7064
mp 6861 1174 1174
intro 7066
intro 7067
mp 6866 1174 7068
intro 7069
dne 7070
mp 6861 7065 7071
intro 7072
= 6918 5
imp 7074 89
all 7075
imp 7076 89
+ 2160 137
= 7078 965
imp 7079 89
imp 7077 7080
imp 7081 89
subst 7082 433 203 1174 1174
mp 6867 7073 7083
mp 6857 1174 7084
intro 7085
gen 7086
mp 6824 6853 7087
intro 7088
dne 7089
intro 7090
intro 7091
gen 7092
gen 7093
gen 7094
gen 7095
gen 7096
gen 7097
mp 621 6821 7098
intro 7099
* 569 17
+ 7101 137
s 7102
+ 7103 1
= 7104 7102
imp 7105 89
all 7106
imp 7107 89
spec 191 575 1174
* 569 5
+ 7110 122
+ 7111 1
= 7112 7102
imp 7113 89
all 7114
imp 7115 89
= 7104 7111
imp 7117 89
all 7118
imp 7119 89
* 6972 122
+ 7121 433
s 7122
+ 7123 1
* 6972 17
+ 7125 137
= 7124 7126
imp 7127 89
all 7128
imp 7129 89
+ 7126 1
= 7131 5
imp 7132 89
all 7133
imp 7134 89
= 7124 5
imp 7136 89
all 7137
imp 7138 89
imp 7135 7139
imp 7130 7140
* 6986 137
+ 7142 725
s 7143
+ 7144 1
= 7145 17
imp 7146 89
all 7147
imp 7148 89
= 7145 5
imp 7150 89
all 7151
imp 7152 89
imp 118 7153
imp 7149 7154
all 7155
s 575
spec 135 7157 1174
spec 7156 578 7158
spec 7141 575 7159
+ 7101 569
+ 7161 1
= 7162 7111
imp 7163 89
all 7164
imp 7165 89
= 7104 7161
imp 7167 89
all 7168
imp 7169 89
+ 7121 6972
= 7124 7171
imp 7172 89
all 7173
imp 7174 89
+ 7171 1
= 7176 5
imp 7177 89
all 7178
imp 7179 89
imp 7180 7139
imp 7175 7181
+ 574 567
spec 7156 7183 7158
spec 7182 578 7184
+ 7101 567
+ 7186 1
= 7187 7161
imp 7188 89
all 7189
imp 7190 89
= 7104 7186
imp 7192 89
all 7193
imp 7194 89
+ 7121 569
= 7124 7196
imp 7197 89
all 7198
imp 7199 89
+ 7196 1
= 7201 5
imp 7202 89
all 7203
imp 7204 89
imp 7205 7139
imp 7200 7206
+ 574 272
spec 7156 7208 7158
spec 7207 7183 7209
= 7157 7208
= 7103 1
imp 7212 7139
spec 120 7157 1174
spec 7213 7208 7214
= 1 7186
addS 574 122
law 7217
refl 7208
law 7219
subst 7216 7208 7157 7218 7220
mp 7211 7215 7221
mp 7195 7210 7222
+ 7101 1
= 7224 7101
imp 7225 89
all 7226
imp 7227 89
+ 7121 1
= 7229 7121
imp 7230 89
all 7231
imp 7232 89
+ 7121 5
= 7201 7234
imp 7235 89
all 7236
imp 7237 89
imp 7077 7238
imp 7233 7239
+ 7142 1
= 7241 7142
imp 7242 89
all 7243
imp 7244 89
+ 7142 17
+ 7246 1
+ 7142 5
= 7247 7248
imp 7249 89
all 7250
imp 7251 89
imp 118 7252
imp 7245 7253
all 7254
s 984
* 7256 433
+ 7257 1
= 7258 122
imp 7259 89
all 7260
imp 7261 89
+ 7257 17
+ 7263 1
= 7264 145
imp 7265 89
all 7266
imp 7267 89
imp 118 7268
imp 7262 7269
all 7270
all 7271
spec 154 574 1174
spec 7272 574 7273
spec 7255 272 7274
spec 7240 567 7275
spec 107 574 1174
mp 7228 7276 7277
mp 573 7278 1174
mp 7191 7223 7279
mp 7170 7185 7280
+ 7110 1
= 7282 7111
imp 7283 89
all 7284
imp 7285 89
= 7162 7110
imp 7287 89
all 7288
imp 7289 89
= 7176 7125
imp 7291 89
all 7292
imp 7293 89
+ 7125 1
= 7295 5
imp 7296 89
all 7297
imp 7298 89
imp 7299 7180
imp 7294 7300
+ 7142 6986
+ 7302 1
= 7303 17
imp 7304 89
all 7305
imp 7306 89
= 7303 5
imp 7308 89
all 7309
imp 7310 89
imp 118 7311
imp 7307 7312
all 7313
spec 135 7183 1174
spec 7314 577 7315
spec 7301 578 7316
* 569 178
+ 7318 1
= 7319 7110
imp 7320 89
all 7321
imp 7322 89
= 7162 7318
imp 7324 89
all 7325
imp 7326 89
* 6972 272
= 7176 7328
imp 7329 89
all 7330
imp 7331 89
+ 7328 1
= 7333 5
imp 7334 89
all 7335
imp 7336 89
imp 7337 7180
imp 7332 7338
* 567 6
spec 7314 7340 7315
spec 7339 577 7341
= 7183 7340
= 7161 1
imp 7344 7180
spec 120 7183 1174
spec 7345 7340 7346
= 1 7318
mulS 567 5
law 7349
refl 7340
law 7351
subst 7348 7340 7183 7350 7352
mp 7343 7347 7353
mp 7327 7342 7354
= 6918 569
imp 7356 89
all 7357
imp 7358 89
= 6973 6972
imp 7360 89
all 7361
imp 7362 89
* 6972 5
= 7333 7364
imp 7365 89
all 7366
imp 7367 89
imp 5967 7368
imp 7363 7369
= 6987 6986
imp 7371 89
all 7372
imp 7373 89
* 6986 17
+ 7375 1
* 6986 5
= 7376 7377
imp 7378 89
all 7379
imp 7380 89
imp 118 7381
imp 7374 7382
all 7383
+ 7256 1
= 7385 122
imp 7386 89
all 7387
imp 7388 89
* 7256 17
+ 7390 1
= 7391 158
imp 7392 89
all 7393
imp 7394 89
imp 118 7395
imp 7389 7396
all 7397
all 7398
spec 167 567 1174
spec 7399 567 7400
spec 7384 6 7401
spec 7370 1 7402
spec 107 567 1174
mp 7359 7403 7404
mp 196 7405 1174
mp 7323 7355 7406
mp 7290 7317 7407
= 578 578
spec 7284 17 1174
refl 578
law 7411
mp 7409 7410 7412
intro 7413
mp 7286 7408 7414
mp 7166 7281 7415
mp 7120 7160 7416
= 578 575
= 7111 1
imp 7419 7135
spec 120 578 1174
spec 7420 575 7421
= 1 7102
refl 575
law 7424
subst 7423 575 433 1174 7425
subst 7419 433 575 7426 1174
mp 7418 7422 7427
mp 7116 7417 7428
mp 7108 7109 7429
intro 7430
imp 214 89
spec 565 1 1174
spec 564 5 7433
mp 7432 7434 1174
mp 196 7431 7435
intro 7436
dne 7437
intro 7438
intro 7439
intro 7440
gen 7441
gen 7442
gen 7443
gen 7444
gen 7445
gen 7446
mp 588 7100 7447
intro 7448
imp 4904 89
spec 220 1 1174
spec 219 5 7451
imp 131 89
imp 7453 4885
spec 216 5 1174
spec 7454 1 7455
mp 210 7456 1174
mp 214 7452 7457
spec 5073 1 5074
subst 4904 1 5 1174 4916
mp 114 7459 7460
mp 118 1174 7461
intro 7462
mp 7450 7458 7463
intro 7464
gen 7465
gen 7466
mp 566 7449 7467
intro 7468
= 295 137
imp 7470 89
imp 294 7471
imp 7472 89
imp 7473 89
all 7474
imp 7475 89
imp 7476 89
all 7477
imp 7478 89
imp 264 7479
spec 307 5 1174
spec 7480 1 7481
mp 264 7482 4447
imp 6321 89
imp 647 201
imp 608 89
all 7486
imp 7487 89
imp 653 7488
imp 7489 89
imp 7485 7490
imp 7491 89
imp 7492 89
all 7493
imp 7494 89
spec 7493 5 1174
imp 541 6525
imp 608 6427
all 7498
imp 6535 6454
all 7500
all 7501
spec 552 122 1174
spec 7502 17 7503
spec 7499 5 7504
spec 7497 1 7505
mp 299 7506 1174
mp 548 7496 7507
intro 7508
mp 7495 1174 7509
intro 7510
gen 7511
mp 301 1174 7512
intro 7513
dne 7514
mp 7484 1174 7515
intro 7516
gen 7517
mp 304 7483 7518
intro 7519
dne 7520
mp 561 1174 7521
intro 7522
= 0 0
imp 201 7524
* 5 0
+ 7526 1
= 7527 17
imp 7528 89
imp 344 7529
imp 7530 89
imp 7531 89
all 7532
imp 7533 89
imp 264 7534
imp 7535 89
imp 7525 7536
imp 7537 89
spec 559 0 1174
intro 4435
mp 7525 1174 7540
spec 4411 1 4412
mp 264 7542 1174
mp 4409 7543 4925
intro 7544
dne 7545
intro 7546
mp 7535 7541 7547
intro 7548
mp 7538 7539 7549
intro 7550
mp 561 1174 7551
intro 7552
mp 202 7523 7553
intro 7554
dne 7555
gen 7556
gen 7557
mp 563 7469 7558
intro 7559
spec 4411 17 4412
= 260 178
imp 7562 89
all 7563
imp 7564 89
imp 196 264
imp 7565 7566
spec 4821 203 4822
spec 7567 17 7568
spec 6842 1 6843
mp 112 7570 4442
mp 270 7569 7571
mp 298 1174 5996
intro 7573
dne 7574
mp 294 7572 7575
mp 315 7561 7576
mp 5980 7577 4385
intro 7578
dne 7579
intro 7580
mp 531 1174 7581
spec 542 1 1174
mp 299 7583 1174
intro 7584
intro 7585
mp 545 7582 7586
intro 7587
intro 7588
gen 7589
gen 7590
gen 7591
gen 7592
mp 553 7560 7593
intro 7594
+ 122 69
+ 0 70
= 7596 7597
imp 7598 89
all 7599
imp 7600 89
imp 7601 89
all 7602
imp 7603 89
spec 431 1 1174
spec 430 5 7605
+ 137 69
= 7607 7597
imp 7608 89
all 7609
imp 7610 89
imp 7611 89
all 7612
imp 7613 89
+ 137 70
= 7596 7615
imp 7616 89
all 7617
imp 7618 89
imp 7619 89
all 7620
imp 7621 89
+ 137 158
+ 433 316
= 7623 7624
imp 7625 89
all 7626
imp 7627 89
imp 7628 89
all 7629
imp 7630 89
+ 433 158
+ 17 316
= 7632 7633
imp 7634 89
all 7635
imp 7636 89
imp 7637 89
all 7638
imp 7639 89
= 7623 7633
imp 7641 89
all 7642
imp 7643 89
imp 7644 89
all 7645
imp 7646 89
imp 7640 7647
imp 7631 7648
+ 433 467
= 7650 479
imp 7651 89
all 7652
imp 7653 89
imp 7654 89
all 7655
imp 7656 89
= 7650 470
imp 7658 89
all 7659
imp 7660 89
imp 7661 89
all 7662
imp 7663 89
imp 477 7664
imp 7657 7665
all 7666
spec 465 1 1174
spec 464 5 7668
spec 7667 17 7669
spec 7649 0 7670
+ 122 70
= 7607 7672
imp 7673 89
all 7674
imp 7675 89
imp 7676 89
all 7677
imp 7678 89
= 417 7624
imp 7680 89
all 7681
imp 7682 89
imp 7683 89
all 7684
imp 7685 89
imp 7640 7686
spec 489 1 1174
spec 488 17 7688
spec 7687 5 7689
+ 433 1621
+ 17 1539
= 7691 7692
imp 7693 89
all 7694
imp 7695 89
imp 7696 89
all 7697
imp 7698 89
imp 7699 7640
imp 1291 7700
= 316 725
imp 7702 89
all 7703
imp 7704 89
+ 122 991
+ 17 1599
= 7706 7707
imp 7708 89
all 7709
imp 7710 89
imp 7711 89
all 7712
imp 7713 89
imp 7714 477
imp 7705 7715
all 7716
spec 499 1 1174
spec 498 122 7718
spec 7717 17 7719
spec 7701 5 7720
mp 513 1174 1174
intro 7722
intro 7723
mp 515 1174 7724
intro 7725
dne 7726
mp 512 7727 1308
intro 7728
dne 7729
mp 372 7721 7730
mp 444 7731 1174
mp 7679 7690 7732
mp 7622 7671 7733
spec 502 1 1174
spec 501 17 7735
mp 515 1174 4272
intro 7737
dne 7738
mp 368 7736 7739
mp 7614 7734 7740
mp 7604 7606 7741
mp 249 1174 7742
mp 372 1174 7730
imp 507 1315
all 7745
imp 7746 89
imp 1291 7747
imp 7748 89
imp 7749 89
imp 874 7750
mp 7749 1174 1174
intro 7752
intro 7753
mp 7751 1174 7754
intro 7755
dne 7756
mp 7746 1174 1174
intro 7758
intro 7759
mp 7748 7757 7760
intro 7761
dne 7762
spec 7745 1 7763
+ 433 69
= 7765 7597
imp 7766 89
all 7767
imp 7768 89
imp 7769 89
all 7770
imp 7771 89
spec 430 122 7605
= 7765 7615
imp 7774 89
all 7775
imp 7776 89
imp 7777 89
all 7778
imp 7779 89
+ 725 158
= 7781 7624
imp 7782 89
all 7783
imp 7784 89
imp 7785 89
all 7786
imp 7787 89
= 7781 7633
imp 7789 89
all 7790
imp 7791 89
imp 7792 89
all 7793
imp 7794 89
imp 7640 7795
imp 7788 7796
+ 965 467
= 7798 479
imp 7799 89
all 7800
imp 7801 89
imp 7802 89
all 7803
imp 7804 89
= 7798 470
imp 7806 89
all 7807
imp 7808 89
imp 7809 89
all 7810
imp 7811 89
imp 477 7812
imp 7805 7813
all 7814
spec 464 122 7668
spec 7815 17 7816
spec 7797 0 7817
+ 433 70
= 7607 7819
imp 7820 89
all 7821
imp 7822 89
imp 7823 89
all 7824
imp 7825 89
spec 7687 122 7689
= 70 725
imp 7828 89
all 7829
imp 7830 89
= 6204 7707
imp 7832 89
all 7833
imp 7834 89
imp 7835 89
all 7836
imp 7837 89
imp 7838 7640
imp 7831 7839
+ 122 987
+ 17 3356
= 7841 7842
imp 7843 89
all 7844
imp 7845 89
imp 7846 89
all 7847
imp 7848 89
imp 7849 477
imp 4686 7850
all 7851
spec 498 137 7718
spec 7852 17 7853
spec 7840 122 7854
mp 507 7855 1174
+ 137 1539
= 7691 7857
imp 7858 89
all 7859
imp 7860 89
imp 7861 89
all 7862
imp 7863 89
+ 725 991
= 7865 7707
imp 7866 89
all 7867
imp 7868 89
imp 7869 89
all 7870
imp 7871 89
+ 17 991
+ 725 1599
= 7873 7874
imp 7875 89
all 7876
imp 7877 89
imp 7878 89
all 7879
imp 7880 89
imp 7872 7881
+ 17 987
= 7883 6225
imp 7884 89
all 7885
imp 7886 89
imp 7887 89
all 7888
imp 7889 89
imp 7849 7890
all 7891
spec 489 137 1174
spec 7892 122 7893
spec 7882 17 7894
mp 7864 7895 1174
mp 6201 7856 7896
mp 7826 7827 7897
mp 7780 7818 7898
mp 368 7736 1174
mp 7614 7899 7900
mp 7772 7773 7901
mp 372 7764 7902
mp 507 7903 1174
intro 7904
intro 7905
gen 7906
mp 518 7744 7907
intro 7908
mp 521 7743 7909
intro 7910
intro 7911
intro 7912
gen 7913
gen 7914
gen 7915
gen 7916
mp 530 7595 7917
intro 7918
+ 0 469
= 468 7920
imp 7921 89
all 7922
imp 7923 89
imp 7924 89
all 7925
imp 7926 89
+ 17 6354
= 7928 418
imp 7929 89
all 7930
imp 7931 89
spec 7925 0 1174
+ 5 5014
= 7934 7597
spec 7930 1 1174
= 7928 1
+ 0 158
= 1 7938
= 7938 1
+ 0 2781
spec 3 2781 1174
= 7938 2
refl 7597
law 7944
subst 7943 70 2781 5298 7945
subst 7940 7941 2781 7942 7946
subst 7939 7597 2781 7947 7945
subst 5007 2781 7597 7948 5298
subst 610 70 7597 7949 5023
+ 5 0
add0 5
law 7952
= 7928 25
refl 7934
law 7955
subst 7954 5014 0 5016 7956
subst 7937 7951 5 7953 7957
subst 7937 5 7597 7950 7958
mp 7935 7936 7959
intro 7960
mp 7932 7933 7961
intro 7962
mp 7927 1174 7963
intro 7964
gen 7965
mp 428 1174 7966
intro 7967
dne 7968
intro 7969
gen 7970
gen 7971
mp 503 7919 7972
intro 7973
+ 122 1539
= 6193 7975
imp 7976 89
all 7977
imp 7978 89
imp 7979 89
all 7980
imp 7981 89
+ 137 1599
= 6204 7983
imp 7984 89
all 7985
imp 7986 89
imp 7987 89
all 7988
imp 7989 89
+ 725 987
+ 433 3356
= 7991 7992
imp 7993 89
all 7994
imp 7995 89
imp 7996 89
all 7997
imp 7998 89
* 965 536
+ 433 8000
= 8001 7983
imp 8002 89
all 8003
imp 8004 89
spec 7997 69 1174
* 725 69
+ 137 8007
* 725 70
+ 122 8009
= 8008 8010
spec 8003 70 1174
= 8001 1
* 988 5
+ 137 8014
* 1434 17
+ 433 8016
= 8017 1
+ 433 988
= 8019 1
= 6193 1
+ 122 4486
* 1434 5
+ 137 8023
= 8024 1
* 1 2865
+ 8026 122
* 965 158
+ 137 8028
= 1 8029
= 8029 1
+ 122 8026
= 138 3602
spec 15 122 1174
spec 8033 8026 8034
= 8029 138
= 8028 1
* 725 2781
* 965 895
= 8039 1
* 1 988
* 5 1434
= 8042 59
refl 8041
law 8044
subst 8043 988 2865 2885 8045
* 2891 17
* 3352 1
* 5 1599
= 8048 8049
spec 85 725 5723
spec 8050 17 8051
* 1539 17
* 991 122
= 8054 1219
spec 2883 1 2884
refl 8053
law 8057
subst 8055 1539 2891 8056 8058
= 1 8054
spec 3246 1 3247
spec 3189 17 8061
subst 8060 8053 8038 8062 8058
subst 8040 8053 8047 8059 8063
subst 8040 8047 8041 8052 8064
subst 8040 8041 8026 8046 8065
= 8028 1599
refl 8009
law 8068
subst 8067 70 2781 5298 8069
subst 8037 8038 8026 8066 8070
refl 8010
law 8072
subst 8036 8009 8026 8071 8073
subst 8031 8032 8027 8035 8074
subst 8030 8010 8027 8075 8073
= 8024 138
= 8023 1
* 2865 1
* 2923 5
= 8080 1
* 17 2891
* 122 3352
= 8083 1
* 2781 725
spec 5748 725 5749
* 70 725
* 158 965
= 8088 2882
refl 8087
law 8090
subst 8089 70 2781 5298 8091
= 1 8088
spec 1210 725 5757
subst 8093 8087 8082 8094 8091
subst 8084 8087 8085 8092 8095
subst 8084 8085 8026 8086 8096
* 17 1539
* 122 991
= 8099 316
refl 8098
law 8101
subst 8100 1539 2891 8056 8102
spec 3230 1 3231
subst 8081 8098 8082 8103 8104
subst 8081 8082 8026 8097 8105
= 8023 64
refl 4486
law 8108
subst 8107 988 2865 2885 8109
subst 8078 8079 8026 8106 8110
refl 8022
law 8112
subst 8077 4486 8026 8111 8113
subst 8025 8032 8027 8035 8114
subst 8025 8027 8010 8076 8115
+ 137 64
= 6193 8117
= 1 1434
refl 988
law 8120
subst 8119 988 433 1174 8121
refl 437
law 8123
subst 8118 433 988 8122 8124
subst 8021 8022 8010 8116 8125
subst 8020 437 8010 8126 1174
+ 433 2781
= 8017 8128
refl 8015
law 8130
subst 8129 988 433 1174 8131
subst 8018 435 8010 8127 8132
* 5 2865
+ 8134 137
= 1 8017
+ 137 8134
= 4983 3538
spec 15 137 1174
spec 8138 8134 8139
= 8017 4983
= 8016 1
* 2865 5
* 2923 17
= 8144 1
* 5 725
* 17 8146
* 122 4670
= 8148 1
* 888 725
spec 1207 725 1213
* 69 725
* 536 965
= 8153 2882
refl 8152
law 8155
subst 8154 69 888 1222 8156
= 1 8153
spec 1228 725 1233
subst 8158 8152 8147 8159 8156
subst 8149 8152 8150 8157 8160
subst 8149 8150 8134 8151 8161
* 17 1621
* 122 1376
= 8164 316
spec 2883 5 2884
refl 8163
law 8167
subst 8165 1621 8146 8166 8168
spec 3230 5 3231
subst 8145 8163 8147 8169 8170
subst 8145 8147 8134 8162 8171
= 8016 2781
refl 8014
law 8174
subst 8173 988 2865 2885 8175
subst 8142 8143 8134 8172 8176
subst 8141 8014 8134 8177 8131
subst 8018 8137 8135 8140 8178
subst 8136 8015 8135 8179 8131
= 8001 4983
= 8000 1
* 725 888
* 965 749
= 8184 1
* 5 988
* 17 1434
= 8187 70
refl 8186
law 8189
subst 8188 988 2865 2885 8190
* 8146 17
* 4670 1
* 17 1599
= 8193 8194
spec 1211 725 1212
spec 8195 17 8196
* 1621 17
* 1376 122
= 8199 1219
refl 8198
law 8201
subst 8200 1621 8146 8166 8202
= 1 8199
* 1376 1
* 965 70
= 8205 8206
spec 3246 5 3247
spec 8207 17 8208
subst 8204 8198 8183 8209 8202
subst 8185 8198 8192 8203 8210
subst 8185 8192 8186 8197 8211
subst 8185 8186 8134 8191 8212
= 8000 1599
refl 8007
law 8215
subst 8214 69 888 1222 8216
subst 8182 8183 8134 8213 8217
refl 8008
law 8219
subst 8181 8007 8134 8218 8220
subst 8013 8137 8135 8140 8221
subst 8013 8135 8015 8180 8222
subst 8013 8015 8010 8133 8223
mp 8011 8012 8224
intro 8225
mp 8005 8006 8226
intro 8227
mp 7999 1174 8228
intro 8229
gen 8230
mp 440 1174 8231
intro 8232
dne 8233
mp 7990 1174 8234
intro 8235
gen 8236
mp 443 1174 8237
intro 8238
dne 8239
mp 7982 1174 8240
intro 8241
gen 8242
mp 493 1174 8243
intro 8244
dne 8245
intro 8246
intro 8247
gen 8248
gen 8249
gen 8250
gen 8251
mp 500 7974 8252
intro 8253
spec 6199 1 1174
= 470 468
spec 6187 5 1174
+ 137 992
= 1 8258
refl 468
law 8260
subst 8259 468 470 1174 8261
mp 8256 8257 8262
intro 8263
mp 6189 8255 8264
intro 8265
mp 6201 1174 8266
intro 8267
gen 8268
mp 473 1174 8269
intro 8270
dne 8271
mp 6192 1174 8272
intro 8273
gen 8274
mp 476 1174 8275
intro 8276
dne 8277
intro 8278
gen 8279
gen 8280
gen 8281
mp 490 8254 8282
intro 8283
= 7691 7975
imp 8285 89
all 8286
imp 8287 89
imp 8288 89
all 8289
imp 8290 89
= 7865 7983
imp 8292 89
all 8293
imp 8294 89
imp 8295 89
all 8296
imp 8297 89
+ 965 987
= 8299 7992
imp 8300 89
all 8301
imp 8302 89
imp 8303 89
all 8304
imp 8305 89
+ 984 3376
+ 725 1029
= 8307 8308
imp 8309 89
all 8310
imp 8311 89
imp 8312 89
all 8313
imp 8314 89
* 984 143
+ 965 8316
= 8317 7992
imp 8318 89
all 8319
imp 8320 89
spec 8313 145 1174
* 965 145
+ 725 8323
* 965 25
+ 137 8325
= 8324 8326
spec 8319 25 1174
= 8317 1
+ 725 1434
+ 8330 991
+ 965 2976
+ 8332 2530
= 8333 1
+ 433 1376
+ 8335 991
+ 725 6700
+ 8337 2530
= 8338 1
+ 6204 1376
+ 725 2530
+ 8341 6700
= 8342 1
+ 7983 1376
+ 433 987
+ 8345 6700
= 8346 1
+ 4670 137
+ 2882 8348
* 984 145
+ 433 8350
= 1 8351
= 8351 1
+ 2882 4670
+ 137 8354
* 122 984
+ 3339 8356
+ 433 8357
= 8358 1
+ 137 4670
+ 2882 8360
+ 433 8356
+ 3339 8362
+ 3339 1
= 8363 8364
spec 8138 4670 8139
refl 8361
law 8367
subst 8365 8360 8348 8366 8368
+ 433 8364
+ 3339 4983
= 8370 8371
+ 725 8
+ 5 6878
= 8373 8374
all 8375
spec 34 137 1174
spec 8376 2882 8377
spec 8372 4670 8378
subst 8359 8361 8349 8369 8379
= 8351 4983
= 8350 1
* 965 42
+ 5 122
* 984 8384
= 8385 1
+ 1599 1376
+ 987 6700
= 8388 1
+ 2882 1376
+ 3339 6700
= 8391 8364
spec 3366 17 3367
refl 8390
law 8394
subst 8392 1376 4670 8393 8395
+ 1 6700
= 8388 8397
spec 3366 1 3367
refl 8387
law 8400
subst 8398 1599 2882 8399 8401
subst 8389 8390 8354 8396 8402
* 984 8
+ 987 3356
= 8404 8405
* 1001 8
+ 3376 1029
= 8407 8408
all 8409
spec 74 965 1174
spec 8410 1 8411
spec 8406 17 8412
subst 8386 8387 8354 8403 8413
= 8350 3356
+ 1 122
= 123 8416
spec 15 17 1174
spec 8417 1 8418
refl 8325
law 8420
subst 8415 25 42 8419 8421
subst 8382 8383 8354 8414 8422
refl 8326
law 8424
subst 8381 8325 8354 8423 8425
subst 8353 8355 8349 8380 8426
subst 8352 8326 8349 8427 8425
+ 2882 137
+ 8429 4670
+ 3339 433
+ 8431 8356
= 8432 1
+ 8431 1
= 8434 8371
+ 3342 5
+ 8436 1
+ 3342 8
= 8437 8438
all 8439
spec 23 2882 1174
spec 8440 137 8441
spec 8435 4670 8442
subst 8433 8361 8349 8369 8443
+ 8429 1376
+ 8431 6700
= 8446 8434
refl 8445
law 8448
subst 8447 1376 4670 8393 8449
= 8346 8397
= 8345 1
+ 137 2882
spec 8138 2882 8139
= 8345 4983
refl 7983
law 8456
subst 8455 1599 2882 8399 8457
subst 8452 8453 8429 8454 8458
refl 8344
law 8460
subst 8451 7983 8429 8459 8461
subst 8347 8445 8430 8450 8462
subst 8347 8430 8349 8444 8463
subst 8347 8349 8326 8428 8464
= 8342 8397
refl 8340
law 8467
subst 8466 6204 7983 1174 8468
subst 8343 8344 8326 8465 8469
+ 4670 433
+ 3352 8471
= 1 8342
+ 3352 433
+ 8474 4670
+ 3354 725
+ 8476 8356
= 8477 1
+ 433 4670
+ 3352 8479
+ 725 8356
+ 3354 8481
= 8482 3568
+ 1 725
= 6878 8484
spec 15 433 1174
spec 8485 4670 8486
refl 8480
law 8488
subst 8483 8479 8471 8487 8489
+ 8476 1
+ 3354 6878
= 8491 8492
spec 3534 433 3535
spec 8493 4670 8494
subst 8478 8480 8472 8490 8495
+ 8474 1376
+ 8476 6700
= 8498 8491
refl 8497
law 8500
subst 8499 1376 4670 8393 8501
= 8341 1
+ 433 3352
spec 8485 3352 8486
= 8341 6878
refl 6204
law 8507
subst 8506 991 3352 3368 8508
subst 8503 8504 8474 8505 8509
subst 8466 6204 8474 8510 8468
subst 8343 8497 8475 8502 8511
subst 8343 8475 8472 8496 8512
subst 8473 8340 8472 8513 8468
+ 8471 3352
+ 8356 725
+ 8516 3354
= 8517 1
+ 4670 8474
+ 8356 3568
+ 8356 1
+ 3354 8521
= 8520 8522
* 137 1001
+ 8524 8
+ 8524 1
+ 5 8526
= 8525 8527
all 8528
spec 34 4670 1174
spec 8529 3352 8530
spec 8523 433 8531
+ 4670 8504
+ 725 3354
+ 8356 8534
= 8535 8521
refl 8533
law 8537
subst 8536 8504 8474 8505 8538
+ 8516 1
+ 8356 6878
= 8540 8541
+ 8524 5
+ 8543 1
= 8544 8525
all 8545
spec 23 4670 1174
spec 8546 433 8547
spec 8542 3352 8548
subst 8518 8533 8519 8539 8549
subst 8518 8519 8472 8532 8550
+ 8471 991
+ 8516 2530
= 8553 8540
refl 8552
law 8555
subst 8554 991 3352 3368 8556
= 8338 3552
= 8337 1
= 8337 6878
refl 8335
law 8561
subst 8560 1376 4670 8393 8562
subst 8559 8479 8471 8487 8563
refl 8336
law 8565
subst 8558 8335 8471 8564 8566
subst 8339 8552 8515 8557 8567
subst 8339 8515 8472 8551 8568
subst 8339 8472 8340 8514 8569
subst 8339 8340 8326 8470 8570
= 8333 3552
refl 8331
law 8573
subst 8572 8330 8335 1174 8574
subst 8334 8336 8326 8571 8575
+ 2923 725
+ 3352 8577
= 1 8333
+ 8577 3352
* 137 984
+ 8581 965
+ 8582 3354
= 8583 1
+ 3352 725
+ 2923 8585
+ 8581 3568
+ 8581 1
+ 3354 8588
= 8587 8589
* 433 1001
+ 8591 8
+ 8591 1
+ 5 8593
= 8592 8594
all 8595
spec 34 2923 1174
spec 8596 3352 8597
spec 8590 725 8598
+ 725 3352
+ 2923 8600
+ 965 3354
+ 8581 8602
= 8603 8588
spec 2914 3352 2915
refl 8601
law 8606
subst 8604 8600 8585 8605 8607
+ 8582 1
+ 8581 2912
= 8609 8610
+ 8591 5
+ 8612 1
= 8613 8592
all 8614
spec 23 2923 1174
spec 8615 725 8616
spec 8611 3352 8617
subst 8584 8601 8586 8608 8618
subst 8584 8586 8578 8599 8619
+ 8577 991
+ 8582 2530
= 8622 8609
refl 8621
law 8624
subst 8623 991 3352 3368 8625
= 8332 1
+ 725 2923
spec 2914 2923 2915
= 8332 2912
spec 3366 122 3367
refl 8330
law 8632
subst 8630 1434 2923 8631 8633
subst 8627 8628 8577 8629 8634
subst 8572 8330 8577 8635 8574
subst 8334 8621 8580 8626 8636
subst 8334 8580 8578 8620 8637
subst 8579 8331 8578 8638 8574
+ 3352 2923
+ 725 8640
+ 3354 8581
+ 965 8642
= 8643 1
+ 3352 8628
+ 965 8581
+ 3354 8646
= 8647 3568
refl 8645
law 8649
subst 8648 8628 8577 8629 8650
+ 965 3568
+ 3354 2912
= 8652 8653
+ 984 8
+ 984 1
+ 5 8656
= 8655 8657
all 8658
spec 34 725 1174
spec 8659 3352 8660
spec 8654 2923 8661
subst 8644 8645 8578 8651 8662
= 8317 2912
= 8316 1
* 965 8384
+ 17 137
* 984 8667
= 8668 1
+ 991 1434
+ 2530 2976
= 8671 1
+ 3352 1434
+ 3354 2976
= 8674 3568
refl 8673
law 8676
subst 8675 1434 2923 8631 8677
+ 1 2976
= 8671 8679
refl 8670
law 8681
subst 8680 991 3352 3368 8682
subst 8672 8673 8640 8678 8683
* 984 25
+ 2530 3356
= 8685 8686
spec 8410 5 8411
spec 8687 122 8688
subst 8669 8670 8640 8684 8689
= 8316 3356
spec 8033 5 8034
refl 8323
law 8693
subst 8691 145 8384 8692 8694
subst 8665 8666 8640 8690 8695
refl 8324
law 8697
subst 8664 8323 8640 8696 8698
subst 8329 8641 8578 8663 8699
subst 8329 8578 8331 8639 8700
subst 8329 8331 8326 8576 8701
mp 8327 8328 8702
intro 8703
mp 8321 8322 8704
intro 8705
mp 8315 1174 8706
intro 8707
gen 8708
mp 7986 1174 8709
intro 8710
dne 8711
mp 8306 1174 8712
intro 8713
gen 8714
mp 7989 1174 8715
intro 8716
dne 8717
mp 8298 1174 8718
intro 8719
gen 8720
mp 440 1174 8721
intro 8722
dne 8723
mp 8291 1174 8724
intro 8725
gen 8726
mp 443 1174 8727
intro 8728
dne 8729
intro 8730
intro 8731
gen 8732
gen 8733
gen 8734
gen 8735
mp 466 8284 8736
intro 8737
+ 122 156
= 469 8739
imp 8740 89
all 8741
imp 8742 89
= 469 156
imp 8744 89
all 8745
imp 8746 89
+ 137 5
= 436 8748
imp 8749 89
all 8750
imp 8751 89
= 436 137
imp 8753 89
all 8754
imp 8755 89
imp 8752 8756
imp 5147 8757
= 1539 5
imp 8759 89
all 8760
imp 8761 89
= 1539 18
imp 8763 89
all 8764
imp 8765 89
= 1539 17
imp 8767 89
all 8768
imp 8769 89
imp 8766 8770
imp 8762 8771
all 8772
spec 415 122 1174
spec 8773 17 8774
spec 8758 158 8775
= 158 158
spec 8745 5 1174
mp 8777 8778 2826
intro 8779
mp 8747 8776 8780
= 316 417
spec 8741 1 1174
= 467 1
= 1 8739
refl 417
law 8786
subst 8785 417 418 1174 8787
+ 0 467
= 1 8789
= 8789 1
+ 0 1219
spec 3 1219 1174
= 8789 2
refl 418
law 8795
subst 8794 316 1219 5729 8796
subst 8791 8792 1219 8793 8797
subst 8790 418 1219 8798 8796
subst 8784 1219 418 8799 5729
subst 8784 418 417 8788 8800
mp 8782 8783 8801
intro 8802
mp 8743 8781 8803
mp 494 1174 8804
intro 8805
gen 8806
mp 421 1174 8807
intro 8808
dne 8809
mp 398 1174 8810
intro 8811
gen 8812
mp 424 1174 8813
intro 8814
dne 8815
intro 8816
gen 8817
gen 8818
mp 432 8738 8819
intro 8820
+ 5 17
= 316 8822
imp 8823 89
all 8824
imp 8825 89
= 469 18
imp 8827 89
all 8828
imp 8829 89
imp 8830 5461
imp 5790 8831
= 436 18
imp 8833 89
all 8834
imp 8835 89
imp 8836 5147
imp 5467 8837
all 8838
spec 410 17 1174
spec 8839 1 8840
spec 8832 5 8841
mp 406 8842 1174
spec 6487 1 6488
subst 5461 8 13 8844 1174
mp 8826 8843 8845
intro 8846
intro 8847
gen 8848
gen 8849
gen 8850
mp 416 8821 8851
intro 8852
+ 4191 1
= 8854 137
imp 8855 89
all 8856
imp 8857 89
spec 102 137 1174
subst 8762 0 17 4385 8859
intro 8860
= 123 0
imp 8862 89
all 8863
imp 8864 89
spec 244 17 1174
+ 122 137
+ 8867 1
+ 0 137
= 8868 8869
imp 8870 89
all 8871
imp 8872 89
+ 8748 1
= 8874 4388
imp 8875 89
all 8876
imp 8877 89
= 138 0
imp 8879 89
all 8880
imp 8881 89
imp 8878 8882
+ 433 5
+ 8884 1
= 8885 18
imp 8886 89
all 8887
imp 8888 89
imp 8889 4987
all 8890
spec 176 17 1174
spec 8891 0 8892
spec 8883 122 8893
= 8854 8869
imp 8895 89
all 8896
imp 8897 89
= 8868 4191
imp 8899 89
all 8900
imp 8901 89
+ 137 433
+ 8903 1
= 8904 960
imp 8905 89
all 8906
imp 8907 89
+ 960 1
= 8909 5
imp 8910 89
all 8911
imp 8912 89
= 8904 5
imp 8914 89
all 8915
imp 8916 89
imp 8913 8917
imp 8908 8918
+ 0 122
+ 2869 1
= 8921 17
imp 8922 89
all 8923
imp 8924 89
= 8921 5
imp 8926 89
all 8927
imp 8928 89
imp 118 8929
imp 8925 8930
all 8931
+ 17 122
spec 135 8933 1174
spec 8932 939 8934
spec 8919 8920 8935
= 8933 939
= 8867 1
imp 8938 8917
spec 120 8933 1174
spec 8939 939 8940
= 1 4191
spec 8033 17 8034
refl 939
law 8944
subst 8942 939 8933 8943 8945
mp 8937 8941 8946
mp 8902 8936 8947
= 138 8869
imp 8949 89
all 8950
imp 8951 89
= 8909 433
imp 8953 89
all 8954
imp 8955 89
imp 4991 8913
imp 8956 8957
+ 2860 1
= 8959 17
imp 8960 89
all 8961
imp 8962 89
= 8959 5
imp 8964 89
all 8965
imp 8966 89
imp 118 8967
imp 8963 8968
all 8969
spec 135 939 1174
spec 8970 122 8971
spec 8958 8920 8972
mp 8858 8973 1174
= 122 8920
= 137 1
imp 8976 4991
spec 120 122 1174
spec 8977 8920 8978
= 1 8869
spec 3 122 1174
refl 8920
law 8982
subst 8980 8920 122 8981 8983
mp 8975 8979 8984
mp 8952 8974 8985
mp 8898 8948 8986
mp 8873 8894 8987
mp 8865 8866 8988
mp 309 8861 8989
intro 8990
= 6636 137
imp 8992 89
all 8993
imp 8994 89
= 8854 434
imp 8996 89
all 8997
imp 8998 89
= 8909 988
imp 9000 89
all 9001
imp 9002 89
+ 988 1
= 9004 5
imp 9005 89
all 9006
imp 9007 89
imp 9008 8913
imp 9003 9009
spec 8970 469 8971
spec 9010 122 9011
= 939 469
= 4191 1
imp 9014 8913
spec 120 939 1174
spec 9015 469 9016
= 1 434
refl 469
law 9019
subst 9018 469 939 1174 9020
mp 9013 9017 9021
mp 8999 9012 9022
= 5112 137
imp 9024 89
all 9025
imp 9026 89
= 6636 992
imp 9028 89
all 9029
imp 9030 89
= 9004 2862
imp 9032 89
all 9033
imp 9034 89
+ 2862 1
= 9036 5
imp 9037 89
all 9038
imp 9039 89
imp 9040 9008
imp 9035 9041
+ 1434 1
= 9043 17
imp 9044 89
all 9045
imp 9046 89
= 9043 5
imp 9048 89
all 9049
imp 9050 89
imp 118 9051
imp 9047 9052
all 9053
spec 135 469 1174
spec 9054 467 9055
spec 9042 122 9056
= 4983 433
imp 9058 89
all 9059
imp 9060 89
= 6878 725
imp 9062 89
all 9063
imp 9064 89
= 9004 1621
imp 9066 89
all 9067
imp 9068 89
imp 118 9069
imp 9065 9070
= 2912 965
imp 9072 89
all 9073
imp 9074 89
+ 1376 1
= 9076 991
imp 9077 89
all 9078
imp 9079 89
imp 118 9080
imp 9075 9081
all 9082
= 8656 122
imp 9084 89
all 9085
imp 9086 89
+ 2530 1
= 9088 158
imp 9089 89
all 9090
imp 9091 89
imp 118 9092
imp 9087 9093
all 9094
all 9095
spec 167 137 1174
spec 9096 137 9097
spec 9083 1 9098
spec 9071 5 9099
spec 107 137 1174
mp 9061 9100 9101
mp 214 9102 7457
mp 9031 9057 9103
= 467 122
= 992 1
imp 9106 9040
spec 120 467 1174
spec 9107 122 9108
mp 9105 9109 1174
mp 9027 9104 9110
mp 8995 9023 9111
mp 8858 8991 9112
mp 5794 1174 9113
intro 9114
= 1539 137
imp 9116 89
all 9117
imp 9118 89
spec 9117 1 1174
= 6185 4191
+ 1 1621
= 9122 3602
= 1621 137
imp 9123 9124
+ 1 1376
= 9126 13
= 1376 5
imp 9127 9128
all 9129
spec 46 436 1174
spec 9130 122 9131
spec 9125 137 9132
= 7691 1
+ 2862 1621
= 9135 1
* 725 145
= 9137 1
= 9137 1539
refl 4771
law 9140
subst 9139 25 5 1174 9141
subst 9138 434 4191 1174 9142
= 1 9137
* 725 123
+ 2862 1539
= 9145 9146
* 965 8
+ 991 1599
= 9148 9149
all 9150
spec 74 433 1174
spec 9151 17 9152
spec 9147 1 9153
subst 9144 4771 4772 9154 9141
subst 9136 4771 4191 9143 9155
= 7691 9122
= 1 2862
refl 992
law 9159
subst 9158 992 137 1174 9160
refl 6185
law 9162
subst 9157 137 992 9161 9163
subst 9134 4772 4191 9156 9164
mp 9121 9133 9165
mp 5791 9120 9166
intro 9167
mp 9119 1174 9168
intro 9169
gen 9170
mp 117 1174 9171
intro 9172
dne 9173
mp 5794 1174 9174
intro 9175
mp 210 9115 9176
intro 9177
dne 9178
mp 5794 1174 9179
intro 9180
gen 9181
mp 4746 1174 9182
intro 9183
dne 9184
mp 5790 1174 9185
intro 9186
gen 9187
mp 397 1174 9188
intro 9189
dne 9190
intro 9191
intro 9192
gen 9193
gen 9194
gen 9195
mp 411 8853 9196
intro 9197
mp 378 1174 1174
intro 9199
intro 9200
mp 380 1174 9201
intro 9202
dne 9203
mp 377 9204 4219
intro 9205
dne 9206
mp 249 1174 9207
mp 380 1174 4272
intro 9209
dne 9210
mp 368 1174 9211
mp 881 1174 1174
intro 9213
intro 9214
mp 883 4650 9215
intro 9216
dne 9217
spec 880 1 9218
mp 372 9219 1174
mp 368 9220 1174
intro 9221
intro 9222
gen 9223
mp 384 9212 9224
intro 9225
mp 387 9208 9226
intro 9227
intro 9228
gen 9229
gen 9230
gen 9231
mp 394 9198 9232
intro 9233
+ 17 51
+ 9235 1
+ 5 51
= 9236 9237
imp 9238 89
all 9239
imp 9240 89
= 8874 18
imp 9242 89
all 9243
imp 9244 89
imp 9245 5064
all 9246
spec 176 5 1174
spec 9247 1 9248
spec 174 51 9249
= 179 9237
imp 9251 89
all 9252
imp 9253 89
= 9236 178
imp 9255 89
all 9256
imp 9257 89
+ 122 51
+ 9259 1
= 9260 272
imp 9261 89
all 9262
imp 9263 89
= 9260 5
imp 9265 89
all 9266
imp 9267 89
imp 5967 9268
imp 9264 9269
+ 1 51
+ 137 51
+ 9272 1
= 9273 17
imp 9274 89
all 9275
imp 9276 89
= 9273 5
imp 9278 89
all 9279
imp 9280 89
imp 118 9281
imp 9277 9282
all 9283
spec 135 9237 1174
spec 9284 6 9285
spec 9270 9271 9286
= 9237 6
= 9235 1
imp 9289 9268
spec 120 9237 1174
spec 9290 6 9291
+ 51 5
= 1 178
= 178 1
spec 6487 51 6488
= 1 9235
s 7951
s 4355
= 9299 203
refl 9298
law 9301
subst 9300 7951 5 7953 9302
addS 5 0
law 9304
subst 9289 9298 6 9303 9305
refl 9237
law 9307
subst 9297 9237 6 9306 9308
subst 9295 9237 9293 9296 9309
refl 6
law 9311
subst 9294 6 9293 9310 9312
subst 9289 9293 6 9313 9296
mp 9288 9292 9314
mp 9258 9287 9315
= 7 9237
imp 9317 89
all 9318
imp 9319 89
imp 196 5967
imp 6895 9321
= 568 17
imp 9323 89
all 9324
imp 9325 89
imp 118 6837
imp 9326 9327
all 9328
spec 135 6 1174
spec 9329 203 9330
spec 9322 9271 9331
mp 183 9332 1174
= 203 9271
= 6 1
imp 9335 196
spec 120 203 1174
spec 9336 9271 9337
= 1 9237
spec 15 1 1174
spec 14 51 9340
refl 9271
law 9342
subst 9339 9271 260 9341 9343
= 9237 1
+ 1 0
s 9346
= 9298 203
add0 1
law 9349
refl 9347
law 9351
subst 9348 9346 1 9350 9352
addS 1 0
law 9354
subst 9345 9347 203 9353 9355
subst 9339 9271 203 9356 9343
subst 9335 9271 260 9341 9357
subst 9335 260 9271 9344 9358
mp 9334 9338 9359
mp 9320 9333 9360
mp 9254 9316 9361
mp 9241 9250 9362
intro 9363
gen 9364
gen 9365
mp 364 9234 9366
intro 9367
imp 328 89
all 9369
imp 9370 89
imp 6409 89
all 9372
imp 9373 89
spec 9372 1 1174
imp 541 6409
imp 608 6440
all 9377
imp 6535 6466
all 9379
all 9380
spec 332 122 1174
spec 9381 17 9382
spec 9378 5 9383
spec 9376 1 9384
mp 299 9385 1174
mp 328 9375 9386
intro 9387
mp 9374 1174 9388
intro 9389
gen 9390
mp 301 1174 9391
intro 9392
dne 9393
mp 9371 1174 9394
intro 9395
gen 9396
mp 304 7483 9397
intro 9398
dne 9399
mp 359 1174 9400
intro 9401
= 5 5
imp 201 9403
+ 59 17
= 9405 17
imp 9406 89
all 9407
imp 9408 89
imp 9409 89
imp 196 9410
imp 9411 89
imp 264 9412
imp 9413 89
imp 9404 9414
imp 9415 89
spec 357 5 1174
intro 4366
mp 9404 1174 9418
mp 9413 9419 7547
intro 9420
mp 9416 9417 9421
intro 9422
mp 359 1174 9423
intro 9424
mp 202 9402 9425
intro 9426
dne 9427
gen 9428
gen 9429
mp 361 9368 9430
intro 9431
mp 311 1174 7581
mp 294 1174 7575
spec 319 5 1174
mp 298 1174 6550
intro 9436
dne 9437
mp 296 9435 9438
intro 9439
mp 321 9434 9440
intro 9441
intro 9442
mp 325 9433 9443
intro 9444
intro 9445
gen 9446
gen 9447
gen 9448
gen 9449
mp 333 9432 9450
intro 9451
spec 265 1 1174
mp 264 9453 1174
imp 6315 89
all 9455
imp 9456 89
imp 6328 89
all 9458
imp 9459 89
subst 335 5 203 1174 4366
= 7 178
imp 9462 89
all 9463
imp 9464 89
+ 6911 5
= 9466 137
imp 9467 89
all 9468
imp 9469 89
imp 9470 89
imp 9465 9471
imp 9472 89
imp 9473 89
all 9474
spec 289 1 1174
spec 288 17 9476
+ 6923 1
= 9478 433
imp 9479 89
imp 5951 9480
imp 9481 89
imp 9482 89
all 9483
imp 9484 89
imp 9485 89
all 9486
imp 9487 89
= 7 569
imp 9489 89
all 9490
imp 9491 89
+ 574 1
= 9493 725
imp 9494 89
imp 9492 9495
imp 9496 89
imp 9497 89
all 9498
imp 9499 89
imp 9500 89
all 9501
imp 9502 89
spec 9501 1 1174
= 179 272
imp 9505 89
all 9506
imp 9507 89
imp 9508 9468
imp 9509 89
spec 9483 5 1174
mp 9508 1174 1174
mp 9467 9512 1174
intro 9513
mp 9510 9511 9514
intro 9515
mp 9485 9504 9516
intro 9517
mp 9503 1174 9518
intro 9519
gen 9520
mp 9469 1174 9521
intro 9522
dne 9523
intro 9524
mp 9470 1174 1174
intro 9526
intro 9527
mp 9472 1174 9528
intro 9529
dne 9530
mp 9470 9525 9531
intro 9532
mp 9465 1174 1174
intro 9534
intro 9535
mp 9472 1174 9536
intro 9537
dne 9538
mp 9465 9533 9539
intro 9540
mp 9473 9541 1174
mp 9488 1174 9542
intro 9543
gen 9544
mp 9475 9477 9545
intro 9546
dne 9547
subst 9460 203 5 9461 9548
mp 9457 1174 9549
intro 9550
gen 9551
mp 206 9454 9552
intro 9553
dne 9554
intro 9555
gen 9556
gen 9557
mp 308 9452 9558
intro 9559
= 278 178
imp 9561 89
all 9562
imp 9563 89
imp 9564 89
imp 276 9565
imp 9566 89
imp 9567 89
all 9568
imp 9569 89
imp 288 9570
all 9571
= 9466 0
imp 9573 89
all 9574
imp 9575 89
imp 9576 89
imp 9465 9577
imp 9578 89
imp 9579 89
all 9580
imp 9581 89
ind 288
+ 58 0
= 9584 0
imp 9585 89
all 9586
imp 9587 89
imp 9588 89
imp 270 9589
imp 9590 89
spec 9580 0 1174
spec 270 1 1174
mp 270 1174 9593
* 203 0
+ 9595 0
= 9596 0
spec 9586 0 1174
* 6 0
+ 9599 0
= 9600 1
mul0 203
law 9602
add0 9595
law 9604
subst 9601 9595 0 9603 9605
mp 9597 9598 9606
intro 9607
mp 9588 9594 9608
intro 9609
mp 9591 9592 9610
intro 9611
mp 9582 9583 9612
+ 577 5
= 9614 272
imp 9615 89
all 9616
imp 9617 89
imp 9618 89
imp 5951 9619
imp 9620 89
imp 9621 89
all 9622
imp 9623 89
mp 282 1174 1174
intro 9625
intro 9626
mp 284 1174 9627
intro 9628
dne 9629
* 569 1
+ 9631 5
= 9632 567
imp 9633 89
all 9634
imp 9635 89
imp 9636 89
imp 9492 9637
imp 9638 89
imp 9639 89
all 9640
imp 9641 89
= 6 272
imp 9643 89
s 178
+ 9645 1
= 9646 567
imp 9647 89
all 9648
imp 9649 89
+ 577 178
= 9651 272
imp 9652 89
all 9653
imp 9654 89
imp 9655 89
imp 9650 9656
imp 9657 89
spec 9640 6 1174
= 179 567
imp 9660 89
all 9661
imp 9662 89
imp 9295 89
s 272
+ 9665 1
= 9666 5
imp 9667 89
all 9668
imp 9669 89
imp 9664 9670
imp 5967 9671
spec 220 6 1174
spec 9672 272 9673
mp 9663 9674 1174
mp 9644 9675 1174
mp 9650 1174 9676
+ 277 6
= 9678 178
spec 9653 1 1174
+ 574 178
= 9681 1
s 278
+ 574 17
s 9684
= 9685 203
refl 9683
law 9687
subst 9686 278 17 1174 9688
addS 277 5
law 9690
subst 9682 9683 178 9689 9691
mp 9679 9680 9692
intro 9693
mp 9655 9677 9694
intro 9695
mp 9658 9659 9696
intro 9697
mp 9642 1174 9698
intro 9699
+ 577 0
= 9701 272
imp 9702 89
all 9703
imp 9704 89
imp 9705 89
imp 6833 9706
imp 9707 89
spec 9640 0 1174
spec 270 122 1174
mp 6833 1174 9710
* 272 203
+ 9712 0
= 9713 178
spec 9703 203 1174
+ 7340 0
= 9716 1
+ 277 272
= 7183 1
+ 64 1
+ 64 178
= 9720 9721
= 1 567
subst 9294 6 272 1174 9312
refl 272
law 9725
subst 9723 272 6 9724 9726
+ 58 6
refl 9728
law 9729
subst 9722 6 272 9727 9730
subst 9719 9678 178 9692 9731
mulS 272 1
law 9733
add0 9712
law 9735
subst 9717 9712 9718 9734 9736
subst 9717 9718 178 9732 9737
mp 9714 9715 9738
intro 9739
mp 9705 9711 9740
intro 9741
mp 9708 9709 9742
intro 9743
mp 9642 1174 9744
intro 9745
mp 9644 9700 9746
intro 9747
dne 9748
mp 9642 1174 9749
intro 9750
gen 9751
mp 281 9630 9752
intro 9753
dne 9754
intro 9755
mp 276 1174 1174
intro 9757
intro 9758
mp 284 1174 9759
intro 9760
dne 9761
mp 276 9756 9762
mp 9624 1174 9763
intro 9764
gen 9765
mp 287 1174 9766
intro 9767
dne 9768
intro 9769
gen 9770
mp 9572 9613 9771
gen 9772
mp 290 9560 9773
intro 9774
gen 7571
mp 271 9775 9776
intro 9777
spec 208 1 1174
mp 202 9779 7545
intro 9780
gen 9781
mp 266 9778 9782
intro 9783
mp 102 1174 4283
spec 92 1 1174
mp 92 1174 9786
intro 1174
intro 9788
gen 9789
mp 252 9787 9790
intro 9791
mp 255 9785 9792
intro 9793
gen 9794
mp 259 9784 9795
intro 9796
spec 224 1 1174
spec 223 0 9798
mp 243 9799 1174
mp 112 9800 4442
intro 9801
gen 9802
mp 245 9797 9803
intro 9804
imp 127 89
= 231 230
= 123 137
imp 9808 89
all 9809
imp 9810 89
= 230 5611
imp 9812 6016
imp 9811 9813
= 5611 231
imp 9815 609
imp 5064 9816
all 9817
spec 236 5 1174
spec 9818 17 9819
spec 9814 1 9820
imp 4980 89
imp 9822 5934
spec 216 17 1174
spec 9823 5 9824
mp 9806 9825 1174
mp 687 9821 9826
* 122 6
= 1 9828
refl 230
law 9830
subst 9829 230 231 1174 9831
mp 9807 9827 9832
subst 335 5 17 9833 4366
mp 37 1174 9834
intro 9835
= 5611 230
= 122 17
imp 9837 9838
imp 142 9839
* 137 203
= 9841 231
imp 9842 6641
imp 4987 9843
all 9844
spec 236 17 1174
spec 9845 5 9846
spec 9840 1 9847
mp 127 9848 1174
mp 232 9849 1174
mp 37 1174 9850
intro 9851
mp 9806 9836 9852
intro 9853
dne 9854
intro 9855
gen 9856
gen 9857
gen 9858
mp 240 9805 9859
intro 9860
* 1 6
= 9862 0
= 137 138
+ 137 0
= 1 9865
refl 6358
law 9867
subst 9866 6358 122 6360 9868
subst 9864 0 1 4925 9869
subst 8976 123 17 1174 9870
intro 9871
= 9720 0
+ 888 1
= 9874 0
imp 9875 201
spec 228 64 1174
spec 9876 1 9877
+ 888 5
= 9879 1
* 5 178
= 1 9881
mulS 1 5
law 9883
refl 9862
law 9885
subst 9882 9862 9720 9884 9886
subst 9880 9862 0 1174 9887
mp 9873 9878 9888
mp 201 9872 9889
intro 9890
+ 9828 9862
+ 9828 0
= 9892 9893
+ 1 9881
= 9895 9346
= 9881 0
imp 9896 9897
* 17 272
+ 1 9899
= 9900 13
= 9899 5
imp 9901 9902
all 9903
spec 46 9862 1174
spec 9904 0 9905
spec 9898 9828 9906
* 137 178
+ 9908 9881
= 9909 1
* 123 6
* 8748 178
= 9912 1
* 17 6
* 122 178
= 9915 1
+ 9908 0
= 1 9917
add0 9828
law 9919
refl 9893
law 9921
subst 9918 9893 9828 9920 9922
= 1 9908
refl 9828
law 9925
subst 9924 9828 9914 1174 9926
subst 9916 9828 9893 9923 9927
* 1 178
= 9912 9929
refl 9911
law 9931
subst 9930 123 17 1174 9932
subst 9913 9914 9893 9928 9933
+ 895 122
+ 64 9935
+ 1 9936
= 1 9912
* 8416 9293
+ 5 137
+ 51 17
* 9940 9941
= 9942 1
+ 1 64
+ 9944 9935
+ 5 888
+ 9946 1
+ 5 9874
= 9947 9948
spec 23 1 1174
spec 22 64 9950
spec 9949 9935 9951
* 1 9293
* 122 9293
+ 9953 9954
* 5 9941
* 137 9941
+ 9956 9957
= 9958 1
+ 9944 9954
+ 9946 9957
= 9961 9947
= 9957 1
+ 122 895
spec 8033 895 8034
+ 4511 158
+ 4471 156
= 9967 1
+ 122 158
+ 137 156
= 9970 138
refl 9969
law 9972
subst 9971 158 895 1240 9973
+ 1 156
= 9967 9975
refl 9966
law 9977
subst 9976 4511 122 4513 9978
subst 9968 9969 9964 9974 9979
* 137 260
+ 4471 469
= 9981 9982
* 433 8
+ 434 436
= 9984 9985
all 9986
spec 74 122 1174
spec 9987 51 9988
spec 9983 5 9989
subst 9963 9966 9964 9980 9990
subst 9963 9964 9935 9965 9991
refl 9960
law 9993
subst 9962 9954 9935 9992 9994
+ 1 9957
= 9958 9996
= 9956 1
+ 52 64
+ 5068 888
+ 1 888
= 10000 10001
spec 53 1 1174
refl 9999
law 10004
subst 10002 52 1 10003 10005
* 5 260
+ 5068 59
= 10007 10008
spec 74 1 1174
spec 73 51 10010
spec 10009 5 10011
subst 9998 9999 9944 10006 10012
refl 9955
law 10014
subst 9997 9953 9944 10013 10015
subst 9959 9960 9945 9995 10016
* 9940 1
+ 59 469
= 10018 10019
spec 80 1 1174
spec 79 122 10021
spec 10020 9293 10022
subst 9943 9955 9945 10017 10023
subst 9943 9945 9937 9952 10024
* 8416 6
* 9940 178
= 10027 10018
refl 10026
law 10029
subst 10028 6 9293 9310 10030
spec 8033 1 8034
subst 9930 123 8416 10032 9932
subst 9913 10026 9939 10031 10033
subst 9913 9939 9937 10025 10034
subst 9938 9911 9937 10035 9932
+ 9935 9944
+ 744 137
+ 10038 9946
= 10039 1
+ 64 122
+ 1 10041
+ 895 10042
+ 888 137
+ 5 10044
+ 744 10045
= 10046 1
+ 895 10041
+ 1 10048
+ 744 10044
+ 5 10050
= 10051 8
+ 744 9874
+ 744 1
+ 888 10054
= 10053 10055
+ 1123 8
+ 1123 1
+ 5 10058
= 10057 10059
all 10060
spec 34 895 1174
spec 10061 64 10062
spec 10056 122 10063
refl 10049
law 10065
subst 10052 10048 9936 10064 10066
+ 744 8
+ 5 10054
= 10068 10069
spec 10061 1 10062
spec 10070 10041 10071
subst 10047 10049 9937 10067 10072
+ 122 9944
+ 895 10074
+ 137 9946
+ 744 10076
= 10077 10054
= 10076 1
+ 122 64
+ 1 10080
+ 137 888
+ 5 10082
= 10083 8
spec 8033 64 8034
refl 10081
law 10086
subst 10084 10080 10041 10085 10087
+ 137 8
+ 5 138
= 10089 10090
+ 433 8
+ 5 4983
= 10092 10093
all 10094
spec 34 122 1174
spec 10095 1 10096
spec 10091 64 10097
subst 10079 10081 10042 10088 10098
refl 10075
law 10100
subst 10078 10074 10042 10099 10101
+ 10038 1
+ 744 138
= 10103 10104
+ 1123 5
+ 10106 1
= 10107 10057
all 10108
spec 23 895 1174
spec 10109 122 10110
spec 10105 9944 10111
subst 10040 10075 10043 10102 10112
subst 10040 10043 9937 10073 10113
+ 9935 9862
+ 10038 9881
= 10116 10103
= 9881 1
= 9881 59
subst 10119 6 9293 9310 9886
subst 10118 9953 9944 10013 10120
refl 10115
law 10122
subst 10117 9862 9944 10121 10123
= 9909 9895
= 9908 1
= 9908 469
subst 10127 6 9293 9310 9926
subst 10126 9954 9935 9992 10128
refl 9892
law 10130
subst 10125 9828 9935 10129 10131
subst 9910 10115 10037 10124 10132
subst 9910 10037 9937 10114 10133
subst 9910 9937 9911 10036 10134
subst 9910 9911 9893 9934 10135
mp 9894 9907 10136
mp 9863 9891 10137
mp 9838 1174 10138
intro 10139
gen 10140
mp 126 1174 10141
intro 10142
dne 10143
intro 10144
intro 10145
gen 10146
gen 10147
gen 10148
mp 237 9861 10149
intro 10150
+ 5 203
= 10152 0
= 203 0
imp 10153 10154
imp 227 10155
all 10156
= 9346 0
imp 10158 7524
ind 227
mp 10159 10160 7540
= 9 0
nz 8
law 10163
s 18
= 10165 1
+ 17 6
= 1 10167
addS 5 1
law 10169
refl 10152
law 10171
subst 10168 10152 9 10170 10172
subst 10166 10152 0 1174 10173
mp 10162 10164 10174
intro 10175
dne 10176
intro 10177
intro 10178
gen 10179
mp 10157 10161 10180
gen 10181
mp 229 10151 10182
intro 10183
= 179 17
imp 10185 89
all 10186
imp 10187 89
spec 191 5 1174
spec 9329 1 9330
spec 5969 5 10190
imp 611 5967
imp 131 10192
spec 220 5 1174
spec 10193 1 10194
mp 118 10195 1174
mp 197 10196 1174
mp 196 10191 10197
mp 214 10198 1174
mp 10188 10189 10199
intro 10200
dne 10201
intro 10202
intro 10203
gen 10204
gen 10205
mp 225 10184 10206
intro 10207
mp 202 9779 1174
= 568 122
imp 10210 89
all 10211
imp 10212 89
spec 10211 1 1174
+ 567 5
= 10215 1
= 1 143
refl 145
law 10218
subst 10217 145 17 1174 10219
subst 310 17 145 10220 4384
= 10215 138
+ 51 8416
+ 122 203
+ 137 6
= 1 10225
= 10225 1
+ 122 260
+ 137 9293
= 10229 1
+ 51 123
+ 51 8748
= 10232 260
refl 10231
law 10234
subst 10233 123 8416 10032 10235
+ 137 260
+ 51 138
= 10237 10238
spec 10095 51 10096
spec 10239 1 10240
subst 10230 10231 10223 10236 10241
= 10225 138
refl 10224
law 10244
subst 10243 203 260 9358 10245
subst 10227 10228 10223 10242 10246
subst 10226 10224 10223 10247 10245
+ 51 122
+ 10249 1
+ 51 137
+ 10251 5
= 10252 1
+ 10251 1
= 10254 10238
+ 9293 1
+ 51 8
= 10256 10257
all 10258
spec 23 51 1174
spec 10259 122 10260
spec 10255 1 10261
subst 10253 10231 10223 10236 10262
= 10215 13
= 567 1
spec 8033 51 8034
= 1 9272
= 9272 1
s 6358
s 9865
= 10270 203
refl 10269
law 10272
subst 10271 6358 122 6360 10273
addS 122 0
law 10275
subst 10268 10269 272 10274 10276
refl 9259
law 10278
subst 10267 9259 272 10277 10279
subst 10265 9259 10249 10266 10280
refl 589
law 10282
subst 10264 272 10249 10281 10283
subst 10216 10250 10223 10263 10284
subst 10216 10223 10224 10248 10285
subst 10222 203 5 9461 10286
subst 10216 145 17 10221 10287
mp 5960 10214 10288
intro 10289
mp 10213 1174 10290
intro 10291
gen 10292
mp 206 10209 10293
intro 10294
dne 10295
mp 5963 1174 10296
intro 10297
= 122 123
= 1 6358
refl 4355
law 10301
subst 10300 4355 17 4357 10302
subst 10299 0 1 4925 10303
subst 6615 25 5 1174 10304
mp 37 1174 10305
intro 10306
dne 10307
mp 5963 1174 10308
intro 10309
mp 202 10298 10310
intro 10311
dne 10312
mp 5963 1174 10313
intro 10314
gen 10315
mp 117 1174 10316
intro 10317
dne 10318
intro 10319
intro 10320
gen 10321
gen 10322
mp 221 10208 10323
intro 10324
imp 196 89
= 8 178
imp 10327 89
all 10328
imp 10329 89
imp 10326 10330
all 10331
imp 216 10332
all 10333
imp 112 89
imp 10335 243
all 10336
ind 216
mp 112 1174 4442
intro 10339
dne 10340
intro 10341
gen 10342
mp 10337 10338 10343
= 8 567
imp 10345 89
all 10346
imp 10347 89
spec 185 1 1174
spec 184 17 10349
spec 9823 1 1174
imp 4980 6861
spec 185 17 1174
spec 10352 1 10353
mp 131 10354 1174
subst 6837 203 5 9461 10355
mp 5963 1174 10356
intro 10357
mp 7453 10351 10358
mp 4885 10350 10359
subst 10348 203 5 9461 10360
mp 5863 1174 10361
intro 10362
gen 10363
mp 206 10209 10364
intro 10365
dne 10366
mp 10330 1174 10367
intro 10368
= 8 272
imp 10370 89
all 10371
imp 10372 89
spec 112 6 1174
subst 10373 0 1 4925 10374
mp 10330 1174 10375
intro 10376
mp 202 10369 10377
intro 10378
dne 10379
intro 10380
gen 10381
intro 10382
gen 10383
mp 10334 10344 10384
mp 217 10325 10385
intro 10386
imp 10154 89
= 6 203
imp 10389 89
all 10390
imp 10391 89
imp 10388 10392
imp 208 10393
all 10394
imp 7524 89
= 0 203
imp 10397 89
all 10398
imp 10399 89
imp 10396 10400
ind 208
mp 7524 1174 4435
intro 10403
dne 10404
intro 10405
mp 10401 10402 10406
= 203 203
spec 10390 1 1174
refl 203
law 10410
mp 10408 10409 10411
intro 10412
intro 10413
intro 10414
gen 10415
mp 10395 10407 10416
mp 209 10387 10417
intro 10418
mp 196 10191 1174
spec 120 1 1174
spec 119 5 10421
subst 335 5 1 1174 4366
mp 4904 10422 10423
mp 214 10420 10424
mp 10188 10189 10425
intro 10426
intro 10427
gen 10428
gen 10429
mp 200 10419 10430
intro 10431
nz 1
law 10433
= 10152 7951
+ 1 6
= 10436 9346
= 6 0
imp 10437 10438
+ 1 178
= 10440 13
= 178 5
imp 10441 10442
all 10443
spec 46 203 1174
spec 10444 0 10445
spec 10439 5 10446
= 10167 1
+ 178 5
= 10449 1
= 1 4355
refl 7951
law 10452
subst 10451 7951 5 7953 10453
subst 10450 5 7951 10454 1174
+ 51 13
= 1 10449
+ 9941 5
= 10458 1
+ 51 18
= 10460 260
refl 10257
law 10462
subst 10461 8 13 8844 10463
+ 9941 1
+ 51 25
= 10465 10466
spec 10259 5 10260
spec 10467 1 10468
subst 10459 10257 10456 10464 10469
= 10449 13
refl 7
law 10472
subst 10471 6 9293 9310 10473
subst 10450 10256 10456 10470 10474
subst 10457 7 10456 10475 10473
+ 5 260
+ 17 9293
= 10478 1
+ 17 260
= 10480 10466
+ 122 8
+ 5 123
= 10482 10483
all 10484
spec 34 5 1174
spec 10485 51 10486
spec 10481 1 10487
subst 10479 10257 10456 10464 10488
= 10167 25
subst 10490 203 260 9358 10172
subst 10448 10477 10456 10489 10491
subst 10448 10456 7 10476 10492
subst 10448 7 7951 10455 10493
mp 10435 10447 10494
mp 10154 10434 10495
mp 89 1174 10496
intro 10497
gen 10498
mp 189 1174 10499
intro 10500
dne 10501
intro 10502
gen 10503
mp 192 10432 10504
intro 10505
spec 6893 1 1174
+ 272 5
= 10508 203
= 1 145
refl 25
law 10511
subst 10510 25 5 1174 10512
subst 335 5 25 10513 4366
= 10508 1
+ 51 42
s 25
s 145
= 1 10518
= 10518 1
+ 42 51
+ 8384 51
= 10522 1
+ 1 9941
= 10477 10257
spec 34 1 1174
spec 33 51 10526
spec 10525 17 10527
+ 1 9235
+ 5 9259
= 10530 8
spec 8417 51 8418
refl 10529
law 10533
subst 10531 9235 9941 10532 10534
+ 8384 1
= 10536 10483
spec 22 17 9950
spec 10537 51 10538
subst 10523 10529 10524 10535 10539
subst 10523 10524 10516 10528 10540
s 42
= 1 10522
+ 42 0
s 10544
+ 8384 0
s 10546
= 10547 203
add0 42
law 10549
refl 10545
law 10551
subst 10548 10544 42 10550 10552
addS 42 0
law 10554
subst 10523 10545 10542 10553 10555
refl 10521
law 10557
subst 10543 10521 10542 10556 10558
= 10518 203
refl 10517
law 10561
subst 10560 25 42 8419 10562
subst 10520 10542 10521 10559 10563
subst 10520 10521 10516 10541 10564
subst 10519 10517 10516 10565 10562
+ 10249 5
= 10567 1
+ 51 145
= 10569 260
refl 10466
law 10571
subst 10570 25 42 8419 10572
= 10250 10231
spec 10259 17 10260
spec 10574 1 10575
subst 10568 10466 10516 10573 10576
= 10508 13
= 272 1
= 1 9259
= 9259 1
= 10269 203
refl 9299
law 10583
subst 10582 4355 17 4357 10584
addS 17 0
law 10586
subst 10581 9299 178 10585 10587
refl 9235
law 10589
subst 10580 9235 178 10588 10590
subst 10579 9235 9941 10532 10591
refl 179
law 10593
subst 10578 178 9941 10592 10594
subst 10515 10465 10516 10577 10595
subst 10515 10516 10517 10566 10596
subst 10509 25 5 10514 10597
mp 180 10507 10598
intro 10599
mp 6895 1174 10600
intro 10601
gen 10602
mp 117 1174 10603
intro 10604
dne 10605
intro 10606
gen 10607
gen 10608
mp 186 10506 10609
intro 10610
spec 140 1 1174
+ 123 5
= 10613 18
= 8874 123
= 8748 122
imp 10615 10616
+ 4202 1
= 10618 8
= 4202 5
imp 10619 10620
all 10621
spec 40 123 1174
spec 10622 17 10623
spec 10617 5 10624
+ 8748 17
= 10626 1
+ 1 8384
+ 143 5
= 1 10629
= 10629 1
+ 8667 5
= 10632 1
+ 5 8416
spec 10485 1 10486
spec 32 122 10635
+ 17 8748
= 10637 25
refl 10483
law 10639
subst 10638 123 8416 10032 10640
+ 8667 1
+ 17 138
= 10642 10643
= 169 10482
all 10645
spec 23 5 1174
spec 10646 122 10647
spec 10644 1 10648
subst 10633 10483 10634 10641 10649
subst 10633 10634 10628 10636 10650
= 10629 13
refl 169
law 10653
subst 10652 145 8384 8692 10654
subst 10631 10536 10628 10651 10655
subst 10630 169 10628 10656 10654
+ 8416 5
+ 9940 17
= 10659 1
+ 1 145
+ 5 143
= 10662 8
refl 10661
law 10664
subst 10663 145 8384 8692 10665
+ 9940 1
= 10667 10090
spec 22 122 9950
spec 10668 5 10669
subst 10660 10661 10628 10666 10670
= 10626 42
refl 10613
law 10673
subst 10672 123 8416 10032 10674
subst 10627 10658 10628 10671 10675
subst 10627 10628 169 10657 10676
subst 10627 169 18 1174 10677
mp 10614 10625 10678
mp 124 10612 10679
intro 10680
mp 142 1174 10681
intro 10682
gen 10683
mp 172 1174 10684
intro 10685
dne 10686
intro 10687
gen 10688
gen 10689
gen 10690
mp 177 10611 10691
intro 10692
+ 2142 1
= 10694 156
imp 10695 89
all 10696
imp 10697 89
* 725 137
+ 10699 1
= 10700 2142
imp 10701 89
all 10702
imp 10703 89
+ 895 469
+ 2142 10705
= 10706 156
spec 10702 10705 1174
+ 744 64
+ 10699 10709
= 10710 1219
+ 725 17
= 1 10712
refl 8884
law 10714
subst 10713 8884 137 1174 10715
subst 6428 137 8884 10716 7021
* 10712 5
+ 744 10718
+ 10699 10719
* 10712 1
= 10720 10721
= 1 8748
refl 123
law 10724
subst 10723 123 17 1174 10725
subst 310 17 123 10726 4384
= 10720 1
+ 895 1123
+ 2160 10729
+ 64 10730
* 8884 123
* 10712 8748
= 1 10733
= 10733 1
+ 5 433
* 10736 8416
+ 17 725
* 10738 9940
= 10739 1
+ 64 895
+ 2160 1123
+ 10741 10742
+ 888 744
+ 8146 1134
+ 10744 10745
= 10746 1
+ 895 10742
+ 64 10748
+ 744 10745
+ 888 10750
= 10751 9874
+ 8146 1
+ 744 10753
+ 8146 10054
= 10754 10755
spec 10061 2160 10062
spec 10756 1123 10757
refl 10749
law 10759
subst 10752 10748 10730 10758 10760
+ 10744 1
= 10762 10055
+ 749 5
+ 10764 1
+ 749 8
= 10765 10766
all 10767
spec 23 64 1174
spec 10768 895 10769
spec 10763 10742 10770
subst 10747 10749 10731 10761 10771
* 5 8416
* 433 8416
+ 10773 10774
* 17 9940
* 725 9940
+ 10776 10777
= 10778 1
+ 10741 10774
+ 10744 10777
= 10781 10762
= 10777 1
+ 436 2142
+ 1621 10699
= 10785 1
+ 2160 2142
+ 8146 10699
= 10788 10753
spec 2892 122 2893
refl 10787
law 10791
subst 10789 2142 1123 10790 10792
+ 1 10699
= 10785 10794
spec 2892 1 2893
refl 10784
law 10797
subst 10795 436 2160 10796 10798
subst 10786 10787 10742 10793 10799
spec 9151 1 9152
spec 4776 122 10801
subst 10783 10784 10742 10800 10802
refl 10780
law 10804
subst 10782 10774 10742 10803 10805
+ 1 10777
= 10778 10807
= 10776 1
+ 59 895
+ 69 744
+ 1 744
= 10811 10812
= 70 2781
spec 66 5 1174
spec 10814 1 10815
refl 10810
law 10817
subst 10813 59 64 10816 10818
spec 2801 1 2802
spec 72 122 10820
subst 10809 10810 10741 10819 10821
refl 10775
law 10823
subst 10808 10773 10741 10822 10824
subst 10779 10780 10743 10806 10825
* 10738 1
+ 70 1539
= 10827 10828
* 145 1
+ 316 59
= 10830 10831
all 10832
spec 80 5 1174
spec 10833 433 10834
spec 10829 8416 10835
subst 10740 10775 10743 10826 10836
subst 10740 10743 10731 10772 10837
* 10736 123
* 10738 8748
= 10840 10827
refl 10839
law 10842
subst 10841 123 8416 10032 10843
* 1 8748
= 10733 10845
spec 8485 5 8486
refl 10732
law 10848
subst 10846 8884 10736 10847 10849
subst 10735 10839 10737 10844 10850
subst 10735 10737 10731 10838 10851
subst 10734 10732 10731 10852 10849
+ 2160 895
+ 64 10854
+ 1123 10855
+ 8146 744
+ 888 10857
+ 1134 10858
= 10859 1
+ 1123 10854
+ 64 10861
+ 1134 10857
+ 888 10863
= 10864 9874
= 10863 1
+ 1123 895
+ 2160 10867
+ 1134 744
+ 8146 10869
= 10870 10753
+ 1134 1
+ 1 1134
= 10872 10873
spec 15 1123 1174
spec 10874 895 10875
refl 10868
law 10877
subst 10871 10867 10729 10876 10878
+ 1134 10753
+ 8146 10872
= 10880 10881
+ 2237 8
+ 2237 1
+ 5 10884
= 10883 10885
all 10886
spec 34 1123 1174
spec 10887 2160 10888
spec 10882 895 10889
subst 10866 10868 10730 10879 10890
refl 10862
law 10892
subst 10865 10861 10730 10891 10893
+ 1134 9874
+ 888 10872
= 10895 10896
spec 10887 64 10888
spec 10897 10854 10898
subst 10860 10862 10731 10894 10899
* 8884 1
+ 895 10901
+ 1123 10902
+ 1134 10719
= 10904 10872
= 10719 1
+ 64 2160
+ 895 10907
+ 888 8146
+ 744 10909
= 10910 1
+ 895 2160
+ 64 10912
+ 744 8146
+ 888 10914
= 10915 9874
= 10054 10812
spec 15 895 1174
spec 10917 2160 10918
refl 10913
law 10920
subst 10916 10912 10854 10919 10921
spec 10056 2160 10063
subst 10911 10913 10855 10922 10923
= 10719 10054
= 10718 1
* 10736 1
* 10738 5
= 10928 1
+ 59 436
+ 69 1621
= 10931 1
+ 64 436
+ 888 1621
= 10934 9874
refl 10933
law 10936
subst 10935 436 2160 10796 10937
= 10931 9122
refl 10930
law 10940
subst 10939 59 64 10816 10941
subst 10932 10933 10907 10938 10942
spec 10829 1 10835
subst 10929 10930 10907 10943 10944
= 10718 64
refl 10901
law 10947
subst 10946 8884 10736 10847 10948
subst 10926 10927 10907 10945 10949
refl 10902
law 10951
subst 10925 10901 10907 10950 10952
subst 10906 10908 10855 10924 10953
refl 10903
law 10955
subst 10905 10902 10855 10954 10956
+ 1 10719
= 10720 10958
+ 2142 10902
refl 10960
law 10961
subst 10959 2142 1123 10790 10962
subst 10728 10903 10856 10957 10963
subst 10728 10856 10731 10900 10964
subst 10728 10731 10732 10853 10965
subst 10722 123 17 10727 10966
subst 10711 8884 137 10717 10967
mp 10707 10708 10968
intro 10969
mp 10704 1174 10970
intro 10971
gen 10972
mp 126 1174 10973
intro 10974
dne 10975
mp 10698 1174 10976
intro 10977
gen 10978
mp 141 1174 10979
intro 10980
dne 10981
intro 10982
intro 10983
gen 10984
gen 10985
gen 10986
gen 10987
mp 168 10693 10988
intro 10989
+ 957 1
= 10991 143
imp 10992 89
all 10993
imp 10994 89
+ 955 1
= 10996 957
imp 10997 89
all 10998
imp 10999 89
+ 957 8
= 11001 143
spec 10998 8 1174
+ 955 18
= 11004 8416
+ 10712 1
= 11004 11006
= 11004 1
+ 122 433
+ 5 11009
+ 1 11010
+ 8884 123
+ 10712 8748
= 1 11013
= 11013 1
+ 10736 8416
+ 10738 9940
= 11017 1
+ 1 11009
+ 5 11019
spec 32 11009 10635
+ 433 8416
+ 5 11022
+ 725 9940
+ 17 11024
= 11025 25
= 11024 1
+ 1 957
+ 5 955
= 11029 8
spec 8485 122 8486
refl 11028
law 11032
subst 11030 957 11009 11031 11033
+ 965 8
+ 5 2912
= 11035 11036
all 11037
spec 34 433 1174
spec 11038 1 11039
spec 8375 122 11040
subst 11027 11028 11019 11034 11041
refl 11023
law 11043
subst 11026 11022 11019 11042 11044
+ 10738 1
+ 17 6878
= 11046 11047
spec 10646 433 10647
spec 11048 8416 11049
subst 11018 11023 11020 11045 11050
subst 11018 11020 11011 11021 11051
+ 10736 123
+ 10738 8748
= 11054 11046
refl 11053
law 11056
subst 11055 123 8416 10032 11057
+ 1 8748
= 11013 11059
refl 11012
law 11061
subst 11060 8884 10736 10847 11062
subst 11015 11053 11016 11058 11063
subst 11015 11016 11011 11052 11064
subst 11014 11012 11011 11065 11062
+ 11009 13
+ 137 725
+ 11068 8822
= 11069 1
+ 1 10736
+ 122 11071
+ 5 10738
+ 137 11073
= 11074 1
+ 122 10736
+ 1 11076
+ 137 10738
+ 5 11078
= 11079 8
+ 137 25
= 11081 10643
spec 10095 5 10096
spec 11082 433 11083
refl 11077
law 11085
subst 11080 11076 11010 11084 11086
spec 10091 10736 10097
subst 11075 11077 11011 11087 11088
+ 433 13
+ 122 11090
+ 725 8822
+ 137 11092
= 11093 138
= 11092 1
+ 1 8884
+ 5 10712
= 11097 8
refl 11096
law 11099
subst 11098 8884 10736 10847 11100
spec 8375 5 11040
subst 11095 11096 11071 11101 11102
refl 11091
law 11104
subst 11094 11090 11071 11103 11105
+ 11068 1
+ 137 6878
= 11107 11108
= 8885 10092
all 11110
spec 23 122 1174
spec 11111 433 11112
spec 11109 13 11113
subst 11070 11091 11072 11106 11114
subst 11070 11072 11011 11089 11115
+ 11009 8
+ 11068 18
= 11118 11107
refl 11117
law 11120
subst 11119 8 13 8844 11121
+ 1 18
= 11004 11123
refl 11001
law 11125
subst 11124 957 11009 11031 11126
subst 11008 11117 11067 11122 11127
subst 11008 11067 11011 11116 11128
subst 11008 11011 11012 11066 11129
subst 11007 123 17 10727 11130
subst 11005 8884 137 10717 11131
mp 11002 11003 11132
intro 11133
mp 11000 1174 11134
intro 11135
gen 11136
mp 126 1174 11137
intro 11138
dne 11139
mp 10995 1174 11140
intro 11141
gen 11142
mp 141 1174 11143
intro 11144
dne 11145
intro 11146
intro 11147
gen 11148
gen 11149
gen 11150
gen 11151
mp 155 10990 11152
intro 11153
= 10089 17
spec 5109 8 1174
+ 433 18
= 11157 1
= 11157 13
= 1 4202
refl 8748
law 11161
subst 11160 8748 122 1174 11162
subst 4500 122 8748 11163 4502
+ 1 9940
+ 4202 5
= 1 11166
= 11166 1
+ 17 433
+ 11169 5
= 11170 1
+ 5 3602
spec 32 137 10635
+ 17 8884
= 11174 25
spec 8138 1 8139
refl 10090
law 11177
subst 11175 138 3602 11176 11178
+ 11169 1
+ 17 4983
= 11180 11181
spec 10646 137 10647
spec 11182 1 11183
subst 11171 10090 11172 11179 11184
subst 11171 11172 11165 11173 11185
= 11166 13
spec 8138 5 8139
refl 8874
law 11189
subst 11187 8748 9940 11188 11190
subst 11168 10667 11165 11186 11191
subst 11167 8874 11165 11192 11190
+ 137 13
+ 433 8822
= 11195 1
+ 5 4202
= 11197 8
refl 11059
law 11199
subst 11198 8748 9940 11188 11200
spec 8376 1 8377
spec 10094 5 11202
subst 11196 11059 11165 11201 11203
= 11157 4983
refl 10089
law 11206
subst 11205 8 13 8844 11207
subst 11158 11194 11165 11204 11208
subst 11158 11165 8874 11193 11209
subst 11159 8748 122 11164 11210
subst 11158 123 17 10727 11211
mp 11155 11156 11212
intro 11213
mp 5111 1174 11214
intro 11215
gen 11216
mp 126 1174 11217
intro 11218
dne 11219
mp 5064 1174 11220
intro 11221
gen 11222
mp 126 1174 11223
intro 11224
dne 11225
intro 11226
intro 11227
gen 11228
gen 11229
gen 11230
mp 136 11154 11231
intro 11232
= 7951 1
spec 116 0 1174
= 4355 1
subst 11236 5 1 1174 7953
mp 11234 11235 11237
intro 11238
intro 11239
gen 11240
gen 11241
mp 121 11233 11242
intro 11243
spec 110 1 1174
mp 3 11245 6565
intro 11246
gen 11247
mp 113 11244 11248
intro 11249
= 9346 1
spec 105 0 1174
mp 11251 11252 9350
intro 11253
gen 11254
mp 108 11250 11255
intro 11256
* 1 0
= 11258 0
spec 100 0 1174
mul0 1
law 11261
mp 11259 11260 11262
intro 11263
gen 11264
mp 103 11257 11265
intro 11266
spec 95 1 1174
spec 56 1 1174
mp 56 11268 11269
intro 11270
gen 11271
mp 98 11267 11272
intro 11273
spec 90 51 1174
mp 53 11275 10003
intro 11276
gen 11277
mp 93 11274 11278
intro 11279
* 69 203
* 17 231
= 11281 11282
imp 84 11283
all 11284
* 59 0
* 5 11258
= 11286 11287
ind 84
* 69 0
= 11290 1
= 5014 70
= 1 7526
refl 11258
law 11294
subst 11293 11258 0 11262 11295
refl 7526
law 11297
subst 11292 0 11258 11296 11298
= 1 5014
mul0 5
law 11301
subst 11300 7526 0 11302 11298
subst 4409 7526 11287 11299 11303
mul0 59
law 11305
subst 11291 0 11287 11304 11306
mp 11288 11289 11307
* 536 6
= 11309 1
+ 82 69
* 536 5
+ 11312 536
= 11313 1
+ 83 69
+ 1189 536
= 11316 1
+ 59 5
* 17 11318
+ 69 17
* 122 11320
= 11321 316
= 1 9914
mulS 5 1
law 11324
refl 231
law 11326
subst 11323 231 11318 11325 11327
refl 11319
law 11329
subst 11322 11318 231 11328 11330
= 1 11321
* 122 295
+ 1189 316
= 11333 11334
spec 3911 59 3912
spec 11335 5 11336
subst 11332 11319 11315 11337 11330
subst 11317 11319 11282 11331 11338
+ 1 536
= 11313 11340
refl 11311
law 11342
subst 11341 82 83 1174 11343
subst 11314 11315 11282 11339 11344
mulS 69 1
law 11346
subst 11310 11311 11282 11345 11347
intro 11348
gen 11349
mp 11285 11308 11350
gen 11351
gen 11352
mp 87 11280 11353
intro 11354
* 939 5
= 11356 1
* 1 18
* 5 939
= 11359 1
+ 2781 64
+ 895 888
= 11362 1
+ 70 64
+ 158 888
= 11365 4960
spec 66 1 1174
spec 65 5 11367
refl 11364
law 11369
subst 11366 64 59 11368 11370
= 11362 10001
spec 65 17 11367
refl 11361
law 11374
subst 11372 2781 70 11373 11375
subst 11363 11364 77 11371 11376
* 5 123
+ 895 59
= 11378 11379
spec 73 17 10010
spec 11380 5 11381
subst 11360 11361 77 11377 11382
* 939 1
* 1 939
= 11384 11385
spec 66 18 1174
spec 11386 1 11387
subst 11357 11358 77 11383 11388
gen 11389
gen 11390
gen 11391
mp 81 11355 11392
intro 11393
* 17 10152
+ 69 230
= 11395 11396
imp 72 11397
all 11398
* 5 9346
+ 59 7526
= 11400 11401
ind 72
* 17 7951
= 11404 1
= 69 1
+ 59 0
+ 69 0
= 11408 295
refl 11407
law 11410
subst 11409 0 7526 11303 11411
= 1 11408
add0 59
law 11414
subst 11413 11407 59 11415 11411
subst 11406 11407 11401 11412 11416
= 11404 70
refl 11400
law 11419
subst 11418 9346 1 9350 11420
subst 11405 59 11401 11417 11421
mp 11402 11403 11422
* 122 10167
= 11424 1
* 17 9
* 122 10165
= 11427 1
+ 68 17
* 122 18
+ 11430 122
= 11431 1
+ 71 17
+ 536 158
+ 11434 122
= 11435 1
+ 70 17
+ 69 11437
+ 158 122
+ 536 11439
= 11440 537
mulS 17 1
law 11442
subst 9829 230 11437 11443 9831
refl 11438
law 11445
subst 11441 11437 230 11444 11446
+ 11434 1
+ 536 4960
= 11448 11449
+ 6622 1
+ 594 8
= 11451 11452
all 11453
spec 23 69 1174
spec 11454 70 11455
spec 11450 17 11456
subst 11436 11438 11396 11447 11457
= 11431 8416
refl 11429
law 11460
subst 11459 68 71 1174 11461
subst 11432 11433 11396 11458 11462
mulS 17 8
law 11464
subst 11428 11429 11396 11463 11465
= 11424 316
refl 11395
law 11468
subst 11467 10152 9 10170 11469
subst 11425 11426 11396 11466 11470
intro 11471
gen 11472
mp 11399 11423 11473
gen 11474
gen 11475
mp 75 11394 11476
intro 11477
* 203 5
= 231 11479
imp 65 11480
all 11481
= 11258 48
ind 65
= 7526 1
subst 4945 48 0 4943 4947
subst 11485 0 48 11486 11262
mp 11483 11484 11487
= 9914 1
= 11320 1
+ 64 5
* 6 17
= 1 11492
spec 62 1 1174
spec 61 5 11494
refl 11479
law 11496
subst 11493 11479 11491 11495 11497
= 11320 42
refl 11318
law 11500
subst 11499 59 64 1174 11501
subst 11490 11491 11479 11498 11502
subst 11489 11318 11479 11503 11325
intro 11504
gen 11505
mp 11482 11488 11506
gen 11507
mp 67 11478 11508
intro 11509
* 6 203
+ 231 203
= 11511 11512
imp 61 11513
all 11514
+ 11258 0
= 9595 11516
ind 61
= 9599 1
+ 7526 0
= 1 11520
add0 11258
law 11522
refl 11516
law 11524
subst 11521 11516 11258 11523 11525
subst 4409 11258 11516 11526 11296
subst 11519 0 11516 11527 9603
mp 11517 11518 11528
* 178 6
= 11530 1
+ 6908 178
= 11532 1
+ 60 6
+ 69 5
+ 11535 178
= 11536 1
+ 60 5
s 11538
+ 11535 17
s 11540
= 11541 1
+ 11318 1
s 11543
+ 11320 5
s 11545
= 11546 1
+ 11318 203
+ 11320 6
= 11549 10436
refl 11548
law 11551
subst 11550 11318 231 11328 11552
= 1 11549
addS 11318 1
law 11555
subst 11554 11548 11544 11556 11552
subst 11547 11548 11512 11553 11557
= 11541 203
+ 11535 1
+ 295 5
= 11560 11561
+ 6556 1
+ 537 5
= 11563 11564
all 11565
spec 29 59 1174
spec 11566 1 11567
spec 11562 5 11568
refl 11539
law 11570
subst 11559 11538 11543 11569 11571
subst 11542 11544 11512 11558 11572
addS 60 5
law 11574
subst 11537 11539 11512 11573 11575
= 11532 10440
subst 11577 58 60 1174 9730
subst 11533 11534 11512 11576 11578
mulS 6 1
law 11580
subst 11531 9728 11512 11579 11581
intro 11582
gen 11583
mp 11515 11529 11584
gen 11585
mp 63 11510 11586
intro 11587
* 51 203
= 11589 203
imp 56 11590
all 11591
* 51 0
= 11593 0
ind 56
mul0 51
law 11596
mp 11594 11595 11597
* 51 6
= 11599 1
+ 55 51
* 51 5
+ 11602 51
= 11603 1
+ 55 0
s 11605
+ 11602 0
s 11607
= 11608 1
s 55
s 11602
= 11611 203
refl 11610
law 11613
subst 11612 55 1 1174 11614
= 11608 203
add0 55
law 11617
refl 11606
law 11619
subst 11616 11605 55 11618 11620
subst 11609 11610 203 11615 11621
addS 55 0
law 11623
subst 11604 11606 203 11622 11624
mulS 51 1
law 11626
subst 11600 11601 203 11625 11627
intro 11628
gen 11629
mp 11592 11598 11630
mp 57 11588 11631
intro 11632
= 5068 1
+ 11258 1
+ 7526 5
= 11636 1
= 11636 13
refl 11635
law 11639
subst 11638 11258 0 11262 11640
subst 11637 2 1 6565 11641
mulS 1 0
law 11643
subst 11634 11635 1 11642 11644
gen 11645
mp 54 11633 11646
intro 11647
* 0 203
= 11649 0
imp 49 11650
all 11651
* 0 0
= 11653 0
ind 49
mul0 0
law 11656
mp 11654 11655 11657
* 0 6
= 11659 1
+ 48 0
+ 4944 0
= 11662 1
add0 48
law 11664
subst 11663 48 0 1174 11665
mulS 0 1
law 11667
subst 11660 11661 0 11666 11668
intro 11669
gen 11670
mp 11652 11658 11671
mp 50 11648 11672
intro 11673
= 123 25
imp 11675 9838
= 138 8
imp 11677 6641
all 11678
spec 40 17 1174
spec 11679 5 11680
spec 11676 1 11681
= 145 1
= 8384 1
spec 14 5 9340
subst 11684 13 8 11685 1174
subst 11683 42 8 11686 8419
mp 36 11682 11687
intro 11688
gen 11689
gen 11690
gen 11691
mp 47 11674 11692
intro 11693
+ 17 203
= 11695 10152
imp 11696 37
imp 38 11697
all 11698
= 7951 9346
imp 11700 114
ind 38
subst 11236 9346 1 9350 1174
subst 610 7951 1 11703 10454
intro 11704
mp 11701 11702 11705
= 10517 9
inj 25 8
law 11708
+ 122 6
= 11710 1
subst 11711 10152 9 10170 1174
= 1 11710
addS 17 1
law 11714
refl 11695
law 11716
subst 11713 11695 10517 11715 11717
subst 10520 11695 9 11712 11718
mp 11707 11709 11719
mp 36 1174 11720
intro 11721
intro 11722
gen 11723
mp 11699 11706 11724
gen 11725
gen 11726
mp 41 11694 11727
intro 11728
+ 122 18
= 11730 1
+ 939 5
= 11732 1
+ 8822 1
+ 8933 1
+ 17 123
= 11735 11736
spec 10646 17 10647
spec 11737 1 11738
= 11732 13
spec 8417 5 8418
refl 19
law 11742
subst 11740 18 8822 11741 11743
subst 11733 11734 31 11739 11744
= 1 11732
+ 939 1
+ 122 25
= 11747 11748
= 8874 10089
all 11750
spec 23 17 1174
spec 11751 5 11752
spec 11749 1 11753
subst 11746 19 20 11754 11743
subst 11731 19 31 11745 11755
gen 11756
gen 11757
gen 11758
mp 35 11729 11759
intro 11760
+ 17 13
+ 145 17
= 1 11763
spec 11751 1 11752
spec 10645 5 11765
refl 26
law 11767
subst 11764 26 11762 11766 11768
= 11730 123
refl 20
law 11771
subst 11770 8 13 8844 11772
subst 11731 11762 26 11769 11773
subst 11733 20 26 11774 11754
gen 11775
gen 11776
gen 11777
mp 30 11761 11778
intro 11779
+ 18 203
+ 17 10152
= 11781 11782
imp 21 11783
all 11784
+ 8 0
+ 5 9346
= 11786 11787
ind 21
+ 18 0
= 11790 1
= 18 25
= 1 7951
refl 9346
law 11794
subst 11793 9346 1 9350 11795
refl 8
law 11797
subst 11792 1 9346 11796 11798
add0 8
law 11800
subst 11791 8 11787 11799 11801
mp 11788 11789 11802
+ 939 6
= 11804 1
s 19
s 11732
= 11807 1
s 20
s 11730
= 11810 1
+ 17 9
+ 122 10165
= 11813 123
refl 11812
law 11815
subst 11814 9 10152 10173 11816
= 1 11813
addS 17 8
law 11819
subst 11818 11812 11809 11820 11816
subst 11811 11812 11782 11817 11821
= 11807 203
refl 11806
law 11824
subst 11823 19 20 1174 11825
subst 11808 11809 11782 11822 11826
addS 18 1
law 11828
subst 11805 11806 11782 11827 11829
intro 11830
gen 11831
mp 11785 11803 11832
gen 11833
gen 11834
mp 24 11780 11835
intro 11836
+ 203 5
= 10152 11838
imp 14 11839
all 11840
= 9346 2
ind 14
= 1 4388
refl 2
law 11845
subst 11844 2 1 6565 11846
subst 11234 1 2 11847 9350
mp 11842 11843 11848
s 13
+ 6 17
= 1 11851
spec 11 1 1174
spec 10 5 11853
refl 11838
law 11855
subst 11852 11838 11850 11854 11856
= 10165 203
refl 9
law 11859
subst 11858 8 13 1174 11860
subst 10166 11850 11838 11857 11861
subst 10448 9 11838 11862 10170
intro 11863
gen 11864
mp 11841 11849 11865
gen 11866
mp 16 11837 11867
intro 11868
+ 6 203
s 10152
= 11870 11871
imp 10 11872
all 11873
+ 203 0
= 11875 9347
ind 10
+ 6 0
= 11878 1
subst 10389 1 9346 11796 10411
add0 203
law 11881
subst 11879 203 9347 11880 11882
mp 11876 11877 11883
+ 178 6
= 11885 1
s 7
s 10449
= 11888 1
s 9
s 10165
= 11891 203
refl 11890
law 11893
subst 11892 9 10152 10173 11894
= 11888 203
refl 11887
law 11897
subst 11896 7 9 1174 11898
subst 11889 11890 11871 11895 11899
addS 6 1
law 11901
subst 11886 11887 11871 11900 11902
intro 11903
gen 11904
mp 11874 11884 11905
gen 11906
mp 12 11869 11907
intro 11908
+ 0 203
= 11910 203
imp 3 11911
all 11912
+ 0 0
= 11914 0
ind 3
add0 0
law 11917
mp 11915 11916 11918
+ 0 6
= 11920 1
s 2
s 4388
= 11923 203
refl 11922
law 11925
subst 11924 2 1 1174 11926
addS 0 1
law 11928
subst 11921 11922 203 11927 11929
intro 11930
gen 11931
mp 11913 11919 11932
mp 4 11909 11933"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 8
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 15
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 13
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 2
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 2
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 15 result5
    (link Peanis.Theory.pa target part5.rest 13 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 2 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((((n0 * n10) + (n2 * n9)) + n5) = (((n1 * n10) + (n3 * n9)) + n4)) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = (n0 + n1)) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = n6) → False)) → False) → (n12 = (Nat.succ 0))))) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = (n2 + n3)) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = n7) → False)) → False) → (n12 = (Nat.succ 0))))) → (((((∀ n12 : Nat, (((n8 * n12) = n6) → False)) → False) → (((((∀ n12 : Nat, (((n8 * n12) = n7) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = n6) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = n7) → False)) → False) → ((∀ n13 : Nat, (((n12 * n13) = n8) → False)) → False)))) → False)) → False) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n8) → False)) → False) → (((n8 * n9) = n6) → (((n8 * n10) = n7) → (((((∀ n12 : Nat, (((n11 * n12) = (n4 + n5)) → False)) → False) → (((((∀ n12 : Nat, (((n11 * n12) = n8) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = (n4 + n5)) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = n8) → False)) → False) → ((∀ n13 : Nat, (((n12 * n13) = n11) → False)) → False)))) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, (((n11 * n12) = (n4 + n5)) → False)) → False) → (((((∀ n12 : Nat, (((n11 * n12) = (n9 * n7)) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = (n4 + n5)) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = (n9 * n7)) → False)) → False) → ((∀ n13 : Nat, (((n12 * n13) = n11) → False)) → False)))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((n8 * n11) * n12) = (n8 * (n4 + n5))) → False)) → False) → (((((∀ n12 : Nat, ((((n8 * n11) * n12) = (n8 * (n9 * n7))) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = (n8 * (n4 + n5))) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = (n8 * (n9 * n7))) → False)) → False) → ((∀ n13 : Nat, (((n12 * n13) = (n8 * n11)) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((((n0 * n10) + (n2 * n9)) + n5) = (((n1 * n10) + (n3 * n9)) + n4)) → ((∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = (n0 + n1))) → ((∃ n13 : Nat, ((n12 * n13) = n6)) → (n12 = (Nat.succ 0))))) → ((∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = (n2 + n3))) → ((∃ n13 : Nat, ((n12 * n13) = n7)) → (n12 = (Nat.succ 0))))) → (((∃ n12 : Nat, ((n8 * n12) = n6)) ∧ ((∃ n12 : Nat, ((n8 * n12) = n7)) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = n6)) → ((∃ n13 : Nat, ((n12 * n13) = n7)) → (∃ n13 : Nat, ((n12 * n13) = n8))))))) → ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n8)) → (((n8 * n9) = n6) → (((n8 * n10) = n7) → (((∃ n12 : Nat, ((n11 * n12) = (n4 + n5))) ∧ ((∃ n12 : Nat, ((n11 * n12) = n8)) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = (n4 + n5))) → ((∃ n13 : Nat, ((n12 * n13) = n8)) → (∃ n13 : Nat, ((n12 * n13) = n11))))))) → (((∃ n12 : Nat, ((n11 * n12) = (n4 + n5))) ∧ ((∃ n12 : Nat, ((n11 * n12) = (n9 * n7))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = (n4 + n5))) → ((∃ n13 : Nat, ((n12 * n13) = (n9 * n7))) → (∃ n13 : Nat, ((n12 * n13) = n11))))))) ∧ ((∃ n12 : Nat, (((n8 * n11) * n12) = (n8 * (n4 + n5)))) ∧ ((∃ n12 : Nat, (((n8 * n11) * n12) = (n8 * (n9 * n7)))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = (n8 * (n4 + n5)))) → ((∃ n13 : Nat, ((n12 * n13) = (n8 * (n9 * n7)))) → (∃ n13 : Nat, ((n12 * n13) = (n8 * n11)))))))))))))))))))))))))))))))) :=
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
