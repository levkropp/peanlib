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
  peanis_table% "v n1
z
= 0 1
v n0
= 3 1
imp 2 4
s 1
+ 6 3
v n2
= 7 8
bot
imp 9 10
all 11
imp 12 10
s 0
+ 14 3
v n3
= 15 16
imp 17 10
all 18
imp 19 10
* 8 0
+ 21 3
= 22 16
imp 23 10
imp 20 24
imp 25 10
imp 26 10
all 27
imp 28 10
imp 13 29
imp 30 10
imp 5 31
imp 32 10
= 0 6
= 3 8
imp 34 35
imp 33 36
all 37
all 38
all 39"
noncomputable def certificate : Peanis.Proof :=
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
= 11 8
bot
imp 85 86
all 87
imp 88 86
all 89
= 5 8
imp 91 86
all 92
imp 93 86
all 94
= 8 0
= 28 8
imp 97 86
all 98
imp 99 86
imp 96 100
all 101
all 102
v n3
+ 104 0
= 105 20
imp 106 86
all 107
imp 108 86
= 105 8
imp 110 86
all 111
imp 112 86
imp 100 113
imp 109 114
all 115
all 116
all 117
v n4
+ 119 0
= 120 104
imp 121 86
all 122
imp 123 86
+ 119 20
+ 125 0
+ 104 8
= 126 127
imp 128 86
all 129
imp 130 86
imp 100 131
imp 124 132
all 133
all 134
all 135
all 136
* 119 20
+ 138 0
* 104 8
= 139 140
imp 141 86
all 142
imp 143 86
imp 100 144
imp 124 145
all 146
all 147
all 148
all 149
s 20
+ 151 0
= 152 9
imp 153 86
all 154
imp 155 86
imp 100 156
all 157
all 158
= 10 8
imp 160 86
all 161
imp 162 86
imp 163 86
all 164
= 152 8
imp 166 86
all 167
imp 168 86
imp 96 86
imp 169 170
all 171
all 172
= 0 1
imp 174 86
s 0
= 8 176
imp 177 86
all 178
imp 179 86
imp 175 180
all 181
imp 100 86
= 11 20
imp 184 86
all 185
imp 186 86
imp 183 187
all 188
all 189
imp 170 169
imp 100 191
all 192
all 193
imp 187 96
imp 100 195
all 196
all 197
= 10 20
imp 199 86
all 200
imp 201 86
imp 183 202
all 203
all 204
= 104 8
= 20 0
+ 104 20
= 208 11
imp 207 209
imp 206 210
all 211
all 212
all 213
all 214
+ 54 0
= 176 216
all 217
* 1 20
+ 219 0
= 8 220
imp 96 221
all 222
all 223
all 224
v n6
v n5
+ 226 227
= 228 20
+ 119 104
= 230 8
* 226 0
+ 232 119
* 227 0
+ 234 104
+ 233 235
+ 73 8
= 236 237
imp 231 238
imp 229 239
all 240
all 241
all 242
all 243
all 244
all 245
all 246
= 216 8
imp 248 86
all 249
imp 250 86
imp 251 180
all 252
= 216 9
imp 254 86
all 255
imp 256 86
all 257
s 104
= 10 259
imp 260 86
all 261
imp 262 86
* 259 0
+ 264 8
= 265 20
imp 266 86
all 267
imp 268 86
imp 269 86
imp 263 270
imp 271 86
imp 272 86
all 273
imp 274 86
all 275
all 276
= 10 104
imp 278 86
all 279
imp 280 86
+ 72 0
= 282 104
imp 283 86
imp 281 284
imp 285 86
imp 286 86
all 287
imp 288 86
imp 289 86
all 290
imp 291 86
imp 251 292
all 293
all 294
= 20 1
= 0 104
imp 296 297
= 216 104
imp 299 86
all 300
imp 301 86
* 104 0
+ 303 8
= 304 119
imp 305 86
all 306
imp 307 86
imp 308 86
imp 281 309
imp 310 86
imp 302 311
imp 312 86
imp 298 313
imp 314 86
imp 286 315
all 316
all 317
all 318
all 319
= 8 1
= 0 20
imp 321 322
= 216 20
imp 324 86
all 325
imp 326 86
= 237 104
imp 328 86
all 329
imp 330 86
imp 331 86
imp 202 332
imp 333 86
imp 327 334
imp 335 86
imp 323 336
imp 337 86
imp 338 86
all 339
imp 340 86
all 341
all 342
s 119
+ 344 0
s 227
= 345 346
imp 347 86
all 348
imp 349 86
* 344 8
+ 351 104
= 352 227
* 344 0
+ 354 20
= 355 227
imp 356 187
imp 353 357
imp 350 358
all 359
all 360
all 361
all 362
all 363
all 364
+ 259 0
= 366 227
imp 367 86
all 368
imp 369 86
* 119 104
+ 371 20
= 372 227
imp 373 86
imp 370 374
imp 375 86
= 10 227
imp 377 86
all 378
imp 379 86
* 119 8
+ 381 0
= 382 227
imp 383 86
imp 380 384
imp 385 86
imp 207 86
imp 206 387
imp 388 86
imp 386 389
imp 376 390
all 391
all 392
all 393
all 394
all 395
all 396
imp 296 321
= 10 119
imp 399 86
all 400
imp 401 86
* 104 20
+ 403 0
= 404 119
imp 405 86
imp 402 406
imp 407 86
imp 408 86
all 409
imp 410 86
imp 302 411
imp 412 86
imp 398 413
imp 414 86
imp 315 286
imp 415 416
imp 302 417
all 418
all 419
all 420
all 421
imp 315 283
imp 415 423
all 424
all 425
all 426
all 427
imp 321 174
imp 327 289
imp 430 86
imp 429 431
imp 432 86
all 284
imp 434 86
imp 433 435
all 436
all 437
all 438
= 345 104
imp 440 86
all 441
imp 442 86
s 125
+ 444 0
= 445 127
imp 446 86
all 447
imp 448 86
imp 100 449
imp 443 450
all 451
all 452
all 453
all 454
* 20 9
= 366 456
imp 457 86
all 458
imp 459 86
imp 433 460
imp 327 461
all 462
all 463
all 464
imp 169 86
imp 466 187
all 467
all 468
= 62 58
* 8 176
* 54 176
= 471 472
= 472 176
= 11 119
imp 475 86
all 476
imp 477 86
* 104 151
= 345 479
imp 480 86
all 481
imp 482 86
* 54 8
= 0 484
* 54 9
= 456 486
= 484 8
= 486 9
= 8 104
imp 489 490
imp 488 491
imp 487 492
imp 485 493
imp 483 494
imp 478 495
* 119 259
= 152 497
imp 498 86
all 499
imp 500 86
* 54 20
= 0 502
* 54 151
= 479 504
= 502 20
= 504 151
imp 507 40
imp 506 508
imp 505 509
imp 503 510
imp 501 511
imp 187 512
all 513
= 152 104
imp 515 86
all 516
imp 517 86
* 54 104
= 0 519
* 54 259
= 20 521
= 519 104
= 521 259
imp 524 206
imp 523 525
imp 522 526
imp 520 527
imp 518 528
imp 187 529
all 530
all 531
* 54 344
= 20 533
= 104 119
= 533 344
= 119 8
imp 536 537
imp 535 538
imp 534 539
imp 297 540
imp 518 541
imp 187 542
all 543
all 544
all 545
= 20 119
= 104 227
= 119 346
= 227 8
imp 549 550
imp 548 551
imp 547 552
imp 297 553
imp 518 554
imp 187 555
all 556
all 557
all 558
all 559
all 560
= 28 226
imp 562 86
all 563
imp 564 86
+ 226 0
= 566 20
imp 567 86
all 568
imp 569 86
v n7
+ 571 0
= 572 8
imp 573 86
all 574
imp 575 86
= 11 571
imp 577 86
all 578
imp 579 86
= 226 0
imp 580 581
imp 576 582
hyp
spec 197 227 584
spec 583 8 585
= 152 226
imp 587 86
all 588
imp 589 86
imp 590 86
= 366 8
imp 592 86
all 593
imp 594 86
imp 595 86
= 11 104
imp 597 86
all 598
imp 599 86
imp 596 600
spec 468 8 584
spec 601 227 602
+ 21 119
+ 604 226
s 605
+ 606 0
= 607 605
imp 608 86
all 609
imp 610 86
+ 11 104
+ 612 227
spec 164 613 584
+ 8 119
+ 615 226
+ 616 151
+ 617 0
= 618 605
imp 619 86
all 620
imp 621 86
= 607 617
imp 623 86
all 624
imp 625 86
+ 208 227
+ 627 571
s 628
+ 629 0
+ 20 227
+ 631 571
+ 632 259
= 630 633
imp 634 86
all 635
imp 636 86
+ 633 0
= 638 8
imp 639 86
all 640
imp 641 86
= 630 8
imp 643 86
all 644
imp 645 86
imp 642 646
imp 637 647
+ 230 226
v n8
+ 649 650
s 651
+ 652 0
= 653 20
imp 654 86
all 655
imp 656 86
= 653 8
imp 658 86
all 659
imp 660 86
imp 100 661
imp 657 662
all 663
+ 0 104
+ 665 227
+ 666 9
s 613
spec 117 668 584
spec 664 667 669
spec 648 613 670
+ 668 1
= 672 667
spec 624 1 584
+ 606 1
= 675 0
* 1 119
* 54 227
+ 678 54
+ 677 679
+ 519 680
+ 219 681
+ 484 682
+ 58 683
= 0 617
= 617 0
* 1 8
+ 678 1
+ 677 688
+ 519 689
+ 219 690
+ 687 691
+ 58 692
* 1 104
* 1 227
+ 695 54
+ 677 696
+ 694 697
+ 219 698
+ 484 699
+ 51 700
+ 693 701
+ 692 700
= 703 683
+ 54 1
= 705 54
* 54 119
* 54 226
+ 708 1
+ 695 709
+ 707 710
+ 694 711
+ 219 712
* 1 226
+ 714 54
+ 695 715
+ 677 716
+ 694 717
+ 502 718
+ 713 719
+ 708 54
+ 695 721
+ 707 722
+ 694 723
+ 502 724
= 720 725
+ 58 713
+ 51 719
+ 727 728
+ 58 725
= 729 730
imp 726 731
imp 706 732
* 54 571
+ 734 1
+ 714 735
+ 678 736
+ 677 737
+ 694 738
* 1 571
+ 740 54
+ 714 741
+ 695 742
+ 677 743
+ 519 744
+ 739 745
= 746 8
+ 58 739
+ 51 745
+ 748 749
+ 58 8
= 750 751
imp 747 752
imp 706 753
all 754
= 705 20
* 54 650
+ 757 1
+ 740 758
+ 708 759
+ 695 760
+ 677 761
* 1 650
+ 763 54
+ 740 764
+ 714 765
+ 695 766
+ 707 767
+ 762 768
= 769 8
+ 58 762
+ 51 768
+ 771 772
= 773 237
imp 770 774
imp 756 775
all 776
all 777
v n9
* 54 779
+ 780 1
+ 763 781
+ 734 782
+ 714 783
+ 695 784
+ 785 104
= 786 8
+ 58 785
+ 51 104
+ 788 789
= 790 237
imp 787 791
imp 756 792
all 793
all 794
all 795
+ 58 119
+ 797 789
= 798 237
imp 231 799
imp 756 800
all 801
all 802
all 803
all 804
+ 54 227
= 806 20
+ 797 235
= 808 237
imp 231 809
imp 807 810
all 811
all 812
all 813
all 814
all 815
spec 246 54 584
spec 816 1 817
spec 805 692 818
spec 796 700 819
spec 778 54 820
spec 755 683 821
spec 733 0 822
spec 3 54 584
mp 706 823 824
+ 691 699
= 826 682
+ 1 54
= 828 54
+ 712 718
= 830 724
+ 51 712
+ 58 718
+ 832 833
+ 58 724
= 834 835
imp 831 836
imp 829 837
+ 738 744
= 839 8
+ 51 738
+ 58 744
+ 841 842
= 843 751
imp 840 844
imp 829 845
all 846
= 828 20
+ 761 767
= 849 8
+ 51 761
+ 58 767
+ 851 852
= 853 237
imp 850 854
imp 848 855
all 856
all 857
+ 784 104
= 859 8
+ 51 784
+ 58 104
+ 861 862
= 863 237
imp 860 864
imp 848 865
all 866
all 867
all 868
+ 51 119
+ 870 862
= 871 237
imp 231 872
imp 848 873
all 874
all 875
all 876
all 877
+ 1 227
= 879 20
+ 870 235
= 881 237
imp 231 882
imp 880 883
all 884
all 885
all 886
all 887
all 888
spec 246 1 584
spec 889 54 890
spec 878 691 891
spec 869 699 892
spec 858 54 893
spec 847 682 894
spec 838 8 895
spec 6 54 584
mp 829 896 897
+ 690 698
= 899 681
+ 1 1
= 901 1
+ 711 717
= 903 723
+ 51 711
+ 51 717
+ 905 906
+ 51 723
= 907 908
imp 904 909
imp 902 910
+ 737 743
= 912 8
+ 51 737
+ 51 743
+ 914 915
+ 51 8
= 916 917
imp 913 918
imp 902 919
all 920
= 901 20
+ 760 766
= 923 8
+ 51 760
+ 51 766
+ 925 926
= 927 237
imp 924 928
imp 922 929
all 930
all 931
+ 783 104
= 933 8
+ 51 783
+ 935 789
= 936 237
imp 934 937
imp 922 938
all 939
all 940
all 941
+ 870 789
= 943 237
imp 231 944
imp 922 945
all 946
all 947
all 948
all 949
spec 889 1 890
spec 950 690 951
spec 942 698 952
spec 932 1 953
spec 921 681 954
spec 911 20 955
spec 3 1 584
mp 902 956 957
+ 689 697
= 959 680
+ 710 716
= 961 722
+ 58 710
+ 51 716
+ 963 964
+ 58 722
= 965 966
imp 962 967
imp 706 968
+ 736 742
= 970 8
+ 58 736
+ 51 742
+ 972 973
= 974 751
imp 971 975
imp 706 976
all 977
+ 759 765
= 979 8
+ 58 759
+ 51 765
+ 981 982
= 983 237
imp 980 984
imp 756 985
all 986
all 987
+ 782 104
= 989 8
+ 58 782
+ 991 789
= 992 237
imp 990 993
imp 756 994
all 995
all 996
all 997
spec 805 689 818
spec 998 697 999
spec 988 54 1000
spec 978 680 1001
spec 969 104 1002
mp 706 1003 824
+ 688 696
= 1005 679
+ 709 715
= 1007 721
+ 51 709
+ 51 715
+ 1009 1010
+ 51 721
= 1011 1012
imp 1008 1013
imp 902 1014
+ 735 741
= 1016 8
+ 51 735
+ 51 741
+ 1018 1019
= 1020 917
imp 1017 1021
imp 902 1022
all 1023
+ 758 764
= 1025 8
+ 51 758
+ 51 764
+ 1027 1028
= 1029 237
imp 1026 1030
imp 922 1031
all 1032
all 1033
+ 781 104
= 1035 8
+ 51 781
+ 1037 789
= 1038 237
imp 1036 1039
imp 922 1040
all 1041
all 1042
all 1043
spec 950 688 951
spec 1044 696 1045
spec 1034 1 1046
spec 1024 679 1047
spec 1015 119 1048
mp 902 1049 957
+ 58 1
+ 51 54
+ 1051 1052
+ 58 54
= 1053 1054
imp 829 1055
imp 706 1056
= 828 8
= 1053 751
imp 1058 1059
imp 706 1060
all 1061
= 1053 237
imp 1058 1063
imp 756 1064
all 1065
all 1066
+ 1 104
= 1068 8
+ 1051 789
= 1070 237
imp 1069 1071
imp 756 1072
all 1073
all 1074
all 1075
spec 805 1 818
spec 1076 54 1077
spec 1067 54 1078
spec 1062 54 1079
spec 1057 227 1080
mp 706 1081 824
mp 829 1082 897
mp 1006 1050 1083
mp 960 1004 1084
mp 900 958 1085
mp 827 898 1086
mp 704 825 1087
= 9 701
= 666 693
+ 484 713
= 616 1091
= 151 0
+ 1091 0
= 617 1094
imp 1093 1095
imp 1092 1096
= 632 8
= 259 0
= 633 11
imp 1099 1100
imp 1098 1101
all 1102
+ 104 226
+ 1104 650
= 1105 8
+ 1105 20
= 1107 11
imp 207 1108
imp 1106 1109
all 1110
all 1111
spec 214 666 584
spec 1112 9 1113
spec 1103 693 1114
spec 1097 701 1115
= 616 0
+ 695 1
+ 677 1118
+ 519 1119
+ 219 1120
+ 687 1121
+ 58 1122
+ 694 689
+ 219 1124
+ 687 1125
+ 51 1126
+ 1123 1127
+ 1122 1126
= 1129 692
+ 714 1
+ 695 1131
+ 707 1132
+ 694 1133
+ 219 1134
+ 677 710
+ 694 1136
+ 219 1137
+ 1135 1138
= 1139 713
+ 58 1135
+ 51 1138
+ 1141 1142
= 1143 727
imp 1140 1144
imp 706 1145
+ 740 1
+ 714 1147
+ 678 1148
+ 677 1149
+ 694 1150
+ 695 736
+ 677 1152
+ 694 1153
+ 1151 1154
= 1155 8
+ 58 1151
+ 51 1154
+ 1157 1158
= 1159 751
imp 1156 1160
imp 706 1161
all 1162
+ 763 1
+ 740 1164
+ 708 1165
+ 695 1166
+ 677 1167
+ 714 759
+ 695 1169
+ 677 1170
+ 1168 1171
= 1172 8
+ 58 1168
+ 51 1171
+ 1174 1175
= 1176 237
imp 1173 1177
imp 756 1178
all 1179
all 1180
* 1 779
+ 1182 1
+ 763 1183
+ 734 1184
+ 714 1185
+ 695 1186
+ 1187 104
= 1188 8
+ 58 1187
+ 1190 789
= 1191 237
imp 1189 1192
imp 756 1193
all 1194
all 1195
all 1196
spec 805 1122 818
spec 1197 1126 1198
spec 1181 54 1199
spec 1163 692 1200
spec 1146 0 1201
mp 706 1202 824
+ 1121 1125
= 1204 691
+ 1134 1137
= 1206 712
+ 51 1134
+ 51 1137
+ 1208 1209
= 1210 832
imp 1207 1211
imp 902 1212
+ 1150 1153
= 1214 8
+ 51 1150
+ 51 1153
+ 1216 1217
= 1218 917
imp 1215 1219
imp 902 1220
all 1221
+ 1167 1170
= 1223 8
+ 51 1167
+ 51 1170
+ 1225 1226
= 1227 237
imp 1224 1228
imp 922 1229
all 1230
all 1231
+ 1186 104
= 1233 8
+ 51 1186
+ 1235 789
= 1236 237
imp 1234 1237
imp 922 1238
all 1239
all 1240
all 1241
spec 950 1121 951
spec 1242 1125 1243
spec 1232 1 1244
spec 1222 691 1245
spec 1213 8 1246
mp 902 1247 957
+ 1120 1124
= 1249 690
+ 1133 1136
= 1251 711
+ 51 1133
+ 51 1136
+ 1253 1254
= 1255 905
imp 1252 1256
imp 902 1257
+ 1149 1152
= 1259 8
+ 51 1149
+ 51 1152
+ 1261 1262
= 1263 917
imp 1260 1264
imp 902 1265
all 1266
+ 1166 1169
= 1268 8
+ 51 1166
+ 51 1169
+ 1270 1271
= 1272 237
imp 1269 1273
imp 922 1274
all 1275
all 1276
+ 1185 104
= 1278 8
+ 51 1185
+ 1280 789
= 1281 237
imp 1279 1282
imp 922 1283
all 1284
all 1285
all 1286
spec 950 1120 951
spec 1287 1124 1288
spec 1277 1 1289
spec 1267 690 1290
spec 1258 20 1291
mp 902 1292 957
+ 1119 689
= 1294 689
+ 1132 710
= 1296 710
+ 58 1132
+ 51 710
+ 1298 1299
= 1300 963
imp 1297 1301
imp 706 1302
+ 1148 736
= 1304 8
+ 58 1148
+ 51 736
+ 1306 1307
= 1308 751
imp 1305 1309
imp 706 1310
all 1311
+ 1165 759
= 1313 8
+ 58 1165
+ 51 759
+ 1315 1316
= 1317 237
imp 1314 1318
imp 756 1319
all 1320
all 1321
+ 1184 104
= 1323 8
+ 58 1184
+ 1325 789
= 1326 237
imp 1324 1327
imp 756 1328
all 1329
all 1330
all 1331
spec 805 1119 818
spec 1332 689 1333
spec 1322 54 1334
spec 1312 689 1335
spec 1303 104 1336
mp 706 1337 824
+ 1118 688
= 1339 688
+ 1131 709
= 1341 709
+ 51 1131
+ 1343 1009
= 1344 1009
imp 1342 1345
imp 902 1346
+ 1147 735
= 1348 8
+ 51 1147
+ 1350 1018
= 1351 917
imp 1349 1352
imp 902 1353
all 1354
+ 1164 758
= 1356 8
+ 51 1164
+ 1358 1027
= 1359 237
imp 1357 1360
imp 922 1361
all 1362
all 1363
+ 1183 104
= 1365 8
+ 51 1183
+ 1367 789
= 1368 237
imp 1366 1369
imp 922 1370
all 1371
all 1372
all 1373
spec 950 1118 951
spec 1374 688 1375
spec 1364 1 1376
spec 1355 688 1377
spec 1347 119 1378
mp 902 1379 957
+ 51 1
+ 1381 1051
= 1382 1051
imp 902 1383
imp 829 1384
= 901 8
= 1382 751
imp 1386 1387
imp 829 1388
all 1389
= 1382 237
imp 1386 1391
imp 848 1392
all 1393
all 1394
+ 1381 862
= 1396 237
imp 1069 1397
imp 848 1398
all 1399
all 1400
all 1401
spec 878 1 891
spec 1402 1 1403
spec 1395 54 1404
spec 1390 1 1405
spec 1385 227 1406
mp 829 1407 897
mp 902 1408 957
mp 1340 1380 1409
mp 1295 1338 1410
mp 1250 1293 1411
mp 1205 1248 1412
mp 1130 1203 1413
= 227 1127
= 665 1123
+ 484 1135
= 615 1417
+ 1417 0
= 616 1419
imp 581 1420
imp 1418 1421
= 631 8
= 571 0
= 632 11
imp 1424 1425
imp 1423 1426
all 1427
= 1104 8
+ 1104 20
= 1430 11
imp 207 1431
imp 1429 1432
all 1433
all 1434
spec 214 665 584
spec 1435 227 1436
spec 1428 1123 1437
spec 1422 1127 1438
= 615 0
+ 694 1119
+ 219 1441
+ 687 1442
+ 58 1443
+ 51 1122
+ 1444 1445
+ 1443 1122
= 1447 1122
+ 677 1132
+ 694 1449
+ 219 1450
+ 1451 1135
= 1452 1135
+ 58 1451
+ 51 1135
+ 1454 1455
= 1456 1141
imp 1453 1457
imp 706 1458
+ 695 1148
+ 677 1460
+ 694 1461
+ 1462 1151
= 1463 8
+ 58 1462
+ 51 1151
+ 1465 1466
= 1467 751
imp 1464 1468
imp 706 1469
all 1470
+ 714 1165
+ 695 1472
+ 677 1473
+ 1474 1168
= 1475 8
+ 58 1474
+ 51 1168
+ 1477 1478
= 1479 237
imp 1476 1480
imp 756 1481
all 1482
all 1483
+ 740 1184
+ 714 1485
+ 695 1486
+ 1487 104
= 1488 8
+ 58 1487
+ 1490 789
= 1491 237
imp 1489 1492
imp 756 1493
all 1494
all 1495
all 1496
spec 805 1443 818
spec 1497 1122 1498
spec 1484 54 1499
spec 1471 1122 1500
spec 1459 0 1501
mp 706 1502 824
+ 1442 1121
= 1504 1121
+ 1450 1134
= 1506 1134
+ 51 1450
+ 1508 1208
= 1509 1208
imp 1507 1510
imp 902 1511
+ 1461 1150
= 1513 8
+ 51 1461
+ 1515 1216
= 1516 917
imp 1514 1517
imp 902 1518
all 1519
+ 1473 1167
= 1521 8
+ 51 1473
+ 1523 1225
= 1524 237
imp 1522 1525
imp 922 1526
all 1527
all 1528
+ 1486 104
= 1530 8
+ 51 1486
+ 1532 789
= 1533 237
imp 1531 1534
imp 922 1535
all 1536
all 1537
all 1538
spec 950 1442 951
spec 1539 1121 1540
spec 1529 1 1541
spec 1520 1121 1542
spec 1512 8 1543
mp 902 1544 957
+ 1441 1120
= 1546 1120
+ 1449 1133
= 1548 1133
+ 51 1449
+ 1550 1253
= 1551 1253
imp 1549 1552
imp 902 1553
+ 1460 1149
= 1555 8
+ 51 1460
+ 1557 1261
= 1558 917
imp 1556 1559
imp 902 1560
all 1561
+ 1472 1166
= 1563 8
+ 51 1472
+ 1565 1270
= 1566 237
imp 1564 1567
imp 922 1568
all 1569
all 1570
+ 1485 104
= 1572 8
+ 51 1485
+ 1574 789
= 1575 237
imp 1573 1576
imp 922 1577
all 1578
all 1579
all 1580
spec 950 1441 951
spec 1581 1120 1582
spec 1571 1 1583
spec 1562 1120 1584
spec 1554 20 1585
mp 902 1586 957
+ 1119 1119
= 1588 1119
+ 1132 1132
= 1590 1132
+ 51 1132
+ 1592 1298
= 1593 1298
imp 1591 1594
imp 829 1595
+ 1148 1148
= 1597 8
+ 51 1148
+ 1599 1306
= 1600 751
imp 1598 1601
imp 829 1602
all 1603
+ 1165 1165
= 1605 8
+ 51 1165
+ 1607 1315
= 1608 237
imp 1606 1609
imp 848 1610
all 1611
all 1612
+ 51 1184
+ 1614 862
= 1615 237
imp 1324 1616
imp 848 1617
all 1618
all 1619
all 1620
spec 878 1119 891
spec 1621 1119 1622
spec 1613 54 1623
spec 1604 1119 1624
spec 1596 104 1625
mp 829 1626 897
+ 1118 1118
= 1628 1118
+ 1131 1131
= 1630 1131
+ 1343 1343
= 1632 1343
imp 1631 1633
imp 902 1634
+ 1147 1147
= 1636 8
+ 1350 1350
= 1638 917
imp 1637 1639
imp 902 1640
all 1641
+ 1164 1164
= 1643 8
+ 1358 1358
= 1645 237
imp 1644 1646
imp 922 1647
all 1648
all 1649
spec 1374 1118 1375
spec 1650 1 1651
spec 1642 1118 1652
spec 1635 119 1653
mp 902 1654 957
+ 1381 1381
= 1656 1381
imp 902 1657
imp 902 1658
= 1656 917
imp 1386 1660
imp 902 1661
all 1662
= 1656 237
imp 1386 1664
imp 922 1665
all 1666
all 1667
+ 1381 789
= 1669 237
imp 1069 1670
imp 922 1671
all 1672
all 1673
all 1674
spec 950 1 951
spec 1675 1 1676
spec 1668 1 1677
spec 1663 1 1678
spec 1659 227 1679
mp 902 1680 957
mp 902 1681 957
mp 1629 1655 1682
mp 1589 1627 1683
mp 1547 1587 1684
mp 1505 1545 1685
mp 1448 1503 1686
= 104 1445
= 0 1444
+ 484 1451
= 8 1690
= 119 0
+ 1690 0
= 615 1693
imp 1692 1694
imp 1691 1695
= 227 0
= 631 11
imp 1697 1698
imp 40 1699
all 1700
spec 214 0 584
spec 213 104 1702
spec 1701 1444 1703
spec 1696 1445 1704
= 0 1690
= 1690 0
add0 0
law 1708
+ 0 1443
+ 8 1451
= 1711 11
= 1451 0
add0 1
law 1714
+ 1 1442
+ 1 1450
= 1717 5
= 1450 0
+ 1 1441
+ 1 1449
= 1721 5
= 1449 0
+ 1 1119
+ 1 1132
= 1725 5
= 1132 0
+ 1 1118
+ 1 1131
= 1729 5
= 1131 0
= 1131 2
spec 52 227 584
refl 1118
law 1734
subst 1732 695 1 1733 1735
subst 1731 901 1 1715 1736
refl 1728
law 1738
subst 1730 1118 1 1737 1739
+ 0 1131
= 1132 1741
spec 52 119 584
refl 1119
law 1744
subst 1742 677 1 1743 1745
subst 1727 1728 901 1740 1746
subst 1727 901 1 1715 1747
refl 1724
law 1749
subst 1726 1119 1 1748 1750
+ 0 1132
= 1449 1752
spec 52 104 584
refl 1441
law 1755
subst 1753 694 1 1754 1756
subst 1723 1724 901 1751 1757
subst 1723 901 1 1715 1758
refl 1720
law 1760
subst 1722 1441 1 1759 1761
+ 0 1449
= 1450 1763
spec 52 20 584
refl 1442
law 1766
subst 1764 219 1 1765 1767
subst 1719 1720 901 1762 1768
subst 1719 901 1 1715 1769
refl 1716
law 1771
subst 1718 1442 1 1770 1772
+ 0 1450
= 1451 1774
spec 52 8 584
refl 1443
law 1777
subst 1775 687 1 1776 1778
subst 1713 1716 901 1773 1779
subst 1713 901 1 1715 1780
refl 1710
law 1782
subst 1712 1443 1 1781 1783
+ 0 1451
= 1690 1785
spec 59 0 584
refl 1444
law 1788
subst 1786 58 0 1787 1789
subst 1707 1710 2 1784 1790
subst 1707 2 0 1709 1791
subst 1706 1444 0 1792 1789
mp 1689 1705 1793
+ 687 1135
= 0 1795
= 1795 0
spec 6 104 584
+ 1 1122
+ 1 1135
= 1800 5
= 1135 0
+ 1 1121
+ 1 1134
= 1804 5
= 1134 0
+ 1 1120
+ 1 1133
= 1808 5
= 1133 0
+ 104 1
add0 104
law 1812
+ 104 1119
+ 119 1132
= 1815 120
refl 1814
law 1817
subst 1816 1119 1 1748 1818
= 1133 1752
spec 59 104 584
refl 1120
law 1822
subst 1820 519 104 1821 1823
subst 1810 1814 1811 1819 1824
subst 1810 1811 104 1813 1825
refl 1807
law 1827
subst 1809 1120 104 1826 1828
+ 0 1133
= 1134 1830
refl 1121
law 1832
subst 1831 219 1 1765 1833
subst 1806 1807 1068 1829 1834
subst 1806 1068 104 1798 1835
refl 1803
law 1837
subst 1805 1121 104 1836 1838
+ 0 1134
= 1135 1840
refl 1122
law 1842
subst 1841 687 1 1776 1843
subst 1802 1803 1068 1839 1844
subst 1802 1068 104 1798 1845
refl 1799
law 1847
subst 1801 1122 104 1846 1848
+ 0 1135
= 1795 1850
spec 52 0 584
refl 1445
law 1853
subst 1851 51 1 1852 1854
subst 1797 1799 1068 1849 1855
subst 1797 1068 104 1798 1856
subst 1796 1445 104 1857 1854
mp 1688 1794 1858
subst 1440 1446 1123 1687 1859
mp 1416 1439 1860
+ 687 1138
= 0 1862
= 1862 0
spec 6 227 584
+ 1 1126
+ 1 1138
= 1867 5
= 1138 0
+ 1 1125
+ 1 1137
= 1871 5
= 1137 0
+ 1 1124
+ 1 1136
= 1875 5
= 1136 0
+ 1 689
+ 1 710
= 1879 5
= 710 0
+ 1 688
+ 1 709
= 1883 5
= 709 0
+ 227 1
add0 227
law 1887
= 709 2
spec 59 227 584
refl 688
law 1891
subst 1889 678 227 1890 1892
subst 1885 1886 227 1888 1893
refl 1882
law 1895
subst 1884 688 227 1894 1896
+ 0 709
= 710 1898
refl 689
law 1900
subst 1899 677 1 1743 1901
subst 1881 1882 879 1897 1902
subst 1881 879 227 1865 1903
refl 1878
law 1905
subst 1880 689 227 1904 1906
+ 0 710
= 1136 1908
refl 1124
law 1910
subst 1909 694 1 1754 1911
subst 1877 1878 879 1907 1912
subst 1877 879 227 1865 1913
refl 1874
law 1915
subst 1876 1124 227 1914 1916
+ 0 1136
= 1137 1918
refl 1125
law 1920
subst 1919 219 1 1765 1921
subst 1873 1874 879 1917 1922
subst 1873 879 227 1865 1923
refl 1870
law 1925
subst 1872 1125 227 1924 1926
+ 0 1137
= 1138 1928
refl 1126
law 1930
subst 1929 687 1 1776 1931
subst 1869 1870 879 1927 1932
subst 1869 879 227 1865 1933
refl 1866
law 1935
subst 1868 1126 227 1934 1936
+ 0 1138
= 1862 1938
refl 1127
law 1940
subst 1939 51 1 1852 1941
subst 1864 1866 879 1937 1942
subst 1864 879 227 1865 1943
subst 1863 1127 227 1944 1941
mp 1415 1861 1945
subst 1117 1128 693 1414 1946
mp 1090 1116 1947
+ 54 8
+ 54 20
= 1950 0
+ 687 699
+ 51 1952
+ 484 1442
+ 51 1954
+ 1953 1955
+ 1952 1954
= 1957 700
+ 219 718
+ 502 1450
+ 1959 1960
= 1961 719
+ 51 1959
+ 51 1960
+ 1963 1964
= 1965 728
imp 1962 1966
imp 902 1967
+ 694 744
+ 519 1461
+ 1969 1970
= 1971 8
+ 51 1969
+ 51 1970
+ 1973 1974
= 1975 917
imp 1972 1976
imp 902 1977
all 1978
+ 677 767
+ 707 1473
+ 1980 1981
= 1982 8
+ 51 1980
+ 51 1981
+ 1984 1985
= 1986 237
imp 1983 1987
imp 922 1988
all 1989
all 1990
+ 1182 54
+ 763 1992
+ 740 1993
+ 714 1994
+ 695 1995
+ 1996 104
= 1997 8
+ 51 1996
+ 1999 789
= 2000 237
imp 1998 2001
imp 922 2002
all 2003
all 2004
all 2005
spec 950 1952 951
spec 2006 1954 2007
spec 1991 1 2008
spec 1979 700 2009
spec 1968 0 2010
mp 902 2011 957
+ 699 1442
= 2013 699
+ 718 1450
= 2015 718
+ 51 718
+ 58 1450
+ 2017 2018
= 2019 833
imp 2016 2020
imp 829 2021
+ 744 1461
= 2023 8
+ 51 744
+ 58 1461
+ 2025 2026
= 2027 751
imp 2024 2028
imp 829 2029
all 2030
+ 767 1473
= 2032 8
+ 51 767
+ 58 1473
+ 2034 2035
= 2036 237
imp 2033 2037
imp 848 2038
all 2039
all 2040
+ 1995 104
= 2042 8
+ 51 1995
+ 2044 862
= 2045 237
imp 2043 2046
imp 848 2047
all 2048
all 2049
all 2050
spec 878 699 891
spec 2051 1442 2052
spec 2041 54 2053
spec 2031 699 2054
spec 2022 8 2055
mp 829 2056 897
+ 698 1441
= 2058 698
+ 717 1449
= 2060 717
+ 906 1550
= 2062 906
imp 2061 2063
imp 902 2064
+ 743 1460
= 2066 8
+ 915 1557
= 2068 917
imp 2067 2069
imp 902 2070
all 2071
+ 766 1472
= 2073 8
+ 926 1565
= 2075 237
imp 2074 2076
imp 922 2077
all 2078
all 2079
+ 1994 104
= 2081 8
+ 51 1994
+ 2083 789
= 2084 237
imp 2082 2085
imp 922 2086
all 2087
all 2088
all 2089
spec 950 698 951
spec 2090 1441 2091
spec 2080 1 2092
spec 2072 698 2093
spec 2065 20 2094
mp 902 2095 957
+ 697 1119
= 2097 697
+ 716 1132
= 2099 716
+ 964 1592
= 2101 964
imp 2100 2102
imp 902 2103
+ 742 1148
= 2105 8
+ 973 1599
= 2107 917
imp 2106 2108
imp 902 2109
all 2110
+ 765 1165
= 2112 8
+ 982 1607
= 2114 237
imp 2113 2115
imp 922 2116
all 2117
all 2118
+ 1993 104
= 2120 8
+ 51 1993
+ 2122 789
= 2123 237
imp 2121 2124
imp 922 2125
all 2126
all 2127
all 2128
spec 950 697 951
spec 2129 1119 2130
spec 2119 1 2131
spec 2111 697 2132
spec 2104 104 2133
mp 902 2134 957
+ 696 1118
= 2136 696
+ 715 1131
= 2138 715
+ 1010 1343
= 2140 1010
imp 2139 2141
imp 902 2142
+ 741 1147
= 2144 8
+ 1019 1350
= 2146 917
imp 2145 2147
imp 902 2148
all 2149
+ 764 1164
= 2151 8
+ 1028 1358
= 2153 237
imp 2152 2154
imp 922 2155
all 2156
all 2157
+ 1992 104
= 2159 8
+ 51 1992
+ 2161 789
= 2162 237
imp 2160 2163
imp 922 2164
all 2165
all 2166
all 2167
spec 950 696 951
spec 2168 1118 2169
spec 2158 1 2170
spec 2150 696 2171
spec 2143 119 2172
mp 902 2173 957
+ 1052 1381
= 2175 1052
imp 706 2176
imp 902 2177
= 705 8
= 2175 917
imp 2179 2180
imp 902 2181
all 2182
= 2175 237
imp 2179 2184
imp 922 2185
all 2186
all 2187
+ 54 104
= 2189 8
+ 1052 789
= 2191 237
imp 2190 2192
imp 922 2193
all 2194
all 2195
all 2196
spec 950 54 951
spec 2197 1 2198
spec 2188 1 2199
spec 2183 54 2200
spec 2178 227 2201
mp 902 2202 957
mp 706 2203 824
mp 2137 2174 2204
mp 2098 2135 2205
mp 2059 2096 2206
mp 2014 2057 2207
mp 1958 2012 2208
= 8 1955
= 54 1953
+ 687 1959
= 54 2212
+ 2212 0
= 1950 2214
imp 207 2215
imp 2213 2216
= 54 8
= 104 0
= 2189 11
imp 2219 2220
imp 2218 2221
all 2222
= 1950 11
imp 207 2224
imp 2218 2225
all 2226
all 2227
spec 214 54 584
spec 2228 8 2229
spec 2223 1953 2230
spec 2217 1955 2231
= 54 1952
= 54 0
+ 687 0
= 54 2235
imp 2234 2236
spec 224 0 584
spec 223 54 2238
spec 2237 1952 2239
= 54 699
= 54 220
imp 2234 2242
+ 694 0
= 8 2244
imp 96 2245
all 2246
spec 224 8 584
spec 2247 54 2248
spec 2243 699 2249
= 54 698
= 54 2244
imp 2234 2252
+ 677 0
= 8 2254
imp 96 2255
all 2256
spec 224 20 584
spec 2257 54 2258
spec 2253 698 2259
= 54 697
= 54 2254
imp 2234 2262
+ 695 0
= 8 2264
imp 96 2265
all 2266
spec 224 104 584
spec 2267 54 2268
spec 2263 697 2269
= 54 696
= 54 2264
imp 2234 2272
+ 714 0
= 8 2274
imp 96 2275
all 2276
spec 224 119 584
spec 2277 54 2278
spec 2273 696 2279
= 54 54
= 54 2274
imp 2234 2282
+ 740 0
= 8 2284
imp 96 2285
all 2286
spec 224 227 584
spec 2287 54 2288
spec 2283 54 2289
refl 54
law 2291
mp 2281 2290 2292
mp 2271 2280 2293
mp 2261 2270 2294
mp 2251 2260 2295
mp 2241 2250 2296
mp 2233 2240 2297
mp 2211 2232 2298
+ 687 1960
= 0 2300
= 2300 0
+ 1 8
spec 6 8 584
+ 1 1954
+ 1 1960
= 2306 5
= 1960 0
+ 8 1
add0 8
law 2310
+ 8 1442
+ 20 1450
= 2313 28
refl 2312
law 2315
subst 2314 1442 1 1770 2316
= 1960 1774
spec 59 8 584
refl 1954
law 2320
subst 2318 484 8 2319 2321
subst 2308 2312 2309 2317 2322
subst 2308 2309 8 2311 2323
refl 2305
law 2325
subst 2307 1954 8 2324 2326
+ 0 1960
= 2300 2328
refl 1955
law 2330
subst 2329 51 1 1852 2331
subst 2302 2305 2303 2327 2332
subst 2302 2303 8 2304 2333
subst 2301 1955 8 2334 2331
mp 2210 2299 2335
subst 1951 1956 701 2209 2336
spec 217 8 584
subst 1093 1949 701 2337 2338
mp 1089 1948 2339
subst 686 702 684 1088 2340
refl 667
law 2342
subst 685 667 684 2341 2343
+ 51 1443
+ 684 2345
+ 683 1443
= 2347 683
+ 725 1451
= 2349 725
+ 51 1451
+ 730 2351
= 2352 730
imp 2350 2353
imp 706 2354
+ 734 54
+ 714 2356
+ 678 2357
+ 677 2358
+ 519 2359
+ 2360 1462
= 2361 8
+ 58 2360
+ 51 1462
+ 2363 2364
= 2365 751
imp 2362 2366
imp 706 2367
all 2368
+ 757 54
+ 740 2370
+ 708 2371
+ 695 2372
+ 707 2373
+ 2374 1474
= 2375 8
+ 58 2374
+ 51 1474
+ 2377 2378
= 2379 237
imp 2376 2380
imp 756 2381
all 2382
all 2383
+ 780 54
+ 763 2385
+ 734 2386
+ 714 2387
+ 678 2388
+ 2389 104
= 2390 8
+ 58 2389
+ 2392 789
= 2393 237
imp 2391 2394
imp 756 2395
all 2396
all 2397
all 2398
spec 805 683 818
spec 2399 1443 2400
spec 2384 54 2401
spec 2369 683 2402
spec 2355 0 2403
mp 706 2404 824
+ 682 1442
= 2406 682
+ 724 1450
= 2408 724
+ 835 1508
= 2410 835
imp 2409 2411
imp 706 2412
+ 2359 1461
= 2414 8
+ 58 2359
+ 2416 1515
= 2417 751
imp 2415 2418
imp 706 2419
all 2420
+ 2373 1473
= 2422 8
+ 58 2373
+ 2424 1523
= 2425 237
imp 2423 2426
imp 756 2427
all 2428
all 2429
+ 2388 104
= 2431 8
+ 58 2388
+ 2433 789
= 2434 237
imp 2432 2435
imp 756 2436
all 2437
all 2438
all 2439
spec 805 682 818
spec 2440 1442 2441
spec 2430 54 2442
spec 2421 682 2443
spec 2413 8 2444
mp 706 2445 824
+ 681 1441
= 2447 681
+ 723 1449
= 2449 723
+ 908 1550
= 2451 908
imp 2450 2452
imp 902 2453
+ 2358 1460
= 2455 8
+ 51 2358
+ 2457 1557
= 2458 917
imp 2456 2459
imp 902 2460
all 2461
+ 2372 1472
= 2463 8
+ 51 2372
+ 2465 1565
= 2466 237
imp 2464 2467
imp 922 2468
all 2469
all 2470
+ 2387 104
= 2472 8
+ 51 2387
+ 2474 789
= 2475 237
imp 2473 2476
imp 922 2477
all 2478
all 2479
all 2480
spec 950 681 951
spec 2481 1441 2482
spec 2471 1 2483
spec 2462 681 2484
spec 2454 20 2485
mp 902 2486 957
+ 680 1119
= 2488 680
+ 722 1132
= 2490 722
+ 966 1592
= 2492 966
imp 2491 2493
imp 706 2494
+ 2357 1148
= 2496 8
+ 58 2357
+ 2498 1599
= 2499 751
imp 2497 2500
imp 706 2501
all 2502
+ 2371 1165
= 2504 8
+ 58 2371
+ 2506 1607
= 2507 237
imp 2505 2508
imp 756 2509
all 2510
all 2511
+ 2386 104
= 2513 8
+ 58 2386
+ 2515 789
= 2516 237
imp 2514 2517
imp 756 2518
all 2519
all 2520
all 2521
spec 805 680 818
spec 2522 1119 2523
spec 2512 54 2524
spec 2503 680 2525
spec 2495 104 2526
mp 706 2527 824
+ 679 1118
= 2529 679
+ 721 1131
= 2531 721
+ 1012 1343
= 2533 1012
imp 2532 2534
imp 902 2535
+ 2356 1147
= 2537 8
+ 51 2356
+ 2539 1350
= 2540 917
imp 2538 2541
imp 902 2542
all 2543
+ 2370 1164
= 2545 8
+ 51 2370
+ 2547 1358
= 2548 237
imp 2546 2549
imp 922 2550
all 2551
all 2552
+ 2385 104
= 2554 8
+ 51 2385
+ 2556 789
= 2557 237
imp 2555 2558
imp 922 2559
all 2560
all 2561
all 2562
spec 950 679 951
spec 2563 1118 2564
spec 2553 1 2565
spec 2544 679 2566
spec 2536 119 2567
mp 902 2568 957
+ 1054 1381
= 2570 1054
imp 706 2571
imp 706 2572
= 2570 751
imp 2179 2574
imp 706 2575
all 2576
= 2570 237
imp 2179 2578
imp 756 2579
all 2580
all 2581
+ 1054 789
= 2583 237
imp 2190 2584
imp 756 2585
all 2586
all 2587
all 2588
spec 805 54 818
spec 2589 1 2590
spec 2582 54 2591
spec 2577 54 2592
spec 2573 227 2593
mp 706 2594 824
mp 706 2595 824
mp 2530 2569 2596
mp 2489 2528 2597
mp 2448 2487 2598
mp 2407 2446 2599
mp 2348 2405 2600
= 1 2345
= 668 684
+ 484 725
= 606 2604
= 1 0
+ 2604 0
= 675 2607
imp 2606 2608
imp 2605 2609
= 629 8
+ 629 1
= 2612 11
imp 2606 2613
imp 2611 2614
all 2615
= 652 8
+ 652 20
= 2618 11
imp 207 2619
imp 2617 2620
all 2621
all 2622
spec 214 668 584
spec 2623 1 2624
spec 2616 684 2625
spec 2610 2345 2626
= 606 0
+ 54 613
+ 54 605
= 2630 0
+ 484 691
+ 58 2632
+ 1953 2633
+ 1952 2632
= 2635 683
+ 502 712
+ 1959 2637
= 2638 725
+ 58 2637
+ 1963 2640
= 2641 730
imp 2639 2642
imp 829 2643
+ 519 738
+ 1969 2645
= 2646 8
+ 58 2645
+ 1973 2648
= 2649 751
imp 2647 2650
imp 829 2651
all 2652
+ 707 761
+ 1980 2654
= 2655 8
+ 58 2654
+ 1984 2657
= 2658 237
imp 2656 2659
imp 848 2660
all 2661
all 2662
+ 1999 862
= 2664 237
imp 1998 2665
imp 848 2666
all 2667
all 2668
all 2669
spec 878 1952 891
spec 2670 2632 2671
spec 2663 54 2672
spec 2653 683 2673
spec 2644 0 2674
mp 829 2675 897
+ 699 691
= 2677 682
+ 718 712
= 2679 724
+ 58 712
+ 2017 2681
= 2682 835
imp 2680 2683
imp 829 2684
+ 744 738
= 2686 8
+ 58 738
+ 2025 2688
= 2689 751
imp 2687 2690
imp 829 2691
all 2692
+ 767 761
= 2694 8
+ 58 761
+ 2034 2696
= 2697 237
imp 2695 2698
imp 848 2699
all 2700
all 2701
spec 2051 691 2052
spec 2702 54 2703
spec 2693 682 2704
spec 2685 8 2705
mp 829 2706 897
+ 698 690
= 2708 681
+ 717 711
= 2710 723
+ 906 905
= 2712 908
imp 2711 2713
imp 902 2714
+ 743 737
= 2716 8
+ 915 914
= 2718 917
imp 2717 2719
imp 902 2720
all 2721
+ 766 760
= 2723 8
+ 926 925
= 2725 237
imp 2724 2726
imp 922 2727
all 2728
all 2729
spec 2090 690 2091
spec 2730 1 2731
spec 2722 681 2732
spec 2715 20 2733
mp 902 2734 957
+ 697 689
= 2736 680
+ 716 710
= 2738 722
+ 964 963
= 2740 966
imp 2739 2741
imp 829 2742
+ 742 736
= 2744 8
+ 973 972
= 2746 751
imp 2745 2747
imp 829 2748
all 2749
+ 765 759
= 2751 8
+ 982 981
= 2753 237
imp 2752 2754
imp 848 2755
all 2756
all 2757
+ 2122 862
= 2759 237
imp 2121 2760
imp 848 2761
all 2762
all 2763
all 2764
spec 878 697 891
spec 2765 689 2766
spec 2758 54 2767
spec 2750 680 2768
spec 2743 104 2769
mp 829 2770 897
+ 696 688
= 2772 679
+ 715 709
= 2774 721
+ 1010 1009
= 2776 1012
imp 2775 2777
imp 902 2778
+ 741 735
= 2780 8
+ 1019 1018
= 2782 917
imp 2781 2783
imp 902 2784
all 2785
+ 764 758
= 2787 8
+ 1028 1027
= 2789 237
imp 2788 2790
imp 922 2791
all 2792
all 2793
spec 2168 688 2169
spec 2794 1 2795
spec 2786 679 2796
spec 2779 119 2797
mp 902 2798 957
+ 1052 1051
= 2800 1054
imp 706 2801
imp 829 2802
= 2800 751
imp 2179 2804
imp 829 2805
all 2806
= 2800 237
imp 2179 2808
imp 848 2809
all 2810
all 2811
+ 1052 862
= 2813 237
imp 2190 2814
imp 848 2815
all 2816
all 2817
all 2818
spec 878 54 891
spec 2819 1 2820
spec 2812 54 2821
spec 2807 54 2822
spec 2803 227 2823
mp 829 2824 897
mp 706 2825 824
mp 2773 2799 2826
mp 2737 2771 2827
mp 2709 2735 2828
mp 2678 2707 2829
mp 2636 2676 2830
= 613 2633
= 605 0
= 2630 2214
imp 2833 2834
imp 2213 2835
= 628 0
+ 54 628
= 2838 11
imp 2837 2839
imp 2218 2840
all 2841
spec 2228 613 2229
spec 2842 1953 2843
spec 2836 2633 2844
mp 2211 2845 2298
+ 484 1121
+ 58 2847
+ 2848 1127
+ 2847 1126
= 2850 2632
+ 502 1134
+ 2852 1138
= 2853 2637
+ 58 2852
+ 2855 1142
= 2856 2640
imp 2854 2857
imp 706 2858
+ 519 1150
+ 2860 1154
= 2861 8
+ 58 2860
+ 2863 1158
= 2864 751
imp 2862 2865
imp 706 2866
all 2867
+ 707 1167
+ 2869 1171
= 2870 8
+ 58 2869
+ 2872 1175
= 2873 237
imp 2871 2874
imp 756 2875
all 2876
all 2877
+ 678 1186
+ 2879 104
= 2880 8
+ 58 2879
+ 2882 789
= 2883 237
imp 2881 2884
imp 756 2885
all 2886
all 2887
all 2888
spec 805 2847 818
spec 2889 1126 2890
spec 2878 54 2891
spec 2868 2632 2892
spec 2859 0 2893
mp 706 2894 824
+ 58 1134
+ 2896 1209
= 2897 2681
imp 1207 2898
imp 706 2899
+ 58 1150
+ 2901 1217
= 2902 751
imp 1215 2903
imp 706 2904
all 2905
+ 58 1167
+ 2907 1226
= 2908 237
imp 1224 2909
imp 756 2910
all 2911
all 2912
+ 58 1186
+ 2914 789
= 2915 237
imp 1234 2916
imp 756 2917
all 2918
all 2919
all 2920
spec 805 1121 818
spec 2921 1125 2922
spec 2913 54 2923
spec 2906 691 2924
spec 2900 8 2925
mp 706 2926 824
mp 1205 2927 1412
mp 2851 2895 2928
= 612 2848
+ 484 2852
= 604 2931
+ 2931 0
= 605 2933
imp 581 2934
imp 2932 2935
= 627 8
= 628 11
imp 1424 2938
imp 2937 2939
all 2940
= 649 8
+ 649 20
= 2943 11
imp 207 2944
imp 2942 2945
all 2946
all 2947
spec 214 612 584
spec 2948 227 2949
spec 2941 2848 2950
spec 2936 1127 2951
= 604 0
+ 58 1954
+ 2954 1445
+ 1954 1122
= 2956 2847
+ 1960 1135
= 2958 2852
+ 58 1960
+ 2960 1455
= 2961 2855
imp 2959 2962
imp 706 2963
+ 1970 1151
= 2965 8
+ 58 1970
+ 2967 1466
= 2968 751
imp 2966 2969
imp 706 2970
all 2971
+ 1981 1168
= 2973 8
+ 58 1981
+ 2975 1478
= 2976 237
imp 2974 2977
imp 756 2978
all 2979
all 2980
+ 678 1486
+ 2982 104
= 2983 8
+ 58 2982
+ 2985 789
= 2986 237
imp 2984 2987
imp 756 2988
all 2989
all 2990
all 2991
spec 805 1954 818
spec 2992 1122 2993
spec 2981 54 2994
spec 2972 2847 2995
spec 2964 0 2996
mp 706 2997 824
+ 2018 1208
= 2999 2896
imp 1507 3000
imp 706 3001
+ 2026 1216
= 3003 751
imp 1514 3004
imp 706 3005
all 3006
+ 2035 1225
= 3008 237
imp 1522 3009
imp 756 3010
all 3011
all 3012
+ 58 1486
+ 3014 789
= 3015 237
imp 1531 3016
imp 756 3017
all 3018
all 3019
all 3020
spec 805 1442 818
spec 3021 1121 3022
spec 3013 54 3023
spec 3007 1121 3024
spec 3002 8 3025
mp 706 3026 824
mp 1505 3027 1685
mp 2957 2998 3028
= 11 2954
+ 484 1960
= 21 3031
+ 3031 0
= 604 3033
imp 1692 3034
imp 3032 3035
= 208 8
= 627 11
imp 1697 3038
imp 3037 3039
all 3040
+ 230 20
= 3042 11
imp 207 3043
imp 231 3044
all 3045
all 3046
spec 214 11 584
spec 3047 104 3048
spec 3041 2954 3049
spec 3036 1445 3050
= 21 0
+ 1955 1444
+ 1954 1443
= 3054 1954
+ 1960 1451
= 3056 1960
+ 1964 1454
= 3058 2960
imp 3057 3059
imp 829 3060
+ 1970 1462
= 3062 8
+ 1974 1465
= 3064 751
imp 3063 3065
imp 829 3066
all 3067
+ 1981 1474
= 3069 8
+ 1985 1477
= 3071 237
imp 3070 3072
imp 848 3073
all 3074
all 3075
+ 51 2982
+ 3077 862
= 3078 237
imp 2984 3079
imp 848 3080
all 3081
all 3082
all 3083
spec 878 1954 891
spec 3084 1443 3085
spec 3076 54 3086
spec 3068 1954 3087
spec 3061 0 3088
mp 829 3089 897
+ 1442 1442
= 3091 1442
+ 1450 1450
= 3093 1450
+ 2018 1508
= 3095 2018
imp 3094 3096
imp 706 3097
+ 1461 1461
= 3099 8
+ 2026 1515
= 3101 751
imp 3100 3102
imp 706 3103
all 3104
+ 1473 1473
= 3106 8
+ 2035 1523
= 3108 237
imp 3107 3109
imp 756 3110
all 3111
all 3112
spec 3021 1442 3022
spec 3113 54 3114
spec 3105 1442 3115
spec 3098 8 3116
mp 706 3117 824
+ 1441 1441
= 3119 1441
+ 1449 1449
= 3121 1449
+ 1550 1550
= 3123 1550
imp 3122 3124
imp 902 3125
+ 1460 1460
= 3127 8
+ 1557 1557
= 3129 917
imp 3128 3130
imp 902 3131
all 3132
+ 1472 1472
= 3134 8
+ 1565 1565
= 3136 237
imp 3135 3137
imp 922 3138
all 3139
all 3140
spec 1581 1441 1582
spec 3141 1 3142
spec 3133 1441 3143
spec 3126 20 3144
mp 902 3145 957
+ 1592 1592
= 3147 1592
imp 1591 3148
imp 902 3149
+ 1599 1599
= 3151 917
imp 1598 3152
imp 902 3153
all 3154
+ 1607 1607
= 3156 237
imp 1606 3157
imp 922 3158
all 3159
all 3160
+ 1614 789
= 3162 237
imp 1324 3163
imp 922 3164
all 3165
all 3166
all 3167
spec 950 1119 951
spec 3168 1119 3169
spec 3161 1 3170
spec 3155 1119 3171
spec 3150 104 3172
mp 902 3173 957
mp 1589 3174 1683
mp 3120 3146 3175
mp 3092 3118 3176
mp 3055 3090 3177
= 20 2300
+ 2300 0
= 21 3180
imp 96 3181
imp 3179 3182
= 125 11
imp 207 3184
imp 537 3185
all 3186
all 3187
spec 214 8 584
spec 3188 0 3189
spec 212 1955 3190
spec 3183 1444 3191
mp 2210 3192 2335
mp 1689 3193 1793
subst 3052 3053 2954 3178 3194
mp 3030 3051 3195
mp 1688 3196 1858
subst 2953 2955 2848 3029 3197
mp 2930 2952 3198
mp 1415 3199 1945
subst 2833 2849 2633 2929 3200
mp 2832 2846 3201
subst 2631 2634 684 2831 3202
spec 217 613 584
subst 2628 2629 684 3203 3204
mp 2603 2627 3205
= 1 1443
= 1 2235
imp 2606 3208
spec 223 1 2238
spec 3209 1443 3210
= 1 1442
= 1 220
imp 2606 3213
spec 2247 1 2248
spec 3214 1442 3215
= 1 1441
= 1 2244
imp 2606 3218
spec 2257 1 2258
spec 3219 1441 3220
= 1 1119
= 1 2254
imp 2606 3223
spec 2267 1 2268
spec 3224 1119 3225
= 1 1118
= 1 2264
imp 2606 3228
spec 2277 1 2278
spec 3229 1118 3230
= 1 1
= 1 2274
imp 2606 3233
spec 2287 1 2288
spec 3234 1 3235
refl 1
law 3237
mp 3232 3236 3238
mp 3227 3231 3239
mp 3222 3226 3240
mp 3217 3221 3241
mp 3212 3216 3242
mp 3207 3211 3243
mp 2602 3206 3244
subst 676 2346 684 2601 3245
subst 676 684 667 2344 3246
mp 673 674 3247
intro 3248
mp 626 671 3249
+ 616 0
= 3251 604
imp 3252 86
all 3253
imp 3254 86
+ 632 0
= 3256 627
imp 3257 86
all 3258
imp 3259 86
+ 627 8
= 638 3261
imp 3262 86
all 3263
imp 3264 86
imp 595 3265
imp 3260 3266
+ 1105 0
= 3268 649
imp 3269 86
all 3270
imp 3271 86
+ 1107 0
+ 649 8
= 3273 3274
imp 3275 86
all 3276
imp 3277 86
imp 100 3278
imp 3272 3279
all 3280
+ 119 571
+ 3282 779
+ 3283 0
= 3284 104
imp 3285 86
all 3286
imp 3287 86
+ 3283 20
+ 3289 0
= 3290 127
imp 3291 86
all 3292
imp 3293 86
imp 100 3294
imp 3288 3295
all 3296
all 3297
spec 136 666 584
spec 3298 612 3299
spec 3281 9 3300
spec 3267 227 3301
= 566 119
imp 3303 86
all 3304
imp 3305 86
+ 615 0
= 3307 21
imp 3308 86
all 3309
imp 3310 86
+ 631 0
= 3312 208
imp 3313 86
all 3314
imp 3315 86
+ 208 8
= 3256 3317
imp 3318 86
all 3319
imp 3320 86
imp 576 3321
imp 3316 3322
+ 1104 0
= 3324 230
imp 3325 86
all 3326
imp 3327 86
+ 1430 0
+ 230 8
= 3329 3330
imp 3331 86
all 3332
imp 3333 86
imp 100 3334
imp 3328 3335
all 3336
+ 3282 0
= 3338 104
imp 3339 86
all 3340
imp 3341 86
+ 3282 20
+ 3343 0
= 3344 127
imp 3345 86
all 3346
imp 3347 86
imp 100 3348
imp 3342 3349
all 3350
all 3351
spec 136 665 584
spec 3352 11 3353
spec 3337 227 3354
spec 3323 104 3355
= 120 8
imp 3357 86
all 3358
imp 3359 86
= 28 104
imp 3361 86
all 3362
imp 3363 86
+ 227 0
= 3365 8
imp 3366 86
all 3367
imp 3368 86
= 3312 127
imp 3370 86
all 3371
imp 3372 86
imp 3369 3373
imp 3364 3374
= 105 119
imp 3376 86
all 3377
imp 3378 86
+ 208 0
+ 119 8
= 3380 3381
imp 3382 86
all 3383
imp 3384 86
imp 100 3385
imp 3379 3386
all 3387
spec 136 0 584
spec 135 8 3389
spec 3388 104 3390
spec 3375 0 3391
mp 187 3392 584
imp 1692 3369
spec 102 104 584
spec 3394 0 3395
= 0 8
refl 0
law 3398
subst 3397 0 104 584 3399
mp 2219 3396 3400
mp 3360 3393 3401
mp 3311 3356 3402
= 227 104
imp 581 576
spec 102 227 584
spec 3405 104 3406
= 0 119
refl 104
law 3409
subst 3408 104 227 584 3410
mp 3404 3407 3411
mp 3306 3403 3412
mp 3255 3302 3413
mp 590 3414 584
mp 622 3250 3415
mp 611 614 3416
intro 3417
mp 591 603 3418
mp 570 586 3419
s 226
+ 3421 0
= 3422 20
imp 3423 86
all 3424
imp 3425 86
imp 3426 86
s 571
+ 3428 0
= 3429 8
imp 3430 86
all 3431
imp 3432 86
imp 3433 86
imp 3434 580
spec 468 227 584
spec 3435 8 3436
+ 104 227
+ 3438 3421
+ 3439 20
s 3440
+ 3441 0
= 3442 3440
imp 3443 86
all 3444
imp 3445 86
+ 20 119
+ 3447 346
+ 3448 8
spec 164 3449 584
+ 151 104
+ 3451 227
+ 3452 3421
+ 3453 0
= 3454 3440
imp 3455 86
all 3456
imp 3457 86
= 3442 3453
imp 3459 86
all 3460
imp 3461 86
+ 119 226
+ 3463 3428
+ 3464 104
s 3465
+ 3466 0
+ 259 119
+ 3468 226
+ 3469 3428
= 3467 3470
imp 3471 86
all 3472
imp 3473 86
+ 3470 0
= 3475 8
imp 3476 86
all 3477
imp 3478 86
= 3467 8
imp 3480 86
all 3481
imp 3482 86
imp 3479 3483
imp 3474 3484
+ 227 571
s 650
+ 3486 3487
+ 3488 119
s 3489
+ 3490 0
= 3491 20
imp 3492 86
all 3493
imp 3494 86
= 3491 8
imp 3496 86
all 3497
imp 3498 86
imp 100 3499
imp 3495 3500
all 3501
+ 9 20
+ 3503 119
+ 3504 346
s 3449
spec 117 3506 584
spec 3502 3505 3507
spec 3485 3449 3508
+ 3506 1
= 3510 3505
spec 3460 1 584
+ 3441 1
= 3513 0
s 54
+ 678 3515
+ 707 3516
+ 694 3517
+ 502 3518
+ 484 3519
+ 51 3520
= 0 3453
= 3453 0
+ 707 696
+ 694 3524
+ 502 3525
+ 484 3526
+ 51 3527
+ 694 680
+ 219 3529
+ 687 3530
+ 51 3531
+ 3528 3532
+ 3527 3531
= 3534 3520
+ 678 715
+ 677 3536
+ 519 3537
+ 502 3538
+ 677 722
+ 694 3540
+ 219 3541
+ 3539 3542
+ 708 3515
+ 678 3544
+ 677 3545
+ 519 3546
+ 502 3547
= 3543 3548
+ 51 3539
+ 51 3542
+ 3550 3551
+ 51 3548
= 3552 3553
imp 3549 3554
imp 902 3555
+ 708 741
+ 695 3557
+ 707 3558
+ 519 3559
+ 695 2357
+ 677 3561
+ 694 3562
+ 3560 3563
= 3564 8
+ 51 3560
+ 51 3563
+ 3566 3567
= 3568 917
imp 3565 3569
imp 902 3570
all 3571
+ 734 764
+ 714 3573
+ 678 3574
+ 707 3575
+ 714 2371
+ 695 3577
+ 677 3578
+ 3576 3579
= 3580 8
+ 51 3576
+ 51 3579
+ 3582 3583
= 3584 237
imp 3581 3585
imp 922 3586
all 3587
all 3588
+ 757 1992
+ 740 3590
+ 708 3591
+ 678 3592
+ 3593 104
= 3594 8
+ 51 3593
+ 3596 789
= 3597 237
imp 3595 3598
imp 922 3599
all 3600
all 3601
all 3602
spec 950 3527 951
spec 3603 3531 3604
spec 3589 1 3605
spec 3572 3520 3606
spec 3556 0 3607
mp 902 3608 957
+ 3526 3530
= 3610 3519
+ 3538 3541
= 3612 3547
+ 58 3538
+ 51 3541
+ 3614 3615
+ 58 3547
= 3616 3617
imp 3613 3618
imp 706 3619
+ 3559 3562
= 3621 8
+ 58 3559
+ 51 3562
+ 3623 3624
= 3625 751
imp 3622 3626
imp 706 3627
all 3628
+ 3575 3578
= 3630 8
+ 58 3575
+ 51 3578
+ 3632 3633
= 3634 237
imp 3631 3635
imp 756 3636
all 3637
all 3638
+ 3592 104
= 3640 8
+ 58 3592
+ 3642 789
= 3643 237
imp 3641 3644
imp 756 3645
all 3646
all 3647
all 3648
spec 805 3526 818
spec 3649 3530 3650
spec 3639 54 3651
spec 3629 3519 3652
spec 3620 8 3653
mp 706 3654 824
+ 3525 3529
= 3656 3518
+ 3537 3540
= 3658 3546
+ 58 3537
+ 51 3540
+ 3660 3661
+ 58 3546
= 3662 3663
imp 3659 3664
imp 706 3665
+ 3558 3561
= 3667 8
+ 58 3558
+ 51 3561
+ 3669 3670
= 3671 751
imp 3668 3672
imp 706 3673
all 3674
+ 3574 3577
= 3676 8
+ 58 3574
+ 51 3577
+ 3678 3679
= 3680 237
imp 3677 3681
imp 756 3682
all 3683
all 3684
+ 3591 104
= 3686 8
+ 58 3591
+ 3688 789
= 3689 237
imp 3687 3690
imp 756 3691
all 3692
all 3693
all 3694
spec 805 3525 818
spec 3695 3529 3696
spec 3685 54 3697
spec 3675 3518 3698
spec 3666 20 3699
mp 706 3700 824
+ 3524 680
= 3702 3517
+ 3536 722
= 3704 3545
+ 51 3536
+ 51 722
+ 3706 3707
+ 51 3545
= 3708 3709
imp 3705 3710
imp 902 3711
+ 3557 2357
= 3713 8
+ 51 3557
+ 51 2357
+ 3715 3716
= 3717 917
imp 3714 3718
imp 902 3719
all 3720
+ 3573 2371
= 3722 8
+ 51 3573
+ 51 2371
+ 3724 3725
= 3726 237
imp 3723 3727
imp 922 3728
all 3729
all 3730
+ 3590 104
= 3732 8
+ 51 3590
+ 3734 789
= 3735 237
imp 3733 3736
imp 922 3737
all 3738
all 3739
all 3740
spec 950 3524 951
spec 3741 680 3742
spec 3731 1 3743
spec 3721 3517 3744
spec 3712 104 3745
mp 902 3746 957
+ 696 679
= 3748 3516
+ 715 721
= 3750 3544
+ 58 715
+ 3752 1012
+ 58 3544
= 3753 3754
imp 3751 3755
imp 706 3756
+ 741 2356
= 3758 8
+ 58 741
+ 3760 2539
= 3761 751
imp 3759 3762
imp 706 3763
all 3764
+ 764 2370
= 3766 8
+ 58 764
+ 3768 2547
= 3769 237
imp 3767 3770
imp 756 3771
all 3772
all 3773
+ 58 1992
+ 3775 789
= 3776 237
imp 2160 3777
imp 756 3778
all 3779
all 3780
all 3781
spec 805 696 818
spec 3782 679 3783
spec 3774 54 3784
spec 3765 3516 3785
spec 3757 119 3786
mp 706 3787 824
+ 54 54
= 3789 3515
+ 1052 1054
+ 58 3515
= 3791 3792
imp 3790 3793
imp 829 3794
= 3789 8
= 3791 751
imp 3796 3797
imp 829 3798
all 3799
= 3791 237
imp 3796 3801
imp 848 3802
all 3803
all 3804
spec 2819 54 2820
spec 3805 54 3806
spec 3800 3515 3807
spec 3795 227 3808
mp 829 3809 897
= 3789 0
s 705
= 3812 176
refl 3812
law 3814
subst 3813 705 54 824 3815
addS 54 1
law 3817
subst 3811 3812 3515 3816 3818
mp 3790 3810 3819
mp 3749 3788 3820
mp 3703 3747 3821
mp 3657 3701 3822
mp 3611 3655 3823
mp 3535 3609 3824
= 346 3532
= 3504 3528
+ 687 3539
= 3452 3828
= 3421 0
+ 3828 0
= 3453 3831
imp 3830 3832
imp 3829 3833
= 3469 8
= 3428 0
= 3470 11
imp 3836 3837
imp 3835 3838
all 3839
+ 344 227
+ 3841 571
= 3842 8
+ 3842 20
= 3844 11
imp 207 3845
imp 3843 3846
all 3847
all 3848
spec 214 3504 584
spec 3849 346 3850
spec 3840 3528 3851
spec 3834 3532 3852
= 3452 0
+ 502 698
+ 484 3855
+ 51 3856
+ 707 1118
+ 694 3858
+ 219 3859
+ 687 3860
+ 51 3861
+ 3857 3862
+ 3856 3861
= 3864 3527
+ 519 717
+ 502 3866
+ 678 1131
+ 677 3868
+ 694 3869
+ 219 3870
+ 3867 3871
= 3872 3539
+ 51 3867
+ 51 3871
+ 3874 3875
= 3876 3550
imp 3873 3877
imp 902 3878
+ 707 743
+ 519 3880
+ 708 1147
+ 695 3882
+ 677 3883
+ 694 3884
+ 3881 3885
= 3886 8
+ 51 3881
+ 51 3885
+ 3888 3889
= 3890 917
imp 3887 3891
imp 902 3892
all 3893
+ 678 766
+ 707 3895
+ 734 1164
+ 714 3897
+ 695 3898
+ 677 3899
+ 3896 3900
= 3901 8
+ 51 3896
+ 51 3900
+ 3903 3904
= 3905 237
imp 3902 3906
imp 922 3907
all 3908
all 3909
+ 708 1994
+ 678 3911
+ 3912 104
= 3913 8
+ 51 3912
+ 3915 789
= 3916 237
imp 3914 3917
imp 922 3918
all 3919
all 3920
all 3921
spec 950 3856 951
spec 3922 3861 3923
spec 3910 1 3924
spec 3894 3527 3925
spec 3879 0 3926
mp 902 3927 957
+ 3855 3860
= 3929 3526
+ 3866 3870
= 3931 3538
+ 58 3866
+ 51 3870
+ 3933 3934
= 3935 3614
imp 3932 3936
imp 706 3937
+ 3880 3884
= 3939 8
+ 58 3880
+ 51 3884
+ 3941 3942
= 3943 751
imp 3940 3944
imp 706 3945
all 3946
+ 3895 3899
= 3948 8
+ 58 3895
+ 51 3899
+ 3950 3951
= 3952 237
imp 3949 3953
imp 756 3954
all 3955
all 3956
+ 3911 104
= 3958 8
+ 58 3911
+ 3960 789
= 3961 237
imp 3959 3962
imp 756 3963
all 3964
all 3965
all 3966
spec 805 3855 818
spec 3967 3860 3968
spec 3957 54 3969
spec 3947 3526 3970
spec 3938 8 3971
mp 706 3972 824
+ 698 3859
= 3974 3525
+ 717 3869
= 3976 3537
+ 58 717
+ 51 3869
+ 3978 3979
= 3980 3660
imp 3977 3981
imp 706 3982
+ 743 3883
= 3984 8
+ 58 743
+ 51 3883
+ 3986 3987
= 3988 751
imp 3985 3989
imp 706 3990
all 3991
+ 766 3898
= 3993 8
+ 58 766
+ 51 3898
+ 3995 3996
= 3997 237
imp 3994 3998
imp 756 3999
all 4000
all 4001
+ 58 1994
+ 4003 789
= 4004 237
imp 2082 4005
imp 756 4006
all 4007
all 4008
all 4009
spec 805 698 818
spec 4010 3859 4011
spec 4002 54 4012
spec 3992 3525 4013
spec 3983 20 4014
mp 706 4015 824
+ 697 3858
= 4017 3524
+ 716 3868
= 4019 3536
+ 51 3868
+ 964 4021
= 4022 3706
imp 4020 4023
imp 902 4024
+ 742 3882
= 4026 8
+ 51 3882
+ 973 4028
= 4029 917
imp 4027 4030
imp 902 4031
all 4032
+ 765 3897
= 4034 8
+ 51 3897
+ 982 4036
= 4037 237
imp 4035 4038
imp 922 4039
all 4040
all 4041
spec 2129 3858 2130
spec 4042 1 4043
spec 4033 3524 4044
spec 4025 104 4045
mp 902 4046 957
+ 58 1131
+ 1010 4048
= 4049 3752
imp 2139 4050
imp 829 4051
+ 58 1147
+ 1019 4053
= 4054 751
imp 2145 4055
imp 829 4056
all 4057
+ 58 1164
+ 1028 4059
= 4060 237
imp 2152 4061
imp 848 4062
all 4063
all 4064
+ 2161 862
= 4066 237
imp 2160 4067
imp 848 4068
all 4069
all 4070
all 4071
spec 878 696 891
spec 4072 1118 4073
spec 4065 54 4074
spec 4058 696 4075
spec 4052 119 4076
mp 829 4077 897
mp 2137 4078 2204
mp 4018 4047 4079
mp 3975 4016 4080
mp 3930 3973 4081
mp 3865 3928 4082
= 119 3862
= 3503 3857
+ 687 3867
= 3451 4086
+ 4086 0
= 3452 4088
imp 1697 4089
imp 4087 4090
= 3468 8
= 3469 11
imp 581 4093
imp 4092 4094
all 4095
= 3841 8
+ 3841 20
= 4098 11
imp 207 4099
imp 4097 4100
all 4101
all 4102
spec 214 3503 584
spec 4103 119 4104
spec 4096 3857 4105
spec 4091 3862 4106
= 3451 0
+ 502 1441
+ 687 4109
+ 51 4110
+ 701 4111
+ 700 4110
= 4113 3856
+ 519 1449
+ 219 4115
+ 719 4116
= 4117 3867
+ 51 4116
+ 728 4119
= 4120 3874
imp 4118 4121
imp 902 4122
+ 707 1460
+ 694 4124
+ 745 4125
= 4126 8
+ 51 4125
+ 749 4128
= 4129 917
imp 4127 4130
imp 902 4131
all 4132
+ 678 1472
+ 677 4134
+ 768 4135
= 4136 8
+ 51 4135
+ 772 4138
= 4139 237
imp 4137 4140
imp 922 4141
all 4142
all 4143
+ 678 1995
+ 4145 104
= 4146 8
+ 51 4145
+ 4148 789
= 4149 237
imp 4147 4150
imp 922 4151
all 4152
all 4153
all 4154
spec 950 700 951
spec 4155 4110 4156
spec 4144 1 4157
spec 4133 3856 4158
spec 4123 0 4159
mp 902 4160 957
+ 699 4109
= 4162 3855
+ 718 4115
= 4164 3866
+ 51 4115
+ 833 4166
= 4167 3933
imp 4165 4168
imp 706 4169
+ 744 4124
= 4171 8
+ 51 4124
+ 842 4173
= 4174 751
imp 4172 4175
imp 706 4176
all 4177
+ 767 4134
= 4179 8
+ 51 4134
+ 852 4181
= 4182 237
imp 4180 4183
imp 756 4184
all 4185
all 4186
+ 58 1995
+ 4188 789
= 4189 237
imp 2043 4190
imp 756 4191
all 4192
all 4193
all 4194
spec 805 699 818
spec 4195 4109 4196
spec 4187 54 4197
spec 4178 3855 4198
spec 4170 8 4199
mp 706 4200 824
+ 58 1449
+ 906 4202
= 4203 3978
imp 2061 4204
imp 829 4205
+ 58 1460
+ 915 4207
= 4208 751
imp 2067 4209
imp 829 4210
all 4211
+ 58 1472
+ 926 4213
= 4214 237
imp 2074 4215
imp 848 4216
all 4217
all 4218
+ 2083 862
= 4220 237
imp 2082 4221
imp 848 4222
all 4223
all 4224
all 4225
spec 878 698 891
spec 4226 1441 4227
spec 4219 54 4228
spec 4212 698 4229
spec 4206 20 4230
mp 829 4231 897
mp 2059 4232 2206
mp 4163 4201 4233
mp 4114 4161 4234
= 20 4111
+ 687 719
= 151 4237
+ 4237 0
= 3451 4239
imp 2219 4240
imp 4238 4241
= 259 8
= 3468 11
imp 1692 4244
imp 4243 4245
all 4246
= 344 8
+ 344 20
= 4249 11
imp 207 4250
imp 4248 4251
all 4252
all 4253
spec 214 9 584
spec 4254 20 4255
spec 4247 701 4256
spec 4242 4111 4257
mp 1089 4258 2339
+ 687 4116
= 0 4260
= 4260 0
+ 1 20
spec 6 20 584
+ 1 4110
+ 1 4116
= 4266 5
= 4116 0
+ 1 4109
+ 1 4115
= 4270 5
= 4115 0
+ 20 1
add0 20
law 4274
+ 20 1441
+ 104 1449
= 4277 105
refl 4276
law 4279
subst 4278 1441 1 1759 4280
= 4115 1763
spec 59 20 584
refl 4109
law 4284
subst 4282 502 20 4283 4285
subst 4272 4276 4273 4281 4286
subst 4272 4273 20 4275 4287
refl 4269
law 4289
subst 4271 4109 20 4288 4290
+ 0 4115
= 4116 4292
refl 4110
law 4294
subst 4293 687 1 1776 4295
subst 4268 4269 4263 4291 4296
subst 4268 4263 20 4264 4297
refl 4265
law 4299
subst 4267 4110 20 4298 4300
+ 0 4116
= 4260 4302
refl 4111
law 4304
subst 4303 51 1 1852 4305
subst 4262 4265 4263 4301 4306
subst 4262 4263 20 4264 4307
subst 4261 4111 20 4308 4305
mp 4236 4259 4309
subst 4108 4112 3857 4235 4310
mp 4085 4107 4311
+ 687 3871
= 0 4313
= 4313 0
+ 1 119
spec 6 119 584
+ 1 3861
+ 1 3871
= 4319 5
= 3871 0
+ 1 3860
+ 1 3870
= 4323 5
= 3870 0
+ 1 3859
+ 1 3869
= 4327 5
= 3869 0
+ 1 3858
+ 1 3868
= 4331 5
= 3868 0
+ 119 1
add0 119
law 4335
+ 119 1118
+ 227 1131
= 4338 3365
refl 4337
law 4340
subst 4339 1118 1 1737 4341
= 3868 1741
spec 59 119 584
refl 3858
law 4345
subst 4343 707 119 4344 4346
subst 4333 4337 4334 4342 4347
subst 4333 4334 119 4336 4348
refl 4330
law 4350
subst 4332 3858 119 4349 4351
+ 0 3868
= 3869 4353
refl 3859
law 4355
subst 4354 694 1 1754 4356
subst 4329 4330 4316 4352 4357
subst 4329 4316 119 4317 4358
refl 4326
law 4360
subst 4328 3859 119 4359 4361
+ 0 3869
= 3870 4363
refl 3860
law 4365
subst 4364 219 1 1765 4366
subst 4325 4326 4316 4362 4367
subst 4325 4316 119 4317 4368
refl 4322
law 4370
subst 4324 3860 119 4369 4371
+ 0 3870
= 3871 4373
refl 3861
law 4375
subst 4374 687 1 1776 4376
subst 4321 4322 4316 4372 4377
subst 4321 4316 119 4317 4378
refl 4318
law 4380
subst 4320 3861 119 4379 4381
+ 0 3871
= 4313 4383
refl 3862
law 4385
subst 4384 51 1 1852 4386
subst 4315 4318 4316 4382 4387
subst 4315 4316 119 4317 4388
subst 4314 3862 119 4389 4386
mp 4084 4312 4390
subst 3854 3863 3528 4083 4391
mp 3827 3853 4392
+ 54 226
= 4394 0
+ 1953 1127
+ 1952 1126
= 4397 3531
+ 1959 1138
= 4399 3542
+ 1963 1142
= 4401 3551
imp 4400 4402
imp 902 4403
+ 1969 1154
= 4405 8
+ 1973 1158
= 4407 917
imp 4406 4408
imp 902 4409
all 4410
+ 1980 1171
= 4412 8
+ 1984 1175
= 4414 237
imp 4413 4415
imp 922 4416
all 4417
all 4418
spec 2006 1126 2007
spec 4419 1 4420
spec 4411 3531 4421
spec 4404 0 4422
mp 902 4423 957
+ 699 1125
= 4425 3530
+ 718 1137
= 4427 3541
+ 2017 1209
= 4429 3615
imp 4428 4430
imp 902 4431
+ 744 1153
= 4433 8
+ 2025 1217
= 4435 917
imp 4434 4436
imp 902 4437
all 4438
+ 767 1170
= 4440 8
+ 2034 1226
= 4442 237
imp 4441 4443
imp 922 4444
all 4445
all 4446
+ 2044 789
= 4448 237
imp 2043 4449
imp 922 4450
all 4451
all 4452
all 4453
spec 950 699 951
spec 4454 1125 4455
spec 4447 1 4456
spec 4439 3530 4457
spec 4432 8 4458
mp 902 4459 957
+ 698 1124
= 4461 3529
+ 717 1136
= 4463 3540
+ 906 1254
= 4465 3661
imp 4464 4466
imp 902 4467
+ 743 1152
= 4469 8
+ 915 1262
= 4471 917
imp 4470 4472
imp 902 4473
all 4474
+ 766 1169
= 4476 8
+ 926 1271
= 4478 237
imp 4477 4479
imp 922 4480
all 4481
all 4482
spec 2090 1124 2091
spec 4483 1 4484
spec 4475 3529 4485
spec 4468 20 4486
mp 902 4487 957
+ 964 1299
= 4489 3707
imp 2739 4490
imp 902 4491
+ 973 1307
= 4493 917
imp 2745 4494
imp 902 4495
all 4496
+ 982 1316
= 4498 237
imp 2752 4499
imp 922 4500
all 4501
all 4502
spec 2129 689 2130
spec 4503 1 4504
spec 4497 680 4505
spec 4492 104 4506
mp 902 4507 957
mp 2737 4508 2827
mp 4462 4488 4509
mp 4426 4460 4510
mp 4398 4424 4511
= 4394 2214
imp 581 4513
imp 2213 4514
+ 54 571
= 4516 11
imp 1424 4517
imp 2218 4518
all 4519
spec 2228 227 2229
spec 4520 1953 4521
spec 4515 1127 4522
mp 2211 4523 2298
mp 1415 4524 1945
subst 4395 4396 3532 4512 4525
spec 217 227 584
subst 3830 806 3532 4526 4527
mp 3826 4393 4528
subst 3523 3533 3521 3825 4529
refl 3505
law 4531
subst 3522 3505 3521 4530 4532
+ 3521 2345
+ 3520 1443
= 4535 3520
+ 3548 1451
= 4537 3548
+ 3553 2351
= 4539 3553
imp 4538 4540
imp 902 4541
+ 734 3515
+ 708 4543
+ 695 4544
+ 707 4545
+ 519 4546
+ 4547 1462
= 4548 8
+ 51 4547
+ 4550 2364
= 4551 917
imp 4549 4552
imp 902 4553
all 4554
+ 757 3515
+ 734 4556
+ 714 4557
+ 678 4558
+ 707 4559
+ 4560 1474
= 4561 8
+ 51 4560
+ 4563 2378
= 4564 237
imp 4562 4565
imp 922 4566
all 4567
all 4568
+ 780 3515
+ 757 4570
+ 740 4571
+ 708 4572
+ 678 4573
+ 4574 104
= 4575 8
+ 51 4574
+ 4577 789
= 4578 237
imp 4576 4579
imp 922 4580
all 4581
all 4582
all 4583
spec 950 3520 951
spec 4584 1443 4585
spec 4569 1 4586
spec 4555 3520 4587
spec 4542 0 4588
mp 902 4589 957
+ 3519 1442
= 4591 3519
+ 3547 1450
= 4593 3547
+ 3617 1508
= 4595 3617
imp 4594 4596
imp 706 4597
+ 4546 1461
= 4599 8
+ 58 4546
+ 4601 1515
= 4602 751
imp 4600 4603
imp 706 4604
all 4605
+ 4559 1473
= 4607 8
+ 58 4559
+ 4609 1523
= 4610 237
imp 4608 4611
imp 756 4612
all 4613
all 4614
+ 4573 104
= 4616 8
+ 58 4573
+ 4618 789
= 4619 237
imp 4617 4620
imp 756 4621
all 4622
all 4623
all 4624
spec 805 3519 818
spec 4625 1442 4626
spec 4615 54 4627
spec 4606 3519 4628
spec 4598 8 4629
mp 706 4630 824
+ 3518 1441
= 4632 3518
+ 3546 1449
= 4634 3546
+ 3663 1550
= 4636 3663
imp 4635 4637
imp 706 4638
+ 4545 1460
= 4640 8
+ 58 4545
+ 4642 1557
= 4643 751
imp 4641 4644
imp 706 4645
all 4646
+ 4558 1472
= 4648 8
+ 58 4558
+ 4650 1565
= 4651 237
imp 4649 4652
imp 756 4653
all 4654
all 4655
+ 4572 104
= 4657 8
+ 58 4572
+ 4659 789
= 4660 237
imp 4658 4661
imp 756 4662
all 4663
all 4664
all 4665
spec 805 3518 818
spec 4666 1441 4667
spec 4656 54 4668
spec 4647 3518 4669
spec 4639 20 4670
mp 706 4671 824
+ 3517 1119
= 4673 3517
+ 3545 1132
= 4675 3545
+ 3709 1592
= 4677 3709
imp 4676 4678
imp 902 4679
+ 4544 1148
= 4681 8
+ 51 4544
+ 4683 1599
= 4684 917
imp 4682 4685
imp 902 4686
all 4687
+ 4557 1165
= 4689 8
+ 51 4557
+ 4691 1607
= 4692 237
imp 4690 4693
imp 922 4694
all 4695
all 4696
+ 4571 104
= 4698 8
+ 51 4571
+ 4700 789
= 4701 237
imp 4699 4702
imp 922 4703
all 4704
all 4705
all 4706
spec 950 3517 951
spec 4707 1119 4708
spec 4697 1 4709
spec 4688 3517 4710
spec 4680 104 4711
mp 902 4712 957
+ 3516 1118
= 4714 3516
+ 3544 1131
= 4716 3544
+ 3754 1343
= 4718 3754
imp 4717 4719
imp 706 4720
+ 4543 1147
= 4722 8
+ 58 4543
+ 4724 1350
= 4725 751
imp 4723 4726
imp 706 4727
all 4728
+ 4556 1164
= 4730 8
+ 58 4556
+ 4732 1358
= 4733 237
imp 4731 4734
imp 756 4735
all 4736
all 4737
+ 4570 104
= 4739 8
+ 58 4570
+ 4741 789
= 4742 237
imp 4740 4743
imp 756 4744
all 4745
all 4746
all 4747
spec 805 3516 818
spec 4748 1118 4749
spec 4738 54 4750
spec 4729 3516 4751
spec 4721 119 4752
mp 706 4753 824
+ 3515 1
= 4755 3515
+ 3792 1381
= 4757 3792
imp 4756 4758
imp 706 4759
= 4755 8
= 4757 751
imp 4761 4762
imp 706 4763
all 4764
= 4757 237
imp 4761 4766
imp 756 4767
all 4768
all 4769
+ 3515 104
= 4771 8
+ 3792 789
= 4773 237
imp 4772 4774
imp 756 4775
all 4776
all 4777
all 4778
spec 805 3515 818
spec 4779 1 4780
spec 4770 54 4781
spec 4765 3515 4782
spec 4760 227 4783
mp 706 4784 824
spec 3 3515 584
mp 4756 4785 4786
mp 4715 4754 4787
mp 4674 4713 4788
mp 4633 4672 4789
mp 4592 4631 4790
mp 4536 4590 4791
= 3506 3521
+ 687 3548
= 3441 4794
+ 4794 0
= 3513 4796
imp 2606 4797
imp 4795 4798
= 3466 8
+ 3466 1
= 4801 11
imp 2606 4802
imp 4800 4803
all 4804
= 3490 8
+ 3490 20
= 4807 11
imp 207 4808
imp 4806 4809
all 4810
all 4811
spec 214 3506 584
spec 4812 1 4813
spec 4805 3521 4814
spec 4799 2345 4815
= 3441 0
+ 54 3449
+ 54 3440
= 4819 0
+ 707 679
+ 694 4821
+ 502 4822
+ 484 4823
+ 51 4824
+ 1953 4825
+ 1952 4824
= 4827 3520
+ 678 721
+ 677 4829
+ 519 4830
+ 502 4831
+ 1959 4832
= 4833 3548
+ 51 4832
+ 1963 4835
= 4836 3553
imp 4834 4837
imp 902 4838
+ 708 2356
+ 695 4840
+ 707 4841
+ 519 4842
+ 1969 4843
= 4844 8
+ 51 4843
+ 1973 4846
= 4847 917
imp 4845 4848
imp 902 4849
all 4850
+ 734 2370
+ 714 4852
+ 678 4853
+ 707 4854
+ 1980 4855
= 4856 8
+ 51 4855
+ 1984 4858
= 4859 237
imp 4857 4860
imp 922 4861
all 4862
all 4863
spec 2006 4824 2007
spec 4864 1 4865
spec 4851 3520 4866
spec 4839 0 4867
mp 902 4868 957
+ 699 4823
= 4870 3519
+ 718 4831
= 4872 3547
+ 58 4831
+ 2017 4874
= 4875 3617
imp 4873 4876
imp 829 4877
+ 744 4842
= 4879 8
+ 58 4842
+ 2025 4881
= 4882 751
imp 4880 4883
imp 829 4884
all 4885
+ 767 4854
= 4887 8
+ 58 4854
+ 2034 4889
= 4890 237
imp 4888 4891
imp 848 4892
all 4893
all 4894
spec 2051 4823 2052
spec 4895 54 4896
spec 4886 3519 4897
spec 4878 8 4898
mp 829 4899 897
+ 698 4822
= 4901 3518
+ 717 4830
= 4903 3546
+ 58 4830
+ 906 4905
= 4906 3663
imp 4904 4907
imp 829 4908
+ 743 4841
= 4910 8
+ 58 4841
+ 915 4912
= 4913 751
imp 4911 4914
imp 829 4915
all 4916
+ 766 4853
= 4918 8
+ 58 4853
+ 926 4920
= 4921 237
imp 4919 4922
imp 848 4923
all 4924
all 4925
spec 4226 4822 4227
spec 4926 54 4927
spec 4917 3518 4928
spec 4909 20 4929
mp 829 4930 897
+ 697 4821
= 4932 3517
+ 716 4829
= 4934 3545
+ 51 4829
+ 964 4936
= 4937 3709
imp 4935 4938
imp 902 4939
+ 742 4840
= 4941 8
+ 51 4840
+ 973 4943
= 4944 917
imp 4942 4945
imp 902 4946
all 4947
+ 765 4852
= 4949 8
+ 51 4852
+ 982 4951
= 4952 237
imp 4950 4953
imp 922 4954
all 4955
all 4956
spec 2129 4821 2130
spec 4957 1 4958
spec 4948 3517 4959
spec 4940 104 4960
mp 902 4961 957
+ 58 721
+ 1010 4963
= 4964 3754
imp 3751 4965
imp 829 4966
+ 58 2356
+ 1019 4968
= 4969 751
imp 3759 4970
imp 829 4971
all 4972
+ 58 2370
+ 1028 4974
= 4975 237
imp 3767 4976
imp 848 4977
all 4978
all 4979
spec 4072 679 4073
spec 4980 54 4981
spec 4973 3516 4982
spec 4967 119 4983
mp 829 4984 897
mp 3749 4985 3820
mp 4933 4962 4986
mp 4902 4931 4987
mp 4871 4900 4988
mp 4828 4869 4989
= 3449 4825
= 3440 0
= 4819 2214
imp 4992 4993
imp 2213 4994
= 3465 0
+ 54 3465
= 4997 11
imp 4996 4998
imp 2218 4999
all 5000
spec 2228 3449 2229
spec 5001 1953 5002
spec 4995 4825 5003
mp 2211 5004 2298
+ 687 4823
+ 51 5006
+ 5007 1955
+ 5006 1954
= 5009 4824
+ 219 4831
+ 5011 1960
= 5012 4832
+ 51 5011
+ 5014 1964
= 5015 4835
imp 5013 5016
imp 902 5017
+ 694 4842
+ 5019 1970
= 5020 8
+ 51 5019
+ 5022 1974
= 5023 917
imp 5021 5024
imp 902 5025
all 5026
+ 677 4854
+ 5028 1981
= 5029 8
+ 51 5028
+ 5031 1985
= 5032 237
imp 5030 5033
imp 922 5034
all 5035
all 5036
+ 757 2385
+ 740 5038
+ 708 5039
+ 695 5040
+ 5041 104
= 5042 8
+ 51 5041
+ 5044 789
= 5045 237
imp 5043 5046
imp 922 5047
all 5048
all 5049
all 5050
spec 950 5006 951
spec 5051 1954 5052
spec 5037 1 5053
spec 5027 4824 5054
spec 5018 0 5055
mp 902 5056 957
+ 4823 1442
= 5058 4823
+ 4831 1450
= 5060 4831
+ 51 4831
+ 5062 2018
= 5063 4874
imp 5061 5064
imp 829 5065
+ 4842 1461
= 5067 8
+ 51 4842
+ 5069 2026
= 5070 751
imp 5068 5071
imp 829 5072
all 5073
+ 4854 1473
= 5075 8
+ 51 4854
+ 5077 2035
= 5078 237
imp 5076 5079
imp 848 5080
all 5081
all 5082
+ 5040 104
= 5084 8
+ 51 5040
+ 5086 862
= 5087 237
imp 5085 5088
imp 848 5089
all 5090
all 5091
all 5092
spec 878 4823 891
spec 5093 1442 5094
spec 5083 54 5095
spec 5074 4823 5096
spec 5066 8 5097
mp 829 5098 897
+ 4822 1441
= 5100 4822
+ 4830 1449
= 5102 4830
+ 4905 1550
= 5104 4905
imp 5103 5105
imp 706 5106
+ 4841 1460
= 5108 8
+ 4912 1557
= 5110 751
imp 5109 5111
imp 706 5112
all 5113
+ 4853 1472
= 5115 8
+ 4920 1565
= 5117 237
imp 5116 5118
imp 756 5119
all 5120
all 5121
+ 5039 104
= 5123 8
+ 58 5039
+ 5125 789
= 5126 237
imp 5124 5127
imp 756 5128
all 5129
all 5130
all 5131
spec 805 4822 818
spec 5132 1441 5133
spec 5122 54 5134
spec 5114 4822 5135
spec 5107 20 5136
mp 706 5137 824
+ 4821 1119
= 5139 4821
+ 4829 1132
= 5141 4829
+ 4936 1592
= 5143 4936
imp 5142 5144
imp 902 5145
+ 4840 1148
= 5147 8
+ 4943 1599
= 5149 917
imp 5148 5150
imp 902 5151
all 5152
+ 4852 1165
= 5154 8
+ 4951 1607
= 5156 237
imp 5155 5157
imp 922 5158
all 5159
all 5160
+ 5038 104
= 5162 8
+ 51 5038
+ 5164 789
= 5165 237
imp 5163 5166
imp 922 5167
all 5168
all 5169
all 5170
spec 950 4821 951
spec 5171 1119 5172
spec 5161 1 5173
spec 5153 4821 5174
spec 5146 104 5175
mp 902 5176 957
+ 4963 1343
= 5178 4963
imp 2532 5179
imp 706 5180
+ 4968 1350
= 5182 751
imp 2538 5183
imp 706 5184
all 5185
+ 4974 1358
= 5187 237
imp 2546 5188
imp 756 5189
all 5190
all 5191
+ 58 2385
+ 5193 789
= 5194 237
imp 2555 5195
imp 756 5196
all 5197
all 5198
all 5199
spec 805 679 818
spec 5200 1118 5201
spec 5192 54 5202
spec 5186 679 5203
spec 5181 119 5204
mp 706 5205 824
mp 2530 5206 2596
mp 5140 5177 5207
mp 5101 5138 5208
mp 5059 5099 5209
mp 5010 5057 5210
= 3448 5007
+ 687 5011
= 3439 5213
+ 5213 0
= 3440 5215
imp 207 5216
imp 5214 5217
= 3464 8
= 3465 11
imp 2219 5220
imp 5219 5221
all 5222
= 3488 8
+ 3488 20
= 5225 11
imp 207 5226
imp 5224 5227
all 5228
all 5229
spec 214 3448 584
spec 5230 8 5231
spec 5223 5007 5232
spec 5218 1955 5233
= 3439 0
+ 502 3859
+ 687 5236
+ 51 5237
+ 5238 3532
+ 5237 3531
= 5240 5006
+ 519 3869
+ 219 5242
+ 5243 3542
= 5244 5011
+ 51 5243
+ 5246 3551
= 5247 5014
imp 5245 5248
imp 902 5249
+ 707 3883
+ 694 5251
+ 5252 3563
= 5253 8
+ 51 5252
+ 5255 3567
= 5256 917
imp 5254 5257
imp 902 5258
all 5259
+ 678 3898
+ 677 5261
+ 5262 3579
= 5263 8
+ 51 5262
+ 5265 3583
= 5266 237
imp 5264 5267
imp 922 5268
all 5269
all 5270
+ 757 1183
+ 740 5272
+ 708 5273
+ 695 5274
+ 5275 104
= 5276 8
+ 51 5275
+ 5278 789
= 5279 237
imp 5277 5280
imp 922 5281
all 5282
all 5283
all 5284
spec 950 5237 951
spec 5285 3531 5286
spec 5271 1 5287
spec 5260 5006 5288
spec 5250 0 5289
mp 902 5290 957
+ 5236 3530
= 5292 4823
+ 5242 3541
= 5294 4831
+ 51 5242
+ 5296 3615
= 5297 5062
imp 5295 5298
imp 902 5299
+ 5251 3562
= 5301 8
+ 51 5251
+ 5303 3624
= 5304 917
imp 5302 5305
imp 902 5306
all 5307
+ 5261 3578
= 5309 8
+ 51 5261
+ 5311 3633
= 5312 237
imp 5310 5313
imp 922 5314
all 5315
all 5316
+ 5274 104
= 5318 8
+ 51 5274
+ 5320 789
= 5321 237
imp 5319 5322
imp 922 5323
all 5324
all 5325
all 5326
spec 950 5236 951
spec 5327 3530 5328
spec 5317 1 5329
spec 5308 4823 5330
spec 5300 8 5331
mp 902 5332 957
+ 3859 3529
= 5334 4822
+ 3869 3540
= 5336 4830
+ 58 3869
+ 5338 3661
= 5339 4905
imp 5337 5340
imp 706 5341
+ 3883 3561
= 5343 8
+ 58 3883
+ 5345 3670
= 5346 751
imp 5344 5347
imp 706 5348
all 5349
+ 3898 3577
= 5351 8
+ 58 3898
+ 5353 3679
= 5354 237
imp 5352 5355
imp 756 5356
all 5357
all 5358
+ 5273 104
= 5360 8
+ 58 5273
+ 5362 789
= 5363 237
imp 5361 5364
imp 756 5365
all 5366
all 5367
all 5368
spec 805 3859 818
spec 5369 3529 5370
spec 5359 54 5371
spec 5350 4822 5372
spec 5342 20 5373
mp 706 5374 824
+ 3858 680
= 5376 4821
+ 3868 722
= 5378 4829
+ 4021 3707
= 5380 4936
imp 5379 5381
imp 902 5382
+ 3882 2357
= 5384 8
+ 4028 3716
= 5386 917
imp 5385 5387
imp 902 5388
all 5389
+ 3897 2371
= 5391 8
+ 4036 3725
= 5393 237
imp 5392 5394
imp 922 5395
all 5396
all 5397
+ 5272 104
= 5399 8
+ 51 5272
+ 5401 789
= 5402 237
imp 5400 5403
imp 922 5404
all 5405
all 5406
all 5407
spec 950 3858 951
spec 5408 680 5409
spec 5398 1 5410
spec 5390 4821 5411
spec 5383 104 5412
mp 902 5413 957
+ 1118 679
= 5415 679
+ 1131 721
= 5417 721
+ 4048 1012
= 5419 4963
imp 5418 5420
imp 706 5421
+ 1147 2356
= 5423 8
+ 4053 2539
= 5425 751
imp 5424 5426
imp 706 5427
all 5428
+ 1164 2370
= 5430 8
+ 4059 2547
= 5432 237
imp 5431 5433
imp 756 5434
all 5435
all 5436
+ 58 1183
+ 5438 789
= 5439 237
imp 1366 5440
imp 756 5441
all 5442
all 5443
all 5444
spec 805 1118 818
spec 5445 679 5446
spec 5437 54 5447
spec 5429 679 5448
spec 5422 119 5449
mp 706 5450 824
+ 1381 1054
= 5452 1054
imp 829 5453
imp 829 5454
= 5452 751
imp 1058 5456
imp 829 5457
all 5458
= 5452 237
imp 1058 5460
imp 848 5461
all 5462
all 5463
spec 1402 54 1403
spec 5464 54 5465
spec 5459 54 5466
spec 5455 227 5467
mp 829 5468 897
mp 829 5469 897
mp 5416 5451 5470
mp 5377 5414 5471
mp 5335 5375 5472
mp 5293 5333 5473
mp 5241 5291 5474
= 3447 5238
+ 687 5243
= 3438 5477
+ 5477 0
= 3439 5479
imp 3830 5480
imp 5478 5481
= 3463 8
= 3464 11
imp 3836 5484
imp 5483 5485
all 5486
= 3486 8
+ 3486 20
= 5489 11
imp 207 5490
imp 5488 5491
all 5492
all 5493
spec 214 3447 584
spec 5494 346 5495
spec 5487 5238 5496
spec 5482 3532 5497
= 3438 0
+ 4111 3862
+ 4110 3861
= 5501 5237
+ 4116 3871
= 5503 5243
+ 4119 3875
= 5505 5246
imp 5504 5506
imp 902 5507
+ 4125 3885
= 5509 8
+ 4128 3889
= 5511 917
imp 5510 5512
imp 902 5513
all 5514
+ 4135 3900
= 5516 8
+ 4138 3904
= 5518 237
imp 5517 5519
imp 922 5520
all 5521
all 5522
+ 708 1485
+ 695 5524
+ 5525 104
= 5526 8
+ 51 5525
+ 5528 789
= 5529 237
imp 5527 5530
imp 922 5531
all 5532
all 5533
all 5534
spec 950 4110 951
spec 5535 3861 5536
spec 5523 1 5537
spec 5515 5237 5538
spec 5508 0 5539
mp 902 5540 957
+ 4109 3860
= 5542 5236
+ 4115 3870
= 5544 5242
+ 4166 3934
= 5546 5296
imp 5545 5547
imp 902 5548
+ 4124 3884
= 5550 8
+ 4173 3942
= 5552 917
imp 5551 5553
imp 902 5554
all 5555
+ 4134 3899
= 5557 8
+ 4181 3951
= 5559 237
imp 5558 5560
imp 922 5561
all 5562
all 5563
+ 5524 104
= 5565 8
+ 51 5524
+ 5567 789
= 5568 237
imp 5566 5569
imp 922 5570
all 5571
all 5572
all 5573
spec 950 4109 951
spec 5574 3860 5575
spec 5564 1 5576
spec 5556 5236 5577
spec 5549 8 5578
mp 902 5579 957
+ 1441 3859
= 5581 3859
+ 1449 3869
= 5583 3869
+ 4202 3979
= 5585 5338
imp 5584 5586
imp 706 5587
+ 1460 3883
= 5589 8
+ 4207 3987
= 5591 751
imp 5590 5592
imp 706 5593
all 5594
+ 1472 3898
= 5596 8
+ 4213 3996
= 5598 237
imp 5597 5599
imp 756 5600
all 5601
all 5602
+ 58 1485
+ 5604 789
= 5605 237
imp 1573 5606
imp 756 5607
all 5608
all 5609
all 5610
spec 805 1441 818
spec 5611 3859 5612
spec 5603 54 5613
spec 5595 3859 5614
spec 5588 20 5615
mp 706 5616 824
+ 1119 3858
= 5618 3858
+ 1132 3868
= 5620 3868
+ 1592 4021
= 5622 4021
imp 5621 5623
imp 902 5624
+ 1148 3882
= 5626 8
+ 1599 4028
= 5628 917
imp 5627 5629
imp 902 5630
all 5631
+ 1165 3897
= 5633 8
+ 1607 4036
= 5635 237
imp 5634 5636
imp 922 5637
all 5638
all 5639
spec 3168 3858 3169
spec 5640 1 5641
spec 5632 3858 5642
spec 5625 104 5643
mp 902 5644 957
+ 1343 4048
= 5646 4048
imp 1631 5647
imp 829 5648
+ 1350 4053
= 5650 751
imp 1637 5651
imp 829 5652
all 5653
+ 1358 4059
= 5655 237
imp 1644 5656
imp 848 5657
all 5658
all 5659
+ 1367 862
= 5661 237
imp 1366 5662
imp 848 5663
all 5664
all 5665
all 5666
spec 878 1118 891
spec 5667 1118 5668
spec 5660 54 5669
spec 5654 1118 5670
spec 5649 119 5671
mp 829 5672 897
mp 1629 5673 1682
mp 5619 5645 5674
mp 5582 5617 5675
mp 5543 5580 5676
mp 5502 5541 5677
= 104 4260
+ 4260 0
= 3438 5680
imp 1697 5681
imp 5679 5682
= 3463 11
imp 581 5684
imp 537 5685
all 5686
+ 227 20
= 5688 11
imp 207 5689
imp 550 5690
all 5691
all 5692
spec 214 20 584
spec 5693 119 5694
spec 5687 4111 5695
spec 5683 3862 5696
mp 4236 5697 4309
mp 4084 5698 4390
subst 5499 5500 5238 5678 5699
mp 5476 5498 5700
mp 3826 5701 4528
subst 5235 5239 5007 5475 5702
mp 5212 5234 5703
mp 2210 5704 2335
subst 4992 5008 4825 5211 5705
mp 4991 5005 5706
subst 4820 4826 3521 4990 5707
spec 217 3449 584
subst 4817 4818 3521 5708 5709
mp 4793 4816 5710
mp 2602 5711 3244
subst 3514 4534 3521 4792 5712
subst 3514 3521 3505 4533 5713
mp 3511 3512 5714
intro 5715
mp 3462 3509 5716
+ 3452 0
= 5718 3439
imp 5719 86
all 5720
imp 5721 86
+ 3469 0
= 5723 3464
imp 5724 86
all 5725
imp 5726 86
+ 3464 8
= 3475 5728
imp 5729 86
all 5730
imp 5731 86
imp 3433 5732
imp 5727 5733
+ 3842 0
= 5735 3488
imp 5736 86
all 5737
imp 5738 86
+ 3844 0
+ 3488 8
= 5740 5741
imp 5742 86
all 5743
imp 5744 86
imp 100 5745
imp 5739 5746
all 5747
+ 346 226
+ 5749 650
+ 5750 0
= 5751 104
imp 5752 86
all 5753
imp 5754 86
+ 5750 20
+ 5756 0
= 5757 127
imp 5758 86
all 5759
imp 5760 86
imp 100 5761
imp 5755 5762
all 5763
all 5764
spec 136 3504 584
spec 5765 3448 5766
spec 5748 346 5767
spec 5734 8 5768
= 3365 3421
imp 5770 86
all 5771
imp 5772 86
+ 3451 0
= 5774 3438
imp 5775 86
all 5776
imp 5777 86
+ 3468 0
= 5779 3463
imp 5780 86
all 5781
imp 5782 86
= 566 8
imp 5784 86
all 5785
imp 5786 86
+ 3463 8
= 5723 5788
imp 5789 86
all 5790
imp 5791 86
imp 5787 5792
imp 5783 5793
+ 3841 0
= 5795 3486
imp 5796 86
all 5797
imp 5798 86
+ 4098 0
+ 3486 8
= 5800 5801
imp 5802 86
all 5803
imp 5804 86
imp 100 5805
imp 5799 5806
all 5807
+ 5749 0
= 5809 104
imp 5810 86
all 5811
imp 5812 86
+ 5749 20
+ 5814 0
= 5815 127
imp 5816 86
all 5817
imp 5818 86
imp 100 5819
imp 5813 5820
all 5821
all 5822
spec 136 3503 584
spec 5823 3447 5824
spec 5808 119 5825
spec 5794 346 5826
= 105 227
imp 5828 86
all 5829
imp 5830 86
= 366 119
imp 5832 86
all 5833
imp 5834 86
= 5779 3381
imp 5836 86
all 5837
imp 5838 86
imp 3360 5839
imp 5835 5840
= 345 227
imp 5842 86
all 5843
imp 5844 86
+ 4249 0
+ 227 8
= 5846 5847
imp 5848 86
all 5849
imp 5850 86
imp 100 5851
imp 5845 5852
all 5853
+ 346 0
= 5855 104
imp 5856 86
all 5857
imp 5858 86
+ 346 20
+ 5860 0
= 5861 127
imp 5862 86
all 5863
imp 5864 86
imp 100 5865
imp 5859 5866
all 5867
all 5868
spec 136 9 584
spec 5869 20 5870
spec 5854 20 5871
spec 5841 119 5872
mp 518 5873 584
imp 2219 3360
spec 102 20 584
spec 5875 119 5876
mp 547 5877 584
mp 5831 5874 5878
mp 5778 5827 5879
imp 1697 5787
spec 102 119 584
spec 5881 346 5882
mp 549 5883 584
mp 5773 5880 5884
mp 5722 5769 5885
mp 3426 5886 584
mp 3458 5717 5887
mp 3446 3450 5888
intro 5889
mp 3427 3437 5890
mp 565 3420 5891
intro 5892
intro 5893
intro 5894
intro 5895
intro 5896
intro 5897
gen 5898
gen 5899
gen 5900
gen 5901
gen 5902
gen 5903
spec 561 0 5904
spec 560 472 5905
spec 546 58 5906
spec 532 471 5907
spec 514 20 5908
spec 496 62 5909
mp 435 5910 584
mp 460 5911 584
mp 470 5912 584
mp 473 5913 584
mp 59 5914 584
mp 474 5915 584
intro 5916
= 486 0
= 0 9
= 9 0
+ 0 54
spec 18 0 584
spec 17 54 5922
+ 8 54
= 0 5924
= 5924 0
s 2
s 2309
= 5928 176
refl 5927
law 5930
subst 5929 2 0 1709 5931
addS 0 1
law 5933
subst 5926 5927 176 5932 5934
refl 5921
law 5936
subst 5925 5921 176 5935 5937
subst 5920 5921 216 5923 5938
refl 176
law 5940
subst 5919 176 216 5939 5941
* 54 216
* 54 1949
= 5944 0
* 54 54
+ 5946 58
+ 5946 484
= 5948 0
+ 54 58
+ 54 484
= 5951 216
refl 5950
law 5953
subst 5952 58 0 1787 5954
+ 0 484
= 5948 5956
spec 59 54 584
refl 5947
law 5959
subst 5957 5946 54 5958 5960
subst 5949 5950 216 5955 5961
= 5943 5947
* 54 11
+ 484 58
= 5964 5965
all 5966
spec 77 54 584
spec 5967 54 5968
spec 5963 0 5969
subst 5945 5947 216 5962 5970
= 486 58
refl 472
law 5973
subst 5972 176 216 5939 5974
subst 5918 5943 216 5971 5975
subst 5918 216 176 5942 5976
mp 474 5917 5977
intro 5978
mp 59 5979 1787
intro 5980
* 0 9
= 456 5982
refl 471
law 5984
subst 5983 8 54 584 5985
mp 473 5981 5986
intro 5987
= 72 67
refl 62
law 5990
subst 5989 8 54 584 5991
mp 470 5988 5992
intro 5993
imp 296 174
+ 140 0
= 5996 119
imp 5997 86
imp 402 5998
imp 5999 86
imp 6000 86
all 6001
imp 6002 86
imp 302 6003
imp 6004 86
imp 5995 6005
imp 6006 86
* 104 9
= 345 6008
imp 6009 86
all 6010
imp 6011 86
imp 6007 6012
imp 302 6013
= 282 227
imp 6015 86
imp 281 6016
imp 6017 86
imp 6018 86
all 6019
imp 6020 86
imp 327 6021
imp 6022 86
imp 429 6023
imp 6024 86
= 5855 456
imp 6026 86
all 6027
imp 6028 86
imp 6025 6029
imp 327 6030
all 6031
spec 464 20 584
spec 6032 8 6033
spec 6014 0 6034
mp 327 6035 584
mp 433 6036 584
mp 460 5994 6037
intro 6038
all 5998
imp 6040 86
imp 6007 6041
all 6016
imp 6043 86
imp 6025 6044
all 6045
spec 438 20 584
spec 6046 8 6047
spec 6042 0 6048
mp 433 6049 584
mp 435 6039 6050
intro 6051
= 8 54
= 0 54
imp 6054 251
= 11 1
imp 6056 86
all 6057
imp 6058 86
imp 6059 86
spec 204 0 584
spec 203 1 6061
+ 5928 0
= 6063 2309
imp 6064 86
all 6065
imp 6066 86
spec 164 2 584
+ 1949 0
= 6069 2309
imp 6070 86
all 6071
imp 6072 86
= 6063 1949
imp 6074 86
all 6075
imp 6076 86
s 4273
+ 6078 0
= 6079 1950
imp 6080 86
all 6081
imp 6082 86
+ 1950 0
= 6084 8
imp 6085 86
all 6086
imp 6087 86
= 6079 8
imp 6089 86
all 6090
imp 6091 86
imp 6088 6092
imp 6083 6093
s 1811
+ 6095 0
= 6096 20
imp 6097 86
all 6098
imp 6099 86
= 6096 8
imp 6101 86
all 6102
imp 6103 86
imp 100 6104
imp 6100 6105
all 6106
spec 117 5927 584
spec 6107 216 6108
spec 6094 2 6109
+ 5927 1
= 6111 216
spec 6075 1 584
+ 5928 1
= 6114 0
= 0 1949
= 1949 0
spec 2803 0 2823
mp 829 6118 897
mp 706 6119 824
= 0 1051
= 54 1052
+ 687 54
= 54 6123
+ 6123 0
= 1949 6125
imp 96 6126
imp 6124 6127
spec 2228 0 2229
spec 2227 1052 6129
spec 6128 1051 6130
spec 2237 54 2239
mp 2281 6132 2292
mp 6122 6131 6133
+ 484 1
= 0 6135
= 6135 0
= 6135 2
refl 1051
law 6139
subst 6138 58 0 1787 6140
subst 6137 2 0 1709 6141
subst 6136 1051 0 6142 6140
mp 6121 6134 6143
subst 6117 2800 1054 6120 6144
refl 216
law 6146
subst 6116 216 1054 6145 6147
spec 2573 0 2593
mp 706 6149 824
mp 706 6150 824
= 1 1381
= 5927 1054
+ 484 54
= 5928 6154
+ 6154 0
= 6114 6156
imp 2606 6157
imp 6155 6158
= 6078 8
+ 6078 1
= 6161 11
imp 2606 6162
imp 6160 6163
all 6164
= 6095 8
+ 6095 20
= 6167 11
imp 207 6168
imp 6166 6169
all 6170
all 6171
spec 214 5927 584
spec 6172 1 6173
spec 6165 1054 6174
spec 6159 1381 6175
= 5928 0
+ 54 2
+ 54 2309
= 6179 0
= 2 1051
= 2309 0
= 6179 6125
imp 6182 6183
imp 6124 6184
= 4273 0
+ 54 4273
= 6187 11
imp 6186 6188
imp 2218 6189
all 6190
spec 2228 2 2229
spec 6191 1052 6192
spec 6185 1051 6193
mp 6122 6194 6133
+ 1051 1381
= 6196 1051
imp 902 6197
imp 706 6198
= 6196 751
imp 1386 6200
imp 706 6201
all 6202
= 6196 237
imp 1386 6204
imp 756 6205
all 6206
all 6207
spec 1076 1 1077
spec 6208 54 6209
spec 6203 1 6210
spec 6199 0 6211
mp 706 6212 824
mp 902 6213 957
= 8 6135
+ 6135 0
= 2309 6216
imp 2606 6217
imp 6215 6218
= 4273 11
imp 2606 6220
imp 40 6221
all 6222
spec 213 1 1702
spec 6223 1051 6224
spec 6219 1381 6225
mp 6121 6226 6143
spec 3209 1 3210
mp 3232 6228 3238
mp 6152 6227 6229
subst 6182 6196 1051 6214 6230
mp 6181 6195 6231
subst 6180 2800 1054 6120 6232
spec 217 2 584
subst 6177 6178 1054 6233 6234
mp 6153 6176 6235
mp 6152 6236 6229
subst 6115 2570 1054 6151 6237
subst 6115 1054 216 6148 6238
mp 6112 6113 6239
intro 6240
mp 6077 6110 6241
= 6084 21
imp 6243 86
all 6244
imp 6245 86
imp 100 6246
imp 327 6247
= 6084 127
imp 6249 86
all 6250
imp 6251 86
imp 100 6252
imp 302 6253
all 6254
all 6255
spec 136 54 584
spec 6256 0 6257
spec 6255 0 6258
spec 6248 1 6259
imp 2234 251
spec 102 54 584
spec 6261 0 6262
subst 3397 0 54 584 3399
mp 2234 6263 6264
mp 251 6260 6265
mp 6059 6266 584
mp 6073 6242 6267
mp 6067 6068 6268
intro 6269
mp 6060 6062 6270
intro 6271
gen 6272
spec 6055 8 6273
mp 6053 6274 584
mp 327 6052 6275
intro 6276
intro 6277
gen 6278
gen 6279
gen 6280
intro 6281
imp 187 86
spec 203 8 6061
mp 6283 6284 584
mp 169 584 6285
intro 6286
dne 6287
intro 6288
gen 6289
gen 6290
mp 469 6282 6291
intro 6292
mp 430 584 584
intro 6294
intro 6295
mp 432 584 6296
intro 6297
dne 6298
mp 327 6299 584
+ 8 403
s 6301
+ 6302 0
= 6303 479
imp 6304 86
all 6305
imp 6306 86
= 345 6302
imp 6308 86
all 6309
imp 6310 86
+ 20 371
s 6312
= 5855 6313
imp 6314 86
all 6315
imp 6316 86
+ 6313 0
= 6318 8
imp 6319 86
all 6320
imp 6321 86
= 5855 8
imp 6323 86
all 6324
imp 6325 86
imp 6322 6326
imp 6317 6327
= 3422 8
imp 6329 86
all 6330
imp 6331 86
imp 100 6332
imp 3426 6333
all 6334
+ 0 72
s 6336
spec 117 259 584
spec 6335 6337 6338
spec 6328 456 6339
= 259 6337
= 344 0
imp 6342 6326
spec 102 259 584
spec 6343 6337 6344
= 344 176
+ 403 8
= 6347 0
* 8 20
+ 0 6349
= 0 6301
= 6301 11
* 0 104
= 303 6353
spec 69 20 584
spec 6354 8 6355
refl 6336
law 6357
subst 6352 72 6349 6356 6358
subst 6351 6336 6350 6359 6358
+ 6349 0
* 20 104
+ 6362 0
+ 0 6362
= 6363 6364
spec 18 6349 584
spec 6365 0 6366
= 6347 16
refl 282
law 6369
subst 6368 72 6349 6356 6370
subst 6348 6361 6350 6367 6371
subst 6348 6350 6336 6360 6372
= 0 6347
subst 6374 282 104 584 6370
subst 1692 282 6336 6373 6375
refl 259
law 6377
subst 6346 104 6336 6376 6378
mp 6341 6345 6379
mp 6311 6340 6380
+ 104 403
+ 6382 0
= 6383 479
imp 6384 86
all 6385
imp 6386 86
= 6303 6382
imp 6388 86
all 6389
imp 6390 86
+ 119 371
= 6318 6392
imp 6393 86
all 6394
imp 6395 86
+ 6392 0
= 6397 8
imp 6398 86
all 6399
imp 6400 86
imp 6401 6322
imp 6396 6402
* 227 119
+ 104 6404
s 6405
+ 6406 0
= 6407 20
imp 6408 86
all 6409
imp 6410 86
= 6407 8
imp 6412 86
all 6413
imp 6414 86
imp 100 6415
imp 6411 6416
all 6417
+ 20 72
spec 117 6337 584
spec 6418 6419 6420
spec 6403 456 6421
= 404 403
imp 6423 86
all 6424
imp 6425 86
= 152 119
imp 6427 86
all 6428
imp 6429 86
+ 371 0
= 6431 8
imp 6432 86
all 6433
imp 6434 86
= 6318 3381
imp 6436 86
all 6437
imp 6438 86
imp 6435 6439
imp 6430 6440
s 208
+ 6442 0
= 6443 5847
imp 6444 86
all 6445
imp 6446 86
imp 100 6447
imp 370 6448
all 6449
spec 454 0 584
spec 453 20 6451
spec 6450 72 6452
spec 6441 72 6453
mp 281 6454 584
spec 89 72 584
mp 6426 6455 6456
mp 6391 6422 6457
= 6419 456
= 6382 0
imp 6460 6401
spec 102 6419 584
spec 6461 456 6462
+ 6349 20
= 0 479
= 479 0
* 20 1949
* 104 1950
= 6468 0
+ 20 6349
= 105 665
spec 18 20 584
spec 6471 6349 6472
* 20 54
+ 6474 72
* 104 54
+ 6476 403
= 6477 0
= 6382 105
refl 6419
law 6480
subst 6479 72 6349 6356 6481
+ 0 403
= 6477 6483
spec 56 20 584
refl 6475
law 6486
subst 6484 6474 20 6485 6487
subst 6478 6419 6470 6482 6488
* 104 216
+ 6476 303
= 6490 6491
* 119 11
* 119 0
+ 381 6494
= 6493 6495
all 6496
spec 77 20 584
spec 6497 54 6498
spec 6492 8 6499
subst 6469 6475 6470 6489 6500
subst 6469 6470 6464 6473 6501
= 479 303
= 28 45
spec 18 8 584
spec 6504 54 6505
+ 20 54
= 0 6507
= 6507 0
= 6078 176
refl 5928
law 6511
subst 6510 2309 8 2311 6512
addS 8 1
law 6514
subst 6509 5928 9 6513 6515
refl 5924
law 6517
subst 6508 5924 9 6516 6518
subst 1093 5924 1949 6506 6519
refl 456
law 6521
subst 6503 9 1949 6520 6522
subst 6466 6467 6464 6502 6523
subst 6465 456 6464 6524 6522
subst 6460 6470 6464 6473 6482
subst 6460 6464 456 6525 6526
mp 6459 6463 6527
mp 6387 6458 6528
mp 6307 6381 6529
intro 6530
mp 283 584 584
intro 6532
intro 6533
mp 285 584 6534
intro 6535
dne 6536
mp 283 6531 6537
intro 6538
mp 281 584 584
intro 6540
intro 6541
mp 285 584 6542
intro 6543
dne 6544
mp 281 6539 6545
intro 6546
mp 286 6547 584
mp 483 584 6548
intro 6549
gen 6550
mp 288 6300 6551
intro 6552
dne 6553
intro 6554
intro 6555
gen 6556
gen 6557
gen 6558
mp 465 6293 6559
intro 6560
= 5846 127
imp 6562 86
all 6563
imp 6564 86
= 445 4249
imp 6566 86
all 6567
imp 6568 86
+ 227 104
s 6570
+ 6571 0
+ 346 104
= 6572 6573
imp 6574 86
all 6575
imp 6576 86
+ 6573 0
= 6578 8
imp 6579 86
all 6580
imp 6581 86
= 6572 8
imp 6583 86
all 6584
imp 6585 86
imp 6582 6586
imp 6577 6587
+ 226 119
s 6589
+ 6590 0
= 6591 20
imp 6592 86
all 6593
imp 6594 86
= 6591 8
imp 6596 86
all 6597
imp 6598 86
imp 100 6599
imp 6595 6600
all 6601
+ 259 8
s 127
spec 117 6604 584
spec 6602 6603 6605
spec 6588 28 6606
= 6604 6603
= 444 0
imp 6609 6586
spec 102 6604 584
spec 6610 6603 6611
= 0 4249
s 120
= 345 6614
spec 14 104 584
spec 6615 8 6616
refl 6603
law 6618
subst 6613 6603 6604 6617 6619
mp 6608 6612 6620
mp 6569 6607 6621
= 5855 119
imp 6623 86
all 6624
imp 6625 86
= 6578 3381
imp 6627 86
all 6628
imp 6629 86
imp 113 6630
imp 6626 6631
= 3422 227
imp 6633 86
all 6634
imp 6635 86
+ 3421 20
+ 6637 0
= 6638 5847
imp 6639 86
all 6640
imp 6641 86
imp 100 6642
imp 6636 6643
all 6644
= 3429 104
imp 6646 86
all 6647
imp 6648 86
+ 3428 20
+ 6650 0
= 6651 127
imp 6652 86
all 6653
imp 6654 86
imp 100 6655
imp 6649 6656
all 6657
all 6658
spec 136 259 584
spec 6659 20 6660
spec 6645 8 6661
spec 6632 0 6662
mp 443 6663 584
mp 100 6664 584
mp 6565 6622 6665
intro 6666
intro 6667
gen 6668
gen 6669
gen 6670
gen 6671
mp 455 6561 6672
intro 6673
imp 315 86
all 6675
imp 321 3408
= 237 227
imp 6678 86
all 6679
imp 6680 86
imp 6681 86
imp 202 6682
imp 6683 86
imp 327 6684
imp 6685 86
imp 6677 6686
imp 6687 86
imp 6688 86
all 6689
imp 6690 86
spec 342 20 584
spec 6691 8 6692
all 406
imp 6694 86
spec 406 0 584
= 104 1
imp 6697 296
= 216 119
imp 6699 86
all 6700
imp 6701 86
= 6431 227
imp 6703 86
imp 380 6704
imp 6705 86
imp 6706 86
all 6707
imp 6708 86
imp 6702 6709
imp 6710 86
imp 6698 6711
imp 6712 86
imp 6697 3408
+ 6494 8
= 6715 227
imp 6716 86
all 6717
imp 6718 86
imp 6719 86
imp 402 6720
imp 6721 86
imp 6702 6722
imp 6723 86
imp 6714 6724
imp 6725 86
imp 6726 405
imp 6713 6727
= 119 1
imp 6729 321
= 216 227
imp 6731 86
all 6732
imp 6733 86
= 10 226
imp 6735 86
all 6736
imp 6737 86
* 227 20
+ 6739 0
= 6740 226
imp 6741 86
imp 6738 6742
imp 6743 86
imp 6744 86
all 6745
imp 6746 86
imp 6734 6747
imp 6748 86
imp 6730 6749
imp 6750 86
= 0 227
imp 6729 6752
+ 234 8
= 6754 226
imp 6755 86
all 6756
imp 6757 86
imp 6758 86
imp 380 6759
imp 6760 86
imp 6734 6761
imp 6762 86
imp 6753 6763
imp 6764 86
imp 6765 383
imp 6751 6766
all 6767
= 404 571
imp 6769 86
imp 402 6770
imp 6771 86
imp 6772 86
all 6773
imp 6774 86
imp 302 6775
imp 6776 86
imp 398 6777
imp 6778 86
= 0 226
imp 296 6780
= 304 571
imp 6782 86
all 6783
imp 6784 86
imp 6785 86
imp 281 6786
imp 6787 86
imp 302 6788
imp 6789 86
imp 6781 6790
imp 6791 86
= 282 226
imp 6792 6793
imp 6779 6794
all 6795
all 6796
spec 427 104 584
spec 6797 20 6798
spec 6768 8 6799
spec 6728 0 6800
mp 415 6801 584
mp 315 6802 584
mp 283 6696 6803
intro 6804
mp 6695 584 6805
intro 6806
gen 6807
mp 6676 6693 6808
intro 6809
dne 6810
intro 6811
gen 6812
gen 6813
gen 6814
mp 439 6674 6815
intro 6816
imp 296 86
imp 6726 408
imp 6713 6819
imp 6702 6820
imp 6765 386
imp 6751 6822
imp 6734 6823
all 6824
imp 6793 86
imp 281 6826
imp 6827 86
imp 6792 6828
imp 6779 6829
imp 302 6830
all 6831
all 6832
spec 421 104 584
spec 6833 20 6834
spec 6825 8 6835
spec 6821 0 6836
= 1 20
imp 6838 86
= 5 104
imp 6840 86
all 6841
imp 6842 86
imp 2606 86
imp 6844 251
imp 94 6845
spec 193 1 584
spec 6846 20 6847
spec 94 20 584
mp 6843 6848 6849
subst 174 1 20 584 3238
mp 296 584 6851
intro 6852
mp 6839 6850 6853
mp 302 6837 6854
mp 415 6855 584
mp 315 6856 584
mp 285 6857 6534
intro 6858
dne 6859
mp 283 584 6860
intro 6861
mp 298 584 584
intro 6863
intro 6864
mp 314 584 6865
intro 6866
dne 6867
mp 296 6868 584
spec 6 0 584
= 403 0
* 0 20
= 403 6872
refl 72
law 6874
subst 6873 20 1 584 6875
subst 6871 687 1 1776 6876
subst 6368 72 1 6877 6370
subst 6348 5 0 6870 6878
subst 6348 0 104 6869 6879
mp 283 584 6880
intro 6881
mp 6818 6862 6882
intro 6883
dne 6884
intro 6885
intro 6886
gen 6887
gen 6888
gen 6889
gen 6890
mp 428 6817 6891
intro 6892
mp 412 584 584
intro 6894
intro 6895
mp 414 584 6896
intro 6897
dne 6898
mp 302 6899 584
= 6347 119
imp 6901 86
imp 6430 6902
imp 6903 86
+ 6494 20
= 6905 227
imp 6906 86
all 6907
imp 6908 86
imp 6909 86
imp 6430 6910
imp 6911 86
imp 370 6907
imp 6913 86
+ 6404 0
= 6915 226
imp 6916 86
imp 6738 6917
imp 6918 86
= 8 20
imp 6920 86
imp 2219 6921
= 152 227
imp 6923 86
all 6924
imp 6925 86
+ 371 8
= 6927 227
imp 6928 86
imp 6926 6929
imp 6930 86
= 366 226
imp 6932 86
all 6933
imp 6934 86
+ 6404 20
= 6936 226
imp 6937 86
imp 6935 6938
imp 6939 86
* 227 8
+ 6941 0
= 6942 226
imp 6943 86
imp 6738 6944
imp 6945 86
imp 537 387
imp 6947 86
imp 6946 6948
imp 6940 6949
= 345 571
imp 6951 86
all 6952
imp 6953 86
* 226 227
+ 6955 104
= 6956 571
imp 6957 86
imp 6954 6958
imp 6959 86
= 10 571
imp 6961 86
all 6962
imp 6963 86
* 226 8
+ 6965 0
= 6966 571
imp 6967 86
imp 6964 6968
imp 6969 86
imp 2219 86
imp 550 6971
imp 6972 86
imp 6970 6973
imp 6960 6974
all 6975
= 366 650
imp 6977 86
all 6978
imp 6979 86
* 571 226
+ 6981 20
= 6982 650
imp 6983 86
imp 6980 6984
imp 6985 86
= 10 650
imp 6987 86
all 6988
imp 6989 86
* 571 8
+ 6991 0
= 6992 650
imp 6993 86
imp 6990 6994
imp 6995 86
= 226 8
imp 6997 387
imp 6998 86
imp 6996 6999
imp 6986 7000
all 7001
all 7002
= 366 779
imp 7004 86
all 7005
imp 7006 86
* 650 104
+ 7008 20
= 7009 779
imp 7010 86
imp 7007 7011
imp 7012 86
= 10 779
imp 7014 86
all 7015
imp 7016 86
* 650 8
+ 7018 0
= 7019 779
imp 7020 86
imp 7017 7021
imp 7022 86
imp 7023 389
imp 7013 7024
all 7025
all 7026
all 7027
v n10
= 372 7029
imp 7030 86
imp 370 7031
imp 7032 86
= 382 7029
imp 7034 86
imp 380 7035
imp 7036 86
imp 7037 389
imp 7033 7038
all 7039
all 7040
all 7041
all 7042
spec 396 227 584
spec 7043 119 7044
spec 7028 104 7045
spec 7003 8 7046
spec 6976 0 7047
spec 6950 20 7048
mp 6931 7049 584
mp 6914 7050 584
mp 6920 584 584
intro 7052
intro 7053
mp 6922 7051 7054
intro 7055
dne 7056
subst 6919 8 20 7057 584
intro 7058
mp 370 584 584
mp 6906 7060 584
intro 7061
mp 6914 7059 7062
mp 376 584 7063
intro 7064
gen 7065
mp 6908 584 7066
intro 7067
dne 7068
intro 7069
mp 6909 584 584
intro 7071
intro 7072
mp 6911 584 7073
intro 7074
dne 7075
mp 6909 7070 7076
intro 7077
mp 6430 584 584
intro 7079
intro 7080
mp 6911 584 7081
intro 7082
dne 7083
mp 6430 7078 7084
intro 7085
= 8 119
imp 6697 7087
imp 6702 6912
imp 7089 86
imp 7088 7090
mp 7089 584 584
intro 7092
intro 7093
mp 7091 584 7094
intro 7095
dne 7096
mp 6702 7097 584
mp 6912 7086 7098
intro 7099
mp 405 584 584
intro 7101
intro 7102
mp 407 584 7103
intro 7104
dne 7105
mp 405 7100 7106
intro 7107
mp 402 584 584
intro 7109
intro 7110
mp 407 584 7111
intro 7112
dne 7113
mp 402 7108 7114
intro 7115
mp 408 7116 584
mp 6904 584 7117
intro 7118
gen 7119
mp 410 6900 7120
intro 7121
dne 7122
intro 7123
intro 7124
intro 7125
gen 7126
gen 7127
gen 7128
gen 7129
mp 422 6893 7130
intro 7131
= 227 176
imp 7133 86
all 7134
spec 252 119 584
= 216 259
imp 7137 86
all 7138
imp 7139 86
= 216 344
imp 7141 86
all 7142
imp 7143 86
= 345 8
imp 7145 86
all 7146
imp 7147 86
imp 7148 251
imp 7144 7149
imp 100 251
imp 327 7151
all 7152
spec 117 54 584
spec 7153 151 7154
spec 7150 119 7155
imp 94 257
spec 158 1 584
spec 7157 20 7158
mp 6843 7159 6849
mp 7140 7156 7160
intro 7060
intro 7162
mp 375 584 7163
intro 7164
dne 7165
mp 370 7161 7166
mp 6734 7136 7167
= 119 20
imp 206 86
imp 7169 7170
imp 7171 86
= 345 9
imp 7173 86
all 7174
imp 7175 86
* 176 119
+ 7177 104
= 7178 226
imp 7179 86
imp 7176 7180
imp 7181 86
* 176 20
+ 7183 8
= 7184 226
imp 7185 86
imp 156 7186
imp 7187 86
= 3365 104
imp 7189 86
all 7190
imp 7191 86
= 11 226
imp 7193 86
all 7194
imp 7195 86
imp 7196 1697
imp 5787 7197
spec 197 119 584
spec 7198 20 7199
= 366 151
imp 7201 86
all 7202
imp 7203 86
* 9 104
+ 7205 20
= 7206 571
+ 61 119
= 7208 571
imp 7209 478
imp 7207 7210
imp 7204 7211
= 345 259
imp 7213 86
all 7214
imp 7215 86
* 151 8
+ 7217 104
= 7218 650
* 151 0
+ 7220 227
= 7221 650
imp 7222 187
imp 7219 7223
imp 7216 7224
all 7225
= 5855 344
imp 7227 86
all 7228
imp 7229 86
* 259 8
+ 7231 119
= 7232 779
+ 264 20
= 7234 779
imp 7235 187
imp 7233 7236
imp 7230 7237
all 7238
all 7239
= 352 7029
= 355 7029
imp 7242 187
imp 7241 7243
imp 350 7244
all 7245
all 7246
all 7247
v n11
= 352 7249
= 355 7249
imp 7251 187
imp 7250 7252
imp 350 7253
all 7254
all 7255
all 7256
all 7257
spec 364 226 584
spec 7258 0 7259
spec 7248 8 7260
spec 7240 104 7261
spec 7226 20 7262
spec 7212 119 7263
mp 156 7264 584
mp 7185 7265 584
mp 7179 7266 584
mp 7192 7200 7267
= 5855 151
imp 7269 86
all 7270
imp 7271 86
* 9 227
+ 7273 119
= 7274 571
+ 61 20
= 7276 571
imp 7277 7196
imp 7275 7278
imp 7272 7279
= 3422 259
imp 7281 86
all 7282
imp 7283 86
+ 7217 227
= 7285 650
+ 7220 104
= 7287 650
imp 7288 187
imp 7286 7289
imp 7284 7290
all 7291
= 3429 344
imp 7293 86
all 7294
imp 7295 86
+ 7231 226
= 7297 779
imp 7298 7236
imp 7296 7299
all 7300
all 7301
spec 7248 104 7260
spec 7302 8 7303
spec 7292 119 7304
spec 7280 20 7305
mp 7176 7306 584
mp 7179 7307 584
mp 7185 7308 584
mp 5831 7268 7309
mp 7169 584 7310
+ 7177 8
= 7178 7312
+ 0 119
= 7314 45
imp 7315 7169
+ 0 227
= 7317 16
imp 7318 550
all 7319
spec 49 104 584
spec 7320 8 7321
spec 7316 7177 7322
= 7274 0
= 7206 7276
refl 119
law 7326
subst 6752 119 20 7310 7327
refl 7184
law 7329
subst 7325 20 119 7328 7330
= 0 7206
subst 7332 7184 226 584 7330
subst 1424 7184 7312 7331 7333
subst 7324 226 7312 7334 584
mp 7313 7323 7335
mp 206 7311 7336
intro 7337
intro 7338
mp 7185 584 584
intro 7340
intro 7341
mp 7187 584 7342
intro 7343
dne 7344
mp 7185 7339 7345
intro 7346
mp 156 584 584
intro 7348
intro 7349
mp 7187 584 7350
intro 7351
dne 7352
mp 156 7347 7353
intro 7354
+ 6353 20
= 7356 571
imp 7357 86
imp 595 7358
imp 7359 86
subst 7360 227 176 584 584
mp 7188 7355 7361
intro 7362
mp 7179 584 584
intro 7364
intro 7365
mp 7181 584 7366
intro 7367
dne 7368
mp 7179 7363 7369
intro 7370
mp 7176 584 584
intro 7372
intro 7373
mp 7181 584 7374
intro 7375
dne 7376
mp 7176 7371 7377
intro 7378
* 0 227
+ 7380 119
= 7381 571
imp 7382 86
imp 6326 7383
imp 7384 86
subst 7385 227 176 584 584
mp 7182 7379 7386
mp 7172 584 7387
intro 7388
gen 7389
mp 7135 7168 7390
intro 7391
dne 7392
intro 7393
intro 7394
gen 7395
gen 7396
gen 7397
gen 7398
gen 7399
gen 7400
mp 397 7132 7401
intro 7402
* 346 20
+ 7404 119
s 7405
+ 7406 0
= 7407 7405
imp 7408 86
all 7409
imp 7410 86
spec 164 352 584
* 346 8
+ 7413 104
+ 7414 0
= 7415 7405
imp 7416 86
all 7417
imp 7418 86
= 7407 7414
imp 7420 86
all 7421
imp 7422 86
* 3421 104
+ 7424 227
s 7425
+ 7426 0
* 3421 20
+ 7428 119
= 7427 7429
imp 7430 86
all 7431
imp 7432 86
+ 7429 0
= 7434 8
imp 7435 86
all 7436
imp 7437 86
= 7427 8
imp 7439 86
all 7440
imp 7441 86
imp 7438 7442
imp 7433 7443
* 3428 119
+ 7445 226
s 7446
+ 7447 0
= 7448 20
imp 7449 86
all 7450
imp 7451 86
= 7448 8
imp 7453 86
all 7454
imp 7455 86
imp 100 7456
imp 7452 7457
all 7458
s 352
spec 117 7460 584
spec 7459 355 7461
spec 7444 352 7462
+ 7404 346
+ 7464 0
= 7465 7414
imp 7466 86
all 7467
imp 7468 86
= 7407 7464
imp 7470 86
all 7471
imp 7472 86
+ 7424 3421
= 7427 7474
imp 7475 86
all 7476
imp 7477 86
+ 7474 0
= 7479 8
imp 7480 86
all 7481
imp 7482 86
imp 7483 7442
imp 7478 7484
+ 351 344
spec 7459 7486 7461
spec 7485 355 7487
+ 7404 344
+ 7489 0
= 7490 7464
imp 7491 86
all 7492
imp 7493 86
= 7407 7489
imp 7495 86
all 7496
imp 7497 86
+ 7424 346
= 7427 7499
imp 7500 86
all 7501
imp 7502 86
+ 7499 0
= 7504 8
imp 7505 86
all 7506
imp 7507 86
imp 7508 7442
imp 7503 7509
+ 351 259
spec 7459 7511 7461
spec 7510 7486 7512
= 7460 7511
= 7406 0
imp 7515 7442
spec 102 7460 584
spec 7516 7511 7517
= 0 7489
addS 351 104
law 7520
refl 7511
law 7522
subst 7519 7511 7460 7521 7523
mp 7514 7518 7524
mp 7498 7513 7525
+ 7404 0
= 7527 7404
imp 7528 86
all 7529
imp 7530 86
+ 7424 0
= 7532 7424
imp 7533 86
all 7534
imp 7535 86
+ 7424 8
= 7504 7537
imp 7538 86
all 7539
imp 7540 86
imp 6326 7541
imp 7536 7542
+ 7445 0
= 7544 7445
imp 7545 86
all 7546
imp 7547 86
+ 7445 20
+ 7549 0
+ 7445 8
= 7550 7551
imp 7552 86
all 7553
imp 7554 86
imp 100 7555
imp 7548 7556
all 7557
* 3487 227
+ 7559 0
= 7560 104
imp 7561 86
all 7562
imp 7563 86
+ 7559 20
+ 7565 0
= 7566 127
imp 7567 86
all 7568
imp 7569 86
imp 100 7570
imp 7564 7571
all 7572
all 7573
spec 136 351 584
spec 7574 351 7575
spec 7558 259 7576
spec 7543 344 7577
spec 89 351 584
mp 7531 7578 7579
mp 350 7580 584
mp 7494 7526 7581
mp 7473 7488 7582
+ 7413 0
= 7584 7414
imp 7585 86
all 7586
imp 7587 86
= 7465 7413
imp 7589 86
all 7590
imp 7591 86
= 7479 7428
imp 7593 86
all 7594
imp 7595 86
+ 7428 0
= 7597 8
imp 7598 86
all 7599
imp 7600 86
imp 7601 7483
imp 7596 7602
+ 7445 3428
+ 7604 0
= 7605 20
imp 7606 86
all 7607
imp 7608 86
= 7605 8
imp 7610 86
all 7611
imp 7612 86
imp 100 7613
imp 7609 7614
all 7615
spec 117 7486 584
spec 7616 354 7617
spec 7603 355 7618
* 346 151
+ 7620 0
= 7621 7413
imp 7622 86
all 7623
imp 7624 86
= 7465 7620
imp 7626 86
all 7627
imp 7628 86
* 3421 259
= 7479 7630
imp 7631 86
all 7632
imp 7633 86
+ 7630 0
= 7635 8
imp 7636 86
all 7637
imp 7638 86
imp 7639 7483
imp 7634 7640
* 344 9
spec 7616 7642 7617
spec 7641 354 7643
= 7486 7642
= 7464 0
imp 7646 7483
spec 102 7486 584
spec 7647 7642 7648
= 0 7620
mulS 344 8
law 7651
refl 7642
law 7653
subst 7650 7642 7486 7652 7654
mp 7645 7649 7655
mp 7629 7644 7656
= 5855 346
imp 7658 86
all 7659
imp 7660 86
= 3422 3421
imp 7662 86
all 7663
imp 7664 86
* 3421 8
= 7635 7666
imp 7667 86
all 7668
imp 7669 86
imp 595 7670
imp 7665 7671
= 3429 3428
imp 7673 86
all 7674
imp 7675 86
* 3428 20
+ 7677 0
* 3428 8
= 7678 7679
imp 7680 86
all 7681
imp 7682 86
imp 100 7683
imp 7676 7684
all 7685
+ 3487 0
= 7687 104
imp 7688 86
all 7689
imp 7690 86
* 3487 20
+ 7692 0
= 7693 140
imp 7694 86
all 7695
imp 7696 86
imp 100 7697
imp 7691 7698
all 7699
all 7700
spec 149 344 584
spec 7701 344 7702
spec 7686 9 7703
spec 7672 0 7704
spec 89 344 584
mp 7661 7705 7706
mp 169 7707 584
mp 7625 7657 7708
mp 7592 7619 7709
= 355 355
spec 7586 20 584
refl 355
law 7713
mp 7711 7712 7714
intro 7715
mp 7588 7710 7716
mp 7469 7583 7717
mp 7423 7463 7718
= 355 352
= 7414 0
imp 7721 7438
spec 102 355 584
spec 7722 352 7723
= 0 7405
refl 352
law 7726
subst 7725 352 227 584 7727
subst 7721 227 352 7728 584
mp 7720 7724 7729
mp 7419 7719 7730
mp 7411 7412 7731
intro 7732
mp 169 7733 6285
intro 7734
dne 7735
intro 7736
intro 7737
intro 7738
gen 7739
gen 7740
gen 7741
gen 7742
gen 7743
gen 7744
mp 365 7403 7745
intro 7746
= 282 119
imp 7748 86
imp 281 7749
imp 7750 86
imp 7751 86
all 7752
imp 7753 86
imp 7754 86
all 7755
imp 7756 86
imp 251 7757
spec 294 8 584
spec 7758 0 7759
spec 6846 0 6847
spec 94 0 584
mp 94 7761 7762
subst 174 1 0 584 3238
mp 174 584 7764
intro 7765
mp 6844 7763 7766
mp 251 7760 7767
imp 6676 86
imp 6726 86
all 7770
imp 7771 86
spec 7770 0 584
imp 408 6726
imp 386 6765
all 7775
imp 6828 6792
all 7777
all 7778
spec 319 104 584
spec 7779 20 7780
spec 7776 8 7781
spec 7774 0 7782
mp 286 7783 584
mp 315 7773 7784
intro 7785
mp 7772 584 7786
intro 7787
gen 7788
mp 288 584 7789
intro 7790
dne 7791
mp 7769 584 7792
intro 7793
gen 7794
mp 291 7768 7795
intro 7796
dne 7797
mp 341 584 7798
intro 7799
= 8 8
imp 174 7801
+ 62 20
= 7803 20
imp 7804 86
all 7805
imp 7806 86
imp 7807 86
imp 169 7808
imp 7809 86
imp 251 7810
imp 7811 86
imp 7802 7812
imp 7813 86
spec 339 8 584
refl 8
law 7816
intro 7817
mp 7802 584 7818
imp 251 6844
spec 172 1 584
spec 7820 0 7821
mp 251 7822 584
subst 3397 0 1 584 3399
mp 2606 7823 7824
intro 7825
dne 7826
intro 7827
mp 7811 7819 7828
intro 7829
mp 7814 7815 7830
intro 7831
mp 341 584 7832
intro 7833
mp 175 7800 7834
intro 7835
dne 7836
gen 7837
gen 7838
mp 343 7747 7839
intro 7840
spec 7820 20 7821
= 216 151
imp 7843 86
all 7844
imp 7845 86
imp 169 251
imp 7846 7847
spec 7153 176 7154
spec 7848 20 7849
spec 7157 0 7158
mp 94 7851 7762
mp 257 7850 7852
mp 281 7853 6545
mp 302 7842 7854
refl 20
law 7856
subst 297 20 1 584 7857
mp 6838 7855 7858
intro 7859
dne 7860
intro 7861
mp 298 584 7862
mp 281 584 6545
spec 306 8 584
mp 283 7865 6537
intro 7866
mp 308 7864 7867
intro 7868
intro 7869
mp 312 7863 7870
intro 7871
intro 7872
gen 7873
gen 7874
gen 7875
gen 7876
mp 320 7841 7877
intro 7878
spec 252 0 584
mp 251 7880 584
imp 6003 86
all 7882
imp 7883 86
imp 6021 86
all 7885
imp 7886 86
subst 322 8 176 584 7817
= 10 151
imp 7889 86
all 7890
imp 7891 86
+ 7220 8
= 7893 119
imp 7894 86
all 7895
imp 7896 86
imp 7897 86
imp 7892 7898
imp 7899 86
imp 7900 86
all 7901
spec 276 0 584
spec 275 20 7903
= 10 344
imp 7905 86
all 7906
imp 7907 86
+ 7231 0
= 7909 227
imp 7910 86
imp 7908 7911
imp 7912 86
imp 7913 86
all 7914
imp 7915 86
imp 7916 86
all 7917
imp 7918 86
= 10 346
imp 7920 86
all 7921
imp 7922 86
+ 351 0
= 7924 226
imp 7925 86
imp 7923 7926
imp 7927 86
imp 7928 86
all 7929
imp 7930 86
imp 7931 86
all 7932
imp 7933 86
spec 7932 0 584
= 152 259
imp 7936 86
all 7937
imp 7938 86
imp 7939 7895
imp 7940 86
spec 7914 8 584
mp 7939 584 584
mp 7894 7943 584
intro 7944
mp 7941 7942 7945
intro 7946
mp 7916 7935 7947
intro 7948
mp 7934 584 7949
intro 7950
gen 7951
mp 7896 584 7952
intro 7953
dne 7954
intro 7955
mp 7897 584 584
intro 7957
intro 7958
mp 7899 584 7959
intro 7960
dne 7961
mp 7897 7956 7962
intro 7963
mp 7892 584 584
intro 7965
intro 7966
mp 7899 584 7967
intro 7968
dne 7969
mp 7892 7964 7970
intro 7971
mp 7900 7972 584
mp 7919 584 7973
intro 7974
gen 7975
mp 7902 7904 7976
intro 7977
dne 7978
subst 7887 176 8 7888 7979
mp 7884 584 7980
intro 7981
gen 7982
mp 179 7881 7983
intro 7984
dne 7985
intro 7986
gen 7987
gen 7988
mp 295 7879 7989
intro 7990
= 265 151
imp 7992 86
all 7993
imp 7994 86
imp 7995 86
imp 263 7996
imp 7997 86
imp 7998 86
all 7999
imp 8000 86
imp 275 8001
all 8002
= 7893 1
imp 8004 86
all 8005
imp 8006 86
imp 8007 86
imp 7892 8008
imp 8009 86
imp 8010 86
all 8011
imp 8012 86
ind 275
+ 61 1
= 8015 1
imp 8016 86
all 8017
imp 8018 86
imp 8019 86
imp 257 8020
imp 8021 86
spec 8011 1 584
spec 257 0 584
mp 257 584 8024
* 176 1
+ 8026 1
= 8027 1
spec 8017 1 584
* 9 1
+ 8030 1
= 8031 0
mul0 176
law 8033
add0 8026
law 8035
subst 8032 8026 1 8034 8036
mp 8028 8029 8037
intro 8038
mp 8019 8025 8039
intro 8040
mp 8022 8023 8041
intro 8042
mp 8013 8014 8043
+ 354 8
= 8045 259
imp 8046 86
all 8047
imp 8048 86
imp 8049 86
imp 7908 8050
imp 8051 86
imp 8052 86
all 8053
imp 8054 86
mp 269 584 584
intro 8056
intro 8057
mp 271 584 8058
intro 8059
dne 8060
* 346 0
+ 8062 8
= 8063 344
imp 8064 86
all 8065
imp 8066 86
imp 8067 86
imp 7923 8068
imp 8069 86
imp 8070 86
all 8071
imp 8072 86
= 9 259
imp 8074 86
s 151
+ 8076 0
= 8077 344
imp 8078 86
all 8079
imp 8080 86
+ 354 151
= 8082 259
imp 8083 86
all 8084
imp 8085 86
imp 8086 86
imp 8081 8087
imp 8088 86
spec 8071 9 584
= 152 344
imp 8091 86
all 8092
imp 8093 86
imp 1093 86
s 259
+ 8096 0
= 8097 8
imp 8098 86
all 8099
imp 8100 86
imp 8095 8101
imp 595 8102
spec 193 9 584
spec 8103 259 8104
mp 8094 8105 584
mp 8075 8106 584
mp 8081 584 8107
+ 264 9
= 8109 151
spec 8084 0 584
+ 351 151
= 8112 0
s 265
+ 351 20
s 8115
= 8116 176
refl 8114
law 8118
subst 8117 265 20 584 8119
addS 264 8
law 8121
subst 8113 8114 151 8120 8122
mp 8110 8111 8123
intro 8124
mp 8086 8108 8125
intro 8126
mp 8089 8090 8127
intro 8128
mp 8073 584 8129
intro 8130
+ 354 1
= 8132 259
imp 8133 86
all 8134
imp 8135 86
imp 8136 86
imp 7144 8137
imp 8138 86
spec 8071 1 584
spec 257 104 584
mp 7144 584 8141
* 259 176
+ 8143 1
= 8144 151
spec 8134 176 584
+ 7642 1
= 8147 0
+ 264 259
= 7486 0
+ 67 0
+ 67 151
= 8151 8152
= 0 344
= 0 151
refl 9
law 8156
subst 8155 9 259 584 8157
subst 8154 259 9 8158 6378
+ 61 9
refl 8160
law 8161
subst 8153 9 259 8159 8162
subst 8150 8109 151 8123 8163
mulS 259 0
law 8165
add0 8143
law 8167
subst 8148 8143 8149 8166 8168
subst 8148 8149 151 8164 8169
mp 8145 8146 8170
intro 8171
mp 8136 8142 8172
intro 8173
mp 8139 8140 8174
intro 8175
mp 8073 584 8176
intro 8177
mp 8075 8131 8178
intro 8179
dne 8180
mp 8073 584 8181
intro 8182
gen 8183
mp 268 8061 8184
intro 8185
dne 8186
intro 8187
mp 263 584 584
intro 8189
intro 8190
mp 271 584 8191
intro 8192
dne 8193
mp 263 8188 8194
mp 8055 584 8195
intro 8196
gen 8197
mp 274 584 8198
intro 8199
dne 8200
intro 8201
gen 8202
mp 8003 8044 8203
gen 8204
mp 277 7991 8205
intro 8206
gen 7852
mp 258 8207 8208
intro 8209
spec 181 0 584
mp 175 8211 7826
intro 8212
gen 8213
mp 253 8210 8214
intro 8215
+ 6991 227
+ 6965 119
+ 8217 8218
= 8219 0
* 228 0
+ 8221 230
+ 571 226
* 8223 8
+ 227 119
+ 8224 8225
= 8226 0
+ 73 230
+ 140 8225
= 8229 5996
refl 8228
law 8231
subst 8230 230 8 584 8232
+ 67 8225
= 8226 8234
refl 8222
law 8236
subst 8235 228 20 584 8237
subst 8227 8228 237 8233 8238
* 0 226
+ 104 119
+ 8240 8241
+ 7380 8242
= 0 8226
+ 7380 8240
+ 8245 8241
* 8 226
* 8 571
+ 8247 8248
+ 8249 0
+ 8248 0
+ 8247 8251
= 8250 8252
* 20 571
+ 8254 8
+ 8255 0
+ 8254 11
= 8256 8257
all 8258
spec 26 7380 584
spec 8259 8240 8260
spec 8253 8241 8261
+ 8245 230
+ 8249 8225
= 8264 8250
= 3365 7317
spec 18 119 584
spec 8266 104 8267
refl 8263
law 8269
subst 8265 230 8241 8268 8270
+ 0 8225
= 8226 8272
= 8224 0
+ 227 226
* 8275 0
+ 226 571
* 8277 8
= 8278 0
+ 234 232
+ 6965 6991
= 8281 0
+ 7380 232
+ 8247 6991
+ 8247 0
= 8284 8285
* 571 0
* 0 571
= 8287 8288
spec 69 226 584
spec 8289 0 8290
refl 8283
law 8292
subst 8286 232 8240 8291 8293
+ 0 6991
= 8281 8295
= 232 8240
spec 69 227 584
spec 8297 0 8298
refl 8280
law 8300
subst 8296 234 7380 8299 8301
subst 8282 8283 8245 8294 8302
* 8277 0
+ 232 8287
= 8304 8305
+ 571 8
* 8307 0
+ 8287 62
= 8308 8309
all 8310
spec 83 227 584
spec 8311 226 8312
spec 8306 0 8313
subst 8279 8280 8245 8303 8314
= 8224 67
+ 0 571
= 572 8317
spec 18 226 584
spec 8318 227 8319
refl 8221
law 8321
subst 8316 228 8275 8320 8322
subst 8274 8276 8245 8315 8323
subst 8273 8221 8245 8324 8237
subst 8227 8263 8246 8271 8325
subst 8227 8246 8243 8262 8326
subst 8244 8222 8243 8327 8237
+ 8240 119
+ 7380 104
+ 8329 8330
+ 8248 227
+ 8247 119
+ 8332 8333
= 8334 0
+ 7380 8241
+ 8240 8336
+ 8248 8285
= 8338 8252
* 20 650
+ 8340 11
+ 8340 0
+ 8 8342
= 8341 8343
all 8344
spec 37 8240 584
spec 8345 7380 8346
spec 8339 8241 8347
+ 119 8330
+ 8240 8349
+ 227 8333
+ 8248 8351
= 8352 8251
= 8351 0
+ 7380 230
+ 8247 8225
= 8356 8285
refl 8355
law 8358
subst 8357 230 8241 8268 8359
+ 227 8285
+ 8247 3365
= 8361 8362
+ 226 11
+ 8 566
= 8364 8365
all 8366
spec 37 119 584
spec 8367 7380 8368
spec 8363 104 8369
subst 8354 8355 8336 8360 8370
refl 8350
law 8372
subst 8353 8349 8336 8371 8373
+ 8332 0
+ 8248 3365
= 8375 8376
+ 8340 8
+ 8378 0
= 8379 8341
all 8380
spec 26 8240 584
spec 8381 119 8382
spec 8377 8330 8383
subst 8335 8350 8337 8374 8384
subst 8335 8337 8243 8348 8385
+ 8329 235
+ 8332 8218
= 8388 8375
= 8218 7314
refl 235
law 8391
subst 8390 234 7380 8299 8392
refl 8387
law 8394
subst 8389 235 8330 8393 8395
+ 0 8218
= 8219 8397
= 8217 7317
refl 233
law 8400
subst 8399 232 8240 8291 8401
refl 236
law 8403
subst 8398 233 8329 8402 8404
subst 8220 8387 8331 8396 8405
subst 8220 8331 8243 8386 8406
subst 8220 8243 8222 8328 8407
subst 8220 8222 237 8239 8408
intro 8409
intro 8410
gen 8411
gen 8412
gen 8413
gen 8414
gen 8415
gen 8416
gen 8417
mp 247 8216 8418
intro 8419
+ 694 8
= 0 8421
= 8421 0
= 8421 16
refl 220
law 8425
subst 8424 219 1 1765 8426
subst 8423 5 0 6870 8427
subst 8422 220 0 8428 8426
subst 207 0 220 8429 584
intro 8430
gen 8431
gen 8432
gen 8433
mp 225 8420 8434
intro 8435
gen 5939
mp 218 8436 8437
intro 8438
= 230 0
+ 8 20
+ 20 104
= 8442 28
refl 8441
law 8444
subst 8443 20 0 584 8445
= 230 665
refl 208
law 8448
subst 8447 104 8 584 8449
subst 8440 8441 11 8446 8450
intro 8451
intro 8452
gen 8453
gen 8454
gen 8455
gen 8456
mp 215 8439 8457
intro 8458
imp 3397 86
spec 193 0 584
spec 192 8 8461
imp 113 86
imp 8463 600
spec 189 8 584
spec 8464 0 8465
mp 183 8466 584
mp 187 8462 8467
imp 207 113
spec 102 8 584
spec 8469 0 8470
subst 3397 0 8 584 3399
mp 96 8471 8472
mp 100 584 8473
intro 8474
mp 8460 8468 8475
intro 8476
gen 8477
gen 8478
mp 205 8459 8479
intro 8480
= 152 20
imp 8482 86
all 8483
imp 8484 86
spec 164 8 584
= 366 20
imp 8487 86
all 8488
imp 8489 86
imp 100 595
imp 8490 8491
= 345 20
imp 8493 86
all 8494
imp 8495 86
imp 100 7148
imp 8496 8497
all 8498
spec 117 9 584
spec 8499 0 8500
spec 8492 8 8501
imp 387 595
imp 113 8503
spec 193 8 584
spec 8504 0 8505
mp 100 8506 584
mp 170 8507 584
mp 169 8502 8508
mp 187 8509 584
mp 8485 8486 8510
intro 8511
dne 8512
intro 8513
intro 8514
gen 8515
gen 8516
mp 198 8481 8517
intro 8518
mp 175 8211 584
spec 441 0 584
+ 344 8
= 8522 0
= 0 125
refl 127
law 8525
subst 8524 127 20 584 8526
subst 297 20 127 8527 7857
= 8522 120
+ 54 665
+ 104 176
+ 119 9
= 0 8532
= 8532 0
+ 104 216
+ 119 1949
= 8536 0
+ 54 105
+ 54 3381
= 8539 216
= 120 7314
spec 18 104 584
spec 8541 0 8542
refl 8538
law 8544
subst 8540 105 665 8543 8545
+ 119 216
+ 54 120
= 8547 8548
+ 227 11
+ 8 3365
= 8550 8551
all 8552
spec 37 104 584
spec 8553 54 8554
spec 8549 0 8555
subst 8537 8538 8530 8546 8556
= 8532 120
refl 8531
law 8559
subst 8558 176 216 5939 8560
subst 8534 8535 8530 8557 8561
subst 8533 8531 8530 8562 8560
+ 2189 0
+ 54 119
+ 8565 8
= 8566 0
+ 8565 0
= 8568 8548
+ 54 11
= 6069 8570
all 8571
spec 26 54 584
spec 8572 104 8573
spec 8569 0 8574
subst 8567 8538 8530 8546 8575
= 8522 16
+ 104 54
spec 8541 54 8542
+ 119 54
= 0 8580
= 8580 0
s 4334
= 8583 176
refl 6095
law 8585
subst 8584 1811 104 1813 8586
addS 104 1
law 8588
subst 8582 6095 259 8587 8589
refl 8578
law 8591
subst 8581 8578 259 8590 8592
subst 6342 8578 2189 8579 8593
refl 366
law 8595
subst 8577 259 2189 8594 8596
subst 8523 8564 8530 8576 8597
subst 8523 8530 8531 8563 8598
subst 8529 176 8 7888 8599
subst 8523 127 20 8528 8600
mp 8487 8521 8601
intro 8602
mp 443 584 8603
intro 8604
gen 8605
mp 179 8520 8606
intro 8607
dne 8608
mp 8490 584 8609
intro 8610
= 104 105
= 0 1811
refl 4273
law 8614
subst 8613 4273 20 4275 8615
subst 8612 1 0 7824 8616
subst 2219 28 8 584 8617
mp 40 584 8618
intro 8619
dne 8620
mp 8490 584 8621
intro 8622
mp 175 8611 8623
intro 8624
dne 8625
mp 8490 584 8626
intro 8627
gen 8628
mp 99 584 8629
intro 8630
dne 8631
intro 8632
intro 8633
gen 8634
gen 8635
mp 194 8519 8636
intro 8637
= 11 151
imp 8639 86
all 8640
imp 8641 86
imp 466 8642
all 8643
imp 189 8644
all 8645
imp 94 86
imp 8647 6059
all 8648
ind 189
mp 94 584 7762
intro 8651
dne 8652
intro 8653
gen 8654
mp 8649 8650 8655
= 28 259
imp 8657 86
all 8658
imp 8659 86
= 11 344
imp 8661 86
all 8662
imp 8663 86
spec 158 0 584
spec 157 20 8665
imp 3360 86
imp 8667 478
spec 8668 0 584
imp 3360 7176
spec 158 20 584
spec 8670 0 8671
mp 113 8672 584
subst 7148 176 8 7888 8673
mp 8490 584 8674
intro 8675
mp 8463 8669 8676
mp 600 8666 8677
subst 8664 176 8 7888 8678
mp 8660 584 8679
intro 8680
gen 8681
mp 179 8520 8682
intro 8683
dne 8684
mp 8642 584 8685
intro 8686
= 11 259
imp 8688 86
all 8689
imp 8690 86
spec 94 9 584
subst 8691 1 0 7824 8692
mp 8642 584 8693
intro 8694
mp 175 8687 8695
intro 8696
dne 8697
intro 8698
gen 8699
intro 8700
gen 8701
mp 8646 8656 8702
mp 190 8638 8703
intro 8704
= 176 1
imp 8706 86
= 9 176
imp 8708 86
all 8709
imp 8710 86
imp 8707 8711
imp 181 8712
all 8713
imp 3232 86
= 1 176
imp 8716 86
all 8717
imp 8718 86
imp 8715 8719
ind 181
mp 3232 584 3238
intro 8722
dne 8723
intro 8724
mp 8720 8721 8725
= 176 176
spec 8709 0 584
mp 8727 8728 5941
intro 8729
intro 8730
intro 8731
gen 8732
mp 8714 8726 8733
mp 182 8705 8734
intro 8735
mp 169 8502 584
spec 102 0 584
spec 101 8 8738
subst 322 8 0 584 7817
mp 3397 8739 8740
mp 187 8737 8741
mp 8485 8486 8742
intro 8743
intro 8744
gen 8745
gen 8746
mp 173 8736 8747
intro 8748
nz 0
law 8750
+ 8 176
= 8752 2309
+ 0 9
= 8754 2
= 9 1
imp 8755 8756
+ 0 151
= 8758 16
= 151 8
imp 8759 8760
all 8761
spec 49 176 584
spec 8762 1 8763
spec 8757 8 8764
+ 20 9
= 8766 0
+ 151 8
= 8768 0
= 0 4273
refl 2309
law 8771
subst 8770 2309 8 2311 8772
subst 8769 8 2309 8773 584
+ 54 16
= 0 8768
+ 1950 8
= 8777 0
+ 54 21
= 8779 216
spec 6504 0 6505
refl 8570
law 8782
subst 8780 11 16 8781 8783
+ 54 28
= 6084 8785
spec 8572 8 8573
spec 8786 0 8787
subst 8778 8570 8775 8784 8788
= 8768 16
refl 10
law 8791
subst 8790 9 1949 6520 8792
subst 8769 6069 8775 8789 8793
subst 8776 10 8775 8794 8792
+ 8 216
+ 20 1949
= 8797 0
+ 20 216
= 8799 8785
+ 104 11
+ 8 105
= 8801 8802
all 8803
spec 37 8 584
spec 8804 54 8805
spec 8800 0 8806
subst 8798 8570 8775 8784 8807
= 8766 28
refl 8752
law 8810
subst 8809 176 216 5939 8811
subst 8767 8796 8775 8808 8812
subst 8767 8775 10 8795 8813
subst 8767 10 2309 8774 8814
mp 8753 8765 8815
mp 8706 8751 8816
mp 86 584 8817
intro 8818
gen 8819
mp 162 584 8820
intro 8821
dne 8822
intro 8823
gen 8824
mp 165 8749 8825
intro 8826
spec 7202 0 584
= 6603 176
= 0 127
refl 28
law 8831
subst 8830 28 8 584 8832
subst 322 8 28 8833 7817
= 6603 0
+ 54 45
s 28
= 0 6604
= 6604 0
+ 45 54
+ 8 104
+ 8841 54
= 8842 0
+ 0 1950
= 8796 8570
spec 37 0 584
spec 36 54 8846
spec 8845 20 8847
+ 0 6507
+ 8 8578
= 8850 11
spec 6471 54 6472
refl 8849
law 8853
subst 8851 6507 1950 8852 8854
+ 8841 0
= 8856 8802
spec 26 0 584
spec 25 20 8858
spec 8857 54 8859
subst 8843 8849 8844 8855 8860
subst 8843 8844 8836 8848 8861
s 45
= 0 8842
+ 45 1
s 8865
+ 8841 1
s 8867
= 8868 176
add0 45
law 8870
refl 8866
law 8872
subst 8869 8865 45 8871 8873
addS 45 1
law 8875
subst 8843 8866 8863 8874 8876
refl 8840
law 8878
subst 8864 8840 8863 8877 8879
= 6604 176
spec 6471 0 6472
refl 8837
law 8883
subst 8881 28 45 8882 8884
subst 8839 8863 8840 8880 8885
subst 8839 8840 8836 8862 8886
subst 8838 8837 8836 8887 8884
+ 2189 8
= 8889 0
+ 54 127
= 8891 216
refl 8785
law 8893
subst 8892 28 45 8882 8894
= 8564 8538
spec 8572 20 8573
spec 8896 0 8897
subst 8890 8785 8836 8895 8898
= 6603 16
= 0 8578
= 8578 0
= 6095 176
refl 6078
law 8904
subst 8903 4273 20 4275 8905
addS 20 1
law 8907
subst 8902 6078 151 8906 8908
refl 6507
law 8910
subst 8901 6507 151 8909 8911
subst 1099 6507 1950 8852 8912
refl 152
law 8914
subst 8900 151 1950 8913 8915
subst 8835 6084 8836 8899 8916
subst 8835 8836 8837 8888 8917
subst 8829 28 8 8834 8918
mp 153 8828 8919
intro 8920
mp 7204 584 8921
intro 8922
gen 8923
mp 99 584 8924
intro 8925
dne 8926
intro 8927
gen 8928
gen 8929
mp 159 8827 8930
intro 8931
* 227 104
+ 8933 0
= 8934 138
imp 8935 86
all 8936
imp 8937 86
* 226 119
+ 8939 0
= 8940 8933
imp 8941 86
all 8942
imp 8943 86
* 8 104
+ 8945 6494
+ 8933 8946
= 8947 138
spec 8942 8946 584
* 20 119
+ 8950 67
+ 8939 8951
= 8952 6353
+ 226 20
= 0 8954
refl 5847
law 8956
subst 8955 5847 119 584 8957
subst 6752 119 5847 8958 7327
* 8954 8
+ 8950 8960
+ 8939 8961
* 8954 0
= 8962 8963
= 0 3381
refl 105
law 8966
subst 8965 105 20 584 8967
subst 297 20 105 8968 7857
= 8962 0
* 104 227
+ 8945 8971
+ 7380 8972
+ 67 8973
* 5847 105
* 8954 3381
= 0 8976
= 8976 0
+ 8 227
* 8979 665
+ 20 226
* 8981 615
= 8982 0
+ 67 8945
+ 7380 8971
+ 8984 8985
+ 6349 8950
* 119 226
+ 8247 8988
+ 8987 8989
= 8990 0
+ 8945 8985
+ 67 8992
+ 8950 8989
+ 6349 8994
= 8995 6361
+ 8950 8285
+ 8950 0
+ 8247 8998
= 8997 8999
+ 8971 11
+ 8971 0
+ 8 9002
= 9001 9003
all 9004
spec 37 8945 584
spec 9005 7380 9006
spec 9000 8971 9007
refl 8993
law 9009
subst 8996 8992 8973 9008 9010
+ 8987 0
+ 6349 8998
= 9012 9013
+ 6362 8
+ 9015 0
+ 6362 11
= 9016 9017
all 9018
spec 26 67 584
spec 9019 8945 9020
spec 9014 8985 9021
subst 8991 8993 8974 9011 9022
* 8 665
* 227 665
+ 9024 9025
* 20 615
* 226 615
+ 9027 9028
= 9029 0
+ 8984 9025
+ 8987 9028
= 9032 9012
= 9028 0
+ 234 8933
+ 6965 8939
= 9036 0
+ 7380 8933
+ 8247 8939
= 9039 8285
spec 8297 104 8298
refl 9038
law 9042
subst 9040 8933 8971 9041 9043
+ 0 8939
= 9036 9045
refl 9035
law 9047
subst 9046 234 7380 8299 9048
subst 9037 9038 8985 9044 9049
* 226 11
+ 6965 232
= 9051 9052
* 571 11
+ 6991 8287
= 9054 9055
all 9056
spec 77 227 584
spec 9057 0 9058
spec 9053 104 9059
subst 9034 9035 8985 9050 9060
refl 9031
law 9062
subst 9033 9025 8985 9061 9063
+ 0 9028
= 9029 9065
= 9027 0
+ 62 8945
+ 72 8950
+ 0 8950
= 9069 9070
= 73 6872
spec 69 8 584
spec 9072 0 9073
refl 9068
law 9075
subst 9071 62 67 9074 9076
* 104 11
+ 140 303
= 9078 9079
all 9080
spec 77 8 584
spec 9081 0 9082
spec 75 104 9083
subst 9067 9068 8984 9077 9084
refl 9026
law 9086
subst 9066 9024 8984 9085 9087
subst 9030 9031 8986 9064 9088
* 8981 0
+ 73 232
= 9090 9091
* 127 0
+ 303 62
= 9093 9094
all 9095
spec 83 8 584
spec 9096 227 9097
spec 9092 665 9098
subst 8983 9026 8986 9089 9099
subst 8983 8986 8974 9023 9100
* 8979 105
* 8981 3381
= 9103 9090
refl 9102
law 9105
subst 9104 105 665 8543 9106
* 0 3381
= 8976 9108
+ 0 226
= 566 9110
spec 18 227 584
spec 9111 8 9112
refl 8975
law 9114
subst 9109 5847 8979 9113 9115
subst 8978 9102 8980 9107 9116
subst 8978 8980 8974 9101 9117
subst 8977 8975 8974 9118 9115
+ 7380 8945
+ 67 9120
+ 8971 9121
+ 8247 8950
+ 6349 9123
+ 8988 9124
= 9125 0
+ 8971 9120
+ 67 9127
+ 8988 9123
+ 6349 9129
= 9130 6361
= 9129 0
+ 8971 8945
+ 7380 9133
+ 8988 8950
+ 8247 9135
= 9136 8285
+ 8988 0
+ 0 8988
= 9138 9139
spec 18 8971 584
spec 9140 8945 9141
refl 9134
law 9143
subst 9137 9133 8972 9142 9144
+ 8988 8285
+ 8247 9138
= 9146 9147
* 227 571
+ 9149 11
+ 9149 0
+ 8 9151
= 9150 9152
all 9153
spec 37 8971 584
spec 9154 7380 9155
spec 9148 8945 9156
subst 9132 9134 8973 9145 9157
refl 9128
law 9159
subst 9131 9127 8973 9158 9160
+ 8988 6361
+ 6349 9138
= 9162 9163
spec 9154 67 9155
spec 9164 9120 9165
subst 9126 9128 8974 9161 9166
* 5847 0
+ 8945 9168
+ 8971 9169
+ 8988 8961
= 9171 9138
= 8961 0
+ 67 7380
+ 8945 9174
+ 6349 8247
+ 8950 9176
= 9177 0
+ 8945 7380
+ 67 9179
+ 8950 8247
+ 6349 9181
= 9182 6361
= 8998 9070
spec 18 8945 584
spec 9184 7380 9185
refl 9180
law 9187
subst 9183 9179 9120 9186 9188
+ 8950 6361
= 9190 9013
spec 9005 67 9006
spec 9191 7380 9192
subst 9178 9180 9121 9189 9193
= 8961 8998
= 8960 0
* 8979 0
* 8981 8
= 9198 0
+ 62 234
+ 72 6965
= 9201 0
+ 67 234
+ 6349 6965
= 9204 6361
refl 9203
law 9206
subst 9205 234 7380 8299 9207
+ 0 6965
= 9201 9209
refl 9200
law 9211
subst 9210 62 67 9074 9212
subst 9202 9203 9174 9208 9213
spec 9092 0 9098
subst 9199 9200 9174 9214 9215
= 8960 67
refl 9168
law 9218
subst 9217 5847 8979 9113 9219
subst 9196 9197 9174 9216 9220
refl 9169
law 9222
subst 9195 9168 9174 9221 9223
subst 9173 9175 9121 9194 9224
refl 9170
law 9226
subst 9172 9169 9121 9225 9227
+ 0 8961
= 8962 9229
+ 8933 9169
refl 9231
law 9232
subst 9230 8933 8971 9041 9233
subst 8970 9170 9122 9228 9234
subst 8970 9122 8974 9167 9235
subst 8970 8974 8975 9119 9236
subst 8964 105 20 8969 9237
subst 8953 5847 119 8959 9238
mp 8948 8949 9239
intro 9240
mp 8944 584 9241
intro 9242
gen 9243
mp 108 584 9244
intro 9245
dne 9246
mp 8938 584 9247
intro 9248
gen 9249
mp 123 584 9250
intro 9251
dne 9252
intro 9253
intro 9254
gen 9255
gen 9256
gen 9257
gen 9258
mp 150 8932 9259
intro 9260
+ 6570 0
= 9262 125
imp 9263 86
all 9264
imp 9265 86
+ 6589 0
= 9267 6570
imp 9268 86
all 9269
imp 9270 86
+ 6570 11
= 9272 125
spec 9269 11 584
+ 6589 21
= 9275 665
+ 8954 0
= 9275 9277
= 9275 0
+ 8 3438
+ 0 9280
+ 5847 105
+ 8954 3381
= 0 9283
= 9283 0
+ 8979 665
+ 8981 615
= 9287 0
+ 0 3438
+ 8 9289
spec 8804 0 8805
spec 35 3438 9291
+ 227 665
+ 8 9293
+ 226 615
+ 20 9295
= 9296 28
= 9295 0
+ 0 6570
+ 8 6589
= 9300 11
spec 9111 104 9112
refl 9299
law 9303
subst 9301 6570 3438 9302 9304
+ 571 11
+ 8 572
= 9306 9307
all 9308
spec 37 227 584
spec 9309 0 9310
spec 8366 104 9311
subst 9298 9299 9289 9305 9312
refl 9294
law 9314
subst 9297 9293 9289 9313 9315
+ 8981 0
+ 20 566
= 9317 9318
+ 127 0
= 9320 8801
all 9321
spec 26 8 584
spec 9322 227 9323
spec 9319 665 9324
subst 9288 9294 9290 9316 9325
subst 9288 9290 9281 9292 9326
+ 8979 105
+ 8981 3381
= 9329 9317
refl 9328
law 9331
subst 9330 105 665 8543 9332
+ 0 3381
= 9283 9334
refl 9282
law 9336
subst 9335 5847 8979 9113 9337
subst 9285 9328 9286 9333 9338
subst 9285 9286 9281 9327 9339
subst 9284 9282 9281 9340 9337
+ 3438 16
+ 3463 8441
= 9343 0
+ 0 8979
+ 104 9345
+ 8 8981
+ 119 9347
= 9348 0
+ 104 8979
+ 0 9350
+ 119 8981
+ 8 9352
= 9353 11
+ 119 28
+ 20 120
= 9355 9356
spec 8553 8 8554
spec 9357 227 9358
refl 9351
law 9360
subst 9354 9350 9280 9359 9361
+ 119 11
+ 8 120
= 9363 9364
spec 8553 0 8554
spec 9365 8979 9366
subst 9349 9351 9281 9362 9367
+ 227 16
+ 104 9369
+ 226 8441
+ 119 9371
= 9372 120
= 9371 0
+ 0 5847
+ 8 8954
= 9376 11
refl 9375
law 9378
subst 9377 5847 8979 9113 9379
spec 8366 8 9311
subst 9374 9375 9345 9380 9381
refl 9370
law 9383
subst 9373 9369 9345 9382 9384
+ 3463 0
+ 119 566
= 9386 9387
+ 5847 0
= 9389 8550
all 9390
spec 26 104 584
spec 9391 227 9392
spec 9388 16 9393
subst 9344 9370 9346 9385 9394
subst 9344 9346 9281 9368 9395
+ 3438 11
+ 3463 21
= 9398 9386
refl 9397
law 9400
subst 9399 11 16 8781 9401
+ 0 21
= 9275 9403
refl 9272
law 9405
subst 9404 6570 3438 9302 9406
subst 9279 9397 9342 9402 9407
subst 9279 9342 9281 9396 9408
subst 9279 9281 9282 9341 9409
subst 9278 105 20 8969 9410
subst 9276 5847 119 8959 9411
mp 9273 9274 9412
intro 9413
mp 9271 584 9414
intro 9415
gen 9416
mp 108 584 9417
intro 9418
dne 9419
mp 9266 584 9420
intro 9421
gen 9422
mp 123 584 9423
intro 9424
dne 9425
intro 9426
intro 9427
gen 9428
gen 9429
gen 9430
gen 9431
mp 137 9261 9432
intro 9433
= 120 20
imp 9435 86
all 9436
imp 9437 86
= 9363 20
spec 7190 11 584
+ 227 21
= 9441 0
= 9441 16
= 0 5688
refl 3381
law 9445
subst 9444 3381 104 584 9446
subst 3408 104 3381 9447 3410
+ 0 615
+ 3381 0
+ 5688 8
= 0 9451
= 9451 0
+ 631 8
= 9454 0
+ 8 7314
spec 35 119 9291
+ 20 5847
= 9458 28
spec 8266 0 8267
refl 9364
law 9461
subst 9459 120 7314 9460 9462
+ 20 3365
= 3312 9464
spec 9322 119 9323
spec 9465 0 9466
subst 9455 9364 9456 9463 9467
subst 9455 9456 9449 9457 9468
= 9451 16
spec 8266 8 8267
refl 9450
law 9472
subst 9470 3381 615 9471 9473
subst 9453 3307 9449 9469 9474
subst 9452 9450 9449 9475 9473
+ 119 16
+ 227 8441
= 9478 0
+ 8 5688
= 9480 11
refl 9334
law 9482
subst 9481 3381 615 9471 9483
spec 8367 0 8368
spec 8552 8 9485
subst 9479 9334 9449 9484 9486
= 9441 3365
refl 9363
law 9489
subst 9488 11 16 8781 9490
subst 9442 9477 9449 9487 9491
subst 9442 9449 9450 9476 9492
subst 9443 3381 104 9448 9493
subst 9442 105 20 8969 9494
mp 9439 9440 9495
intro 9496
mp 7192 584 9497
intro 9498
gen 9499
mp 108 584 9500
intro 9501
dne 9502
mp 9438 584 9503
intro 9504
gen 9505
mp 108 584 9506
intro 9507
dne 9508
intro 9509
intro 9510
gen 9511
gen 9512
gen 9513
mp 118 9434 9514
intro 9515
spec 98 1 584
subst 6186 8 0 584 2311
mp 6182 9517 9518
intro 9519
intro 9520
gen 9521
gen 9522
mp 103 9516 9523
intro 9524
spec 92 0 584
mp 6 9526 6870
intro 9527
gen 9528
mp 95 9525 9529
intro 9530
spec 87 1 584
mp 3 9532 1709
intro 9533
gen 9534
mp 90 9531 9535
intro 9536
* 208 8
= 9538 0
* 0 21
* 8 208
= 9541 0
+ 6872 67
+ 8945 6349
= 9544 0
+ 73 67
+ 140 6349
= 9547 5996
spec 69 0 584
spec 68 8 9549
refl 9546
law 9551
subst 9548 67 62 9550 9552
= 9544 6350
spec 68 20 9549
refl 9543
law 9556
subst 9554 6872 73 9555 9557
subst 9545 9546 80 9553 9558
* 8 105
+ 8945 62
= 9560 9561
spec 77 0 584
spec 76 20 9563
spec 9562 8 9564
subst 9542 9543 80 9559 9565
* 208 0
* 0 208
= 9567 9568
spec 69 21 584
spec 9569 0 9570
subst 9539 9540 80 9566 9571
gen 9572
gen 9573
gen 9574
mp 84 9537 9575
intro 9576
* 20 8752
* 20 176
+ 72 9579
= 9578 9580
imp 75 9581
all 9582
* 8 2
* 8 1
+ 62 9585
= 9584 9586
ind 75
* 20 2309
= 9589 0
= 72 0
+ 62 1
+ 72 1
= 9593 282
* 20 1
= 0 9595
mul0 8
law 9597
refl 9585
law 9599
subst 9596 9585 1 9598 9600
refl 9592
law 9602
subst 9594 1 9585 9601 9603
= 0 9593
add0 62
law 9606
subst 9605 9592 62 9607 9603
subst 9591 9592 9586 9604 9608
= 9589 73
refl 9584
law 9611
subst 9610 2 0 1709 9612
subst 9590 62 9586 9609 9613
mp 9587 9588 9614
* 104 8766
= 9616 0
* 20 12
s 21
* 104 9619
= 9620 0
+ 71 20
* 104 21
+ 9623 104
= 9624 0
+ 74 20
+ 403 140
+ 9627 104
= 9628 0
+ 73 20
+ 72 9630
+ 140 104
+ 403 9632
= 9633 404
= 0 6008
mulS 20 0
law 9636
refl 9579
law 9638
subst 9635 9579 9630 9637 9639
refl 9631
law 9641
subst 9634 9630 9579 9640 9642
+ 9627 0
+ 403 5996
= 9644 9645
+ 6927 0
+ 371 11
= 9647 9648
all 9649
spec 26 72 584
spec 9650 73 9651
spec 9646 20 9652
subst 9629 9631 9580 9643 9653
= 9624 665
refl 9622
law 9656
subst 9655 71 74 584 9657
subst 9625 9626 9580 9654 9658
mulS 20 11
law 9660
subst 9621 9622 9580 9659 9661
= 9616 303
addS 8 0
law 9664
refl 9578
law 9666
subst 9663 8752 12 9665 9667
subst 9617 9618 9580 9662 9668
intro 9669
gen 9670
mp 9583 9615 9671
gen 9672
gen 9673
mp 78 9577 9674
intro 9675
* 176 8
= 471 9677
imp 68 9678
all 9679
* 0 1
= 9681 51
ind 68
= 9585 0
= 0 687
refl 51
law 9686
subst 9685 51 1 1852 9687
mul0 0
law 9689
subst 9684 1 51 9688 9690
mp 9682 9683 9691
= 456 0
+ 62 8
+ 72 20
= 9695 0
+ 67 8
* 9 20
= 0 9698
spec 65 0 584
spec 64 8 9700
refl 9677
law 9702
subst 9699 9677 9697 9701 9703
= 9695 45
refl 9694
law 9706
subst 9705 62 67 584 9707
subst 9696 9697 9677 9704 9708
mulS 8 0
law 9710
subst 9693 9694 9677 9709 9711
intro 9712
gen 9713
mp 9680 9692 9714
gen 9715
mp 70 9676 9716
intro 9717
* 9 176
+ 471 176
= 9719 9720
imp 64 9721
all 9722
+ 9681 1
= 8026 9724
ind 64
= 8030 0
+ 9585 1
= 0 9728
add0 9681
law 9730
refl 9724
law 9732
subst 9729 9724 9681 9731 9733
= 0 9585
refl 9681
law 9736
subst 9735 9681 1 9690 9737
subst 2606 9681 9724 9734 9738
subst 9727 1 9724 9739 8034
mp 9725 9726 9740
* 151 9
= 9742 0
+ 7217 151
= 9744 0
+ 63 9
+ 72 8
+ 9747 151
= 9748 0
+ 63 8
s 9750
+ 9747 20
s 9752
= 9753 0
+ 9694 0
s 9755
+ 9695 8
s 9757
= 9758 0
+ 9694 176
+ 9695 9
= 9761 8754
= 0 456
subst 9763 471 9694 9711 5985
refl 9760
law 9765
subst 9762 9694 471 9764 9766
= 0 9761
addS 9694 0
law 9769
subst 9768 9760 9756 9770 9766
subst 9759 9760 9720 9767 9771
= 9753 176
+ 9747 0
+ 282 8
= 9774 9775
+ 6347 0
+ 404 8
= 9777 9778
all 9779
spec 32 62 584
spec 9780 0 9781
spec 9776 8 9782
refl 9751
law 9784
subst 9773 9750 9755 9783 9785
subst 9754 9756 9720 9772 9786
addS 63 8
law 9788
subst 9749 9751 9720 9787 9789
= 9744 8758
subst 9791 61 63 584 8162
subst 9745 9746 9720 9790 9792
mulS 9 0
law 9794
subst 9743 8160 9720 9793 9795
intro 9796
gen 9797
mp 9723 9741 9798
gen 9799
mp 66 9718 9800
intro 9801
imp 59 474
all 9803
* 54 1
= 9805 1
ind 59
mul0 54
law 9808
mp 9806 9807 9809
= 6154 0
s 1051
s 6135
= 9813 0
s 58
s 484
= 9816 176
refl 9815
law 9818
subst 9817 58 0 584 9819
= 9813 176
add0 58
law 9822
refl 9812
law 9824
subst 9821 1051 58 9823 9825
subst 9814 9815 176 9820 9826
addS 58 1
law 9828
subst 9811 9812 176 9827 9829
mulS 54 0
law 9831
subst 5918 1054 176 9830 9832
intro 9833
gen 9834
mp 9804 9810 9835
mp 60 9802 9836
intro 9837
* 8 54
= 9839 0
+ 9681 0
+ 9585 8
= 9842 0
= 9842 16
refl 9841
law 9845
subst 9844 9681 1 9690 9846
subst 9843 5 0 6870 9847
mulS 0 1
law 9849
subst 9840 9841 0 9848 9850
gen 9851
mp 57 9838 9852
intro 9853
* 1 176
= 9855 1
imp 52 9856
all 9857
* 1 1
= 9859 1
ind 52
mul0 1
law 9862
mp 9860 9861 9863
* 1 9
= 9865 0
+ 687 1
= 9867 0
add0 51
law 9869
subst 9868 51 1 584 9870
mulS 1 0
law 9872
subst 9866 1381 1 9871 9873
intro 9874
gen 9875
mp 9858 9864 9876
mp 53 9854 9877
intro 9878
= 105 28
= 104 20
imp 9880 9881
= 120 11
imp 9883 537
all 9884
spec 43 20 584
spec 9885 8 9886
spec 9882 0 9887
= 127 0
= 8841 0
spec 17 8 5922
subst 9890 16 11 9891 584
subst 9889 45 11 9892 8882
mp 39 9888 9893
intro 9894
gen 9895
gen 9896
gen 9897
mp 50 9879 9898
intro 9899
+ 20 176
= 9901 8752
imp 9902 40
imp 41 9903
all 9904
= 2309 2
imp 9906 96
ind 41
subst 6186 2 0 1709 584
subst 207 2309 0 9909 8773
intro 9910
mp 9907 9908 9911
= 8837 12
inj 28 11
law 9914
+ 104 9
= 9916 0
subst 9917 8752 12 9665 584
= 0 9916
addS 20 0
law 9920
refl 9901
law 9922
subst 9919 9901 8837 9921 9923
subst 8839 9901 12 9918 9924
mp 9913 9915 9925
mp 39 584 9926
intro 9927
intro 9928
gen 9929
mp 9905 9912 9930
gen 9931
gen 9932
mp 44 9900 9933
intro 9934
+ 104 21
= 9936 0
= 3317 0
+ 8441 0
+ 8442 0
+ 20 105
= 9940 9941
spec 9322 20 9323
spec 9942 0 9943
= 3317 16
spec 6471 8 6472
refl 22
law 9947
subst 9945 21 8441 9946 9948
subst 9938 9939 34 9944 9949
= 0 3317
+ 104 28
= 3380 9952
= 9450 9363
all 9954
spec 26 20 584
spec 9955 8 9956
spec 9953 0 9957
subst 9951 22 23 9958 9948
subst 9937 22 34 9950 9959
gen 9960
gen 9961
gen 9962
mp 38 9935 9963
intro 9964
+ 20 16
+ 127 20
= 0 9967
spec 9955 0 9956
spec 9321 8 9969
refl 29
law 9971
subst 9968 29 9966 9970 9972
= 9936 105
refl 23
law 9975
subst 9974 11 16 8781 9976
subst 9937 9966 29 9973 9977
subst 9938 23 29 9978 9958
gen 9979
gen 9980
gen 9981
mp 33 9965 9982
intro 9983
+ 21 176
+ 20 8752
= 9985 9986
imp 24 9987
all 9988
+ 11 1
+ 8 2
= 9990 9991
ind 24
+ 21 1
= 9994 0
= 21 28
= 0 2309
refl 2
law 9998
subst 9997 2 0 1709 9999
refl 11
law 10001
subst 9996 0 2 10000 10002
add0 11
law 10004
subst 9995 11 9991 10003 10005
mp 9992 9993 10006
+ 208 9
= 10008 0
s 22
s 3317
= 10011 0
s 23
s 9936
= 10014 0
+ 20 12
+ 104 9619
= 10017 105
= 0 8766
subst 10019 8752 12 9665 8811
refl 10016
law 10021
subst 10018 12 8752 10020 10022
= 0 10017
addS 20 11
law 10025
subst 10024 10016 10013 10026 10022
subst 10015 10016 9986 10023 10027
= 10011 176
refl 10010
law 10030
subst 10029 22 23 584 10031
subst 10012 10013 9986 10028 10032
addS 21 0
law 10034
subst 10009 10010 9986 10033 10035
intro 10036
gen 10037
mp 9989 10007 10038
gen 10039
gen 10040
mp 27 9984 10041
intro 10042
+ 176 8
= 8752 10044
imp 17 10045
all 10046
= 2 5
ind 17
= 0 2303
refl 5
law 10051
subst 10050 5 0 6870 10052
subst 6182 0 5 10053 1709
mp 10048 10049 10054
= 9619 0
s 16
= 0 3503
spec 14 0 584
spec 13 8 10059
refl 10044
law 10061
subst 10058 10044 10057 10060 10062
= 9619 176
refl 12
law 10065
subst 10064 11 16 584 10066
subst 10056 10057 10044 10063 10067
subst 8767 12 10044 10068 9665
intro 10069
gen 10070
mp 10047 10055 10071
gen 10072
mp 19 10043 10073
intro 10074
+ 9 176
s 8752
= 10076 10077
imp 13 10078
all 10079
+ 176 1
= 10081 5927
ind 13
+ 9 1
= 10084 0
subst 8708 0 2 10000 5941
add0 176
law 10087
subst 10085 176 5927 10086 10088
mp 10082 10083 10089
+ 151 9
= 10091 0
s 10
s 8768
= 10094 0
s 12
s 9619
= 10097 176
refl 10096
law 10099
subst 10098 12 8752 10020 10100
= 10094 176
refl 10093
law 10103
subst 10102 10 12 584 10104
subst 10095 10096 10077 10101 10105
addS 9 0
law 10107
subst 10092 10093 10077 10106 10108
intro 10109
gen 10110
mp 10080 10090 10111
gen 10112
mp 15 10075 10113
intro 10114
+ 1 176
= 10116 176
imp 6 10117
all 10118
ind 6
mp 902 10120 1715
+ 1 9
= 10122 0
s 5
s 2303
= 10125 176
refl 10124
law 10127
subst 10126 5 0 584 10128
addS 1 0
law 10130
subst 10123 10124 176 10129 10131
intro 10132
gen 10133
mp 10119 10121 10134
mp 7 10115 10135
intro 10136
gen 1709
mp 4 10137 10138"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 16
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 9 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n1 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → ((((n1 * n2) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((n1 = (Nat.succ 0)) → (n2 = n0)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n1 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (((n1 * n2) + n3) = n0))))) → ((n1 = (Nat.succ 0)) → (n2 = n0)))))) :=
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
