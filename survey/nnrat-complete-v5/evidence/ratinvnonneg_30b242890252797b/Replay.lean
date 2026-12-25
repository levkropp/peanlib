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
v n1
* 0 1
s 0
* 0 3
+ 2 4
v n0
+ 5 6
v n2
* 8 3
+ 2 9
= 7 10
bot
imp 11 12
all 13
imp 14 12
all 15
all 16"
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
* 0 1
= 51 1
all 52
* 1 0
= 54 1
all 55
s 1
* 0 57
= 58 0
all 59
* 57 0
= 61 0
all 62
* 9 0
* 8 0
+ 65 0
= 64 66
all 67
all 68
* 0 8
= 65 70
all 71
all 72
* 20 11
* 20 8
* 20 0
+ 75 76
= 74 77
all 78
all 79
all 80
* 21 0
+ 76 65
= 82 83
all 84
all 85
all 86
* 75 0
* 20 65
= 88 89
all 90
all 91
all 92
= 5 8
bot
imp 94 95
all 96
imp 97 95
all 98
= 8 0
= 28 8
imp 101 95
all 102
imp 103 95
imp 100 104
all 105
all 106
v n3
+ 108 0
= 109 20
imp 110 95
all 111
imp 112 95
= 109 8
imp 114 95
all 115
imp 116 95
imp 104 117
imp 113 118
all 119
all 120
all 121
s 20
+ 123 0
= 124 9
imp 125 95
all 126
imp 127 95
imp 104 128
all 129
all 130
= 10 8
imp 132 95
all 133
imp 134 95
imp 135 95
all 136
= 0 1
imp 138 95
s 0
= 8 140
imp 141 95
all 142
imp 143 95
imp 139 144
all 145
imp 104 95
= 11 20
imp 148 95
all 149
imp 150 95
imp 147 151
all 152
all 153
imp 100 95
= 124 8
imp 156 95
all 157
imp 158 95
imp 155 159
imp 104 160
all 161
all 162
= 10 20
imp 164 95
all 165
imp 166 95
imp 147 167
all 168
all 169
imp 159 95
imp 171 151
all 172
all 173
= 108 8
= 20 0
+ 108 20
= 177 11
imp 176 178
imp 175 179
all 180
all 181
all 182
all 183
+ 57 0
= 140 185
all 186
* 1 20
+ 188 0
= 8 189
imp 100 190
all 191
all 192
all 193
* 108 20
= 195 65
imp 176 196
imp 175 197
all 198
all 199
all 200
all 201
v n5
v n4
* 203 204
= 205 20
* 203 108
= 207 8
* 204 0
+ 209 108
* 203 210
+ 76 8
= 211 212
imp 208 213
imp 206 214
all 215
all 216
all 217
all 218
all 219
all 220
v n6
+ 222 203
= 223 20
+ 204 108
= 225 8
* 222 0
+ 227 204
* 203 0
+ 229 108
+ 228 230
= 231 212
imp 226 232
imp 224 233
all 234
all 235
all 236
all 237
all 238
all 239
all 240
* 1 8
* 20 57
+ 242 243
s 244
+ 245 0
* 1 57
+ 242 247
= 246 248
imp 249 95
all 250
imp 251 95
imp 252 95
* 108 57
+ 188 254
s 255
+ 256 0
= 257 8
imp 258 95
all 259
imp 260 95
imp 261 95
= 11 255
imp 263 95
all 264
imp 265 95
imp 262 266
+ 54 247
* 8 57
+ 54 269
hyp
spec 173 270 271
spec 267 268 272
s 248
+ 274 0
= 275 248
imp 276 95
all 277
imp 278 95
spec 136 268 271
= 275 245
imp 281 95
all 282
imp 283 95
+ 188 247
s 285
+ 286 0
= 287 256
imp 288 95
all 289
imp 290 95
= 287 8
imp 292 95
all 293
imp 294 95
imp 261 295
imp 291 296
* 1 108
+ 298 247
s 299
+ 300 0
= 301 20
imp 302 95
all 303
imp 304 95
= 301 8
imp 306 95
all 307
imp 308 95
imp 104 309
imp 305 310
all 311
s 270
s 268
spec 121 314 271
spec 312 313 315
spec 297 268 316
+ 314 8
= 318 313
spec 282 8 271
+ 274 20
= 321 0
* 57 8
+ 323 57
+ 54 324
= 0 245
= 245 0
+ 57 270
+ 57 244
= 329 0
+ 242 57
+ 54 331
+ 323 1
+ 54 333
+ 332 334
+ 331 333
= 336 324
+ 1 1
= 338 1
+ 188 57
* 57 20
+ 341 1
+ 340 342
+ 341 57
= 343 344
+ 54 340
+ 54 342
+ 346 347
+ 54 344
= 348 349
imp 345 350
imp 339 351
+ 298 57
* 57 108
+ 354 1
+ 353 355
= 356 8
+ 54 353
+ 54 355
+ 358 359
+ 54 8
= 360 361
imp 357 362
imp 339 363
all 364
= 338 20
* 1 204
+ 367 57
* 57 204
+ 369 1
+ 368 370
= 371 8
+ 54 368
+ 54 370
+ 373 374
= 375 212
imp 372 376
imp 366 377
all 378
all 379
* 1 203
+ 381 57
+ 382 108
= 383 8
+ 54 382
+ 54 108
+ 385 386
= 387 212
imp 384 388
imp 366 389
all 390
all 391
all 392
+ 54 204
+ 394 386
= 395 212
imp 226 396
imp 366 397
all 398
all 399
all 400
all 401
+ 1 203
= 403 20
+ 394 230
= 405 212
imp 226 406
imp 404 407
all 408
all 409
all 410
all 411
all 412
spec 240 1 271
spec 413 1 414
spec 402 331 415
spec 393 333 416
spec 380 1 417
spec 365 324 418
spec 352 0 419
spec 3 1 271
mp 339 420 421
+ 57 1
= 423 57
+ 1 57
= 425 57
+ 54 57
+ 61 1
+ 427 428
+ 61 57
= 429 430
imp 424 431
imp 426 432
= 423 8
+ 61 8
= 429 435
imp 434 436
imp 426 437
all 438
= 425 20
= 429 212
imp 434 441
imp 440 442
all 443
all 444
+ 57 108
= 446 8
+ 61 108
+ 427 448
= 449 212
imp 447 450
imp 440 451
all 452
all 453
all 454
+ 394 448
= 456 212
imp 226 457
imp 440 458
all 459
all 460
all 461
all 462
spec 413 57 414
spec 463 57 464
spec 455 1 465
spec 445 57 466
spec 439 57 467
spec 433 8 468
spec 6 57 271
mp 426 469 470
spec 3 57 271
mp 424 471 472
mp 337 422 473
= 270 334
= 57 332
+ 242 340
= 57 477
= 244 0
+ 477 0
= 329 480
imp 479 481
imp 478 482
= 57 8
= 255 0
+ 57 255
= 486 11
imp 485 487
imp 484 488
all 489
+ 57 20
= 491 11
imp 176 492
imp 484 493
all 494
all 495
spec 183 57 271
spec 496 270 497
spec 490 332 498
spec 483 334 499
= 57 331
= 57 0
+ 242 0
= 57 503
imp 502 504
spec 193 0 271
spec 192 57 506
spec 505 331 507
= 57 57
= 57 189
imp 502 510
+ 298 0
= 8 512
imp 100 513
all 514
spec 193 8 271
spec 515 57 516
spec 511 57 517
refl 57
law 519
mp 509 518 520
mp 501 508 521
mp 476 500 522
+ 242 1
+ 54 524
+ 525 334
+ 524 333
= 527 333
+ 188 1
+ 529 342
= 530 342
+ 54 529
+ 532 347
= 533 347
imp 531 534
imp 339 535
+ 298 1
+ 537 355
= 538 8
+ 54 537
+ 540 359
= 541 361
imp 539 542
imp 339 543
all 544
+ 367 1
+ 546 370
= 547 8
+ 54 546
+ 549 374
= 550 212
imp 548 551
imp 366 552
all 553
all 554
+ 381 1
+ 556 108
= 557 8
+ 54 556
+ 559 386
= 560 212
imp 558 561
imp 366 562
all 563
all 564
all 565
spec 402 524 415
spec 566 333 567
spec 555 1 568
spec 545 333 569
spec 536 0 570
mp 339 571 421
+ 54 1
+ 573 428
= 574 428
imp 339 575
imp 426 576
= 338 8
= 574 435
imp 578 579
imp 426 580
all 581
= 574 212
imp 578 583
imp 440 584
all 585
all 586
+ 1 108
= 588 8
+ 573 448
= 590 212
imp 589 591
imp 440 592
all 593
all 594
all 595
spec 463 1 464
spec 596 1 597
spec 587 57 598
spec 582 1 599
spec 577 8 600
mp 426 601 470
mp 339 602 421
mp 528 572 603
= 269 334
= 54 525
+ 242 529
= 242 607
= 243 0
+ 607 0
= 244 610
imp 609 611
imp 608 612
= 188 8
= 254 0
= 255 11
imp 615 616
imp 614 617
all 618
= 298 8
+ 298 20
= 621 11
imp 176 622
imp 620 623
all 624
all 625
spec 183 54 271
spec 626 269 627
spec 619 525 628
spec 613 334 629
= 242 0
+ 61 524
* 1 632
* 1 524
= 634 524
= 247 1
* 1 529
= 637 529
+ 61 529
* 1 639
= 640 532
imp 638 641
imp 636 642
* 1 537
= 644 8
+ 61 537
* 1 646
= 647 361
imp 645 648
imp 636 649
all 650
= 247 20
* 1 546
= 653 8
+ 61 546
* 1 655
= 656 212
imp 654 657
imp 652 658
all 659
all 660
* 1 448
= 662 212
imp 620 663
imp 652 664
all 665
all 666
all 667
= 367 20
* 1 210
= 670 212
imp 620 671
imp 669 672
all 673
all 674
all 675
all 676
spec 220 1 271
spec 677 57 678
spec 668 524 679
spec 661 1 680
spec 651 524 681
spec 643 0 682
spec 55 57 271
mp 636 683 684
* 1 1
= 686 1
* 1 573
= 688 573
imp 687 689
imp 687 690
= 686 8
= 688 361
imp 692 693
imp 687 694
all 695
= 686 20
= 688 212
imp 692 698
imp 697 699
all 700
all 701
* 1 386
= 703 212
imp 620 704
imp 697 705
all 706
all 707
all 708
spec 677 1 678
spec 709 1 710
spec 702 1 711
spec 696 1 712
spec 691 8 713
spec 52 1 271
mp 687 714 715
mp 687 716 715
mp 635 685 717
= 0 632
= 1 1
= 242 54
imp 100 721
imp 720 722
= 1 8
= 188 65
imp 176 725
imp 724 726
all 727
all 728
spec 201 1 271
spec 729 0 730
spec 728 1 731
spec 723 632 732
refl 1
law 734
mp 720 733 735
+ 323 529
= 0 737
= 737 0
add0 0
law 740
+ 0 524
+ 8 529
= 743 11
= 529 0
add0 1
law 746
= 529 2
spec 55 8 271
refl 524
law 750
subst 748 242 1 749 751
subst 745 338 1 747 752
refl 742
law 754
subst 744 524 1 753 755
+ 0 529
= 737 757
spec 62 0 271
refl 632
law 760
subst 758 61 0 759 761
subst 739 742 2 756 762
subst 739 2 0 741 763
subst 738 632 0 764 761
mp 719 736 765
subst 631 633 525 718 766
mp 606 630 767
= 341 0
* 57 334
* 57 333
= 771 333
* 57 1
= 773 1
* 57 342
= 775 342
* 57 347
= 777 347
imp 776 778
imp 774 779
* 57 355
= 781 8
* 57 359
= 783 361
imp 782 784
imp 774 785
all 786
= 773 20
* 57 370
= 789 8
* 57 374
= 791 212
imp 790 792
imp 788 793
all 794
all 795
= 354 8
* 57 386
= 798 212
imp 797 799
imp 788 800
all 801
all 802
all 803
= 369 20
* 57 210
= 806 212
imp 797 807
imp 805 808
all 809
all 810
all 811
all 812
spec 220 57 271
spec 813 1 814
spec 804 333 815
spec 796 1 816
spec 787 333 817
spec 780 0 818
spec 52 57 271
mp 774 819 820
* 57 57
= 822 57
* 57 428
= 824 428
imp 774 825
imp 823 826
= 773 8
= 824 435
imp 828 829
imp 823 830
all 831
= 822 20
= 824 212
imp 828 834
imp 833 835
all 836
all 837
* 57 448
= 839 212
imp 797 840
imp 833 841
all 842
all 843
all 844
spec 813 57 814
spec 845 1 846
spec 838 57 847
spec 832 1 848
spec 827 8 849
spec 59 57 271
mp 823 850 851
mp 774 852 820
mp 772 821 853
= 8 334
= 341 61
imp 176 856
imp 509 857
= 108 0
= 354 65
imp 859 860
imp 484 861
all 862
= 341 65
imp 176 864
imp 484 865
all 866
all 867
spec 201 57 271
spec 868 8 869
spec 863 57 870
spec 858 334 871
mp 509 872 520
+ 242 342
= 0 874
= 874 0
+ 1 8
spec 6 8 271
+ 1 333
+ 1 342
= 880 5
= 342 0
+ 8 1
add0 8
law 884
= 342 2
spec 62 8 271
refl 333
law 888
subst 886 323 8 887 889
subst 882 883 8 885 890
refl 879
law 892
subst 881 333 8 891 893
+ 0 342
= 874 895
spec 55 0 271
refl 334
law 898
subst 896 54 1 897 899
subst 876 879 877 894 900
subst 876 877 8 878 901
subst 875 334 8 902 899
mp 855 873 903
subst 769 770 334 854 904
* 0 20
= 76 906
spec 72 8 271
spec 907 57 908
subst 609 323 334 905 909
mp 605 768 910
subst 479 526 334 604 911
mp 475 523 912
subst 330 335 325 474 913
spec 186 270 271
subst 327 328 325 914 915
refl 313
law 917
subst 326 313 325 916 918
= 314 332
= 274 477
= 321 480
imp 176 922
imp 921 923
= 286 8
+ 286 108
= 926 11
imp 859 927
imp 925 928
all 929
= 300 8
+ 300 20
= 932 11
imp 176 933
imp 931 934
all 935
all 936
spec 183 314 271
spec 937 8 938
spec 930 332 939
spec 924 334 940
= 274 0
+ 57 268
+ 57 248
= 944 0
+ 332 525
+ 331 524
= 947 331
+ 340 529
= 949 340
+ 346 532
= 951 346
imp 950 952
imp 339 953
+ 353 537
= 955 8
+ 358 540
= 957 361
imp 956 958
imp 339 959
all 960
+ 368 546
= 962 8
+ 373 549
= 964 212
imp 963 965
imp 366 966
all 967
all 968
spec 393 524 416
spec 969 1 970
spec 961 331 971
spec 954 0 972
mp 339 973 421
+ 427 573
= 975 427
imp 424 976
imp 339 977
= 975 361
imp 434 979
imp 339 980
all 981
= 975 212
imp 434 983
imp 366 984
all 985
all 986
+ 427 386
= 988 212
imp 447 989
imp 366 990
all 991
all 992
all 993
spec 402 57 415
spec 994 1 995
spec 987 1 996
spec 982 57 997
spec 978 8 998
mp 339 999 421
mp 424 1000 472
mp 948 974 1001
= 268 525
= 248 0
= 944 480
imp 1004 1005
imp 478 1006
= 285 0
+ 57 285
= 1009 11
imp 1008 1010
imp 484 1011
all 1012
spec 496 268 497
spec 1013 332 1014
spec 1007 525 1015
mp 476 1016 522
+ 525 525
+ 524 524
= 1019 524
+ 529 529
= 1021 529
+ 532 532
= 1023 532
imp 1022 1024
imp 339 1025
+ 537 537
= 1027 8
+ 540 540
= 1029 361
imp 1028 1030
imp 339 1031
all 1032
+ 546 546
= 1034 8
+ 549 549
= 1036 212
imp 1035 1037
imp 366 1038
all 1039
all 1040
spec 566 524 567
spec 1041 1 1042
spec 1033 524 1043
spec 1026 0 1044
mp 339 1045 421
+ 573 573
= 1047 573
imp 339 1048
imp 339 1049
= 1047 361
imp 578 1051
imp 339 1052
all 1053
= 1047 212
imp 578 1055
imp 366 1056
all 1057
all 1058
+ 573 386
= 1060 212
imp 589 1061
imp 366 1062
all 1063
all 1064
all 1065
spec 402 1 415
spec 1066 1 1067
spec 1059 1 1068
spec 1054 1 1069
spec 1050 8 1070
mp 339 1071 421
mp 339 1072 421
mp 1020 1046 1073
= 247 525
= 247 0
= 248 610
imp 1076 1077
imp 608 1078
= 285 11
imp 1076 1080
imp 614 1081
all 1082
spec 626 247 627
spec 1083 525 1084
spec 1079 525 1085
mp 606 1086 767
* 1 332
* 1 331
= 1089 524
* 1 340
= 1091 529
* 1 346
= 1093 532
imp 1092 1094
imp 687 1095
* 1 353
= 1097 8
* 1 358
= 1099 361
imp 1098 1100
imp 687 1101
all 1102
* 1 368
= 1104 8
* 1 373
= 1106 212
imp 1105 1107
imp 697 1108
all 1109
all 1110
spec 709 331 710
spec 1111 1 1112
spec 1103 524 1113
spec 1096 0 1114
mp 687 1115 715
* 1 427
= 1117 573
imp 636 1118
imp 687 1119
= 247 8
= 1117 361
imp 1121 1122
imp 687 1123
all 1124
= 1117 212
imp 1121 1126
imp 697 1127
all 1128
all 1129
spec 709 57 710
spec 1130 1 1131
spec 1125 1 1132
spec 1120 8 1133
mp 687 1134 715
mp 636 1135 684
mp 1090 1116 1136
= 247 54
imp 502 1138
imp 720 1139
= 247 65
imp 502 1141
imp 724 1142
all 1143
spec 729 57 730
spec 1144 1 1145
spec 1140 332 1146
mp 720 1147 735
mp 476 1148 522
subst 1076 1088 525 1137 1149
mp 1075 1087 1150
subst 1004 1018 525 1074 1151
mp 1003 1017 1152
subst 945 946 332 1002 1153
spec 186 268 271
subst 942 943 332 1154 1155
mp 920 941 1156
mp 855 1157 903
subst 322 335 325 474 1158
subst 322 325 313 919 1159
mp 319 320 1160
intro 1161
mp 284 317 1162
mp 252 1163 271
mp 279 280 1164
intro 1165
mp 253 273 1166
gen 1167
gen 1168
intro 1169
v n7
* 1171 8
+ 1172 203
* 222 8
+ 1174 204
+ 1173 1175
= 1176 0
* 223 0
+ 1178 225
+ 1171 222
* 1180 8
+ 203 204
+ 1181 1182
= 1183 0
+ 76 225
* 108 8
+ 1186 1182
+ 1186 0
= 1187 1188
refl 1185
law 1190
subst 1189 225 8 271 1191
+ 70 1182
= 1183 1193
refl 1179
law 1195
subst 1194 223 20 271 1196
subst 1184 1185 212 1192 1197
* 0 203
* 0 222
+ 108 204
+ 1200 1201
+ 1199 1202
= 0 1183
+ 1199 1200
+ 1205 1201
* 8 222
* 8 1171
+ 1207 1208
+ 1209 0
+ 1208 0
+ 1207 1211
= 1210 1212
* 20 1171
+ 1214 8
+ 1215 0
+ 1214 11
= 1216 1217
all 1218
spec 26 1199 271
spec 1219 1200 1220
spec 1213 1201 1221
+ 1205 225
+ 1209 1182
= 1224 1210
+ 203 0
+ 0 203
= 1226 1227
spec 18 204 271
spec 1228 108 1229
refl 1223
law 1231
subst 1225 225 1201 1230 1232
+ 0 1182
= 1183 1234
= 1181 0
+ 203 222
* 1237 0
+ 222 1171
* 1239 8
= 1240 0
+ 229 227
+ 1174 1172
= 1243 0
+ 1199 227
+ 1207 1172
+ 1207 0
= 1246 1247
* 1171 0
* 0 1171
= 1249 1250
spec 72 222 271
spec 1251 0 1252
refl 1245
law 1254
subst 1248 227 1200 1253 1255
+ 0 1172
= 1243 1257
= 227 1200
spec 72 203 271
spec 1259 0 1260
refl 1242
law 1262
subst 1258 229 1199 1261 1263
subst 1244 1245 1205 1256 1264
* 1239 0
+ 227 1249
= 1266 1267
+ 1171 8
* 1269 0
+ 1249 65
= 1270 1271
all 1272
spec 86 203 271
spec 1273 222 1274
spec 1268 0 1275
subst 1241 1242 1205 1265 1276
= 1181 70
+ 1171 0
+ 0 1171
= 1279 1280
spec 18 222 271
spec 1281 203 1282
refl 1178
law 1284
subst 1278 223 1237 1283 1285
subst 1236 1238 1205 1277 1286
subst 1235 1178 1205 1287 1196
subst 1184 1223 1206 1233 1288
subst 1184 1206 1203 1222 1289
subst 1204 1179 1203 1290 1196
+ 1200 204
+ 1199 108
+ 1292 1293
+ 1208 203
+ 1207 204
+ 1295 1296
= 1297 0
+ 1199 1201
+ 1200 1299
+ 1208 1247
= 1301 1212
v n8
* 20 1303
+ 1304 11
+ 1304 0
+ 8 1306
= 1305 1307
all 1308
spec 37 1200 271
spec 1309 1199 1310
spec 1302 1201 1311
+ 204 1293
+ 1200 1313
+ 203 1296
+ 1208 1315
= 1316 1211
= 1315 0
+ 1199 225
+ 1207 1182
= 1320 1247
refl 1319
law 1322
subst 1321 225 1201 1230 1323
+ 203 1247
+ 1207 1226
= 1325 1326
+ 222 11
+ 222 0
+ 8 1329
= 1328 1330
all 1331
spec 37 204 271
spec 1332 1199 1333
spec 1327 108 1334
subst 1318 1319 1299 1324 1335
refl 1314
law 1337
subst 1317 1313 1299 1336 1338
+ 1295 0
+ 1208 1226
= 1340 1341
+ 1304 8
+ 1343 0
= 1344 1305
all 1345
spec 26 1200 271
spec 1346 204 1347
spec 1342 1293 1348
subst 1298 1314 1300 1339 1349
subst 1298 1300 1203 1312 1350
+ 1292 230
+ 1295 1175
= 1353 1340
+ 0 204
= 1175 1355
refl 230
law 1357
subst 1356 229 1199 1261 1358
refl 1352
law 1360
subst 1354 230 1293 1359 1361
+ 0 1175
= 1176 1363
= 1173 1227
refl 228
law 1366
subst 1365 227 1200 1253 1367
refl 231
law 1369
subst 1364 228 1292 1368 1370
subst 1177 1352 1294 1362 1371
subst 1177 1294 1203 1351 1372
subst 1177 1203 1179 1291 1373
subst 1177 1179 212 1198 1374
intro 1375
intro 1376
gen 1377
gen 1378
gen 1379
gen 1380
gen 1381
gen 1382
gen 1383
mp 241 1170 1384
intro 1385
* 203 8
+ 1387 204
* 222 1388
= 1389 0
* 205 0
+ 1391 207
* 222 203
* 1393 8
* 222 204
+ 1394 1395
= 1396 0
+ 76 207
+ 1186 1395
= 1399 1188
refl 1398
law 1401
subst 1400 207 8 271 1402
+ 70 1395
= 1396 1404
refl 1392
law 1406
subst 1405 205 20 271 1407
subst 1397 1398 212 1403 1408
* 204 203
* 0 1410
* 108 203
+ 1411 1412
= 0 1396
+ 1411 207
* 203 222
* 8 1416
+ 1417 1395
+ 1417 0
= 1418 1419
spec 1259 108 1260
refl 1415
law 1422
subst 1420 207 1412 1421 1423
+ 0 1395
= 1396 1425
= 1394 0
* 1410 0
* 1416 8
= 1429 0
* 204 1199
* 203 1207
= 1432 0
* 0 204
* 1434 203
* 8 203
* 1436 0
* 8 229
= 1437 1438
spec 92 0 271
spec 91 204 1440
spec 1439 203 1441
* 209 203
* 1387 222
= 1444 1200
= 229 1199
spec 72 204 271
spec 1446 0 1447
refl 1443
law 1449
subst 1445 209 1434 1448 1450
= 0 1444
* 1387 0
* 203 65
= 1453 1454
* 1174 0
* 222 65
= 1456 1457
all 1458
spec 92 204 271
spec 1459 0 1460
spec 1455 203 1461
subst 1452 1443 1431 1462 1450
subst 1433 1443 1435 1451 1463
subst 1433 1435 1411 1442 1464
* 204 229
* 203 1174
= 1467 229
refl 1466
law 1469
subst 1468 229 1199 1261 1470
* 1416 0
* 203 227
= 1472 1473
spec 1459 203 1460
spec 1474 0 1475
subst 1430 1466 1431 1471 1476
subst 1430 1431 1411 1465 1477
= 1394 70
spec 1259 204 1260
refl 1391
law 1481
subst 1479 205 1410 1480 1482
subst 1427 1428 1411 1478 1483
subst 1426 1391 1411 1484 1407
subst 1397 1415 1413 1424 1485
subst 1414 1392 1413 1486 1407
+ 1434 108
* 203 1488
+ 1436 204
* 222 1490
= 1491 0
* 203 1434
+ 1493 207
* 222 1436
+ 1495 1395
= 1496 0
= 1496 1425
= 1495 0
* 0 205
* 8 1393
= 1501 65
refl 1500
law 1503
subst 1502 205 1410 1480 1504
* 1199 204
* 1207 0
* 8 227
= 1507 1508
spec 91 203 1440
spec 1509 204 1510
* 229 204
* 1174 203
= 1513 1199
refl 1512
law 1515
subst 1514 229 1199 1261 1516
= 0 1513
* 1172 0
* 1171 65
= 1519 1520
all 1521
spec 92 203 271
spec 1522 0 1523
spec 1458 204 1524
subst 1518 1512 1493 1525 1516
subst 1499 1512 1506 1517 1526
subst 1499 1506 1500 1511 1527
subst 1499 1500 1411 1505 1528
refl 1494
law 1530
subst 1498 1493 1411 1529 1531
subst 1497 1415 1413 1424 1532
+ 1436 0
* 222 1534
+ 1495 227
= 1535 1536
* 1171 11
+ 1172 1249
= 1538 1539
all 1540
spec 80 203 271
spec 1541 1434 1542
spec 1537 108 1543
subst 1492 1494 1413 1533 1544
= 1389 227
= 1388 1355
refl 210
law 1548
subst 1547 209 1434 1448 1549
refl 211
law 1551
subst 1546 210 1488 1550 1552
subst 1390 1489 1413 1545 1553
subst 1390 1413 1392 1487 1554
subst 1390 1392 212 1409 1555
intro 1556
intro 1557
gen 1558
gen 1559
gen 1560
gen 1561
gen 1562
gen 1563
mp 221 1386 1564
intro 1565
* 204 108
= 1567 0
* 8 20
* 20 108
= 1570 76
refl 1569
law 1572
subst 1571 20 0 271 1573
* 0 108
= 1567 1575
refl 195
law 1577
subst 1576 108 8 271 1578
subst 1568 1569 65 1574 1579
intro 1580
intro 1581
gen 1582
gen 1583
gen 1584
gen 1585
mp 202 1566 1586
intro 1587
+ 298 8
= 0 1589
= 1589 0
spec 6 0 271
= 1589 16
spec 55 20 271
refl 189
law 1595
subst 1593 188 1 1594 1596
subst 1591 5 0 1592 1597
subst 1590 189 0 1598 1596
subst 176 0 189 1599 271
intro 1600
gen 1601
gen 1602
gen 1603
mp 194 1588 1604
intro 1605
= 9 0
+ 0 57
spec 18 0 271
spec 17 57 1609
+ 8 57
= 0 1611
= 1611 0
s 2
s 883
= 1615 140
refl 1614
law 1617
subst 1616 2 0 741 1618
addS 0 1
law 1620
subst 1613 1614 140 1619 1621
refl 1608
law 1623
subst 1612 1608 140 1622 1624
subst 1607 1608 185 1610 1625
gen 1626
mp 187 1606 1627
intro 1628
= 225 0
+ 8 20
+ 20 108
= 1632 28
refl 1631
law 1634
subst 1633 20 0 271 1635
+ 0 108
= 225 1637
refl 177
law 1639
subst 1638 108 8 271 1640
subst 1630 1631 11 1636 1641
intro 1642
intro 1643
gen 1644
gen 1645
gen 1646
gen 1647
mp 184 1629 1648
intro 1649
imp 151 95
spec 169 0 271
spec 168 8 1652
mp 1651 1653 271
mp 159 271 1654
intro 1655
dne 1656
intro 1657
gen 1658
gen 1659
mp 174 1650 1660
intro 1661
= 0 8
imp 1663 95
spec 162 0 271
spec 161 8 1665
imp 117 95
= 11 108
imp 1668 95
all 1669
imp 1670 95
imp 1667 1671
spec 153 8 271
spec 1672 0 1673
mp 147 1674 271
mp 151 1666 1675
imp 176 117
spec 106 8 271
spec 1677 0 1678
refl 0
law 1680
subst 1663 0 8 271 1681
mp 100 1679 1682
mp 104 271 1683
intro 1684
mp 1664 1676 1685
intro 1686
gen 1687
gen 1688
mp 170 1662 1689
intro 1690
s 108
+ 1692 0
= 1693 20
imp 1694 95
all 1695
imp 1696 95
spec 145 0 271
mp 139 1698 271
s 204
+ 1700 0
= 1701 108
imp 1702 95
all 1703
imp 1704 95
spec 1703 0 271
+ 1700 8
= 1707 0
+ 108 8
= 0 108
+ 204 20
= 0 1711
refl 1709
law 1713
subst 1712 1709 20 271 1714
refl 20
law 1716
subst 1710 20 1709 1715 1717
+ 204 0
= 1707 1719
= 0 20
refl 8
law 1722
subst 1721 8 140 271 1723
+ 57 1637
+ 108 140
+ 204 9
= 0 1727
= 1727 0
+ 108 185
+ 57 8
+ 204 1731
= 1732 0
+ 57 109
+ 204 8
+ 57 1735
= 1736 185
= 1719 1355
spec 18 108 271
spec 1738 0 1739
refl 1734
law 1741
subst 1737 109 1637 1740 1742
+ 204 185
+ 57 1719
= 1744 1745
+ 203 11
+ 8 1226
= 1747 1748
all 1749
spec 37 108 271
spec 1750 57 1751
spec 1746 0 1752
subst 1733 1734 1725 1743 1753
= 1727 1719
refl 1726
law 1756
subst 1755 140 185 1626 1757
subst 1729 1730 1725 1754 1758
subst 1728 1726 1725 1759 1757
+ 446 0
+ 57 204
+ 1762 8
= 1763 0
+ 1762 0
= 1765 1745
+ 1731 0
+ 57 11
= 1767 1768
all 1769
spec 26 57 271
spec 1770 108 1771
spec 1766 0 1772
subst 1764 1734 1725 1743 1773
= 1707 16
= 1700 0
+ 108 57
spec 1738 57 1739
+ 204 57
= 0 1779
= 1779 0
+ 108 1
s 1782
+ 204 1
s 1784
= 1785 140
add0 108
law 1787
refl 1783
law 1789
subst 1786 1782 108 1788 1790
addS 108 1
law 1792
subst 1781 1783 1692 1791 1793
refl 1777
law 1795
subst 1780 1777 1692 1794 1796
subst 1776 1777 446 1778 1797
refl 1693
law 1799
subst 1775 1692 446 1798 1800
subst 1708 1761 1725 1774 1801
subst 1708 1725 1726 1760 1802
subst 1720 140 8 1724 1803
subst 1708 1709 20 1718 1804
mp 1694 1706 1805
intro 1806
mp 1705 271 1807
intro 1808
gen 1809
mp 143 1699 1810
intro 1811
dne 1812
mp 1697 271 1813
intro 1814
= 108 109
subst 1663 0 1 271 1681
= 0 1782
+ 20 1
add0 20
law 1820
refl 1819
law 1822
subst 1818 1819 20 1821 1823
subst 1816 1 0 1817 1824
subst 859 28 8 271 1825
mp 40 271 1826
intro 1827
dne 1828
mp 1697 271 1829
intro 1830
mp 139 1815 1831
intro 1832
dne 1833
mp 1697 271 1834
intro 1835
gen 1836
mp 103 271 1837
intro 1838
dne 1839
intro 1840
intro 1841
gen 1842
gen 1843
mp 163 1691 1844
intro 1845
= 11 123
imp 1847 95
all 1848
imp 1849 95
imp 171 1850
all 1851
imp 153 1852
all 1853
imp 98 95
= 11 1
imp 1856 95
all 1857
imp 1858 95
imp 1855 1859
all 1860
ind 153
spec 98 0 271
mp 98 271 1863
intro 1864
dne 1865
intro 1866
gen 1867
mp 1861 1862 1868
= 28 1692
imp 1870 95
all 1871
imp 1872 95
= 11 1700
imp 1874 95
all 1875
imp 1876 95
spec 130 0 271
spec 129 20 1878
= 1719 8
imp 1880 95
all 1881
imp 1882 95
imp 1883 95
= 11 204
imp 1885 95
all 1886
imp 1887 95
imp 1884 1888
spec 1889 0 271
= 1701 8
imp 1891 95
all 1892
imp 1893 95
= 1701 9
imp 1895 95
all 1896
imp 1897 95
imp 1883 1898
spec 130 20 271
spec 1899 0 1900
mp 117 1901 271
subst 1894 140 8 1724 1902
mp 1697 271 1903
intro 1904
mp 1667 1890 1905
mp 1671 1879 1906
subst 1877 140 8 1724 1907
mp 1873 271 1908
intro 1909
gen 1910
mp 143 1699 1911
intro 1912
dne 1913
mp 1850 271 1914
intro 1915
= 11 1692
imp 1917 95
all 1918
imp 1919 95
spec 98 9 271
subst 1920 1 0 1817 1921
mp 1850 271 1922
intro 1923
mp 139 1916 1924
intro 1925
dne 1926
intro 1927
gen 1928
intro 1929
gen 1930
mp 1854 1869 1931
mp 154 1846 1932
intro 1933
= 140 1
imp 1935 95
= 9 140
imp 1937 95
all 1938
imp 1939 95
imp 1936 1940
imp 145 1941
all 1942
imp 720 95
= 1 140
imp 1945 95
all 1946
imp 1947 95
imp 1944 1948
ind 145
mp 720 271 735
intro 1951
dne 1952
intro 1953
mp 1949 1950 1954
= 140 140
spec 1938 0 271
refl 140
law 1958
mp 1956 1957 1959
intro 1960
intro 1961
intro 1962
gen 1963
mp 1943 1955 1964
mp 146 1934 1965
intro 1966
nz 0
law 1968
+ 8 140
= 1970 883
+ 0 9
= 1972 2
= 9 1
imp 1973 1974
+ 0 123
= 1976 16
= 123 8
imp 1977 1978
all 1979
spec 49 140 271
spec 1980 1 1981
spec 1975 8 1982
+ 20 9
= 1984 0
+ 123 8
= 1986 0
= 0 1819
refl 883
law 1989
subst 1988 883 8 885 1990
subst 1987 8 883 1991 271
+ 57 16
= 0 1986
+ 491 8
= 1995 0
+ 57 21
= 1997 185
= 28 45
spec 18 8 271
spec 1999 0 2000
refl 1768
law 2002
subst 1998 11 16 2001 2003
+ 491 0
+ 57 28
= 2005 2006
spec 1770 8 1771
spec 2007 0 2008
subst 1996 1768 1993 2004 2009
= 1986 16
= 123 0
spec 1999 57 2000
+ 20 57
= 0 2014
= 2014 0
s 1819
= 2017 140
refl 1615
law 2019
subst 2018 883 8 885 2020
addS 8 1
law 2022
subst 2016 1615 9 2021 2023
refl 1611
law 2025
subst 2015 1611 9 2024 2026
subst 2012 1611 1731 2013 2027
refl 10
law 2029
subst 2011 9 1731 2028 2030
subst 1987 1767 1993 2010 2031
subst 1994 10 1993 2032 2030
+ 8 185
+ 20 1731
= 2035 0
+ 20 185
= 2037 2006
+ 108 11
+ 8 109
= 2039 2040
all 2041
spec 37 8 271
spec 2042 57 2043
spec 2038 0 2044
subst 2036 1768 1993 2004 2045
= 1984 28
refl 1970
law 2048
subst 2047 140 185 1626 2049
subst 1985 2034 1993 2046 2050
subst 1985 1993 10 2033 2051
subst 1985 10 883 1992 2052
mp 1971 1983 2053
mp 1935 1969 2054
mp 95 271 2055
intro 2056
gen 2057
mp 134 271 2058
intro 2059
dne 2060
intro 2061
gen 2062
mp 137 1967 2063
intro 2064
= 1693 123
imp 2066 95
all 2067
imp 2068 95
spec 2067 0 271
+ 1692 8
= 2071 140
= 0 1709
refl 28
law 2074
subst 2073 28 8 271 2075
subst 1721 8 28 2076 1723
= 2071 0
+ 57 45
s 28
s 1709
= 0 2081
= 2081 0
+ 45 57
+ 8 108
+ 2085 57
= 2086 0
+ 0 491
= 2034 1768
spec 37 0 271
spec 36 57 2090
spec 2089 20 2091
+ 0 2014
+ 8 1777
= 2094 11
= 109 1637
spec 18 20 271
spec 2096 57 2097
refl 2093
law 2099
subst 2095 2014 491 2098 2100
+ 2085 0
= 2102 2040
spec 26 0 271
spec 25 20 2104
spec 2103 57 2105
subst 2087 2093 2088 2101 2106
subst 2087 2088 2079 2092 2107
s 45
= 0 2086
+ 45 1
s 2111
+ 2085 1
s 2113
= 2114 140
add0 45
law 2116
refl 2112
law 2118
subst 2115 2111 45 2117 2119
addS 45 1
law 2121
subst 2087 2112 2109 2120 2122
refl 2084
law 2124
subst 2110 2084 2109 2123 2125
= 2081 140
spec 2096 0 2097
refl 2080
law 2129
subst 2127 28 45 2128 2130
subst 2083 2109 2084 2126 2131
subst 2083 2084 2079 2108 2132
subst 2082 2080 2079 2133 2130
+ 446 8
= 2135 0
+ 57 1709
= 2137 185
refl 2006
law 2139
subst 2138 28 45 2128 2140
= 1761 1734
spec 1770 20 1771
spec 2142 0 2143
subst 2136 2006 2079 2141 2144
= 2071 16
= 1692 0
= 0 1777
= 1777 0
= 1783 140
refl 2017
law 2151
subst 2150 1819 20 1821 2152
addS 20 1
law 2154
subst 2149 2017 123 2153 2155
refl 2014
law 2157
subst 2148 2014 123 2156 2158
subst 2147 2014 491 2098 2159
refl 124
law 2161
subst 2146 123 491 2160 2162
subst 2078 2005 2079 2145 2163
subst 2078 2079 2080 2134 2164
subst 2072 28 8 2077 2165
mp 125 2070 2166
intro 2167
mp 2069 271 2168
intro 2169
gen 2170
mp 103 271 2171
intro 2172
dne 2173
intro 2174
gen 2175
gen 2176
mp 131 2065 2177
intro 2178
= 1719 20
imp 2180 95
all 2181
imp 2182 95
= 1226 108
imp 2184 95
all 2185
imp 2186 95
+ 204 11
= 2188 20
spec 2185 11 271
+ 203 21
= 2191 0
= 0 1735
refl 109
law 2194
subst 2193 109 20 271 2195
subst 1710 20 109 2196 1717
= 2191 16
= 0 204
+ 203 20
= 0 2200
refl 1735
law 2202
subst 2201 1735 108 271 2203
refl 108
law 2205
subst 2199 108 1735 2204 2206
+ 8 204
+ 0 2208
+ 1735 0
+ 2200 8
= 0 2211
= 2211 0
+ 2208 0
+ 20 203
+ 2215 8
= 2216 0
+ 8 1355
spec 2042 0 2043
spec 35 204 2219
+ 8 1719
+ 203 8
+ 20 2222
= 2223 28
spec 1228 0 1229
refl 2221
law 2226
subst 2224 1719 1355 2225 2227
+ 2215 0
+ 20 1226
= 2229 2230
+ 1709 0
= 2232 2039
all 2233
spec 26 8 271
spec 2234 204 2235
spec 2231 0 2236
subst 2217 2221 2218 2228 2237
subst 2217 2218 2209 2220 2238
= 2211 16
spec 1228 8 1229
refl 2210
law 2242
subst 2240 1735 2208 2241 2243
subst 2213 2214 2209 2239 2244
subst 2212 2210 2209 2245 2243
+ 204 16
+ 203 1631
= 2248 0
+ 0 1735
+ 8 2200
= 2251 11
refl 2250
law 2253
subst 2252 1735 2208 2241 2254
spec 1332 0 1333
spec 1749 8 2256
subst 2249 2250 2209 2255 2257
= 2191 1226
refl 2188
law 2260
subst 2259 11 16 2001 2261
subst 2192 2247 2209 2258 2262
subst 2192 2209 2210 2246 2263
subst 2198 1735 108 2207 2264
subst 2192 109 20 2197 2265
mp 2189 2190 2266
intro 2267
mp 2187 271 2268
intro 2269
gen 2270
mp 112 271 2271
intro 2272
dne 2273
mp 2183 271 2274
intro 2275
gen 2276
mp 112 271 2277
intro 2278
dne 2279
intro 2280
intro 2281
gen 2282
gen 2283
gen 2284
mp 122 2179 2285
intro 2286
= 883 0
spec 102 1 271
= 1819 0
subst 2290 8 0 271 885
mp 2288 2289 2291
intro 2292
intro 2293
gen 2294
gen 2295
mp 107 2287 2296
intro 2297
spec 96 0 271
mp 6 2299 1592
intro 2300
gen 2301
mp 99 2298 2302
intro 2303
* 75 140
* 8 140
* 20 2306
= 2305 2307
imp 90 2308
all 2309
* 65 1
* 8 51
= 2311 2312
ind 90
* 75 1
= 2315 0
= 1 0
* 8 1
* 20 1
= 2319 76
= 0 2318
mul0 0
law 2322
refl 51
law 2324
subst 2321 51 1 2323 2325
refl 2318
law 2327
subst 2320 1 51 2326 2328
= 0 2319
mul0 8
law 2331
subst 2330 2318 1 2332 2328
subst 2317 2318 2312 2329 2333
mul0 65
law 2335
subst 2316 1 2312 2334 2336
mp 2313 2314 2337
* 195 9
= 2339 0
+ 88 75
* 195 8
+ 2342 195
= 2343 0
+ 89 75
* 108 75
+ 2346 195
= 2347 0
+ 65 8
* 20 2349
+ 75 20
* 108 2351
* 108 0
= 2352 2353
* 20 9
= 0 2355
mulS 8 0
law 2357
refl 2306
law 2359
subst 2356 2306 2349 2358 2360
refl 2350
law 2362
subst 2354 2349 2306 2361 2363
= 0 2352
+ 75 0
* 108 2366
+ 2346 2353
= 2367 2368
* 204 11
* 204 8
+ 2371 209
= 2370 2372
all 2373
spec 80 20 271
spec 2374 65 2375
spec 2369 8 2376
subst 2365 2350 2345 2377 2363
subst 2348 2350 2307 2364 2378
+ 0 195
= 2343 2380
refl 2341
law 2382
subst 2381 88 89 271 2383
subst 2344 2345 2307 2379 2384
mulS 75 0
law 2386
subst 2340 2341 2307 2385 2387
intro 2388
gen 2389
mp 2310 2338 2390
gen 2391
gen 2392
mp 93 2304 2393
intro 2394
* 177 8
= 2396 0
* 0 21
* 8 177
= 2399 0
+ 906 70
* 8 108
+ 2402 1569
= 2403 0
+ 76 70
+ 1186 1569
= 2406 1188
spec 72 0 271
spec 71 8 2408
refl 2405
law 2410
subst 2407 70 65 2409 2411
+ 0 1569
= 2403 2413
spec 71 20 2408
refl 2401
law 2416
subst 2414 906 76 2415 2417
subst 2404 2405 83 2412 2418
* 8 109
+ 2402 65
= 2420 2421
spec 80 0 271
spec 79 20 2423
spec 2422 8 2424
subst 2400 2401 83 2419 2425
* 177 0
* 0 177
= 2427 2428
spec 72 21 271
spec 2429 0 2430
subst 2397 2398 83 2426 2431
gen 2432
gen 2433
gen 2434
mp 87 2395 2435
intro 2436
* 20 1970
* 20 140
+ 75 2439
= 2438 2440
imp 78 2441
all 2442
* 8 2
+ 65 2318
= 2444 2445
ind 78
* 20 883
= 2448 0
= 75 0
+ 65 1
+ 75 1
= 2452 2366
refl 2451
law 2454
subst 2453 1 2318 2333 2455
= 0 2452
add0 65
law 2458
subst 2457 2451 65 2459 2455
subst 2450 2451 2445 2456 2460
= 2448 76
refl 2444
law 2463
subst 2462 2 0 741 2464
subst 2449 65 2445 2461 2465
mp 2446 2447 2466
* 108 1984
= 2468 0
* 20 12
s 21
* 108 2471
= 2472 0
+ 74 20
* 108 21
+ 2475 108
= 2476 0
+ 77 20
+ 195 1186
+ 2479 108
= 2480 0
+ 76 20
+ 75 2482
+ 1186 108
+ 195 2484
+ 195 0
= 2485 2486
* 108 9
= 0 2488
mulS 20 0
law 2490
refl 2439
law 2492
subst 2489 2439 2482 2491 2493
refl 2483
law 2495
subst 2487 2482 2439 2494 2496
+ 2479 0
+ 195 1188
= 2498 2499
+ 1567 8
+ 2501 0
+ 1567 11
= 2502 2503
all 2504
spec 26 75 271
spec 2505 76 2506
spec 2500 20 2507
subst 2481 2483 2440 2497 2508
= 2476 1637
refl 2474
law 2511
subst 2510 74 77 271 2512
subst 2477 2478 2440 2509 2513
mulS 20 11
law 2515
subst 2473 2474 2440 2514 2516
= 2468 2353
addS 8 0
law 2519
refl 2438
law 2521
subst 2518 1970 12 2520 2522
subst 2469 2470 2440 2517 2523
intro 2524
gen 2525
mp 2443 2467 2526
gen 2527
gen 2528
mp 81 2437 2529
intro 2530
* 140 8
= 2306 2532
imp 71 2533
all 2534
= 51 54
ind 71
= 2318 0
= 0 242
refl 54
law 2540
subst 2539 54 1 897 2541
subst 2538 1 54 2542 2323
mp 2536 2537 2543
= 2355 0
= 2351 0
+ 70 8
* 9 20
= 0 2548
spec 68 0 271
spec 67 8 2550
refl 2532
law 2552
subst 2549 2532 2547 2551 2553
= 2351 45
refl 2349
law 2556
subst 2555 65 70 271 2557
subst 2546 2547 2532 2554 2558
subst 2545 2349 2532 2559 2358
intro 2560
gen 2561
mp 2535 2544 2562
gen 2563
mp 73 2531 2564
intro 2565
* 9 140
+ 2306 140
= 2567 2568
imp 67 2569
all 2570
* 140 1
+ 51 1
= 2572 2573
ind 67
* 9 1
= 2576 0
+ 2318 1
= 0 2578
add0 51
law 2580
refl 2573
law 2582
subst 2579 2573 51 2581 2583
subst 2317 51 2573 2584 2326
mul0 140
law 2586
subst 2577 1 2573 2585 2587
mp 2574 2575 2588
* 123 9
= 2590 0
+ 64 9
* 123 8
+ 2593 123
= 2594 0
+ 66 9
+ 75 8
+ 2597 123
= 2598 0
+ 66 8
s 2600
+ 2597 20
s 2602
= 2603 0
+ 2349 0
s 2605
+ 2351 8
s 2607
= 2608 0
+ 2349 140
+ 2351 9
= 2611 1972
refl 2610
law 2613
subst 2612 2349 2306 2361 2614
= 0 2611
addS 2349 0
law 2617
subst 2616 2610 2606 2618 2614
subst 2609 2610 2568 2615 2619
= 2603 140
+ 2597 0
+ 2366 8
= 2622 2623
+ 195 8
+ 2625 0
+ 2486 8
= 2626 2627
all 2628
spec 32 65 271
spec 2629 0 2630
spec 2624 8 2631
refl 2601
law 2633
subst 2621 2600 2605 2632 2634
subst 2604 2606 2568 2620 2635
addS 66 8
law 2637
subst 2599 2601 2568 2636 2638
= 2594 1976
refl 2592
law 2641
subst 2640 64 66 271 2642
subst 2595 2596 2568 2639 2643
mulS 9 0
law 2645
subst 2591 2592 2568 2644 2646
intro 2647
gen 2648
mp 2571 2589 2649
gen 2650
mp 69 2566 2651
intro 2652
* 57 140
= 2654 140
imp 62 2655
all 2656
ind 62
mul0 57
law 2659
mp 774 2658 2660
* 57 9
= 2662 0
= 324 0
s 428
s 333
= 2666 0
s 61
s 323
= 2669 140
refl 2668
law 2671
subst 2670 61 0 271 2672
= 2666 140
add0 61
law 2675
refl 2665
law 2677
subst 2674 428 61 2676 2678
subst 2667 2668 140 2673 2679
addS 61 1
law 2681
subst 2664 2665 140 2680 2682
mulS 57 0
law 2684
subst 2663 430 140 2683 2685
intro 2686
gen 2687
mp 2657 2661 2688
mp 63 2653 2689
intro 2690
= 269 0
+ 51 0
+ 2318 8
= 2694 0
= 2694 16
refl 2693
law 2697
subst 2696 51 1 2323 2698
subst 2695 5 0 1592 2699
mulS 0 1
law 2701
subst 2692 2693 0 2700 2702
gen 2703
mp 60 2691 2704
intro 2705
* 1 140
= 2707 1
imp 55 2708
all 2709
ind 55
mul0 1
law 2712
mp 687 2711 2713
* 1 9
= 2715 0
= 524 0
add0 54
law 2718
subst 2717 54 1 271 2719
mulS 1 0
law 2721
subst 2716 573 1 2720 2722
intro 2723
gen 2724
mp 2710 2714 2725
mp 56 2706 2726
intro 2727
gen 2323
mp 53 2728 2729
intro 2730
= 109 28
= 108 20
imp 2732 2733
= 1719 11
= 204 8
imp 2735 2736
all 2737
spec 43 20 271
spec 2738 8 2739
spec 2734 0 2740
= 1709 0
= 2085 0
spec 17 8 1609
subst 2743 16 11 2744 271
subst 2742 45 11 2745 2128
mp 39 2741 2746
intro 2747
gen 2748
gen 2749
gen 2750
mp 50 2731 2751
intro 2752
+ 20 140
= 2754 1970
imp 2755 40
imp 41 2756
all 2757
= 883 2
imp 2759 100
ind 41
subst 2290 2 0 741 271
subst 176 883 0 2762 1991
intro 2763
mp 2760 2761 2764
= 2080 12
inj 28 11
law 2767
+ 108 9
= 2769 0
subst 2770 1970 12 2520 271
= 0 2769
addS 20 0
law 2773
refl 2754
law 2775
subst 2772 2754 2080 2774 2776
subst 2083 2754 12 2771 2777
mp 2766 2768 2778
mp 39 271 2779
intro 2780
intro 2781
gen 2782
mp 2758 2765 2783
gen 2784
gen 2785
mp 44 2753 2786
intro 2787
+ 108 21
= 2789 0
+ 177 8
= 2791 0
+ 1631 0
+ 1632 0
+ 20 109
= 2794 2795
spec 2234 20 2235
spec 2796 0 2797
= 2791 16
spec 2096 8 2097
refl 22
law 2801
subst 2799 21 1631 2800 2802
subst 2792 2793 34 2798 2803
= 0 2791
+ 177 0
+ 108 28
= 2806 2807
= 2210 2188
all 2809
spec 26 20 271
spec 2810 8 2811
spec 2808 0 2812
subst 2805 22 23 2813 2802
subst 2790 22 34 2804 2814
gen 2815
gen 2816
gen 2817
mp 38 2788 2818
intro 2819
+ 20 16
+ 1709 20
= 0 2822
spec 2810 0 2811
spec 2233 8 2824
refl 29
law 2826
subst 2823 29 2821 2825 2827
= 2789 109
refl 23
law 2830
subst 2829 11 16 2001 2831
subst 2790 2821 29 2828 2832
subst 2792 23 29 2833 2813
gen 2834
gen 2835
gen 2836
mp 33 2820 2837
intro 2838
+ 21 140
+ 20 1970
= 2840 2841
imp 24 2842
all 2843
+ 11 1
+ 8 2
= 2845 2846
ind 24
+ 21 1
= 2849 0
= 21 28
= 0 883
refl 2
law 2853
subst 2852 2 0 741 2854
refl 11
law 2856
subst 2851 0 2 2855 2857
add0 11
law 2859
subst 2850 11 2846 2858 2860
mp 2847 2848 2861
+ 177 9
= 2863 0
s 22
s 2791
= 2866 0
s 23
s 2789
= 2869 0
+ 20 12
+ 108 2471
= 2872 109
= 0 1984
subst 2874 1970 12 2520 2049
refl 2871
law 2876
subst 2873 12 1970 2875 2877
= 0 2872
addS 20 11
law 2880
subst 2879 2871 2868 2881 2877
subst 2870 2871 2841 2878 2882
= 2866 140
refl 2865
law 2885
subst 2884 22 23 271 2886
subst 2867 2868 2841 2883 2887
addS 21 0
law 2889
subst 2864 2865 2841 2888 2890
intro 2891
gen 2892
mp 2844 2862 2893
gen 2894
gen 2895
mp 27 2839 2896
intro 2897
+ 140 8
= 1970 2899
imp 17 2900
all 2901
= 2 5
ind 17
= 0 877
refl 5
law 2906
subst 2905 5 0 1592 2907
subst 2288 0 5 2908 741
mp 2903 2904 2909
= 2471 0
s 16
+ 9 20
= 0 2913
spec 14 0 271
spec 13 8 2915
refl 2899
law 2917
subst 2914 2899 2912 2916 2918
= 2471 140
refl 12
law 2921
subst 2920 11 16 271 2922
subst 2911 2912 2899 2919 2923
subst 1985 12 2899 2924 2520
intro 2925
gen 2926
mp 2902 2910 2927
gen 2928
mp 19 2898 2929
intro 2930
+ 9 140
s 1970
= 2932 2933
imp 13 2934
all 2935
+ 140 1
= 2937 1614
ind 13
+ 9 1
= 2940 0
subst 1937 0 2 2855 1959
add0 140
law 2943
subst 2941 140 1614 2942 2944
mp 2938 2939 2945
+ 123 9
= 2947 0
s 10
s 1986
= 2950 0
s 12
s 2471
= 2953 140
refl 2952
law 2955
subst 2954 12 1970 2875 2956
= 2950 140
refl 2949
law 2959
subst 2958 10 12 271 2960
subst 2951 2952 2933 2957 2961
addS 9 0
law 2963
subst 2948 2949 2933 2962 2964
intro 2965
gen 2966
mp 2936 2946 2967
gen 2968
mp 15 2931 2969
intro 2970
+ 1 140
= 2972 140
imp 6 2973
all 2974
ind 6
mp 339 2976 747
+ 1 9
= 2978 0
s 5
s 877
= 2981 140
refl 2980
law 2983
subst 2982 5 0 271 2984
addS 1 0
law 2986
subst 2979 2980 140 2985 2987
intro 2988
gen 2989
mp 2975 2977 2990
mp 7 2971 2991
intro 2992
gen 741
mp 4 2993 2994"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((((0 * n1) + (0 * (Nat.succ 0))) + n2) = ((0 * n1) + (n0 * (Nat.succ 0)))) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, ((((0 * n1) + (0 * (Nat.succ 0))) + n2) = ((0 * n1) + (n0 * (Nat.succ 0))))))) :=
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
