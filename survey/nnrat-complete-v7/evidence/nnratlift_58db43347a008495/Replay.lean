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
v n0
* 0 1
v n3
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n2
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
* 9 15
* 14 0
+ 20 21
+ 22 1
* 14 15
+ 24 21
= 23 25
imp 26 5
all 27
imp 28 5
= 0 14
imp 16 5
imp 30 31
imp 32 5
imp 29 33
imp 19 34
all 35
all 36"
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
v n4
+ 123 0
= 124 108
imp 125 95
all 126
imp 127 95
+ 123 20
+ 129 0
+ 108 8
= 130 131
imp 132 95
all 133
imp 134 95
imp 104 135
imp 128 136
all 137
all 138
all 139
all 140
s 20
+ 142 0
= 143 9
imp 144 95
all 145
imp 146 95
imp 104 147
all 148
all 149
= 10 8
imp 151 95
all 152
imp 153 95
imp 154 95
all 155
= 0 1
imp 157 95
s 0
= 8 159
imp 160 95
all 161
imp 162 95
imp 158 163
all 164
imp 104 95
= 11 20
imp 167 95
all 168
imp 169 95
imp 166 170
all 171
all 172
imp 100 95
= 143 8
imp 175 95
all 176
imp 177 95
imp 174 178
imp 104 179
all 180
all 181
imp 170 100
imp 104 183
all 184
all 185
= 10 20
imp 187 95
all 188
imp 189 95
imp 166 190
all 191
all 192
imp 178 95
imp 194 170
all 195
all 196
= 108 8
= 20 0
+ 108 20
= 200 11
imp 199 201
imp 198 202
all 203
all 204
all 205
all 206
+ 57 0
= 159 208
all 209
* 1 20
+ 211 0
= 8 212
imp 100 213
all 214
all 215
all 216
* 108 20
= 218 65
imp 199 219
imp 198 220
all 221
all 222
all 223
all 224
v n5
* 226 123
= 227 20
* 226 108
= 229 8
* 123 0
+ 231 108
* 226 232
+ 76 8
= 233 234
imp 230 235
imp 228 236
all 237
all 238
all 239
all 240
all 241
all 242
v n6
+ 244 226
= 245 20
+ 123 108
= 247 8
* 244 0
+ 249 123
* 226 0
+ 251 108
+ 250 252
= 253 234
imp 248 254
imp 246 255
all 256
all 257
all 258
all 259
all 260
all 261
all 262
= 8 1
= 0 57
hyp
mp 264 266 266
= 65 8
imp 268 95
all 269
imp 270 95
= 65 20
imp 272 95
all 273
imp 274 95
= 65 108
imp 276 95
all 277
imp 278 95
imp 275 265
imp 279 280
spec 281 0 266
= 51 8
spec 273 1 266
* 8 1
= 285 0
= 0 20
refl 8
law 288
subst 287 8 1 266 289
mul0 0
law 291
subst 286 1 8 290 292
mp 283 284 293
intro 294
mp 275 282 295
spec 269 57 266
spec 59 0 266
mp 59 297 298
intro 299
mp 271 296 300
mp 265 267 301
intro 302
intro 303
= 5 20
imp 305 95
all 306
imp 307 95
= 28 1
imp 309 95
all 310
imp 311 95
= 11 108
imp 313 95
all 314
imp 315 95
imp 316 199
imp 117 317
spec 185 8 266
spec 318 1 319
= 208 20
imp 321 95
all 322
imp 323 95
imp 324 95
= 208 8
imp 326 95
all 327
imp 328 95
imp 329 95
= 11 1
imp 331 95
all 332
imp 333 95
imp 330 334
spec 196 1 266
spec 335 8 336
* 1 57
* 1 8
+ 338 339
+ 340 20
s 341
+ 342 0
= 343 341
imp 344 95
all 345
imp 346 95
+ 338 54
+ 348 8
spec 155 349 266
* 20 57
+ 351 339
+ 352 57
+ 353 0
= 354 341
imp 355 95
all 356
imp 357 95
= 343 353
imp 359 95
all 360
imp 361 95
+ 338 211
+ 363 108
s 364
+ 365 0
* 108 57
+ 367 211
+ 368 57
= 366 369
imp 370 95
all 371
imp 372 95
+ 369 0
= 374 8
imp 375 95
all 376
imp 377 95
= 366 8
imp 379 95
all 380
imp 381 95
imp 378 382
imp 373 383
* 1 108
+ 338 385
+ 386 123
s 387
+ 388 0
= 389 20
imp 390 95
all 391
imp 392 95
= 389 8
imp 394 95
all 395
imp 396 95
imp 104 397
imp 393 398
all 399
* 8 57
+ 401 54
+ 402 57
s 349
spec 121 404 266
spec 400 403 405
spec 384 349 406
+ 404 1
= 408 403
spec 360 1 266
+ 342 1
= 411 0
* 57 8
+ 413 57
+ 54 414
= 0 353
= 353 0
+ 413 1
+ 54 418
+ 339 57
+ 54 420
+ 419 421
+ 418 420
= 423 414
+ 1 1
= 425 1
* 57 20
+ 427 1
+ 211 57
+ 428 429
+ 427 57
= 430 431
+ 54 428
+ 54 429
+ 433 434
+ 54 431
= 435 436
imp 432 437
imp 426 438
* 57 108
+ 440 1
+ 385 57
+ 441 442
= 443 8
+ 54 441
+ 54 442
+ 445 446
+ 54 8
= 447 448
imp 444 449
imp 426 450
all 451
= 425 20
* 57 123
+ 454 1
* 1 123
+ 456 57
+ 455 457
= 458 8
+ 54 455
+ 54 457
+ 460 461
= 462 234
imp 459 463
imp 453 464
all 465
all 466
* 57 226
+ 468 1
+ 469 108
= 470 8
+ 54 469
+ 54 108
+ 472 473
= 474 234
imp 471 475
imp 453 476
all 477
all 478
all 479
+ 54 123
+ 481 473
= 482 234
imp 248 483
imp 453 484
all 485
all 486
all 487
all 488
+ 1 226
= 490 20
+ 481 252
= 492 234
imp 248 493
imp 491 494
all 495
all 496
all 497
all 498
all 499
spec 262 1 266
spec 500 1 501
spec 489 418 502
spec 480 420 503
spec 467 1 504
spec 452 414 505
spec 439 0 506
spec 3 1 266
mp 426 507 508
+ 1 57
= 510 57
+ 57 1
= 512 57
+ 61 1
+ 54 57
+ 514 515
+ 61 57
= 516 517
imp 511 518
imp 513 519
= 510 8
+ 61 8
= 516 522
imp 521 523
imp 513 524
all 525
= 512 20
= 516 234
imp 521 528
imp 527 529
all 530
all 531
+ 1 108
= 533 8
+ 514 473
= 535 234
imp 534 536
imp 527 537
all 538
all 539
all 540
+ 61 123
+ 542 473
= 543 234
imp 248 544
imp 527 545
all 546
all 547
all 548
all 549
+ 57 226
= 551 20
+ 542 252
= 553 234
imp 248 554
imp 552 555
all 556
all 557
all 558
all 559
all 560
spec 262 57 266
spec 561 1 562
spec 550 1 563
spec 541 57 564
spec 532 57 565
spec 526 57 566
spec 520 8 567
spec 3 57 266
mp 513 568 569
spec 6 57 266
mp 511 570 571
mp 424 509 572
= 57 421
= 402 419
+ 339 428
= 352 576
= 57 0
+ 576 0
= 353 579
imp 578 580
imp 577 581
= 368 8
= 369 11
imp 578 584
imp 583 585
all 586
* 123 57
+ 588 385
= 589 8
+ 589 20
= 591 11
imp 199 592
imp 590 593
all 594
all 595
spec 206 402 266
spec 596 57 597
spec 587 419 598
spec 582 421 599
= 352 0
+ 339 1
+ 54 602
+ 419 603
+ 418 602
= 605 418
+ 211 1
+ 428 607
= 608 428
+ 54 607
+ 433 610
= 611 433
imp 609 612
imp 426 613
+ 385 1
+ 441 615
= 616 8
+ 54 615
+ 445 618
= 619 448
imp 617 620
imp 426 621
all 622
+ 456 1
+ 455 624
= 625 8
+ 54 624
+ 460 627
= 628 234
imp 626 629
imp 453 630
all 631
all 632
spec 480 602 503
spec 633 1 634
spec 623 418 635
spec 614 0 636
mp 426 637 508
+ 54 1
+ 514 639
= 640 514
imp 426 641
imp 513 642
= 425 8
= 640 522
imp 644 645
imp 513 646
all 647
= 640 234
imp 644 649
imp 527 650
all 651
all 652
spec 541 1 564
spec 653 57 654
spec 648 1 655
spec 643 8 656
mp 513 657 569
mp 426 658 508
mp 606 638 659
= 54 603
= 401 419
= 351 576
= 339 0
= 352 579
imp 664 665
imp 663 666
= 367 8
= 211 0
= 368 11
imp 669 670
imp 668 671
all 672
= 588 8
+ 588 20
= 675 11
imp 199 676
imp 674 677
all 678
all 679
spec 206 401 266
spec 680 54 681
spec 673 419 682
spec 667 603 683
= 351 0
= 427 0
* 57 419
* 57 418
= 688 418
* 57 1
= 690 1
* 57 428
= 692 428
* 57 433
= 694 433
imp 693 695
imp 691 696
* 57 441
= 698 8
* 57 445
= 700 448
imp 699 701
imp 691 702
all 703
= 690 20
* 57 455
= 706 8
* 57 460
= 708 234
imp 707 709
imp 705 710
all 711
all 712
= 440 8
* 57 473
= 715 234
imp 714 716
imp 705 717
all 718
all 719
all 720
= 454 20
* 57 232
= 723 234
imp 714 724
imp 722 725
all 726
all 727
all 728
all 729
spec 242 57 266
spec 730 1 731
spec 721 418 732
spec 713 1 733
spec 704 418 734
spec 697 0 735
spec 52 57 266
mp 691 736 737
* 57 57
= 739 57
* 57 514
= 741 514
imp 691 742
imp 740 743
= 690 8
= 741 522
imp 745 746
imp 740 747
all 748
= 739 20
= 741 234
imp 745 751
imp 750 752
all 753
all 754
+ 61 108
* 57 756
= 757 234
imp 714 758
imp 750 759
all 760
all 761
all 762
spec 730 57 731
spec 763 1 764
spec 755 57 765
spec 749 1 766
spec 744 8 767
spec 59 57 266
mp 740 768 769
mp 691 770 737
mp 689 738 771
= 8 419
= 57 57
= 427 61
imp 199 775
imp 774 776
= 57 8
= 108 0
= 440 65
imp 779 780
imp 778 781
all 782
= 427 65
imp 199 784
imp 778 785
all 786
all 787
spec 224 57 266
spec 788 8 789
spec 783 57 790
spec 777 419 791
refl 57
law 793
mp 774 792 794
= 0 576
= 576 0
+ 1 8
spec 6 8 266
+ 1 418
+ 1 428
= 801 5
= 428 0
+ 8 1
add0 8
law 805
= 428 2
spec 62 8 266
refl 418
law 809
subst 807 413 8 808 810
subst 803 804 8 806 811
refl 800
law 813
subst 802 418 8 812 814
+ 0 428
= 576 816
spec 55 0 266
refl 419
law 819
subst 817 54 1 818 820
subst 797 800 798 815 821
subst 797 798 8 799 822
subst 796 419 8 823 820
mp 773 795 824
subst 686 687 419 772 825
* 0 20
= 76 827
spec 72 8 266
spec 828 57 829
subst 685 413 419 826 830
mp 662 684 831
+ 61 602
* 1 833
* 1 602
= 835 602
= 338 1
* 1 607
= 838 607
+ 61 607
* 1 840
= 841 610
imp 839 842
imp 837 843
* 1 615
= 845 8
+ 61 615
* 1 847
= 848 448
imp 846 849
imp 837 850
all 851
= 338 20
* 1 624
= 854 8
+ 61 624
* 1 856
= 857 234
imp 855 858
imp 853 859
all 860
all 861
= 385 8
* 1 756
= 864 234
imp 863 865
imp 853 866
all 867
all 868
all 869
= 456 20
* 1 232
= 872 234
imp 863 873
imp 871 874
all 875
all 876
all 877
all 878
spec 242 1 266
spec 879 57 880
spec 870 602 881
spec 862 1 882
spec 852 602 883
spec 844 0 884
spec 55 57 266
mp 837 885 886
* 1 1
= 888 1
* 1 639
= 890 639
imp 889 891
imp 889 892
= 888 8
= 890 448
imp 894 895
imp 889 896
all 897
= 888 20
= 890 234
imp 894 900
imp 899 901
all 902
all 903
* 1 473
= 905 234
imp 863 906
imp 899 907
all 908
all 909
all 910
spec 879 1 880
spec 911 1 912
spec 904 1 913
spec 898 1 914
spec 893 8 915
spec 52 1 266
mp 889 916 917
mp 889 918 917
mp 836 887 919
= 0 833
= 1 1
= 339 54
imp 100 923
imp 922 924
= 1 8
= 211 65
imp 199 927
imp 926 928
all 929
all 930
spec 224 1 266
spec 931 0 932
spec 930 1 933
spec 925 833 934
refl 1
law 936
mp 922 935 937
+ 413 607
= 0 939
= 939 0
add0 0
law 942
+ 0 602
+ 8 607
= 945 11
= 607 0
add0 1
law 948
= 607 2
spec 55 8 266
refl 602
law 952
subst 950 339 1 951 953
subst 947 425 1 949 954
refl 944
law 956
subst 946 602 1 955 957
+ 0 607
= 939 959
spec 62 0 266
refl 833
law 962
subst 960 61 0 961 963
subst 941 944 2 958 964
subst 941 2 0 943 965
subst 940 833 0 966 963
mp 921 938 967
subst 664 834 603 920 968
mp 661 832 969
subst 601 604 419 660 970
mp 575 600 971
= 512 0
+ 421 603
+ 420 602
= 975 420
+ 429 607
= 977 429
+ 434 610
= 979 434
imp 978 980
imp 426 981
+ 442 615
= 983 8
+ 446 618
= 985 448
imp 984 986
imp 426 987
all 988
+ 457 624
= 990 8
+ 461 627
= 992 234
imp 991 993
imp 453 994
all 995
all 996
* 1 226
+ 998 57
+ 999 108
= 1000 8
+ 54 999
+ 1002 473
= 1003 234
imp 1001 1004
imp 453 1005
all 1006
all 1007
all 1008
spec 489 420 502
spec 1009 602 1010
spec 997 1 1011
spec 989 420 1012
spec 982 0 1013
mp 426 1014 508
+ 515 639
= 1016 515
imp 513 1017
imp 426 1018
= 512 8
= 1016 448
imp 1020 1021
imp 426 1022
all 1023
= 1016 234
imp 1020 1025
imp 453 1026
all 1027
all 1028
+ 57 108
= 1030 8
+ 515 473
= 1032 234
imp 1031 1033
imp 453 1034
all 1035
all 1036
all 1037
spec 489 57 502
spec 1038 1 1039
spec 1029 1 1040
spec 1024 57 1041
spec 1019 8 1042
mp 426 1043 508
mp 513 1044 569
mp 976 1015 1045
= 1 603
+ 339 429
= 57 1048
= 1 0
+ 1048 0
= 512 1051
imp 1050 1052
imp 1049 1053
= 512 11
imp 1050 1055
imp 778 1056
all 1057
+ 57 20
= 1059 11
imp 199 1060
imp 778 1061
all 1062
all 1063
spec 206 57 266
spec 1064 1 1065
spec 1058 421 1066
spec 1054 603 1067
= 57 420
+ 339 0
= 57 1070
imp 578 1071
spec 216 0 266
spec 215 57 1073
spec 1072 420 1074
= 57 212
imp 578 1076
+ 385 0
= 8 1078
imp 100 1079
all 1080
spec 216 8 266
spec 1081 57 1082
spec 1077 57 1083
mp 774 1084 794
mp 1069 1075 1085
mp 574 1068 1086
= 1 602
= 1 1070
imp 1050 1089
spec 215 1 1073
spec 1090 602 1091
= 1 212
imp 1050 1093
spec 1081 1 1082
spec 1094 1 1095
mp 922 1096 937
mp 1088 1092 1097
mp 1047 1087 1098
subst 973 974 421 1046 1099
spec 209 1 266
subst 578 512 421 1100 1101
mp 574 972 1102
subst 417 422 415 573 1103
refl 403
law 1105
subst 416 403 415 1104 1106
+ 415 603
+ 414 602
= 1109 414
+ 431 607
= 1111 431
+ 436 610
= 1113 436
imp 1112 1114
imp 426 1115
+ 440 57
+ 1117 615
= 1118 8
+ 54 1117
+ 1120 618
= 1121 448
imp 1119 1122
imp 426 1123
all 1124
+ 454 57
+ 1126 624
= 1127 8
+ 54 1126
+ 1129 627
= 1130 234
imp 1128 1131
imp 453 1132
all 1133
all 1134
+ 468 57
+ 1136 108
= 1137 8
+ 54 1136
+ 1139 473
= 1140 234
imp 1138 1141
imp 453 1142
all 1143
all 1144
all 1145
spec 489 414 502
spec 1146 602 1147
spec 1135 1 1148
spec 1125 414 1149
spec 1116 0 1150
mp 426 1151 508
+ 517 639
= 1153 517
imp 513 1154
imp 513 1155
= 1153 522
imp 1020 1157
imp 513 1158
all 1159
= 1153 234
imp 1020 1161
imp 527 1162
all 1163
all 1164
+ 517 473
= 1166 234
imp 1031 1167
imp 527 1168
all 1169
all 1170
all 1171
spec 550 57 563
spec 1172 1 1173
spec 1165 57 1174
spec 1160 57 1175
spec 1156 8 1176
mp 513 1177 569
mp 513 1178 569
mp 1110 1152 1179
= 404 415
+ 339 431
= 342 1182
+ 1182 0
= 411 1184
imp 1050 1185
imp 1183 1186
= 365 8
+ 365 1
= 1189 11
imp 1050 1190
imp 1188 1191
all 1192
= 388 8
+ 388 20
= 1195 11
imp 199 1196
imp 1194 1197
all 1198
all 1199
spec 206 404 266
spec 1200 1 1201
spec 1193 415 1202
spec 1187 603 1203
= 342 0
+ 57 349
+ 57 341
= 1207 0
+ 421 419
+ 420 418
= 1210 414
+ 429 428
= 1212 431
+ 434 433
= 1214 436
imp 1213 1215
imp 426 1216
+ 442 441
= 1218 8
+ 446 445
= 1220 448
imp 1219 1221
imp 426 1222
all 1223
+ 457 455
= 1225 8
+ 461 460
= 1227 234
imp 1226 1228
imp 453 1229
all 1230
all 1231
spec 1009 418 1010
spec 1232 1 1233
spec 1224 414 1234
spec 1217 0 1235
mp 426 1236 508
+ 515 514
= 1238 517
imp 513 1239
imp 511 1240
= 1238 522
imp 1020 1242
imp 511 1243
all 1244
= 510 20
= 1238 234
imp 1020 1247
imp 1246 1248
all 1249
all 1250
+ 515 756
= 1252 234
imp 1031 1253
imp 1246 1254
all 1255
all 1256
all 1257
+ 481 756
= 1259 234
imp 248 1260
imp 1246 1261
all 1262
all 1263
all 1264
all 1265
spec 500 57 501
spec 1266 57 1267
spec 1258 1 1268
spec 1251 57 1269
spec 1245 57 1270
spec 1241 8 1271
mp 511 1272 571
mp 513 1273 569
mp 1211 1237 1274
= 349 419
= 341 0
= 1207 1051
imp 1277 1278
imp 1049 1279
= 364 0
+ 57 364
= 1282 11
imp 1281 1283
imp 778 1284
all 1285
spec 1064 349 1065
spec 1286 421 1287
spec 1280 419 1288
mp 574 1289 1086
+ 603 419
+ 602 418
= 1292 418
+ 607 428
= 1294 428
+ 610 433
= 1296 433
imp 1295 1297
imp 426 1298
+ 615 441
= 1300 8
+ 618 445
= 1302 448
imp 1301 1303
imp 426 1304
all 1305
+ 624 455
= 1307 8
+ 627 460
= 1309 234
imp 1308 1310
imp 453 1311
all 1312
all 1313
+ 998 1
+ 1315 108
= 1316 8
+ 54 1315
+ 1318 473
= 1319 234
imp 1317 1320
imp 453 1321
all 1322
all 1323
all 1324
spec 489 602 502
spec 1325 418 1326
spec 1314 1 1327
spec 1306 418 1328
spec 1299 0 1329
mp 426 1330 508
+ 639 514
= 1332 514
imp 426 1333
imp 511 1334
= 1332 522
imp 644 1336
imp 511 1337
all 1338
= 1332 234
imp 644 1340
imp 1246 1341
all 1342
all 1343
+ 639 756
= 1345 234
imp 534 1346
imp 1246 1347
all 1348
all 1349
all 1350
spec 1266 1 1267
spec 1351 1 1352
spec 1344 57 1353
spec 1339 1 1354
spec 1335 8 1355
mp 511 1356 571
mp 426 1357 508
mp 1293 1331 1358
= 348 603
+ 339 607
= 340 1361
+ 1361 0
= 341 1363
imp 199 1364
imp 1362 1365
= 363 8
= 364 11
imp 779 1368
imp 1367 1369
all 1370
= 386 8
+ 386 20
= 1373 11
imp 199 1374
imp 1372 1375
all 1376
all 1377
spec 206 348 266
spec 1378 8 1379
spec 1371 603 1380
spec 1366 419 1381
= 340 0
+ 603 603
+ 602 602
= 1385 602
+ 607 607
= 1387 607
+ 610 610
= 1389 610
imp 1388 1390
imp 426 1391
+ 615 615
= 1393 8
+ 618 618
= 1395 448
imp 1394 1396
imp 426 1397
all 1398
+ 624 624
= 1400 8
+ 627 627
= 1402 234
imp 1401 1403
imp 453 1404
all 1405
all 1406
spec 1325 602 1326
spec 1407 1 1408
spec 1399 602 1409
spec 1392 0 1410
mp 426 1411 508
+ 639 639
= 1413 639
imp 426 1414
imp 426 1415
= 1413 448
imp 644 1417
imp 426 1418
all 1419
= 1413 234
imp 644 1421
imp 453 1422
all 1423
all 1424
+ 639 473
= 1426 234
imp 534 1427
imp 453 1428
all 1429
all 1430
all 1431
spec 489 1 502
spec 1432 1 1433
spec 1425 1 1434
spec 1420 1 1435
spec 1416 8 1436
mp 426 1437 508
mp 426 1438 508
mp 1386 1412 1439
= 338 603
= 338 1361
= 340 1363
imp 664 1443
imp 1442 1444
= 338 8
= 363 11
imp 669 1447
imp 1446 1448
all 1449
+ 338 20
= 1451 11
imp 199 1452
imp 1446 1453
all 1454
all 1455
spec 206 338 266
spec 1456 54 1457
spec 1450 603 1458
spec 1445 603 1459
= 338 0
* 1 421
* 1 420
= 1463 602
* 1 429
= 1465 607
* 1 434
= 1467 610
imp 1466 1468
imp 889 1469
* 1 442
= 1471 8
* 1 446
= 1473 448
imp 1472 1474
imp 889 1475
all 1476
* 1 457
= 1478 8
* 1 461
= 1480 234
imp 1479 1481
imp 899 1482
all 1483
all 1484
spec 911 420 912
spec 1485 1 1486
spec 1477 602 1487
spec 1470 0 1488
mp 889 1489 917
* 1 515
= 1491 639
imp 837 1492
imp 889 1493
= 1491 448
imp 1446 1495
imp 889 1496
all 1497
= 1491 234
imp 1446 1499
imp 899 1500
all 1501
all 1502
spec 911 57 912
spec 1503 1 1504
spec 1498 1 1505
spec 1494 8 1506
mp 889 1507 917
mp 837 1508 886
mp 1464 1490 1509
= 338 54
imp 578 1511
imp 922 1512
= 338 65
imp 578 1514
imp 926 1515
all 1516
spec 931 57 932
spec 1517 1 1518
spec 1513 421 1519
mp 922 1520 937
mp 574 1521 1086
subst 1461 1462 603 1510 1522
mp 1441 1460 1523
mp 661 1524 969
subst 1383 1384 603 1440 1525
mp 1360 1382 1526
mp 773 1527 824
subst 1277 1291 419 1359 1528
mp 1276 1290 1529
subst 1208 1209 415 1275 1530
spec 209 349 266
subst 1205 1206 415 1531 1532
mp 1181 1204 1533
mp 1047 1534 1098
subst 412 1108 415 1180 1535
subst 412 415 403 1107 1536
mp 409 410 1537
intro 1538
mp 362 407 1539
+ 352 0
= 1541 340
imp 1542 95
all 1543
imp 1544 95
+ 368 0
= 1546 363
imp 1547 95
all 1548
imp 1549 95
+ 363 8
= 374 1551
imp 1552 95
all 1553
imp 1554 95
imp 329 1555
imp 1550 1556
+ 589 0
= 1558 386
imp 1559 95
all 1560
imp 1561 95
+ 591 0
+ 386 8
= 1563 1564
imp 1565 95
all 1566
imp 1567 95
imp 104 1568
imp 1562 1569
all 1570
* 226 57
+ 1572 456
+ 1573 0
= 1574 108
imp 1575 95
all 1576
imp 1577 95
+ 1573 20
+ 1579 0
= 1580 131
imp 1581 95
all 1582
imp 1583 95
imp 104 1584
imp 1578 1585
all 1586
all 1587
spec 140 402 266
spec 1588 348 1589
spec 1571 57 1590
spec 1557 8 1591
mp 1545 1592 266
mp 324 1593 266
mp 358 1540 1594
mp 347 350 1595
intro 1596
mp 325 337 1597
mp 312 320 1598
= 143 1
imp 1600 95
all 1601
imp 1602 95
imp 1603 95
s 108
+ 1605 0
= 1606 8
imp 1607 95
all 1608
imp 1609 95
imp 1610 95
imp 1611 316
spec 196 8 266
spec 1612 1 1613
= 208 1
imp 1615 95
all 1616
imp 1617 95
spec 155 1 266
= 208 142
imp 1620 95
all 1621
imp 1622 95
= 208 1605
imp 1624 95
all 1625
imp 1626 95
imp 1610 329
imp 1627 1628
imp 104 329
imp 324 1630
all 1631
spec 121 57 266
spec 1632 9 1633
spec 1629 1 1634
+ 57 8
= 1636 9
spec 1621 8 266
= 1059 0
= 0 142
= 142 0
= 1059 1051
imp 199 1642
imp 1049 1643
= 1030 11
imp 779 1645
imp 778 1646
all 1647
spec 1064 8 1065
spec 1648 421 1649
spec 1644 419 1650
mp 574 1651 1086
mp 773 1652 824
subst 1639 1209 415 1275 1653
spec 209 8 266
subst 1641 1636 415 1654 1655
refl 9
law 1657
subst 1640 9 415 1656 1658
mp 574 1651 1102
mp 773 1660 824
subst 1639 1209 415 1275 1661
subst 1639 415 9 1659 1662
mp 1637 1638 1663
intro 1664
mp 1623 1635 1665
mp 1603 1666 266
mp 1618 1619 1667
intro 1668
mp 1604 1614 1669
mp 308 1599 1670
mp 264 304 1671
intro 1672
intro 1673
gen 1674
gen 1675
intro 1676
v n7
* 1678 8
+ 1679 226
* 244 8
+ 1681 123
+ 1680 1682
= 1683 0
* 245 0
+ 1685 247
+ 1678 244
* 1687 8
+ 226 123
+ 1688 1689
= 1690 0
+ 76 247
* 108 8
+ 1693 1689
+ 1693 0
= 1694 1695
refl 1692
law 1697
subst 1696 247 8 266 1698
+ 70 1689
= 1690 1700
refl 1686
law 1702
subst 1701 245 20 266 1703
subst 1691 1692 234 1699 1704
* 0 226
* 0 244
+ 108 123
+ 1707 1708
+ 1706 1709
= 0 1690
+ 1706 1707
+ 1712 1708
* 8 244
* 8 1678
+ 1714 1715
+ 1716 0
+ 1715 0
+ 1714 1718
= 1717 1719
* 20 1678
+ 1721 8
+ 1722 0
+ 1721 11
= 1723 1724
all 1725
spec 26 1706 266
spec 1726 1707 1727
spec 1720 1708 1728
+ 1712 247
+ 1716 1689
= 1731 1717
+ 226 0
+ 0 226
= 1733 1734
spec 18 123 266
spec 1735 108 1736
refl 1730
law 1738
subst 1732 247 1708 1737 1739
+ 0 1689
= 1690 1741
= 1688 0
+ 226 244
* 1744 0
+ 244 1678
* 1746 8
= 1747 0
+ 251 249
+ 1681 1679
= 1750 0
+ 1706 249
+ 1714 1679
+ 1714 0
= 1753 1754
* 1678 0
* 0 1678
= 1756 1757
spec 72 244 266
spec 1758 0 1759
refl 1752
law 1761
subst 1755 249 1707 1760 1762
+ 0 1679
= 1750 1764
= 249 1707
spec 72 226 266
spec 1766 0 1767
refl 1749
law 1769
subst 1765 251 1706 1768 1770
subst 1751 1752 1712 1763 1771
* 1746 0
+ 249 1756
= 1773 1774
+ 1678 8
* 1776 0
+ 1756 65
= 1777 1778
all 1779
spec 86 226 266
spec 1780 244 1781
spec 1775 0 1782
subst 1748 1749 1712 1772 1783
= 1688 70
+ 1678 0
+ 0 1678
= 1786 1787
spec 18 244 266
spec 1788 226 1789
refl 1685
law 1791
subst 1785 245 1744 1790 1792
subst 1743 1745 1712 1784 1793
subst 1742 1685 1712 1794 1703
subst 1691 1730 1713 1740 1795
subst 1691 1713 1710 1729 1796
subst 1711 1686 1710 1797 1703
+ 1707 123
+ 1706 108
+ 1799 1800
+ 1715 226
+ 1714 123
+ 1802 1803
= 1804 0
+ 1706 1708
+ 1707 1806
+ 1715 1754
= 1808 1719
v n8
* 20 1810
+ 1811 11
+ 1811 0
+ 8 1813
= 1812 1814
all 1815
spec 37 1707 266
spec 1816 1706 1817
spec 1809 1708 1818
+ 123 1800
+ 1707 1820
+ 226 1803
+ 1715 1822
= 1823 1718
= 1822 0
+ 1706 247
+ 1714 1689
= 1827 1754
refl 1826
law 1829
subst 1828 247 1708 1737 1830
+ 226 1754
+ 1714 1733
= 1832 1833
+ 244 11
+ 244 0
+ 8 1836
= 1835 1837
all 1838
spec 37 123 266
spec 1839 1706 1840
spec 1834 108 1841
subst 1825 1826 1806 1831 1842
refl 1821
law 1844
subst 1824 1820 1806 1843 1845
+ 1802 0
+ 1715 1733
= 1847 1848
+ 1811 8
+ 1850 0
= 1851 1812
all 1852
spec 26 1707 266
spec 1853 123 1854
spec 1849 1800 1855
subst 1805 1821 1807 1846 1856
subst 1805 1807 1710 1819 1857
+ 1799 252
+ 1802 1682
= 1860 1847
+ 0 123
= 1682 1862
refl 252
law 1864
subst 1863 251 1706 1768 1865
refl 1859
law 1867
subst 1861 252 1800 1866 1868
+ 0 1682
= 1683 1870
= 1680 1734
refl 250
law 1873
subst 1872 249 1707 1760 1874
refl 253
law 1876
subst 1871 250 1799 1875 1877
subst 1684 1859 1801 1869 1878
subst 1684 1801 1710 1858 1879
subst 1684 1710 1686 1798 1880
subst 1684 1686 234 1705 1881
intro 1882
intro 1883
gen 1884
gen 1885
gen 1886
gen 1887
gen 1888
gen 1889
gen 1890
mp 263 1677 1891
intro 1892
* 226 8
+ 1894 123
* 244 1895
= 1896 0
* 227 0
+ 1898 229
* 244 226
* 1900 8
* 244 123
+ 1901 1902
= 1903 0
+ 76 229
+ 1693 1902
= 1906 1695
refl 1905
law 1908
subst 1907 229 8 266 1909
+ 70 1902
= 1903 1911
refl 1899
law 1913
subst 1912 227 20 266 1914
subst 1904 1905 234 1910 1915
* 123 226
* 0 1917
* 108 226
+ 1918 1919
= 0 1903
+ 1918 229
* 226 244
* 8 1923
+ 1924 1902
+ 1924 0
= 1925 1926
spec 1766 108 1767
refl 1922
law 1929
subst 1927 229 1919 1928 1930
+ 0 1902
= 1903 1932
= 1901 0
* 1917 0
* 1923 8
= 1936 0
* 123 1706
* 226 1714
= 1939 0
* 0 123
* 1941 226
* 8 226
* 1943 0
* 8 251
= 1944 1945
spec 92 0 266
spec 91 123 1947
spec 1946 226 1948
* 231 226
* 1894 244
= 1951 1707
= 251 1706
spec 72 123 266
spec 1953 0 1954
refl 1950
law 1956
subst 1952 231 1941 1955 1957
= 0 1951
* 1894 0
* 226 65
= 1960 1961
* 1681 0
* 244 65
= 1963 1964
all 1965
spec 92 123 266
spec 1966 0 1967
spec 1962 226 1968
subst 1959 1950 1938 1969 1957
subst 1940 1950 1942 1958 1970
subst 1940 1942 1918 1949 1971
* 123 251
* 226 1681
= 1974 251
refl 1973
law 1976
subst 1975 251 1706 1768 1977
* 1923 0
* 226 249
= 1979 1980
spec 1966 226 1967
spec 1981 0 1982
subst 1937 1973 1938 1978 1983
subst 1937 1938 1918 1972 1984
= 1901 70
spec 1766 123 1767
refl 1898
law 1988
subst 1986 227 1917 1987 1989
subst 1934 1935 1918 1985 1990
subst 1933 1898 1918 1991 1914
subst 1904 1922 1920 1931 1992
subst 1921 1899 1920 1993 1914
+ 1941 108
* 226 1995
+ 1943 123
* 244 1997
= 1998 0
* 226 1941
+ 2000 229
* 244 1943
+ 2002 1902
= 2003 0
= 2003 1932
= 2002 0
* 0 227
* 8 1900
= 2008 65
refl 2007
law 2010
subst 2009 227 1917 1987 2011
* 1706 123
* 1714 0
* 8 249
= 2014 2015
spec 91 226 1947
spec 2016 123 2017
* 251 123
* 1681 226
= 2020 1706
refl 2019
law 2022
subst 2021 251 1706 1768 2023
= 0 2020
* 1679 0
* 1678 65
= 2026 2027
all 2028
spec 92 226 266
spec 2029 0 2030
spec 1965 123 2031
subst 2025 2019 2000 2032 2023
subst 2006 2019 2013 2024 2033
subst 2006 2013 2007 2018 2034
subst 2006 2007 1918 2012 2035
refl 2001
law 2037
subst 2005 2000 1918 2036 2038
subst 2004 1922 1920 1931 2039
+ 1943 0
* 244 2041
+ 2002 249
= 2042 2043
* 1678 11
+ 1679 1756
= 2045 2046
all 2047
spec 80 226 266
spec 2048 1941 2049
spec 2044 108 2050
subst 1999 2001 1920 2040 2051
= 1896 249
= 1895 1862
refl 232
law 2055
subst 2054 231 1941 1955 2056
refl 233
law 2058
subst 2053 232 1995 2057 2059
subst 1897 1996 1920 2052 2060
subst 1897 1920 1899 1994 2061
subst 1897 1899 234 1916 2062
intro 2063
intro 2064
gen 2065
gen 2066
gen 2067
gen 2068
gen 2069
gen 2070
mp 243 1893 2071
intro 2072
* 123 108
= 2074 0
* 8 20
* 20 108
= 2077 76
refl 2076
law 2079
subst 2078 20 0 266 2080
* 0 108
= 2074 2082
refl 218
law 2084
subst 2083 108 8 266 2085
subst 2075 2076 65 2081 2086
intro 2087
intro 2088
gen 2089
gen 2090
gen 2091
gen 2092
mp 225 2073 2093
intro 2094
+ 385 8
= 0 2096
= 2096 0
spec 6 0 266
= 2096 16
spec 55 20 266
refl 212
law 2102
subst 2100 211 1 2101 2103
subst 2098 5 0 2099 2104
subst 2097 212 0 2105 2103
subst 199 0 212 2106 266
intro 2107
gen 2108
gen 2109
gen 2110
mp 217 2095 2111
intro 2112
= 9 0
+ 0 57
spec 18 0 266
spec 17 57 2116
+ 8 57
= 0 2118
= 2118 0
s 2
s 804
= 2122 159
refl 2121
law 2124
subst 2123 2 0 943 2125
addS 0 1
law 2127
subst 2120 2121 159 2126 2128
refl 2115
law 2130
subst 2119 2115 159 2129 2131
subst 2114 2115 208 2117 2132
gen 2133
mp 210 2113 2134
intro 2135
= 247 0
+ 8 20
+ 20 108
= 2139 28
refl 2138
law 2141
subst 2140 20 0 266 2142
+ 0 108
= 247 2144
refl 200
law 2146
subst 2145 108 8 266 2147
subst 2137 2138 11 2143 2148
intro 2149
intro 2150
gen 2151
gen 2152
gen 2153
gen 2154
mp 207 2136 2155
intro 2156
imp 170 95
spec 192 0 266
spec 191 8 2159
mp 2158 2160 266
mp 178 266 2161
intro 2162
dne 2163
intro 2164
gen 2165
gen 2166
mp 197 2157 2167
intro 2168
= 0 8
imp 2170 95
spec 181 0 266
spec 180 8 2172
imp 117 95
imp 2174 316
spec 172 8 266
spec 2175 0 2176
mp 166 2177 266
mp 170 2173 2178
imp 199 117
spec 106 8 266
spec 2180 0 2181
refl 0
law 2183
subst 2170 0 8 266 2184
mp 100 2182 2185
mp 104 266 2186
intro 2187
mp 2171 2179 2188
intro 2189
gen 2190
gen 2191
mp 193 2169 2192
intro 2193
= 143 20
imp 2195 95
all 2196
imp 2197 95
spec 155 8 266
= 1606 20
imp 2200 95
all 2201
imp 2202 95
imp 104 1610
imp 2203 2204
s 123
+ 2206 0
= 2207 20
imp 2208 95
all 2209
imp 2210 95
= 2207 8
imp 2212 95
all 2213
imp 2214 95
imp 104 2215
imp 2211 2216
all 2217
spec 121 9 266
spec 2218 0 2219
spec 2205 8 2220
imp 199 95
imp 2222 1610
imp 117 2223
spec 181 8 266
spec 2224 0 2225
mp 104 2226 266
mp 174 2227 266
mp 178 2221 2228
mp 170 2229 266
mp 2198 2199 2230
intro 2231
dne 2232
intro 2233
intro 2234
gen 2235
gen 2236
mp 186 2194 2237
intro 2238
spec 164 0 266
mp 158 2240 266
= 2207 108
imp 2242 95
all 2243
imp 2244 95
spec 2243 0 266
+ 2206 8
= 2247 0
= 0 108
= 0 129
refl 131
law 2251
subst 2250 131 20 266 2252
refl 20
law 2254
subst 2249 20 131 2253 2255
= 2247 124
subst 287 8 159 266 289
+ 57 2144
+ 108 159
+ 123 9
= 0 2261
= 2261 0
+ 108 208
+ 123 1636
= 2265 0
+ 57 109
+ 123 8
+ 57 2268
= 2269 208
= 124 1862
spec 18 108 266
spec 2271 0 2272
refl 2267
law 2274
subst 2270 109 2144 2273 2275
+ 123 208
+ 57 124
= 2277 2278
+ 226 11
+ 8 1733
= 2280 2281
all 2282
spec 37 108 266
spec 2283 57 2284
spec 2279 0 2285
subst 2266 2267 2259 2276 2286
= 2261 124
refl 2260
law 2289
subst 2288 159 208 2133 2290
subst 2263 2264 2259 2287 2291
subst 2262 2260 2259 2292 2290
+ 1030 0
+ 57 123
+ 2295 8
= 2296 0
+ 2295 0
= 2298 2278
+ 1636 0
+ 57 11
= 2300 2301
all 2302
spec 26 57 266
spec 2303 108 2304
spec 2299 0 2305
subst 2297 2267 2259 2276 2306
= 2247 16
= 2206 0
+ 108 57
spec 2271 57 2272
+ 123 57
= 0 2312
= 2312 0
+ 108 1
s 2315
+ 123 1
s 2317
= 2318 159
add0 108
law 2320
refl 2316
law 2322
subst 2319 2315 108 2321 2323
addS 108 1
law 2325
subst 2314 2316 1605 2324 2326
refl 2310
law 2328
subst 2313 2310 1605 2327 2329
subst 2309 2310 1030 2311 2330
refl 1606
law 2332
subst 2308 1605 1030 2331 2333
subst 2248 2294 2259 2307 2334
subst 2248 2259 2260 2293 2335
subst 2257 159 8 2258 2336
subst 2248 131 20 2256 2337
mp 2200 2246 2338
intro 2339
mp 2245 266 2340
intro 2341
gen 2342
mp 162 2241 2343
intro 2344
dne 2345
mp 2203 266 2346
intro 2347
= 108 109
subst 2170 0 1 266 2184
= 0 2315
+ 20 1
add0 20
law 2353
refl 2352
law 2355
subst 2351 2352 20 2354 2356
subst 2349 1 0 2350 2357
subst 779 28 8 266 2358
mp 40 266 2359
intro 2360
dne 2361
mp 2203 266 2362
intro 2363
mp 158 2348 2364
intro 2365
dne 2366
mp 2203 266 2367
intro 2368
gen 2369
mp 103 266 2370
intro 2371
dne 2372
intro 2373
intro 2374
gen 2375
gen 2376
mp 182 2239 2377
intro 2378
= 11 142
imp 2380 95
all 2381
imp 2382 95
imp 194 2383
all 2384
imp 172 2385
all 2386
imp 98 95
imp 2388 334
all 2389
ind 172
spec 98 0 266
mp 98 266 2392
intro 2393
dne 2394
intro 2395
gen 2396
mp 2390 2391 2397
= 28 1605
imp 2399 95
all 2400
imp 2401 95
= 11 2206
imp 2403 95
all 2404
imp 2405 95
spec 149 0 266
spec 148 20 2407
= 124 8
imp 2409 95
all 2410
imp 2411 95
imp 2412 95
= 11 123
imp 2414 95
all 2415
imp 2416 95
imp 2413 2417
spec 2418 0 266
= 2207 9
imp 2420 95
all 2421
imp 2422 95
imp 2412 2423
spec 149 20 266
spec 2424 0 2425
mp 117 2426 266
subst 2215 159 8 2258 2427
mp 2203 266 2428
intro 2429
mp 2174 2419 2430
mp 316 2408 2431
subst 2406 159 8 2258 2432
mp 2402 266 2433
intro 2434
gen 2435
mp 162 2241 2436
intro 2437
dne 2438
mp 2383 266 2439
intro 2440
= 11 1605
imp 2442 95
all 2443
imp 2444 95
spec 98 9 266
subst 2445 1 0 2350 2446
mp 2383 266 2447
intro 2448
mp 158 2441 2449
intro 2450
dne 2451
intro 2452
gen 2453
intro 2454
gen 2455
mp 2387 2398 2456
mp 173 2379 2457
intro 2458
= 159 1
imp 2460 95
= 9 159
imp 2462 95
all 2463
imp 2464 95
imp 2461 2465
imp 164 2466
all 2467
imp 922 95
= 1 159
imp 2470 95
all 2471
imp 2472 95
imp 2469 2473
ind 164
mp 922 266 937
intro 2476
dne 2477
intro 2478
mp 2474 2475 2479
= 159 159
spec 2463 0 266
refl 159
law 2483
mp 2481 2482 2484
intro 2485
intro 2486
intro 2487
gen 2488
mp 2468 2480 2489
mp 165 2459 2490
intro 2491
nz 0
law 2493
+ 8 159
= 2495 804
+ 0 9
= 2497 2
= 9 1
imp 2498 2499
+ 0 142
= 2501 16
= 142 8
imp 2502 2503
all 2504
spec 49 159 266
spec 2505 1 2506
spec 2500 8 2507
+ 20 9
= 2509 0
+ 142 8
= 2511 0
= 0 2352
refl 804
law 2514
subst 2513 804 8 806 2515
subst 2512 8 804 2516 266
+ 57 16
= 0 2511
+ 1059 8
= 2520 0
+ 57 21
= 2522 208
= 28 45
spec 18 8 266
spec 2524 0 2525
refl 2301
law 2527
subst 2523 11 16 2526 2528
+ 1059 0
+ 57 28
= 2530 2531
spec 2303 8 2304
spec 2532 0 2533
subst 2521 2301 2518 2529 2534
= 2511 16
spec 2524 57 2525
+ 20 57
= 0 2538
= 2538 0
s 2352
= 2541 159
refl 2122
law 2543
subst 2542 804 8 806 2544
addS 8 1
law 2546
subst 2540 2122 9 2545 2547
refl 2118
law 2549
subst 2539 2118 9 2548 2550
subst 1641 2118 1636 2537 2551
refl 10
law 2553
subst 2536 9 1636 2552 2554
subst 2512 2300 2518 2535 2555
subst 2519 10 2518 2556 2554
+ 8 208
+ 20 1636
= 2559 0
+ 20 208
= 2561 2531
+ 108 11
+ 8 109
= 2563 2564
all 2565
spec 37 8 266
spec 2566 57 2567
spec 2562 0 2568
subst 2560 2301 2518 2529 2569
= 2509 28
refl 2495
law 2572
subst 2571 159 208 2133 2573
subst 2510 2558 2518 2570 2574
subst 2510 2518 10 2557 2575
subst 2510 10 804 2517 2576
mp 2496 2508 2577
mp 2460 2494 2578
mp 95 266 2579
intro 2580
gen 2581
mp 153 266 2582
intro 2583
dne 2584
intro 2585
gen 2586
mp 156 2492 2587
intro 2588
= 1606 142
imp 2590 95
all 2591
imp 2592 95
spec 2591 0 266
+ 1605 8
= 2595 159
= 0 131
refl 28
law 2598
subst 2597 28 8 266 2599
subst 287 8 28 2600 289
= 2595 0
+ 57 45
s 28
s 131
= 0 2605
= 2605 0
+ 45 57
+ 8 108
+ 2609 57
= 2610 0
+ 0 1059
= 2558 2301
spec 37 0 266
spec 36 57 2614
spec 2613 20 2615
+ 0 2538
+ 8 2310
= 2618 11
= 109 2144
spec 18 20 266
spec 2620 57 2621
refl 2617
law 2623
subst 2619 2538 1059 2622 2624
+ 2609 0
= 2626 2564
spec 26 0 266
spec 25 20 2628
spec 2627 57 2629
subst 2611 2617 2612 2625 2630
subst 2611 2612 2603 2616 2631
s 45
= 0 2610
+ 45 1
s 2635
+ 2609 1
s 2637
= 2638 159
add0 45
law 2640
refl 2636
law 2642
subst 2639 2635 45 2641 2643
addS 45 1
law 2645
subst 2611 2636 2633 2644 2646
refl 2608
law 2648
subst 2634 2608 2633 2647 2649
= 2605 159
spec 2620 0 2621
refl 2604
law 2653
subst 2651 28 45 2652 2654
subst 2607 2633 2608 2650 2655
subst 2607 2608 2603 2632 2656
subst 2606 2604 2603 2657 2654
+ 1030 8
= 2659 0
+ 57 131
= 2661 208
refl 2531
law 2663
subst 2662 28 45 2652 2664
= 2294 2267
spec 2303 20 2304
spec 2666 0 2667
subst 2660 2531 2603 2665 2668
= 2595 16
= 1605 0
= 0 2310
= 2310 0
= 2316 159
refl 2541
law 2675
subst 2674 2352 20 2354 2676
addS 20 1
law 2678
subst 2673 2541 142 2677 2679
refl 2538
law 2681
subst 2672 2538 142 2680 2682
subst 2671 2538 1059 2622 2683
refl 143
law 2685
subst 2670 142 1059 2684 2686
subst 2602 2530 2603 2669 2687
subst 2602 2603 2604 2658 2688
subst 2596 28 8 2601 2689
mp 144 2594 2690
intro 2691
mp 2593 266 2692
intro 2693
gen 2694
mp 103 266 2695
intro 2696
dne 2697
intro 2698
gen 2699
gen 2700
mp 150 2589 2701
intro 2702
+ 226 108
+ 2704 0
= 2705 129
imp 2706 95
all 2707
imp 2708 95
+ 244 123
+ 2710 0
= 2711 2704
imp 2712 95
all 2713
imp 2714 95
+ 2704 11
= 2716 129
spec 2713 11 266
+ 2710 21
= 2719 2144
+ 226 8
= 0 226
+ 244 20
= 0 2723
refl 2721
law 2725
subst 2724 2721 123 266 2726
refl 123
law 2728
subst 2722 123 2721 2727 2729
+ 2723 0
= 2719 2731
= 0 2268
refl 109
law 2734
subst 2733 109 20 266 2735
subst 2249 20 109 2736 2255
= 2719 0
+ 108 226
+ 8 2739
+ 0 2740
+ 2721 109
+ 2723 2268
= 0 2743
= 2743 0
+ 8 226
+ 2746 2144
+ 20 244
+ 8 123
+ 2748 2749
= 2750 0
+ 0 2739
+ 8 2752
spec 2566 0 2567
spec 35 2739 2754
+ 226 2144
+ 8 2756
+ 244 2749
+ 20 2758
= 2759 28
= 2758 0
+ 0 2704
+ 8 2710
= 2763 11
+ 0 244
= 1836 2765
spec 18 226 266
spec 2766 108 2767
refl 2762
law 2769
subst 2764 2704 2739 2768 2770
+ 1678 11
+ 8 1786
= 2772 2773
all 2774
spec 37 226 266
spec 2775 0 2776
spec 1838 108 2777
subst 2761 2762 2752 2771 2778
refl 2757
law 2780
subst 2760 2756 2752 2779 2781
+ 2748 0
+ 20 1836
= 2783 2784
+ 131 0
= 2786 2563
all 2787
spec 26 8 266
spec 2788 226 2789
spec 2785 2144 2790
subst 2751 2757 2753 2782 2791
subst 2751 2753 2741 2755 2792
+ 2746 109
+ 2748 2268
= 2795 2783
refl 2794
law 2797
subst 2796 109 2144 2273 2798
+ 0 2268
= 2743 2800
spec 2766 8 2767
refl 2742
law 2803
subst 2801 2721 2746 2802 2804
subst 2745 2794 2747 2799 2805
subst 2745 2747 2741 2793 2806
subst 2744 2742 2741 2807 2804
+ 2739 16
+ 123 244
+ 2810 2138
= 2811 0
+ 0 2746
+ 108 2813
+ 8 2748
+ 123 2815
= 2816 0
+ 108 2746
+ 0 2818
+ 123 2748
+ 8 2820
= 2821 11
+ 123 28
+ 20 124
= 2823 2824
spec 2283 8 2284
spec 2825 226 2826
refl 2819
law 2828
subst 2822 2818 2740 2827 2829
+ 123 11
+ 8 124
= 2831 2832
spec 2283 0 2284
spec 2833 2746 2834
subst 2817 2819 2741 2830 2835
+ 226 16
+ 108 2837
+ 244 2138
+ 123 2839
= 2840 124
= 2839 0
+ 0 2721
+ 8 2723
= 2844 11
refl 2843
law 2846
subst 2845 2721 2746 2802 2847
spec 1838 8 2777
subst 2842 2843 2813 2848 2849
refl 2838
law 2851
subst 2841 2837 2813 2850 2852
+ 2810 0
+ 123 1836
= 2854 2855
+ 2721 0
= 2857 2280
all 2858
spec 26 108 266
spec 2859 226 2860
spec 2856 16 2861
subst 2812 2838 2814 2853 2862
subst 2812 2814 2741 2836 2863
+ 2739 11
+ 2810 21
= 2866 2854
refl 2865
law 2868
subst 2867 11 16 2526 2869
+ 0 21
= 2719 2871
refl 2716
law 2873
subst 2872 2704 2739 2768 2874
subst 2738 2865 2809 2870 2875
subst 2738 2809 2741 2864 2876
subst 2738 2741 2742 2808 2877
subst 2732 109 20 2737 2878
subst 2720 2721 123 2730 2879
mp 2717 2718 2880
intro 2881
mp 2715 266 2882
intro 2883
gen 2884
mp 112 266 2885
intro 2886
dne 2887
mp 2709 266 2888
intro 2889
gen 2890
mp 127 266 2891
intro 2892
dne 2893
intro 2894
intro 2895
gen 2896
gen 2897
gen 2898
gen 2899
mp 141 2703 2900
intro 2901
= 124 20
imp 2903 95
all 2904
imp 2905 95
= 1733 108
imp 2907 95
all 2908
imp 2909 95
= 2831 20
spec 2908 11 266
+ 226 21
= 2913 0
= 2913 16
= 0 123
+ 226 20
= 0 2917
refl 2268
law 2919
subst 2918 2268 108 266 2920
refl 108
law 2922
subst 2916 108 2268 2921 2923
+ 0 2749
+ 2268 0
+ 2917 8
= 0 2927
= 2927 0
+ 2749 0
+ 20 226
+ 2931 8
= 2932 0
+ 8 1862
spec 35 123 2754
+ 20 2721
= 2936 28
spec 1735 0 1736
refl 2832
law 2939
subst 2937 124 1862 2938 2940
+ 2931 0
+ 20 1733
= 2942 2943
spec 2788 123 2789
spec 2944 0 2945
subst 2933 2832 2934 2941 2946
subst 2933 2934 2925 2935 2947
= 2927 16
spec 1735 8 1736
refl 2926
law 2951
subst 2949 2268 2749 2950 2952
subst 2929 2930 2925 2948 2953
subst 2928 2926 2925 2954 2952
+ 123 16
+ 226 2138
= 2957 0
+ 8 2917
= 2959 11
refl 2800
law 2961
subst 2960 2268 2749 2950 2962
spec 1839 0 1840
spec 2282 8 2964
subst 2958 2800 2925 2963 2965
= 2913 1733
refl 2831
law 2968
subst 2967 11 16 2526 2969
subst 2914 2956 2925 2966 2970
subst 2914 2925 2926 2955 2971
subst 2915 2268 108 2924 2972
subst 2914 109 20 2737 2973
mp 2911 2912 2974
intro 2975
mp 2910 266 2976
intro 2977
gen 2978
mp 112 266 2979
intro 2980
dne 2981
mp 2906 266 2982
intro 2983
gen 2984
mp 112 266 2985
intro 2986
dne 2987
intro 2988
intro 2989
gen 2990
gen 2991
gen 2992
mp 122 2902 2993
intro 2994
= 804 0
spec 102 1 266
= 2352 0
subst 2998 8 0 266 806
mp 2996 2997 2999
intro 3000
intro 3001
gen 3002
gen 3003
mp 107 2995 3004
intro 3005
spec 96 0 266
mp 6 3007 2099
intro 3008
gen 3009
mp 99 3006 3010
intro 3011
* 75 159
* 8 159
* 20 3014
= 3013 3015
imp 90 3016
all 3017
* 65 1
* 8 51
= 3019 3020
ind 90
* 75 1
= 3023 0
* 20 1
= 3025 76
= 0 285
refl 51
law 3028
subst 3027 51 1 292 3029
refl 285
law 3031
subst 3026 1 51 3030 3032
= 0 3025
mul0 8
law 3035
subst 3034 285 1 3036 3032
subst 1050 285 3020 3033 3037
mul0 65
law 3039
subst 3024 1 3020 3038 3040
mp 3021 3022 3041
* 218 9
= 3043 0
+ 88 75
* 218 8
+ 3046 218
= 3047 0
+ 89 75
* 108 75
+ 3050 218
= 3051 0
+ 65 8
* 20 3053
+ 75 20
* 108 3055
* 108 0
= 3056 3057
* 20 9
= 0 3059
mulS 8 0
law 3061
refl 3014
law 3063
subst 3060 3014 3053 3062 3064
refl 3054
law 3066
subst 3058 3053 3014 3065 3067
= 0 3056
+ 75 0
* 108 3070
+ 3050 3057
= 3071 3072
* 123 11
* 123 8
+ 3075 231
= 3074 3076
all 3077
spec 80 20 266
spec 3078 65 3079
spec 3073 8 3080
subst 3069 3054 3049 3081 3067
subst 3052 3054 3015 3068 3082
+ 0 218
= 3047 3084
refl 3045
law 3086
subst 3085 88 89 266 3087
subst 3048 3049 3015 3083 3088
mulS 75 0
law 3090
subst 3044 3045 3015 3089 3091
intro 3092
gen 3093
mp 3018 3042 3094
gen 3095
gen 3096
mp 93 3012 3097
intro 3098
* 200 8
= 3100 0
* 0 21
* 8 200
= 3103 0
+ 827 70
* 8 108
+ 3106 2076
= 3107 0
+ 76 70
+ 1693 2076
= 3110 1695
spec 72 0 266
spec 71 8 3112
refl 3109
law 3114
subst 3111 70 65 3113 3115
+ 0 2076
= 3107 3117
spec 71 20 3112
refl 3105
law 3120
subst 3118 827 76 3119 3121
subst 3108 3109 83 3116 3122
* 8 109
+ 3106 65
= 3124 3125
spec 80 0 266
spec 79 20 3127
spec 3126 8 3128
subst 3104 3105 83 3123 3129
* 200 0
* 0 200
= 3131 3132
spec 72 21 266
spec 3133 0 3134
subst 3101 3102 83 3130 3135
gen 3136
gen 3137
gen 3138
mp 87 3099 3139
intro 3140
* 20 2495
* 20 159
+ 75 3143
= 3142 3144
imp 78 3145
all 3146
* 8 2
+ 65 285
= 3148 3149
ind 78
* 20 804
= 3152 0
= 75 0
+ 65 1
+ 75 1
= 3156 3070
refl 3155
law 3158
subst 3157 1 285 3037 3159
= 0 3156
add0 65
law 3162
subst 3161 3155 65 3163 3159
subst 3154 3155 3149 3160 3164
= 3152 76
refl 3148
law 3167
subst 3166 2 0 943 3168
subst 3153 65 3149 3165 3169
mp 3150 3151 3170
* 108 2509
= 3172 0
* 20 12
s 21
* 108 3175
= 3176 0
+ 74 20
* 108 21
+ 3179 108
= 3180 0
+ 77 20
+ 218 1693
+ 3183 108
= 3184 0
+ 76 20
+ 75 3186
+ 1693 108
+ 218 3188
+ 218 0
= 3189 3190
* 108 9
= 0 3192
mulS 20 0
law 3194
refl 3143
law 3196
subst 3193 3143 3186 3195 3197
refl 3187
law 3199
subst 3191 3186 3143 3198 3200
+ 3183 0
+ 218 1695
= 3202 3203
+ 2074 8
+ 3205 0
+ 2074 11
= 3206 3207
all 3208
spec 26 75 266
spec 3209 76 3210
spec 3204 20 3211
subst 3185 3187 3144 3201 3212
= 3180 2144
refl 3178
law 3215
subst 3214 74 77 266 3216
subst 3181 3182 3144 3213 3217
mulS 20 11
law 3219
subst 3177 3178 3144 3218 3220
= 3172 3057
addS 8 0
law 3223
refl 3142
law 3225
subst 3222 2495 12 3224 3226
subst 3173 3174 3144 3221 3227
intro 3228
gen 3229
mp 3147 3171 3230
gen 3231
gen 3232
mp 81 3141 3233
intro 3234
* 159 8
= 3014 3236
imp 71 3237
all 3238
= 51 54
ind 71
= 0 339
refl 54
law 3243
subst 3242 54 1 818 3244
subst 286 1 54 3245 292
mp 3240 3241 3246
= 3059 0
= 3055 0
+ 70 8
* 9 20
= 0 3251
spec 68 0 266
spec 67 8 3253
refl 3236
law 3255
subst 3252 3236 3250 3254 3256
= 3055 45
refl 3053
law 3259
subst 3258 65 70 266 3260
subst 3249 3250 3236 3257 3261
subst 3248 3053 3236 3262 3062
intro 3263
gen 3264
mp 3239 3247 3265
gen 3266
mp 73 3235 3267
intro 3268
* 9 159
+ 3014 159
= 3270 3271
imp 67 3272
all 3273
* 159 1
+ 51 1
= 3275 3276
ind 67
* 9 1
= 3279 0
+ 285 1
= 0 3281
add0 51
law 3283
refl 3276
law 3285
subst 3282 3276 51 3284 3286
subst 1050 51 3276 3287 3030
mul0 159
law 3289
subst 3280 1 3276 3288 3290
mp 3277 3278 3291
* 142 9
= 3293 0
+ 64 9
* 142 8
+ 3296 142
= 3297 0
+ 66 9
+ 75 8
+ 3300 142
= 3301 0
+ 66 8
s 3303
+ 3300 20
s 3305
= 3306 0
+ 3053 0
s 3308
+ 3055 8
s 3310
= 3311 0
+ 3053 159
+ 3055 9
= 3314 2497
refl 3313
law 3316
subst 3315 3053 3014 3065 3317
= 0 3314
addS 3053 0
law 3320
subst 3319 3313 3309 3321 3317
subst 3312 3313 3271 3318 3322
= 3306 159
+ 3300 0
+ 3070 8
= 3325 3326
+ 218 8
+ 3328 0
+ 3190 8
= 3329 3330
all 3331
spec 32 65 266
spec 3332 0 3333
spec 3327 8 3334
refl 3304
law 3336
subst 3324 3303 3308 3335 3337
subst 3307 3309 3271 3323 3338
addS 66 8
law 3340
subst 3302 3304 3271 3339 3341
= 3297 2501
refl 3295
law 3344
subst 3343 64 66 266 3345
subst 3298 3299 3271 3342 3346
mulS 9 0
law 3348
subst 3294 3295 3271 3347 3349
intro 3350
gen 3351
mp 3274 3292 3352
gen 3353
mp 69 3269 3354
intro 3355
* 57 159
= 3357 159
imp 62 3358
all 3359
ind 62
mul0 57
law 3362
mp 691 3361 3363
* 57 9
= 3365 0
= 414 0
s 514
s 418
= 3369 0
s 61
s 413
= 3372 159
refl 3371
law 3374
subst 3373 61 0 266 3375
= 3369 159
add0 61
law 3378
refl 3368
law 3380
subst 3377 514 61 3379 3381
subst 3370 3371 159 3376 3382
addS 61 1
law 3384
subst 3367 3368 159 3383 3385
mulS 57 0
law 3387
subst 3366 517 159 3386 3388
intro 3389
gen 3390
mp 3360 3364 3391
mp 63 3356 3392
intro 3393
= 401 0
+ 51 0
+ 285 8
= 3397 0
= 3397 16
refl 3396
law 3400
subst 3399 51 1 292 3401
subst 3398 5 0 2099 3402
mulS 0 1
law 3404
subst 3395 3396 0 3403 3405
gen 3406
mp 60 3394 3407
intro 3408
* 1 159
= 3410 1
imp 55 3411
all 3412
ind 55
mul0 1
law 3415
mp 889 3414 3416
* 1 9
= 3418 0
= 602 0
add0 54
law 3421
subst 3420 54 1 266 3422
mulS 1 0
law 3424
subst 3419 639 1 3423 3425
intro 3426
gen 3427
mp 3413 3417 3428
mp 56 3409 3429
intro 3430
gen 292
mp 53 3431 3432
intro 3433
= 109 28
= 108 20
imp 3435 3436
= 124 11
= 123 8
imp 3438 3439
all 3440
spec 43 20 266
spec 3441 8 3442
spec 3437 0 3443
= 131 0
= 2609 0
spec 17 8 2116
subst 3446 16 11 3447 266
subst 3445 45 11 3448 2652
mp 39 3444 3449
intro 3450
gen 3451
gen 3452
gen 3453
mp 50 3434 3454
intro 3455
+ 20 159
= 3457 2495
imp 3458 40
imp 41 3459
all 3460
= 804 2
imp 3462 100
ind 41
subst 2998 2 0 943 266
subst 199 804 0 3465 2516
intro 3466
mp 3463 3464 3467
= 2604 12
inj 28 11
law 3470
+ 108 9
= 3472 0
subst 3473 2495 12 3224 266
= 0 3472
addS 20 0
law 3476
refl 3457
law 3478
subst 3475 3457 2604 3477 3479
subst 2607 3457 12 3474 3480
mp 3469 3471 3481
mp 39 266 3482
intro 3483
intro 3484
gen 3485
mp 3461 3468 3486
gen 3487
gen 3488
mp 44 3456 3489
intro 3490
+ 108 21
= 3492 0
+ 200 8
= 3494 0
+ 2138 0
+ 2139 0
+ 20 109
= 3497 3498
spec 2788 20 2789
spec 3499 0 3500
= 3494 16
spec 2620 8 2621
refl 22
law 3504
subst 3502 21 2138 3503 3505
subst 3495 3496 34 3501 3506
= 0 3494
+ 200 0
+ 108 28
= 3509 3510
= 2926 2831
all 3512
spec 26 20 266
spec 3513 8 3514
spec 3511 0 3515
subst 3508 22 23 3516 3505
subst 3493 22 34 3507 3517
gen 3518
gen 3519
gen 3520
mp 38 3491 3521
intro 3522
+ 20 16
+ 131 20
= 0 3525
spec 3513 0 3514
spec 2787 8 3527
refl 29
law 3529
subst 3526 29 3524 3528 3530
= 3492 109
refl 23
law 3533
subst 3532 11 16 2526 3534
subst 3493 3524 29 3531 3535
subst 3495 23 29 3536 3516
gen 3537
gen 3538
gen 3539
mp 33 3523 3540
intro 3541
+ 21 159
+ 20 2495
= 3543 3544
imp 24 3545
all 3546
+ 11 1
+ 8 2
= 3548 3549
ind 24
+ 21 1
= 3552 0
= 21 28
= 0 804
refl 2
law 3556
subst 3555 2 0 943 3557
refl 11
law 3559
subst 3554 0 2 3558 3560
add0 11
law 3562
subst 3553 11 3549 3561 3563
mp 3550 3551 3564
+ 200 9
= 3566 0
s 22
s 3494
= 3569 0
s 23
s 3492
= 3572 0
+ 20 12
+ 108 3175
= 3575 109
= 0 2509
subst 3577 2495 12 3224 2573
refl 3574
law 3579
subst 3576 12 2495 3578 3580
= 0 3575
addS 20 11
law 3583
subst 3582 3574 3571 3584 3580
subst 3573 3574 3544 3581 3585
= 3569 159
refl 3568
law 3588
subst 3587 22 23 266 3589
subst 3570 3571 3544 3586 3590
addS 21 0
law 3592
subst 3567 3568 3544 3591 3593
intro 3594
gen 3595
mp 3547 3565 3596
gen 3597
gen 3598
mp 27 3542 3599
intro 3600
+ 159 8
= 2495 3602
imp 17 3603
all 3604
= 2 5
ind 17
= 0 798
refl 5
law 3609
subst 3608 5 0 2099 3610
subst 2996 0 5 3611 943
mp 3606 3607 3612
= 3175 0
s 16
+ 9 20
= 0 3616
spec 14 0 266
spec 13 8 3618
refl 3602
law 3620
subst 3617 3602 3615 3619 3621
= 3175 159
refl 12
law 3624
subst 3623 11 16 266 3625
subst 3614 3615 3602 3622 3626
subst 2510 12 3602 3627 3224
intro 3628
gen 3629
mp 3605 3613 3630
gen 3631
mp 19 3601 3632
intro 3633
+ 9 159
s 2495
= 3635 3636
imp 13 3637
all 3638
+ 159 1
= 3640 2121
ind 13
+ 9 1
= 3643 0
subst 2462 0 2 3558 2484
add0 159
law 3646
subst 3644 159 2121 3645 3647
mp 3641 3642 3648
+ 142 9
= 3650 0
s 10
s 2511
= 3653 0
s 12
s 3175
= 3656 159
refl 3655
law 3658
subst 3657 12 2495 3578 3659
= 3653 159
refl 3652
law 3662
subst 3661 10 12 266 3663
subst 3654 3655 3636 3660 3664
addS 9 0
law 3666
subst 3651 3652 3636 3665 3667
intro 3668
gen 3669
mp 3639 3649 3670
gen 3671
mp 15 3634 3672
intro 3673
+ 1 159
= 3675 159
imp 6 3676
all 3677
ind 6
mp 426 3679 949
+ 1 9
= 3681 0
s 5
s 798
= 3684 159
refl 3683
law 3686
subst 3685 5 0 266 3687
addS 1 0
law 3689
subst 3682 3683 159 3688 3690
intro 3691
gen 3692
mp 3678 3680 3693
mp 7 3674 3694
intro 3695
gen 943
mp 4 3696 3697"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 12 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → (((∀ n2 : Nat, (((((n0 * (Nat.succ 0)) + (0 * n1)) + n2) = ((0 * (Nat.succ 0)) + (0 * n1))) → False)) → False) → (((n0 = 0) → ((n1 = (Nat.succ 0)) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) → ((∃ n2 : Nat, ((((n0 * (Nat.succ 0)) + (0 * n1)) + n2) = ((0 * (Nat.succ 0)) + (0 * n1)))) → ((n0 = 0) ∧ (n1 = (Nat.succ 0))))))) :=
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
