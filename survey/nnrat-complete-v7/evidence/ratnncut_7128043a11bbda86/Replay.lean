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
v n0
+ 1 2
v n4
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
= 3 10
imp 11 6
all 12
imp 13 6
v n6
+ 15 2
v n5
= 16 17
imp 18 6
all 19
imp 20 6
v n2
+ 22 2
v n3
= 23 24
imp 25 6
all 26
imp 27 6
* 15 10
* 22 4
+ 29 30
+ 31 2
* 17 10
* 24 4
+ 33 34
= 32 35
imp 36 6
all 37
imp 38 6
imp 28 39
imp 21 40
s 22
+ 42 2
= 43 24
imp 44 6
all 45
imp 46 6
s 31
+ 48 2
= 49 35
imp 50 6
all 51
imp 52 6
imp 47 53
imp 21 54
imp 55 6
imp 41 56
imp 57 6
imp 14 58
imp 9 59
all 60
all 61
all 62
all 63
all 64
all 65"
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
* 54 0
= 55 0
all 56
* 9 0
* 8 0
+ 59 0
= 58 60
all 61
all 62
* 0 8
= 59 64
all 65
all 66
* 20 11
* 20 8
* 20 0
+ 69 70
= 68 71
all 72
all 73
all 74
* 21 0
+ 70 59
= 76 77
all 78
all 79
all 80
= 11 8
bot
imp 82 83
all 84
imp 85 83
all 86
= 5 8
imp 88 83
all 89
imp 90 83
all 91
= 8 0
= 28 8
imp 94 83
all 95
imp 96 83
imp 93 97
all 98
all 99
v n3
+ 101 0
= 102 20
imp 103 83
all 104
imp 105 83
= 102 8
imp 107 83
all 108
imp 109 83
imp 97 110
imp 106 111
all 112
all 113
all 114
v n4
+ 116 0
= 117 101
imp 118 83
all 119
imp 120 83
+ 116 20
+ 122 0
+ 101 8
= 123 124
imp 125 83
all 126
imp 127 83
imp 97 128
imp 121 129
all 130
all 131
all 132
all 133
* 116 20
+ 135 0
* 101 8
= 136 137
imp 138 83
all 139
imp 140 83
imp 97 141
imp 121 142
all 143
all 144
all 145
all 146
s 20
+ 148 0
= 149 9
imp 150 83
all 151
imp 152 83
imp 97 153
all 154
all 155
= 10 8
imp 157 83
all 158
imp 159 83
imp 160 83
all 161
= 0 1
imp 163 83
s 0
= 8 165
imp 166 83
all 167
imp 168 83
imp 164 169
all 170
imp 97 83
= 11 20
imp 173 83
all 174
imp 175 83
imp 172 176
all 177
all 178
imp 93 83
= 149 8
imp 181 83
all 182
imp 183 83
imp 180 184
imp 97 185
all 186
all 187
= 10 20
imp 189 83
all 190
imp 191 83
imp 172 192
all 193
all 194
imp 184 83
imp 196 176
all 197
all 198
= 101 8
= 20 0
+ 101 20
= 202 11
imp 201 203
imp 200 204
all 205
all 206
all 207
all 208
+ 54 0
= 165 210
all 211
* 1 20
+ 213 0
= 8 214
imp 93 215
all 216
all 217
all 218
v n6
v n5
+ 220 221
= 222 20
+ 116 101
= 224 8
* 220 0
+ 226 116
* 221 0
+ 228 101
+ 227 229
+ 70 8
= 230 231
imp 225 232
imp 223 233
all 234
all 235
all 236
all 237
all 238
all 239
all 240
s 116
+ 242 0
= 243 101
imp 244 83
all 245
imp 246 83
= 210 20
imp 248 83
all 249
imp 250 83
s 135
+ 252 0
= 253 137
imp 254 83
all 255
imp 256 83
imp 97 257
imp 251 258
imp 247 259
all 260
all 261
all 262
all 263
+ 220 0
= 265 221
imp 266 83
all 267
imp 268 83
= 149 101
imp 270 83
all 271
imp 272 83
* 220 8
* 20 116
+ 274 275
s 276
+ 277 0
* 221 8
* 101 116
+ 279 280
= 278 281
imp 282 83
all 283
imp 284 83
imp 273 285
imp 269 286
= 28 101
imp 288 83
all 289
imp 290 83
+ 276 0
= 292 281
imp 293 83
all 294
imp 295 83
imp 291 296
imp 269 297
hyp
+ 274 0
= 300 279
imp 301 83
all 302
imp 303 83
+ 275 0
= 305 280
imp 306 83
all 307
imp 308 83
* 220 20
= 11 310
imp 311 83
all 312
imp 313 83
* 101 221
+ 315 0
* 116 221
= 316 317
imp 318 83
all 319
imp 320 83
+ 8 315
+ 322 0
+ 310 317
= 323 324
imp 325 83
all 326
imp 327 83
imp 321 328
imp 314 329
* 116 220
+ 331 0
* 221 220
= 332 333
imp 334 83
all 335
imp 336 83
+ 8 331
+ 338 0
+ 20 333
= 339 340
imp 341 83
all 342
imp 343 83
imp 337 344
imp 176 345
all 346
* 116 0
v n7
* 220 349
= 102 350
imp 351 83
all 352
imp 353 83
+ 8 101
+ 355 0
+ 20 350
= 356 357
imp 358 83
all 359
imp 360 83
imp 354 361
imp 176 362
all 363
all 364
* 8 101
= 102 116
imp 367 83
all 368
imp 369 83
+ 20 116
= 356 371
imp 372 83
all 373
imp 374 83
imp 370 375
imp 176 376
all 377
all 378
all 379
* 20 101
s 371
+ 382 0
= 383 355
imp 384 83
all 385
imp 386 83
imp 387 83
+ 101 221
s 389
+ 390 0
= 391 8
imp 392 83
all 393
imp 394 83
imp 395 83
= 11 389
imp 397 83
all 398
imp 399 83
imp 396 400
spec 198 355 299
spec 401 45 402
+ 371 355
s 404
+ 405 0
= 406 404
imp 407 83
all 408
imp 409 83
+ 355 45
spec 161 411 299
+ 355 382
+ 413 0
= 414 404
imp 415 83
all 416
imp 417 83
= 406 413
imp 419 83
all 420
imp 421 83
+ 389 371
s 423
+ 424 0
+ 371 390
= 425 426
imp 427 83
all 428
imp 429 83
+ 426 0
= 431 8
imp 432 83
all 433
imp 434 83
= 425 8
imp 436 83
all 437
imp 438 83
imp 435 439
imp 430 440
+ 116 220
+ 442 389
s 443
+ 444 0
= 445 20
imp 446 83
all 447
imp 448 83
= 445 8
imp 450 83
all 451
imp 452 83
imp 97 453
imp 449 454
all 455
s 355
+ 45 457
s 411
spec 114 459 299
spec 456 458 460
spec 441 411 461
+ 459 1
= 463 458
spec 420 1 299
+ 405 1
= 466 0
* 54 8
* 54 20
* 54 101
+ 470 54
+ 469 471
+ 468 472
+ 55 473
= 0 413
= 413 0
* 1 8
* 1 101
+ 478 1
+ 469 479
+ 477 480
+ 55 481
+ 213 471
+ 468 483
+ 51 484
+ 482 485
+ 481 484
= 487 473
+ 54 1
= 489 54
* 1 116
+ 491 1
+ 470 492
+ 213 493
* 54 116
+ 495 54
+ 478 496
+ 469 497
+ 494 498
+ 470 496
+ 469 500
= 499 501
+ 55 494
+ 51 498
+ 503 504
+ 55 501
= 505 506
imp 502 507
imp 490 508
* 1 221
+ 510 1
+ 495 511
+ 478 512
* 54 221
+ 514 54
+ 491 515
+ 470 516
+ 513 517
= 518 8
+ 55 513
+ 51 517
+ 520 521
+ 55 8
= 522 523
imp 519 524
imp 490 525
all 526
= 489 20
* 1 220
+ 529 1
+ 514 530
+ 491 531
* 54 220
+ 533 54
+ 510 534
+ 495 535
+ 532 536
= 537 8
+ 55 532
+ 51 536
+ 539 540
= 541 231
imp 538 542
imp 528 543
all 544
all 545
* 1 349
+ 547 1
+ 533 548
+ 510 549
+ 550 101
= 551 8
+ 55 550
+ 51 101
+ 553 554
= 555 231
imp 552 556
imp 528 557
all 558
all 559
all 560
+ 55 116
+ 562 554
= 563 231
imp 225 564
imp 528 565
all 566
all 567
all 568
all 569
+ 54 221
= 571 20
+ 562 229
= 573 231
imp 225 574
imp 572 575
all 576
all 577
all 578
all 579
all 580
spec 240 54 299
spec 581 1 582
spec 570 481 583
spec 561 484 584
spec 546 54 585
spec 527 473 586
spec 509 0 587
spec 3 54 299
mp 490 588 589
+ 480 483
= 591 472
+ 1 54
= 593 54
+ 493 497
= 595 500
+ 51 493
+ 55 497
+ 597 598
+ 55 500
= 599 600
imp 596 601
imp 594 602
+ 512 516
= 604 8
+ 51 512
+ 55 516
+ 606 607
= 608 523
imp 605 609
imp 594 610
all 611
= 593 20
+ 531 535
= 614 8
+ 51 531
+ 55 535
+ 616 617
= 618 231
imp 615 619
imp 613 620
all 621
all 622
+ 549 101
= 624 8
+ 51 549
+ 55 101
+ 626 627
= 628 231
imp 625 629
imp 613 630
all 631
all 632
all 633
+ 51 116
+ 635 627
= 636 231
imp 225 637
imp 613 638
all 639
all 640
all 641
all 642
+ 1 221
= 644 20
+ 635 229
= 646 231
imp 225 647
imp 645 648
all 649
all 650
all 651
all 652
all 653
spec 240 1 299
spec 654 54 655
spec 643 480 656
spec 634 483 657
spec 623 54 658
spec 612 472 659
spec 603 8 660
spec 6 54 299
mp 594 661 662
+ 479 471
= 664 471
+ 492 496
= 666 496
+ 55 492
+ 51 496
+ 668 669
+ 55 496
= 670 671
imp 667 672
imp 490 673
+ 511 515
= 675 8
+ 55 511
+ 51 515
+ 677 678
= 679 523
imp 676 680
imp 490 681
all 682
+ 530 534
= 684 8
+ 55 530
+ 51 534
+ 686 687
= 688 231
imp 685 689
imp 528 690
all 691
all 692
+ 548 101
= 694 8
+ 55 548
+ 696 554
= 697 231
imp 695 698
imp 528 699
all 700
all 701
all 702
spec 570 479 583
spec 703 471 704
spec 693 54 705
spec 683 471 706
spec 674 20 707
mp 490 708 589
+ 51 1
+ 55 54
+ 710 711
= 712 711
imp 594 713
imp 594 714
= 593 8
= 712 523
imp 716 717
imp 594 718
all 719
= 712 231
imp 716 721
imp 613 722
all 723
all 724
+ 1 101
= 726 8
+ 710 627
= 728 231
imp 727 729
imp 613 730
all 731
all 732
all 733
spec 643 1 656
spec 734 54 735
spec 725 54 736
spec 720 54 737
spec 715 101 738
mp 594 739 662
mp 594 740 662
mp 665 709 741
mp 592 663 742
mp 488 590 743
= 457 485
= 45 482
+ 468 494
= 355 747
= 382 0
+ 747 0
= 413 750
imp 749 751
imp 748 752
= 371 8
= 390 0
= 426 11
imp 755 756
imp 754 757
all 758
= 389 8
+ 389 20
= 761 11
imp 201 762
imp 760 763
all 764
all 765
spec 208 45 299
spec 766 457 767
spec 759 482 768
spec 753 485 769
= 355 0
+ 213 479
+ 477 772
+ 55 773
+ 51 481
+ 774 775
+ 773 481
= 777 481
+ 478 492
+ 213 779
+ 780 494
= 781 494
+ 55 780
+ 51 494
+ 783 784
= 785 503
imp 782 786
imp 490 787
+ 491 511
+ 478 789
+ 790 513
= 791 8
+ 55 790
+ 51 513
+ 793 794
= 795 523
imp 792 796
imp 490 797
all 798
+ 510 530
+ 491 800
+ 801 532
= 802 8
+ 55 801
+ 51 532
+ 804 805
= 806 231
imp 803 807
imp 528 808
all 809
all 810
+ 529 548
+ 510 812
+ 813 101
= 814 8
+ 55 813
+ 816 554
= 817 231
imp 815 818
imp 528 819
all 820
all 821
all 822
spec 570 773 583
spec 823 481 824
spec 811 54 825
spec 799 481 826
spec 788 0 827
mp 490 828 589
+ 772 480
= 830 480
+ 1 1
= 832 1
+ 779 493
= 834 493
+ 51 779
+ 836 597
= 837 597
imp 835 838
imp 833 839
+ 789 512
= 841 8
+ 51 789
+ 843 606
+ 51 8
= 844 845
imp 842 846
imp 833 847
all 848
= 832 20
+ 800 531
= 851 8
+ 51 800
+ 853 616
= 854 231
imp 852 855
imp 850 856
all 857
all 858
+ 812 101
= 860 8
+ 51 812
+ 862 554
= 863 231
imp 861 864
imp 850 865
all 866
all 867
all 868
+ 635 554
= 870 231
imp 225 871
imp 850 872
all 873
all 874
all 875
all 876
spec 654 1 655
spec 877 772 878
spec 869 480 879
spec 859 1 880
spec 849 480 881
spec 840 8 882
spec 3 1 299
mp 833 883 884
+ 479 479
= 886 479
+ 492 492
= 888 492
+ 51 492
+ 890 668
= 891 668
imp 889 892
imp 594 893
+ 511 511
= 895 8
+ 51 511
+ 897 677
= 898 523
imp 896 899
imp 594 900
all 901
+ 530 530
= 903 8
+ 51 530
+ 905 686
= 906 231
imp 904 907
imp 613 908
all 909
all 910
+ 51 548
+ 912 627
= 913 231
imp 695 914
imp 613 915
all 916
all 917
all 918
spec 643 479 656
spec 919 479 920
spec 911 54 921
spec 902 479 922
spec 894 20 923
mp 594 924 662
+ 710 710
= 926 710
imp 833 927
imp 833 928
= 832 8
= 926 845
imp 930 931
imp 833 932
all 933
= 926 231
imp 930 935
imp 850 936
all 937
all 938
+ 710 554
= 940 231
imp 727 941
imp 850 942
all 943
all 944
all 945
spec 877 1 878
spec 946 1 947
spec 939 1 948
spec 934 1 949
spec 929 101 950
mp 833 951 884
mp 833 952 884
mp 887 925 953
mp 831 885 954
mp 778 829 955
= 20 775
= 0 774
+ 468 780
= 8 959
= 101 0
+ 959 0
= 355 962
imp 961 963
imp 960 964
= 116 0
= 371 11
imp 966 967
imp 40 968
all 969
spec 208 0 299
spec 207 20 971
spec 970 774 972
spec 965 775 973
= 0 959
= 959 0
add0 0
law 977
+ 0 773
+ 8 780
= 980 11
= 780 0
add0 1
law 983
+ 1 772
+ 1 779
= 986 5
= 779 0
+ 1 479
+ 1 492
= 990 5
= 492 0
= 492 2
spec 52 101 299
refl 479
law 995
subst 993 478 1 994 996
subst 992 832 1 984 997
refl 989
law 999
subst 991 479 1 998 1000
+ 0 492
= 779 1002
spec 52 20 299
refl 772
law 1005
subst 1003 213 1 1004 1006
subst 988 989 832 1001 1007
subst 988 832 1 984 1008
refl 985
law 1010
subst 987 772 1 1009 1011
+ 0 779
= 780 1013
spec 52 8 299
refl 773
law 1016
subst 1014 477 1 1015 1017
subst 982 985 832 1012 1018
subst 982 832 1 984 1019
refl 979
law 1021
subst 981 773 1 1020 1022
+ 0 780
= 959 1024
spec 56 0 299
refl 774
law 1027
subst 1025 55 0 1026 1028
subst 976 979 2 1023 1029
subst 976 2 0 978 1030
subst 975 774 0 1031 1028
mp 958 974 1032
+ 477 494
= 0 1034
= 1034 0
+ 1 20
spec 6 20 299
+ 1 481
+ 1 494
= 1040 5
= 494 0
+ 1 480
+ 1 493
= 1044 5
= 493 0
+ 20 1
add0 20
law 1048
+ 20 479
+ 101 492
= 1051 102
refl 1050
law 1053
subst 1052 479 1 998 1054
= 493 1002
spec 56 20 299
refl 480
law 1058
subst 1056 469 20 1057 1059
subst 1046 1050 1047 1055 1060
subst 1046 1047 20 1049 1061
refl 1043
law 1063
subst 1045 480 20 1062 1064
+ 0 493
= 494 1066
refl 481
law 1068
subst 1067 477 1 1015 1069
subst 1042 1043 1037 1065 1070
subst 1042 1037 20 1038 1071
refl 1039
law 1073
subst 1041 481 20 1072 1074
+ 0 494
= 1034 1076
spec 52 0 299
refl 775
law 1079
subst 1077 51 1 1078 1080
subst 1036 1039 1037 1075 1081
subst 1036 1037 20 1038 1082
subst 1035 775 20 1083 1080
mp 957 1033 1084
subst 771 776 482 956 1085
mp 746 770 1086
+ 54 355
+ 54 371
= 1089 0
+ 478 54
+ 213 1091
+ 477 1092
+ 51 1093
+ 470 1
+ 213 1095
+ 468 1096
+ 51 1097
+ 1094 1098
+ 1093 1097
= 1100 484
+ 491 54
+ 478 1102
+ 213 1103
+ 495 1
+ 478 1105
+ 469 1106
+ 1104 1107
= 1108 498
+ 51 1104
+ 51 1107
+ 1110 1111
= 1112 504
imp 1109 1113
imp 833 1114
+ 510 54
+ 491 1116
+ 478 1117
+ 514 1
+ 491 1119
+ 470 1120
+ 1118 1121
= 1122 8
+ 51 1118
+ 51 1121
+ 1124 1125
= 1126 845
imp 1123 1127
imp 833 1128
all 1129
+ 529 54
+ 510 1131
+ 491 1132
+ 533 1
+ 510 1134
+ 495 1135
+ 1133 1136
= 1137 8
+ 51 1133
+ 51 1136
+ 1139 1140
= 1141 231
imp 1138 1142
imp 850 1143
all 1144
all 1145
+ 547 54
+ 529 1147
+ 510 1148
+ 1149 101
= 1150 8
+ 51 1149
+ 1152 554
= 1153 231
imp 1151 1154
imp 850 1155
all 1156
all 1157
all 1158
spec 877 1093 878
spec 1159 1097 1160
spec 1146 1 1161
spec 1130 484 1162
spec 1115 0 1163
mp 833 1164 884
+ 1092 1096
= 1166 483
+ 1103 1106
= 1168 497
+ 51 1103
+ 55 1106
+ 1170 1171
= 1172 598
imp 1169 1173
imp 594 1174
+ 1117 1120
= 1176 8
+ 51 1117
+ 55 1120
+ 1178 1179
= 1180 523
imp 1177 1181
imp 594 1182
all 1183
+ 1132 1135
= 1185 8
+ 51 1132
+ 55 1135
+ 1187 1188
= 1189 231
imp 1186 1190
imp 613 1191
all 1192
all 1193
+ 1148 101
= 1195 8
+ 51 1148
+ 1197 627
= 1198 231
imp 1196 1199
imp 613 1200
all 1201
all 1202
all 1203
spec 643 1092 656
spec 1204 1096 1205
spec 1194 54 1206
spec 1184 483 1207
spec 1175 8 1208
mp 594 1209 662
+ 1091 1095
= 1211 471
+ 1102 1105
= 1213 496
+ 51 1102
+ 51 1105
+ 1215 1216
= 1217 669
imp 1214 1218
imp 833 1219
+ 1116 1119
= 1221 8
+ 51 1116
+ 51 1119
+ 1223 1224
= 1225 845
imp 1222 1226
imp 833 1227
all 1228
+ 1131 1134
= 1230 8
+ 51 1131
+ 51 1134
+ 1232 1233
= 1234 231
imp 1231 1235
imp 850 1236
all 1237
all 1238
+ 1147 101
= 1240 8
+ 51 1147
+ 1242 554
= 1243 231
imp 1241 1244
imp 850 1245
all 1246
all 1247
all 1248
spec 877 1091 878
spec 1249 1095 1250
spec 1239 1 1251
spec 1229 471 1252
spec 1220 20 1253
mp 833 1254 884
+ 51 54
+ 55 1
+ 1256 1257
= 1258 711
imp 490 1259
imp 594 1260
= 489 8
= 1258 523
imp 1262 1263
imp 594 1264
all 1265
= 1258 231
imp 1262 1267
imp 613 1268
all 1269
all 1270
+ 54 101
= 1272 8
+ 1256 627
= 1274 231
imp 1273 1275
imp 613 1276
all 1277
all 1278
all 1279
spec 643 54 656
spec 1280 1 1281
spec 1271 54 1282
spec 1266 54 1283
spec 1261 101 1284
mp 594 1285 662
mp 490 1286 589
mp 1212 1255 1287
mp 1167 1210 1288
mp 1101 1165 1289
= 355 1098
= 54 1094
+ 477 1104
= 54 1293
= 371 0
+ 1293 0
= 1089 1296
imp 1295 1297
imp 1294 1298
= 54 8
= 389 0
+ 54 389
= 1302 11
imp 1301 1303
imp 1300 1304
all 1305
+ 54 20
= 1307 11
imp 201 1308
imp 1300 1309
all 1310
all 1311
spec 208 54 299
spec 1312 355 1313
spec 1306 1094 1314
spec 1299 1098 1315
= 54 1093
= 54 0
+ 477 0
= 54 1319
imp 1318 1320
spec 218 0 299
spec 217 54 1322
spec 1321 1093 1323
= 54 1092
= 54 214
imp 1318 1326
+ 478 0
= 8 1328
imp 93 1329
all 1330
spec 218 8 299
spec 1331 54 1332
spec 1327 1092 1333
= 54 1091
= 54 1328
imp 1318 1336
+ 491 0
= 8 1338
imp 93 1339
all 1340
spec 218 20 299
spec 1341 54 1342
spec 1337 1091 1343
= 54 54
= 54 1338
imp 1318 1346
+ 510 0
= 8 1348
imp 93 1349
all 1350
spec 218 101 299
spec 1351 54 1352
spec 1347 54 1353
refl 54
law 1355
mp 1345 1354 1356
mp 1335 1344 1357
mp 1325 1334 1358
mp 1317 1324 1359
mp 1292 1316 1360
+ 468 772
+ 51 1362
+ 477 1096
+ 51 1364
+ 1363 1365
+ 1362 1364
= 1367 1097
+ 469 779
+ 213 1106
+ 1369 1370
= 1371 1107
+ 51 1369
+ 51 1370
+ 1373 1374
= 1375 1111
imp 1372 1376
imp 833 1377
+ 470 789
+ 478 1120
+ 1379 1380
= 1381 8
+ 51 1379
+ 51 1380
+ 1383 1384
= 1385 845
imp 1382 1386
imp 833 1387
all 1388
+ 495 800
+ 491 1135
+ 1390 1391
= 1392 8
+ 51 1390
+ 51 1391
+ 1394 1395
= 1396 231
imp 1393 1397
imp 850 1398
all 1399
all 1400
+ 514 812
+ 1402 101
= 1403 8
+ 51 1402
+ 1405 554
= 1406 231
imp 1404 1407
imp 850 1408
all 1409
all 1410
all 1411
spec 877 1362 878
spec 1412 1364 1413
spec 1401 1 1414
spec 1389 1097 1415
spec 1378 0 1416
mp 833 1417 884
+ 772 1096
= 1419 1096
+ 779 1106
= 1421 1106
+ 55 779
+ 51 1106
+ 1423 1424
= 1425 1171
imp 1422 1426
imp 490 1427
+ 789 1120
= 1429 8
+ 55 789
+ 51 1120
+ 1431 1432
= 1433 523
imp 1430 1434
imp 490 1435
all 1436
+ 800 1135
= 1438 8
+ 55 800
+ 51 1135
+ 1440 1441
= 1442 231
imp 1439 1443
imp 528 1444
all 1445
all 1446
+ 55 812
+ 1448 554
= 1449 231
imp 861 1450
imp 528 1451
all 1452
all 1453
all 1454
spec 570 772 583
spec 1455 1096 1456
spec 1447 54 1457
spec 1437 1096 1458
spec 1428 8 1459
mp 490 1460 589
+ 479 1095
= 1462 1095
+ 492 1105
= 1464 1105
+ 890 1216
= 1466 1216
imp 1465 1467
imp 833 1468
+ 511 1119
= 1470 8
+ 897 1224
= 1472 845
imp 1471 1473
imp 833 1474
all 1475
+ 530 1134
= 1477 8
+ 905 1233
= 1479 231
imp 1478 1480
imp 850 1481
all 1482
all 1483
+ 912 554
= 1485 231
imp 695 1486
imp 850 1487
all 1488
all 1489
all 1490
spec 877 479 878
spec 1491 1095 1492
spec 1484 1 1493
spec 1476 1095 1494
spec 1469 20 1495
mp 833 1496 884
+ 710 1257
= 1498 1257
imp 833 1499
imp 594 1500
= 1498 523
imp 930 1502
imp 594 1503
all 1504
= 1498 231
imp 930 1506
imp 613 1507
all 1508
all 1509
spec 734 1 735
spec 1510 54 1511
spec 1505 1 1512
spec 1501 101 1513
mp 594 1514 662
mp 833 1515 884
mp 1463 1497 1516
mp 1420 1461 1517
mp 1368 1418 1518
= 101 1365
= 8 1363
+ 477 1369
= 20 1522
+ 1522 0
= 371 1524
imp 966 1525
imp 1523 1526
= 221 0
= 389 11
imp 1528 1529
imp 200 1530
all 1531
= 116 8
= 122 11
imp 201 1534
imp 1533 1535
all 1536
all 1537
spec 208 8 299
spec 1538 101 1539
spec 1532 1363 1540
spec 1527 1365 1541
= 0 1522
= 1522 0
+ 1 8
spec 6 8 299
+ 1 1362
+ 1 1369
= 1548 5
= 1369 0
+ 8 1
add0 8
law 1552
+ 8 772
+ 20 779
= 1555 28
refl 1554
law 1557
subst 1556 772 1 1009 1558
= 1369 1013
spec 56 8 299
refl 1362
law 1562
subst 1560 468 8 1561 1563
subst 1550 1554 1551 1559 1564
subst 1550 1551 8 1553 1565
refl 1547
law 1567
subst 1549 1362 8 1566 1568
+ 0 1369
= 1522 1570
refl 1363
law 1572
subst 1571 51 1 1078 1573
subst 1544 1547 1545 1569 1574
subst 1544 1545 8 1546 1575
subst 1543 1363 8 1576 1573
mp 1521 1542 1577
+ 477 1370
= 0 1579
= 1579 0
spec 6 101 299
+ 1 1364
+ 1 1370
= 1584 5
= 1370 0
+ 1 1096
+ 1 1106
= 1588 5
= 1106 0
+ 1 1095
+ 1 1105
= 1592 5
= 1105 0
+ 101 1
add0 101
law 1596
= 1105 2
spec 56 101 299
refl 1095
law 1600
subst 1598 470 101 1599 1601
subst 1594 1595 101 1597 1602
refl 1591
law 1604
subst 1593 1095 101 1603 1605
+ 0 1105
= 1106 1607
refl 1096
law 1609
subst 1608 213 1 1004 1610
subst 1590 1591 726 1606 1611
subst 1590 726 101 1582 1612
refl 1587
law 1614
subst 1589 1096 101 1613 1615
+ 0 1106
= 1370 1617
refl 1364
law 1619
subst 1618 477 1 1015 1620
subst 1586 1587 726 1616 1621
subst 1586 726 101 1582 1622
refl 1583
law 1624
subst 1585 1364 101 1623 1625
+ 0 1370
= 1579 1627
refl 1365
law 1629
subst 1628 51 1 1078 1630
subst 1581 1583 726 1626 1631
subst 1581 726 101 1582 1632
subst 1580 1365 101 1633 1630
mp 1520 1578 1634
subst 1295 1366 1098 1519 1635
mp 1291 1361 1636
subst 1090 1099 485 1290 1637
spec 211 355 299
subst 749 1088 485 1638 1639
mp 745 1087 1640
subst 476 486 474 744 1641
refl 458
law 1643
subst 475 458 474 1642 1644
+ 51 773
+ 474 1646
+ 473 773
= 1648 473
+ 501 780
= 1650 501
+ 51 780
+ 506 1652
= 1653 506
imp 1651 1654
imp 490 1655
+ 495 515
+ 470 1657
+ 1658 790
= 1659 8
+ 55 1658
+ 51 790
+ 1661 1662
= 1663 523
imp 1660 1664
imp 490 1665
all 1666
+ 514 534
+ 495 1668
+ 1669 801
= 1670 8
+ 55 1669
+ 51 801
+ 1672 1673
= 1674 231
imp 1671 1675
imp 528 1676
all 1677
all 1678
* 54 349
+ 1680 54
+ 533 1681
+ 514 1682
+ 1683 101
= 1684 8
+ 55 1683
+ 1686 554
= 1687 231
imp 1685 1688
imp 528 1689
all 1690
all 1691
all 1692
spec 570 473 583
spec 1693 773 1694
spec 1679 54 1695
spec 1667 473 1696
spec 1656 0 1697
mp 490 1698 589
+ 472 772
= 1700 472
+ 500 779
= 1702 500
+ 600 836
= 1704 600
imp 1703 1705
imp 490 1706
+ 1657 789
= 1708 8
+ 55 1657
+ 1710 843
= 1711 523
imp 1709 1712
imp 490 1713
all 1714
+ 1668 800
= 1716 8
+ 55 1668
+ 1718 853
= 1719 231
imp 1717 1720
imp 528 1721
all 1722
all 1723
+ 1682 101
= 1725 8
+ 55 1682
+ 1727 554
= 1728 231
imp 1726 1729
imp 528 1730
all 1731
all 1732
all 1733
spec 570 472 583
spec 1734 772 1735
spec 1724 54 1736
spec 1715 472 1737
spec 1707 8 1738
mp 490 1739 589
+ 471 479
= 1741 471
+ 496 492
= 1743 496
+ 671 890
= 1745 671
imp 1744 1746
imp 490 1747
+ 515 511
= 1749 8
+ 55 515
+ 1751 897
= 1752 523
imp 1750 1753
imp 490 1754
all 1755
+ 534 530
= 1757 8
+ 55 534
+ 1759 905
= 1760 231
imp 1758 1761
imp 528 1762
all 1763
all 1764
+ 1681 101
= 1766 8
+ 55 1681
+ 1768 554
= 1769 231
imp 1767 1770
imp 528 1771
all 1772
all 1773
all 1774
spec 570 471 583
spec 1775 479 1776
spec 1765 54 1777
spec 1756 471 1778
spec 1748 20 1779
mp 490 1780 589
+ 711 710
= 1782 711
imp 490 1783
imp 490 1784
= 1782 523
imp 1262 1786
imp 490 1787
all 1788
= 1782 231
imp 1262 1790
imp 528 1791
all 1792
all 1793
+ 711 554
= 1795 231
imp 1273 1796
imp 528 1797
all 1798
all 1799
all 1800
spec 570 54 583
spec 1801 1 1802
spec 1794 54 1803
spec 1789 54 1804
spec 1785 101 1805
mp 490 1806 589
mp 490 1807 589
mp 1742 1781 1808
mp 1701 1740 1809
mp 1649 1699 1810
= 1 1646
= 459 474
+ 468 501
= 405 1814
= 1 0
+ 1814 0
= 466 1817
imp 1816 1818
imp 1815 1819
= 424 8
+ 424 1
= 1822 11
imp 1816 1823
imp 1821 1824
all 1825
= 444 8
+ 444 20
= 1828 11
imp 201 1829
imp 1827 1830
all 1831
all 1832
spec 208 459 299
spec 1833 1 1834
spec 1826 474 1835
spec 1820 1646 1836
= 405 0
+ 54 411
+ 54 404
= 1840 0
+ 469 1095
+ 468 1842
+ 55 1843
+ 1094 1844
+ 1093 1843
= 1846 473
+ 470 1105
+ 469 1848
+ 1104 1849
= 1850 501
+ 55 1849
+ 1110 1852
= 1853 506
imp 1851 1854
imp 594 1855
+ 495 1119
+ 470 1857
+ 1118 1858
= 1859 8
+ 55 1858
+ 1124 1861
= 1862 523
imp 1860 1863
imp 594 1864
all 1865
+ 514 1134
+ 495 1867
+ 1133 1868
= 1869 8
+ 55 1868
+ 1139 1871
= 1872 231
imp 1870 1873
imp 613 1874
all 1875
all 1876
+ 1152 627
= 1878 231
imp 1151 1879
imp 613 1880
all 1881
all 1882
all 1883
spec 643 1093 656
spec 1884 1843 1885
spec 1877 54 1886
spec 1866 473 1887
spec 1856 0 1888
mp 594 1889 662
+ 1092 1842
= 1891 472
+ 1103 1848
= 1893 500
+ 55 1848
+ 1170 1895
= 1896 600
imp 1894 1897
imp 594 1898
+ 1117 1857
= 1900 8
+ 55 1857
+ 1178 1902
= 1903 523
imp 1901 1904
imp 594 1905
all 1906
+ 1132 1867
= 1908 8
+ 55 1867
+ 1187 1910
= 1911 231
imp 1909 1912
imp 613 1913
all 1914
all 1915
spec 1204 1842 1205
spec 1916 54 1917
spec 1907 472 1918
spec 1899 8 1919
mp 594 1920 662
+ 55 1105
+ 1215 1922
= 1923 671
imp 1214 1924
imp 594 1925
+ 55 1119
+ 1223 1927
= 1928 523
imp 1222 1929
imp 594 1930
all 1931
+ 55 1134
+ 1232 1933
= 1934 231
imp 1231 1935
imp 613 1936
all 1937
all 1938
+ 1242 627
= 1940 231
imp 1241 1941
imp 613 1942
all 1943
all 1944
all 1945
spec 643 1091 656
spec 1946 1095 1947
spec 1939 54 1948
spec 1932 471 1949
spec 1926 20 1950
mp 594 1951 662
mp 1212 1952 1287
mp 1892 1921 1953
mp 1847 1890 1954
= 411 1844
= 404 0
= 1840 1296
imp 1957 1958
imp 1294 1959
= 423 0
+ 54 423
= 1962 11
imp 1961 1963
imp 1300 1964
all 1965
spec 1312 411 1313
spec 1966 1094 1967
spec 1960 1844 1968
mp 1292 1969 1360
+ 1098 482
+ 1097 481
= 1972 1843
+ 1107 494
= 1974 1849
+ 1111 503
= 1976 1852
imp 1975 1977
imp 594 1978
+ 1121 513
= 1980 8
+ 1125 520
= 1982 523
imp 1981 1983
imp 594 1984
all 1985
+ 1136 532
= 1987 8
+ 1140 539
= 1989 231
imp 1988 1990
imp 613 1991
all 1992
all 1993
+ 1680 1
+ 529 1995
+ 514 1996
+ 1997 101
= 1998 8
+ 51 1997
+ 2000 627
= 2001 231
imp 1999 2002
imp 613 2003
all 2004
all 2005
all 2006
spec 643 1097 656
spec 2007 481 2008
spec 1994 54 2009
spec 1986 1843 2010
spec 1979 0 2011
mp 594 2012 662
+ 1096 480
= 2014 1842
+ 1106 493
= 2016 1848
+ 1171 597
= 2018 1895
imp 2017 2019
imp 490 2020
+ 1120 512
= 2022 8
+ 1179 606
= 2024 523
imp 2023 2025
imp 490 2026
all 2027
+ 1135 531
= 2029 8
+ 1188 616
= 2031 231
imp 2030 2032
imp 528 2033
all 2034
all 2035
+ 1996 101
= 2037 8
+ 55 1996
+ 2039 554
= 2040 231
imp 2038 2041
imp 528 2042
all 2043
all 2044
all 2045
spec 570 1096 583
spec 2046 480 2047
spec 2036 54 2048
spec 2028 1842 2049
spec 2021 8 2050
mp 490 2051 589
+ 1095 479
= 2053 1095
+ 1105 492
= 2055 1105
+ 1216 668
= 2057 1922
imp 2056 2058
imp 594 2059
+ 1119 511
= 2061 8
+ 1224 677
= 2063 523
imp 2062 2064
imp 594 2065
all 2066
+ 1134 530
= 2068 8
+ 1233 686
= 2070 231
imp 2069 2071
imp 613 2072
all 2073
all 2074
+ 1995 101
= 2076 8
+ 51 1995
+ 2078 627
= 2079 231
imp 2077 2080
imp 613 2081
all 2082
all 2083
all 2084
spec 643 1095 656
spec 2085 479 2086
spec 2075 54 2087
spec 2067 1095 2088
spec 2060 20 2089
mp 594 2090 662
+ 1257 710
= 2092 1257
imp 833 2093
imp 490 2094
= 2092 523
imp 930 2096
imp 490 2097
all 2098
= 2092 231
imp 930 2100
imp 528 2101
all 2102
all 2103
+ 1257 554
= 2105 231
imp 727 2106
imp 528 2107
all 2108
all 2109
all 2110
spec 570 1 583
spec 2111 1 2112
spec 2104 54 2113
spec 2099 1 2114
spec 2095 101 2115
mp 490 2116 589
mp 833 2117 884
mp 2054 2091 2118
mp 2015 2052 2119
mp 1973 2013 2120
+ 477 1107
= 371 2122
+ 2122 0
= 404 2124
imp 771 2125
imp 2123 2126
= 423 11
imp 1295 2128
imp 760 2129
all 2130
= 442 8
+ 442 20
= 2133 11
imp 201 2134
imp 2132 2135
all 2136
all 2137
spec 208 355 299
spec 2138 45 2139
spec 2131 1098 2140
spec 2127 482 2141
mp 1291 2142 1636
mp 746 2143 1086
subst 1957 1971 1844 2121 2144
mp 1956 1970 2145
subst 1841 1845 474 1955 2146
spec 211 411 299
subst 1838 1839 474 2147 2148
mp 1813 1837 2149
= 1 773
= 1 1319
imp 1816 2152
spec 217 1 1322
spec 2153 773 2154
= 1 772
= 1 214
imp 1816 2157
spec 1331 1 1332
spec 2158 772 2159
= 1 479
= 1 1328
imp 1816 2162
spec 1341 1 1342
spec 2163 479 2164
= 1 1
= 1 1338
imp 1816 2167
spec 1351 1 1352
spec 2168 1 2169
refl 1
law 2171
mp 2166 2170 2172
mp 2161 2165 2173
mp 2156 2160 2174
mp 2151 2155 2175
mp 1812 2150 2176
subst 467 1647 474 1811 2177
subst 467 474 458 1645 2178
mp 464 465 2179
intro 2180
mp 422 462 2181
+ 371 0
= 2183 389
imp 2184 83
all 2185
imp 2186 83
+ 389 8
= 431 2188
imp 2189 83
all 2190
imp 2191 83
imp 395 2192
imp 2187 2193
+ 389 0
= 2195 442
imp 2196 83
all 2197
imp 2198 83
+ 761 0
+ 442 8
= 2200 2201
imp 2202 83
all 2203
imp 2204 83
imp 97 2205
imp 2199 2206
all 2207
+ 442 0
= 2209 101
imp 2210 83
all 2211
imp 2212 83
+ 2133 0
= 2214 124
imp 2215 83
all 2216
imp 2217 83
imp 97 2218
imp 2213 2219
all 2220
all 2221
spec 133 45 299
spec 2222 355 2223
spec 2208 457 2224
spec 2194 45 2225
= 117 8
imp 2227 83
all 2228
imp 2229 83
= 2183 124
imp 2231 83
all 2232
imp 2233 83
imp 2230 2234
imp 291 2235
+ 202 0
+ 116 8
= 2237 2238
imp 2239 83
all 2240
imp 2241 83
imp 97 2242
imp 370 2243
all 2244
spec 133 0 299
spec 132 8 2246
spec 2245 20 2247
spec 2236 101 2248
mp 176 2249 299
mp 370 2250 299
mp 375 2226 2251
mp 387 2252 299
mp 418 2182 2253
mp 410 412 2254
intro 2255
mp 388 403 2256
intro 2257
intro 2258
gen 2259
gen 2260
gen 2261
gen 2262
spec 380 381 2263
spec 365 366 2264
spec 347 348 2265
spec 330 228 2266
mp 304 2267 299
mp 309 2268 299
intro 2269
= 117 116
imp 2271 83
all 2272
imp 2273 83
+ 221 0
= 2275 8
imp 2276 83
all 2277
imp 2278 83
* 116 8
= 316 2280
imp 2281 83
all 2282
imp 2283 83
imp 2279 2284
imp 370 2285
= 117 221
imp 2287 83
all 2288
imp 2289 83
= 136 279
imp 2291 83
all 2292
imp 2293 83
imp 97 2294
imp 2290 2295
all 2296
= 2275 101
imp 2298 83
all 2299
imp 2300 83
* 221 20
+ 2302 0
= 2303 137
imp 2304 83
all 2305
imp 2306 83
imp 97 2307
imp 2301 2308
all 2309
all 2310
spec 146 8 299
spec 2311 20 2312
spec 2297 101 2313
spec 2286 101 2314
mp 291 2315 299
spec 86 101 299
mp 2274 2316 2317
mp 309 2270 2318
intro 2319
+ 349 0
= 2321 220
imp 2322 83
all 2323
imp 2324 83
* 349 20
+ 2326 0
= 2327 274
imp 2328 83
all 2329
imp 2330 83
imp 97 2331
imp 2325 2332
v n8
+ 2334 0
= 2335 349
imp 2336 83
all 2337
imp 2338 83
* 2334 20
+ 2340 0
* 349 8
= 2341 2342
imp 2343 83
all 2344
imp 2345 83
imp 97 2346
imp 2339 2347
all 2348
v n9
+ 2350 0
= 2351 101
imp 2352 83
all 2353
imp 2354 83
* 2350 20
+ 2356 0
= 2357 137
imp 2358 83
all 2359
imp 2360 83
imp 97 2361
imp 2355 2362
all 2363
all 2364
spec 146 221 299
spec 2365 116 2366
spec 2349 0 2367
spec 2333 0 2368
mp 269 2369 299
spec 86 0 299
mp 86 2370 2371
mp 304 2320 2372
intro 2373
intro 2374
mp 298 299 2375
s 275
+ 2377 0
= 2378 280
imp 2379 83
all 2380
imp 2381 83
s 315
+ 2383 0
= 2384 317
imp 2385 83
all 2386
imp 2387 83
s 322
+ 2389 0
= 2390 324
imp 2391 83
all 2392
imp 2393 83
imp 2388 2394
imp 314 2395
s 331
+ 2397 0
= 2398 333
imp 2399 83
all 2400
imp 2401 83
s 338
+ 2403 0
= 2404 340
imp 2405 83
all 2406
imp 2407 83
imp 2402 2408
imp 176 2409
all 2410
s 101
+ 2412 0
= 2413 350
imp 2414 83
all 2415
imp 2416 83
+ 457 0
= 2418 357
imp 2419 83
all 2420
imp 2421 83
imp 2417 2422
imp 176 2423
all 2424
all 2425
= 2413 116
imp 2427 83
all 2428
imp 2429 83
= 2418 371
imp 2431 83
all 2432
imp 2433 83
imp 2430 2434
imp 176 2435
all 2436
all 2437
all 2438
= 2183 355
imp 2440 83
all 2441
imp 2442 83
imp 2443 83
= 2195 8
imp 2445 83
all 2446
imp 2447 83
imp 2448 83
= 10 389
imp 2450 83
all 2451
imp 2452 83
imp 2449 2453
spec 194 355 299
spec 2454 45 2455
+ 8 2412
+ 2457 371
+ 2458 0
= 2459 404
imp 2460 83
all 2461
imp 2462 83
= 406 2458
imp 2464 83
all 2465
imp 2466 83
+ 20 242
+ 2468 389
= 425 2469
imp 2470 83
all 2471
imp 2472 83
+ 2469 0
= 2474 8
imp 2475 83
all 2476
imp 2477 83
imp 2478 439
imp 2473 2479
+ 0 148
+ 2481 355
spec 456 2482 460
spec 2480 411 2483
= 463 2482
spec 2465 1 299
= 0 2458
= 2458 0
+ 469 1091
+ 477 2489
+ 55 2490
+ 2491 1098
+ 2490 1097
= 2493 473
+ 470 1102
+ 213 2495
+ 2496 1107
= 2497 501
+ 55 2496
+ 2499 1111
= 2500 506
imp 2498 2501
imp 490 2502
+ 495 1116
+ 478 2504
+ 2505 1121
= 2506 8
+ 55 2505
+ 2508 1125
= 2509 523
imp 2507 2510
imp 490 2511
all 2512
+ 514 1131
+ 491 2514
+ 2515 1136
= 2516 8
+ 55 2515
+ 2518 1140
= 2519 231
imp 2517 2520
imp 528 2521
all 2522
all 2523
+ 533 1147
+ 510 2525
+ 2526 101
= 2527 8
+ 55 2526
+ 2529 554
= 2530 231
imp 2528 2531
imp 528 2532
all 2533
all 2534
all 2535
spec 570 2490 583
spec 2536 1097 2537
spec 2524 54 2538
spec 2513 473 2539
spec 2503 0 2540
mp 490 2541 589
+ 2489 1096
= 2543 472
+ 2495 1106
= 2545 500
+ 51 2495
+ 2547 1171
= 2548 600
imp 2546 2549
imp 594 2550
+ 2504 1120
= 2552 8
+ 51 2504
+ 2554 1179
= 2555 523
imp 2553 2556
imp 594 2557
all 2558
+ 2514 1135
= 2560 8
+ 51 2514
+ 2562 1188
= 2563 231
imp 2561 2564
imp 613 2565
all 2566
all 2567
+ 2525 101
= 2569 8
+ 51 2525
+ 2571 627
= 2572 231
imp 2570 2573
imp 613 2574
all 2575
all 2576
all 2577
spec 643 2489 656
spec 2578 1096 2579
spec 2568 54 2580
spec 2559 472 2581
spec 2551 8 2582
mp 594 2583 662
+ 55 1102
+ 2585 1216
= 2586 671
imp 1214 2587
imp 490 2588
+ 55 1116
+ 2590 1224
= 2591 523
imp 1222 2592
imp 490 2593
all 2594
+ 55 1131
+ 2596 1233
= 2597 231
imp 1231 2598
imp 528 2599
all 2600
all 2601
+ 55 1147
+ 2603 554
= 2604 231
imp 1241 2605
imp 528 2606
all 2607
all 2608
all 2609
spec 570 1091 583
spec 2610 1095 2611
spec 2602 54 2612
spec 2595 471 2613
spec 2589 20 2614
mp 490 2615 589
mp 1212 2616 1287
mp 2544 2584 2617
mp 2494 2542 2618
= 2481 2491
+ 468 2496
= 2457 2621
+ 2621 0
= 2458 2623
imp 1295 2624
imp 2622 2625
= 2468 8
= 2469 11
imp 1301 2628
imp 2627 2629
all 2630
s 221
+ 101 2632
= 2633 8
+ 2633 20
= 2635 11
imp 201 2636
imp 2634 2637
all 2638
all 2639
spec 208 2481 299
spec 2640 355 2641
spec 2631 2491 2642
spec 2626 1098 2643
= 2457 0
+ 51 2490
+ 774 2646
+ 773 2490
= 2648 2490
+ 780 2496
= 2650 2496
+ 51 2496
+ 783 2652
= 2653 2499
imp 2651 2654
imp 490 2655
+ 790 2505
= 2657 8
+ 51 2505
+ 793 2659
= 2660 523
imp 2658 2661
imp 490 2662
all 2663
+ 801 2515
= 2665 8
+ 51 2515
+ 804 2667
= 2668 231
imp 2666 2669
imp 528 2670
all 2671
all 2672
spec 823 2490 824
spec 2673 54 2674
spec 2664 2490 2675
spec 2656 0 2676
mp 490 2677 589
+ 772 2489
= 2679 2489
+ 779 2495
= 2681 2495
+ 836 2547
= 2683 2547
imp 2682 2684
imp 833 2685
+ 789 2504
= 2687 8
+ 843 2554
= 2689 845
imp 2688 2690
imp 833 2691
all 2692
+ 800 2514
= 2694 8
+ 853 2562
= 2696 231
imp 2695 2697
imp 850 2698
all 2699
all 2700
spec 869 2489 879
spec 2701 1 2702
spec 2693 2489 2703
spec 2686 8 2704
mp 833 2705 884
+ 479 1091
= 2707 1091
+ 492 1102
= 2709 1102
+ 890 2585
= 2711 2585
imp 2710 2712
imp 594 2713
+ 511 1116
= 2715 8
+ 897 2590
= 2717 523
imp 2716 2718
imp 594 2719
all 2720
+ 530 1131
= 2722 8
+ 905 2596
= 2724 231
imp 2723 2725
imp 613 2726
all 2727
all 2728
spec 919 1091 920
spec 2729 54 2730
spec 2721 1091 2731
spec 2714 20 2732
mp 594 2733 662
+ 710 1256
= 2735 1256
imp 594 2736
imp 833 2737
= 2735 845
imp 716 2739
imp 833 2740
all 2741
= 2735 231
imp 716 2743
imp 850 2744
all 2745
all 2746
spec 946 54 947
spec 2747 1 2748
spec 2742 54 2749
spec 2738 101 2750
mp 833 2751 884
mp 594 2752 662
mp 2708 2734 2753
mp 2680 2706 2754
mp 2649 2678 2755
= 148 2646
= 2412 0
= 2457 962
imp 2758 2759
imp 960 2760
= 242 0
= 2468 11
imp 2762 2763
imp 40 2764
all 2765
spec 207 148 971
spec 2766 774 2767
spec 2761 2646 2768
mp 958 2769 1032
= 1272 0
+ 1094 775
+ 1093 481
= 2773 2490
+ 1104 494
= 2775 2496
+ 1110 784
= 2777 2652
imp 2776 2778
imp 833 2779
+ 1118 513
= 2781 8
+ 1124 794
= 2783 845
imp 2782 2784
imp 833 2785
all 2786
+ 1133 532
= 2788 8
+ 1139 805
= 2790 231
imp 2789 2791
imp 850 2792
all 2793
all 2794
spec 1159 481 1160
spec 2795 1 2796
spec 2787 2490 2797
spec 2780 0 2798
mp 833 2799 884
+ 1092 480
= 2801 2489
+ 1103 493
= 2803 2495
+ 1170 597
= 2805 2547
imp 2804 2806
imp 833 2807
+ 1117 512
= 2809 8
+ 1178 606
= 2811 845
imp 2810 2812
imp 833 2813
all 2814
+ 1132 531
= 2816 8
+ 1187 616
= 2818 231
imp 2817 2819
imp 850 2820
all 2821
all 2822
+ 1197 554
= 2824 231
imp 1196 2825
imp 850 2826
all 2827
all 2828
all 2829
spec 877 1092 878
spec 2830 480 2831
spec 2823 1 2832
spec 2815 2489 2833
spec 2808 8 2834
mp 833 2835 884
+ 1091 479
= 2837 1091
+ 1102 492
= 2839 1102
+ 1215 668
= 2841 2585
imp 2840 2842
imp 594 2843
+ 1116 511
= 2845 8
+ 1223 677
= 2847 523
imp 2846 2848
imp 594 2849
all 2850
+ 1131 530
= 2852 8
+ 1232 686
= 2854 231
imp 2853 2855
imp 613 2856
all 2857
all 2858
spec 1946 479 1947
spec 2859 54 2860
spec 2851 1091 2861
spec 2844 20 2862
mp 594 2863 662
+ 1256 710
= 2865 1256
imp 490 2866
imp 833 2867
= 2865 845
imp 1262 2869
imp 833 2870
all 2871
= 2865 231
imp 1262 2873
imp 850 2874
all 2875
all 2876
+ 1256 554
= 2878 231
imp 1273 2879
imp 850 2880
all 2881
all 2882
all 2883
spec 877 54 878
spec 2884 1 2885
spec 2877 1 2886
spec 2872 54 2887
spec 2868 101 2888
mp 833 2889 884
mp 490 2890 589
mp 2838 2864 2891
mp 2802 2836 2892
mp 2774 2800 2893
= 1272 1296
imp 961 2895
imp 1294 2896
+ 54 116
= 2898 11
imp 966 2899
imp 1300 2900
all 2901
spec 1312 20 1313
spec 2902 1094 2903
spec 2897 775 2904
mp 1292 2905 1360
mp 957 2906 1084
subst 2771 2772 2646 2894 2907
spec 211 20 299
subst 2758 1307 2646 2908 2909
mp 2757 2770 2910
subst 2645 2647 2491 2756 2911
mp 2620 2644 2912
mp 1291 2913 1636
subst 2488 2492 474 2619 2914
refl 2482
law 2916
subst 2487 2482 474 2915 2917
subst 467 474 2482 2918 2178
mp 2485 2486 2919
intro 2920
mp 2467 2484 2921
+ 2457 0
= 2923 371
imp 2924 83
all 2925
imp 2926 83
+ 2468 0
= 2928 389
imp 2929 83
all 2930
imp 2931 83
= 2474 2188
imp 2933 83
all 2934
imp 2935 83
imp 2448 2936
imp 2932 2937
+ 2633 0
= 2939 442
imp 2940 83
all 2941
imp 2942 83
+ 2635 0
= 2944 2201
imp 2945 83
all 2946
imp 2947 83
imp 97 2948
imp 2943 2949
all 2950
s 220
+ 116 2952
+ 2953 0
= 2954 101
imp 2955 83
all 2956
imp 2957 83
+ 2953 20
+ 2959 0
= 2960 124
imp 2961 83
all 2962
imp 2963 83
imp 97 2964
imp 2958 2965
all 2966
all 2967
spec 133 2481 299
spec 2968 355 2969
spec 2951 355 2970
spec 2938 45 2971
= 243 8
imp 2973 83
all 2974
imp 2975 83
= 2928 124
imp 2977 83
all 2978
imp 2979 83
imp 2976 2980
imp 291 2981
spec 2245 148 2247
spec 2982 101 2983
mp 176 2984 299
mp 2430 2985 299
mp 2927 2972 2986
mp 2443 2987 299
mp 2463 2922 2988
mp 410 412 2989
intro 2990
mp 2444 2456 2991
intro 2992
intro 2993
gen 2994
gen 2995
gen 2996
gen 2997
spec 2439 381 2998
spec 2426 366 2999
spec 2411 348 3000
spec 2396 228 3001
mp 304 3002 299
mp 2382 3003 299
intro 3004
= 210 116
imp 3006 83
all 3007
imp 3008 83
= 210 221
imp 3010 83
all 3011
imp 3012 83
= 2384 2280
imp 3014 83
all 3015
imp 3016 83
imp 2279 3017
imp 3013 3018
imp 2430 3019
= 243 221
imp 3021 83
all 3022
imp 3023 83
= 253 279
imp 3025 83
all 3026
imp 3027 83
imp 97 3028
imp 251 3029
imp 3024 3030
all 3031
+ 2632 0
= 3033 101
imp 3034 83
all 3035
imp 3036 83
s 2302
+ 3038 0
= 3039 137
imp 3040 83
all 3041
imp 3042 83
imp 97 3043
imp 251 3044
imp 3037 3045
all 3046
all 3047
spec 263 8 299
spec 3048 20 3049
spec 3032 101 3050
spec 3020 101 3051
mp 273 3052 299
mp 3009 3053 299
mp 2274 3054 2317
mp 2382 3005 3055
intro 3056
mp 304 3057 2372
intro 3058
intro 3059
mp 287 2376 3060
intro 3061
intro 3062
intro 3063
gen 3064
gen 3065
gen 3066
gen 3067
gen 3068
gen 3069
intro 3070
* 242 20
+ 3072 0
= 3073 137
imp 3074 83
all 3075
imp 3076 83
= 253 3072
imp 3078 83
all 3079
imp 3080 83
* 221 101
s 3082
+ 3083 0
* 2632 101
= 3084 3085
imp 3086 83
all 3087
imp 3088 83
+ 3085 0
= 3090 8
imp 3091 83
all 3092
imp 3093 83
= 3084 8
imp 3095 83
all 3096
imp 3097 83
imp 3094 3098
imp 3089 3099
* 220 116
s 3101
+ 3102 0
= 3103 20
imp 3104 83
all 3105
imp 3106 83
= 3103 8
imp 3108 83
all 3109
imp 3110 83
imp 97 3111
imp 3107 3112
all 3113
* 2412 8
s 137
spec 114 3116 299
spec 3114 3115 3117
spec 3100 70 3118
+ 135 54
+ 3120 0
= 3121 3072
imp 3122 83
all 3123
imp 3124 83
= 253 3120
imp 3126 83
all 3127
imp 3128 83
+ 3082 54
= 3084 3130
imp 3131 83
all 3132
imp 3133 83
+ 3130 0
= 3135 8
imp 3136 83
all 3137
imp 3138 83
imp 3139 3098
imp 3134 3140
+ 137 54
spec 3114 3142 3117
spec 3141 3115 3143
= 3116 3142
= 252 0
imp 3146 3098
spec 99 3116 299
spec 3147 3142 3148
+ 54 366
= 0 3120
= 3120 0
+ 366 54
+ 0 275
= 305 3154
spec 18 366 299
spec 3155 54 3156
+ 0 54
= 3120 3158
* 0 116
= 348 3160
spec 66 101 299
spec 3161 8 3162
refl 3142
law 3164
subst 3159 137 366 3163 3165
subst 3152 3153 3150 3157 3166
subst 3151 3142 3150 3167 3165
s 366
+ 275 54
= 0 3170
= 3170 0
+ 366 1
s 3173
+ 275 1
s 3175
= 3176 165
add0 366
law 3178
refl 3174
law 3180
subst 3177 3173 366 3179 3181
addS 366 1
law 3183
subst 3172 3174 3169 3182 3184
refl 3153
law 3186
subst 3171 3153 3169 3185 3187
= 252 165
refl 3116
law 3190
subst 3189 137 366 3163 3191
subst 3146 3169 3153 3188 3192
subst 3146 3153 3150 3157 3193
subst 3146 3150 3142 3168 3194
mp 3145 3149 3195
mp 3129 3144 3196
+ 135 20
+ 3198 0
= 3199 3072
imp 3200 83
all 3201
imp 3202 83
= 3121 3198
imp 3204 83
all 3205
imp 3206 83
+ 3082 101
= 3135 3208
imp 3209 83
all 3210
imp 3211 83
+ 3208 0
= 3213 8
imp 3214 83
all 3215
imp 3216 83
imp 3217 3139
imp 3212 3218
+ 3101 54
+ 3220 0
= 3221 20
imp 3222 83
all 3223
imp 3224 83
= 3221 8
imp 3226 83
all 3227
imp 3228 83
imp 97 3229
imp 3225 3230
all 3231
+ 137 8
spec 114 3142 299
spec 3232 3233 3234
spec 3219 3115 3235
= 136 135
imp 3237 83
all 3238
imp 3239 83
+ 3082 0
= 3241 3082
imp 3242 83
all 3243
imp 3244 83
= 210 8
imp 3246 83
all 3247
imp 3248 83
+ 3082 8
= 3135 3250
imp 3251 83
all 3252
imp 3253 83
imp 3249 3254
imp 3245 3255
+ 3101 0
= 3257 3101
imp 3258 83
all 3259
imp 3260 83
+ 3101 20
+ 3262 0
+ 3101 8
= 3263 3264
imp 3265 83
all 3266
imp 3267 83
imp 97 3268
imp 3261 3269
all 3270
* 349 221
+ 3272 0
= 3273 101
imp 3274 83
all 3275
imp 3276 83
+ 3272 20
+ 3278 0
= 3279 124
imp 3280 83
all 3281
imp 3282 83
imp 97 3283
imp 3277 3284
all 3285
all 3286
spec 133 137 299
spec 3287 137 3288
spec 3271 54 3289
spec 3256 8 3290
spec 86 137 299
mp 3240 3291 3292
mp 251 3293 299
mp 3207 3236 3294
= 3233 3115
= 3198 0
imp 3297 3217
spec 99 3233 299
spec 3298 3115 3299
+ 8 366
= 0 3072
= 3072 0
* 1272 8
* 2898 20
= 3305 0
+ 468 137
+ 469 135
= 3308 0
+ 8 137
+ 20 135
= 3311 28
refl 3310
law 3313
subst 3312 137 366 3163 3314
+ 0 135
= 3308 3316
refl 3307
law 3318
subst 3317 468 8 1561 3319
subst 3309 3310 3301 3315 3320
* 2898 0
+ 55 348
= 3322 3323
+ 54 8
* 3325 0
+ 55 59
= 3326 3327
all 3328
spec 80 54 299
spec 3329 101 3330
spec 3324 8 3331
subst 3306 3307 3301 3321 3332
* 0 20
= 3072 3334
+ 101 54
+ 0 116
= 117 3337
spec 18 101 299
spec 3338 54 3339
+ 116 54
= 0 3341
= 3341 0
s 1595
+ 116 1
s 3345
= 3346 165
refl 3344
law 3348
subst 3347 1595 101 1597 3349
addS 101 1
law 3351
subst 3343 3344 2412 3350 3352
refl 3336
law 3354
subst 3342 3336 2412 3353 3355
subst 2762 3336 1272 3340 3356
refl 3115
law 3358
subst 3335 2412 1272 3357 3359
subst 3303 3304 3301 3333 3360
subst 3302 3115 3301 3361 3359
+ 366 8
spec 3155 8 3156
= 3198 45
refl 3233
law 3366
subst 3365 137 366 3163 3367
subst 3297 3363 3301 3364 3368
subst 3297 3301 3115 3362 3369
mp 3296 3300 3370
mp 3203 3295 3371
mp 3125 3197 3372
mp 3081 3119 3373
= 3033 116
imp 3375 83
all 3376
imp 3377 83
= 3090 2280
imp 3379 83
all 3380
imp 3381 83
imp 110 3382
imp 3378 3383
+ 2952 0
= 3385 221
imp 3386 83
all 3387
imp 3388 83
* 2952 20
+ 3390 0
= 3391 279
imp 3392 83
all 3393
imp 3394 83
imp 97 3395
imp 3389 3396
all 3397
s 349
+ 3399 0
= 3400 101
imp 3401 83
all 3402
imp 3403 83
* 3399 20
+ 3405 0
= 3406 137
imp 3407 83
all 3408
imp 3409 83
imp 97 3410
imp 3404 3411
all 3412
all 3413
spec 146 2412 299
spec 3414 20 3415
spec 3398 8 3416
spec 3384 0 3417
mp 247 3418 299
mp 97 3419 299
mp 3077 3374 3420
intro 3421
intro 3422
intro 3423
gen 3424
gen 3425
gen 3426
gen 3427
mp 264 3071 3428
intro 3429
+ 2342 221
+ 274 116
+ 3431 3432
= 3433 0
* 222 0
+ 3435 224
+ 349 220
* 3437 8
+ 221 116
+ 3438 3439
= 3440 0
+ 70 224
+ 137 3439
+ 137 0
= 3443 3444
refl 3442
law 3446
subst 3445 224 8 299 3447
+ 64 3439
= 3440 3449
refl 3436
law 3451
subst 3450 222 20 299 3452
subst 3441 3442 231 3448 3453
* 0 221
* 0 220
+ 101 116
+ 3456 3457
+ 3455 3458
= 0 3440
+ 3455 3456
+ 3461 3457
* 8 220
* 8 349
+ 3463 3464
+ 3465 0
+ 3464 0
+ 3463 3467
= 3466 3468
* 20 349
+ 3470 8
+ 3471 0
+ 3470 11
= 3472 3473
all 3474
spec 26 3455 299
spec 3475 3456 3476
spec 3469 3457 3477
+ 3461 224
+ 3465 3439
= 3480 3466
+ 0 221
= 2275 3482
spec 18 116 299
spec 3483 101 3484
refl 3479
law 3486
subst 3481 224 3457 3485 3487
+ 0 3439
= 3440 3489
= 3438 0
+ 221 220
* 3492 0
+ 220 349
* 3494 8
= 3495 0
+ 228 226
+ 274 2342
= 3498 0
+ 3455 226
+ 3463 2342
+ 3463 0
= 3501 3502
* 349 0
* 0 349
= 3504 3505
spec 66 220 299
spec 3506 0 3507
refl 3500
law 3509
subst 3503 226 3456 3508 3510
+ 0 2342
= 3498 3512
= 226 3456
spec 66 221 299
spec 3514 0 3515
refl 3497
law 3517
subst 3513 228 3455 3516 3518
subst 3499 3500 3461 3511 3519
* 3494 0
+ 226 3504
= 3521 3522
+ 349 8
* 3524 0
+ 3504 59
= 3525 3526
all 3527
spec 80 221 299
spec 3528 220 3529
spec 3523 0 3530
subst 3496 3497 3461 3520 3531
= 3438 64
+ 0 349
= 2321 3534
spec 18 220 299
spec 3535 221 3536
refl 3435
law 3538
subst 3533 222 3492 3537 3539
subst 3491 3493 3461 3532 3540
subst 3490 3435 3461 3541 3452
subst 3441 3479 3462 3488 3542
subst 3441 3462 3459 3478 3543
subst 3460 3436 3459 3544 3452
+ 3456 116
+ 3455 101
+ 3546 3547
+ 3464 221
+ 3463 116
+ 3549 3550
= 3551 0
+ 3455 3457
+ 3456 3553
+ 3464 3502
= 3555 3468
* 20 2334
+ 3557 11
+ 3557 0
+ 8 3559
= 3558 3560
all 3561
spec 37 3456 299
spec 3562 3455 3563
spec 3556 3457 3564
+ 116 3547
+ 3456 3566
+ 221 3550
+ 3464 3568
= 3569 3467
= 3568 0
+ 3455 224
+ 3463 3439
= 3573 3502
refl 3572
law 3575
subst 3574 224 3457 3485 3576
+ 221 3502
+ 3463 2275
= 3578 3579
+ 220 11
+ 8 265
= 3581 3582
all 3583
spec 37 116 299
spec 3584 3455 3585
spec 3580 101 3586
subst 3571 3572 3553 3577 3587
refl 3567
law 3589
subst 3570 3566 3553 3588 3590
+ 3549 0
+ 3464 2275
= 3592 3593
+ 3557 8
+ 3595 0
= 3596 3558
all 3597
spec 26 3456 299
spec 3598 116 3599
spec 3594 3547 3600
subst 3552 3567 3554 3591 3601
subst 3552 3554 3459 3565 3602
+ 3546 229
+ 3549 3432
= 3605 3592
= 3432 3337
refl 229
law 3608
subst 3607 228 3455 3516 3609
refl 3604
law 3611
subst 3606 229 3547 3610 3612
+ 0 3432
= 3433 3614
= 3431 3482
refl 227
law 3617
subst 3616 226 3456 3508 3618
refl 230
law 3620
subst 3615 227 3546 3619 3621
subst 3434 3604 3548 3613 3622
subst 3434 3548 3459 3603 3623
subst 3434 3459 3436 3545 3624
subst 3434 3436 231 3454 3625
intro 3626
intro 3627
gen 3628
gen 3629
gen 3630
gen 3631
gen 3632
gen 3633
gen 3634
mp 241 3430 3635
intro 3636
+ 478 8
= 0 3638
= 3638 0
spec 6 0 299
= 3638 16
refl 214
law 3643
subst 3642 213 1 1004 3644
subst 3640 5 0 3641 3645
subst 3639 214 0 3646 3644
subst 201 0 214 3647 299
intro 3648
gen 3649
gen 3650
gen 3651
mp 219 3637 3652
intro 3653
= 9 0
spec 18 0 299
spec 17 54 3656
+ 8 54
= 0 3658
= 3658 0
s 2
s 1551
= 3662 165
refl 3661
law 3664
subst 3663 2 0 978 3665
addS 0 1
law 3667
subst 3660 3661 165 3666 3668
refl 3158
law 3670
subst 3659 3158 165 3669 3671
subst 3655 3158 210 3657 3672
gen 3673
mp 212 3654 3674
intro 3675
= 224 0
+ 8 20
+ 20 101
= 3679 28
refl 3678
law 3681
subst 3680 20 0 299 3682
+ 0 101
= 224 3684
refl 202
law 3686
subst 3685 101 8 299 3687
subst 3677 3678 11 3683 3688
intro 3689
intro 3690
gen 3691
gen 3692
gen 3693
gen 3694
mp 209 3676 3695
intro 3696
imp 176 83
spec 194 0 299
spec 193 8 3699
mp 3698 3700 299
mp 184 299 3701
intro 3702
dne 3703
intro 3704
gen 3705
gen 3706
mp 199 3697 3707
intro 3708
= 0 8
imp 3710 83
spec 187 0 299
spec 186 8 3712
imp 110 83
= 11 101
imp 3715 83
all 3716
imp 3717 83
imp 3714 3718
spec 178 8 299
spec 3719 0 3720
mp 172 3721 299
mp 176 3713 3722
imp 201 110
spec 99 8 299
spec 3724 0 3725
refl 0
law 3727
subst 3710 0 8 299 3728
mp 93 3726 3729
mp 97 299 3730
intro 3731
mp 3711 3723 3732
intro 3733
gen 3734
gen 3735
mp 195 3709 3736
intro 3737
= 2413 20
imp 3739 83
all 3740
imp 3741 83
spec 170 0 299
mp 164 3743 299
spec 245 0 299
+ 242 8
= 3746 0
= 0 101
= 0 122
refl 124
law 3750
subst 3749 124 20 299 3751
refl 20
law 3753
subst 3748 20 124 3752 3754
= 3746 117
= 0 20
refl 8
law 3758
subst 3757 8 165 299 3759
+ 54 3684
+ 101 165
+ 116 9
= 0 3763
= 3763 0
+ 101 210
+ 116 3325
= 3767 0
+ 54 102
+ 54 2238
= 3770 210
spec 3338 0 3339
refl 3769
law 3773
subst 3771 102 3684 3772 3774
+ 116 210
+ 54 117
= 3776 3777
+ 221 11
+ 8 2275
= 3779 3780
all 3781
spec 37 101 299
spec 3782 54 3783
spec 3778 0 3784
subst 3768 3769 3761 3775 3785
= 3763 117
refl 3762
law 3788
subst 3787 165 210 3673 3789
subst 3765 3766 3761 3786 3790
subst 3764 3762 3761 3791 3789
+ 1272 0
+ 2898 8
= 3794 0
+ 2898 0
= 3796 3777
+ 3325 0
+ 54 11
= 3798 3799
all 3800
spec 26 54 299
spec 3801 101 3802
spec 3797 0 3803
subst 3795 3769 3761 3775 3804
= 3746 16
refl 2413
law 3807
subst 3806 2412 1272 3357 3808
subst 3747 3793 3761 3805 3809
subst 3747 3761 3762 3792 3810
subst 3756 165 8 3760 3811
subst 3747 124 20 3755 3812
mp 3739 3745 3813
intro 3814
mp 247 299 3815
intro 3816
gen 3817
mp 168 3744 3818
intro 3819
dne 3820
mp 3742 299 3821
intro 3822
= 101 102
subst 3710 0 1 299 3728
= 0 1595
refl 1047
law 3827
subst 3826 1047 20 1049 3828
subst 3824 1 0 3825 3829
subst 961 28 8 299 3830
mp 40 299 3831
intro 3832
dne 3833
mp 3742 299 3834
intro 3835
mp 164 3823 3836
intro 3837
dne 3838
mp 3742 299 3839
intro 3840
gen 3841
mp 96 299 3842
intro 3843
dne 3844
intro 3845
intro 3846
gen 3847
gen 3848
mp 188 3738 3849
intro 3850
= 11 148
imp 3852 83
all 3853
imp 3854 83
imp 196 3855
all 3856
imp 178 3857
all 3858
imp 91 83
= 11 1
imp 3861 83
all 3862
imp 3863 83
imp 3860 3864
all 3865
ind 178
spec 91 0 299
mp 91 299 3868
intro 3869
dne 3870
intro 3871
gen 3872
mp 3866 3867 3873
= 28 2412
imp 3875 83
all 3876
imp 3877 83
= 11 242
imp 3879 83
all 3880
imp 3881 83
spec 155 0 299
spec 154 20 3883
imp 2230 83
= 11 116
imp 3886 83
all 3887
imp 3888 83
imp 3885 3889
spec 3890 0 299
= 243 9
imp 3892 83
all 3893
imp 3894 83
imp 2230 3895
spec 155 20 299
spec 3896 0 3897
mp 110 3898 299
subst 2976 165 8 3760 3899
mp 3742 299 3900
intro 3901
mp 3714 3891 3902
mp 3718 3884 3903
subst 3882 165 8 3760 3904
mp 3878 299 3905
intro 3906
gen 3907
mp 168 3744 3908
intro 3909
dne 3910
mp 3855 299 3911
intro 3912
= 11 2412
imp 3914 83
all 3915
imp 3916 83
spec 91 9 299
subst 3917 1 0 3825 3918
mp 3855 299 3919
intro 3920
mp 164 3913 3921
intro 3922
dne 3923
intro 3924
gen 3925
intro 3926
gen 3927
mp 3859 3874 3928
mp 179 3851 3929
intro 3930
= 165 1
imp 3932 83
= 9 165
imp 3934 83
all 3935
imp 3936 83
imp 3933 3937
imp 170 3938
all 3939
imp 2166 83
= 1 165
imp 3942 83
all 3943
imp 3944 83
imp 3941 3945
ind 170
mp 2166 299 2172
intro 3948
dne 3949
intro 3950
mp 3946 3947 3951
= 165 165
spec 3935 0 299
refl 165
law 3955
mp 3953 3954 3956
intro 3957
intro 3958
intro 3959
gen 3960
mp 3940 3952 3961
mp 171 3931 3962
intro 3963
nz 0
law 3965
+ 8 165
= 3967 1551
+ 0 9
= 3969 2
= 9 1
imp 3970 3971
= 2481 16
= 148 8
imp 3973 3974
all 3975
spec 49 165 299
spec 3976 1 3977
spec 3972 8 3978
+ 20 9
= 3980 0
+ 148 8
= 3982 0
= 0 1047
refl 1551
law 3985
subst 3984 1551 8 1553 3986
subst 3983 8 1551 3987 299
+ 54 16
= 0 3982
+ 1307 8
= 3991 0
+ 54 21
= 3993 210
= 28 45
spec 18 8 299
spec 3995 0 3996
refl 3799
law 3998
subst 3994 11 16 3997 3999
+ 1307 0
+ 54 28
= 4001 4002
spec 3801 8 3802
spec 4003 0 4004
subst 3992 3799 3989 4000 4005
= 3982 16
= 148 0
spec 3995 54 3996
+ 20 54
= 0 4010
= 4010 0
s 1047
= 4013 165
refl 3662
law 4015
subst 4014 1551 8 1553 4016
addS 8 1
law 4018
subst 4012 3662 9 4017 4019
refl 3658
law 4021
subst 4011 3658 9 4020 4022
subst 4008 3658 3325 4009 4023
refl 10
law 4025
subst 4007 9 3325 4024 4026
subst 3983 3798 3989 4006 4027
subst 3990 10 3989 4028 4026
+ 8 210
+ 20 3325
= 4031 0
+ 20 210
= 4033 4002
+ 101 11
+ 8 102
= 4035 4036
all 4037
spec 37 8 299
spec 4038 54 4039
spec 4034 0 4040
subst 4032 3799 3989 4000 4041
= 3980 28
refl 3967
law 4044
subst 4043 165 210 3673 4045
subst 3981 4030 3989 4042 4046
subst 3981 3989 10 4029 4047
subst 3981 10 1551 3988 4048
mp 3968 3979 4049
mp 3932 3966 4050
mp 83 299 4051
intro 4052
gen 4053
mp 159 299 4054
intro 4055
dne 4056
intro 4057
gen 4058
mp 162 3964 4059
intro 4060
= 2413 148
imp 4062 83
all 4063
imp 4064 83
spec 4063 0 299
+ 2412 8
= 4067 165
= 0 124
refl 28
law 4070
subst 4069 28 8 299 4071
subst 3757 8 28 4072 3759
= 4067 0
+ 54 45
s 28
s 124
= 0 4077
= 4077 0
+ 45 54
+ 355 54
= 4081 0
+ 0 1307
= 4030 3799
spec 37 0 299
spec 36 54 4085
spec 4084 20 4086
+ 0 4010
+ 8 3336
= 4089 11
= 102 3684
spec 18 20 299
spec 4091 54 4092
refl 4088
law 4094
subst 4090 4010 1307 4093 4095
= 356 4036
spec 26 0 299
spec 25 20 4098
spec 4097 54 4099
subst 4082 4088 4083 4096 4100
subst 4082 4083 4075 4087 4101
s 45
= 0 4081
+ 45 1
s 4105
+ 355 1
s 4107
= 4108 165
add0 45
law 4110
refl 4106
law 4112
subst 4109 4105 45 4111 4113
addS 45 1
law 4115
subst 4082 4106 4103 4114 4116
refl 4080
law 4118
subst 4104 4080 4103 4117 4119
= 4077 165
spec 4091 0 4092
refl 4076
law 4123
subst 4121 28 45 4122 4124
subst 4079 4103 4080 4120 4125
subst 4079 4080 4075 4102 4126
subst 4078 4076 4075 4127 4124
+ 1272 8
= 4129 0
+ 54 124
= 4131 210
refl 4002
law 4133
subst 4132 28 45 4122 4134
= 3793 3769
spec 3801 20 3802
spec 4136 0 4137
subst 4130 4002 4075 4135 4138
= 4067 16
= 0 3336
= 3336 0
= 3344 165
refl 4013
law 4144
subst 4143 1047 20 1049 4145
addS 20 1
law 4147
subst 4142 4013 148 4146 4148
refl 4010
law 4150
subst 4141 4010 148 4149 4151
subst 2758 4010 1307 4093 4152
refl 149
law 4154
subst 4140 148 1307 4153 4155
subst 4074 4001 4075 4139 4156
subst 4074 4075 4076 4128 4157
subst 4068 28 8 4073 4158
mp 150 4066 4159
intro 4160
mp 4065 299 4161
intro 4162
gen 4163
mp 96 299 4164
intro 4165
dne 4166
intro 4167
gen 4168
gen 4169
mp 156 4061 4170
intro 4171
= 3241 135
imp 4173 83
all 4174
imp 4175 83
= 3257 3082
imp 4177 83
all 4178
imp 4179 83
+ 366 348
+ 3082 4181
= 4182 135
spec 4178 4181 299
+ 275 64
+ 3101 4185
* 0 101
= 4186 4187
+ 221 8
= 0 221
+ 220 20
= 0 4191
refl 4189
law 4193
subst 4192 4189 116 299 4194
refl 116
law 4196
subst 4190 116 4189 4195 4197
* 4191 8
+ 275 4199
+ 3101 4200
* 4191 0
= 4201 4202
= 0 2238
refl 102
law 4205
subst 4204 102 20 299 4206
subst 3748 20 102 4207 3754
= 4201 0
+ 366 315
+ 3455 4210
+ 64 4211
* 4189 102
* 4191 2238
= 0 4214
= 4214 0
+ 8 221
* 4217 3684
+ 20 220
+ 8 116
* 4219 4220
= 4221 0
+ 64 366
+ 3455 315
+ 4223 4224
* 8 20
+ 4226 275
+ 3463 331
+ 4227 4228
= 4229 0
+ 366 4224
+ 64 4231
+ 275 4228
+ 4226 4233
+ 4226 0
= 4234 4235
+ 275 3502
+ 3463 305
= 4237 4238
+ 315 11
+ 8 316
= 4240 4241
all 4242
spec 37 366 299
spec 4243 3455 4244
spec 4239 315 4245
refl 4232
law 4247
subst 4236 4231 4211 4246 4248
+ 4227 0
+ 4226 305
= 4250 4251
+ 381 8
+ 4253 0
+ 381 11
= 4254 4255
all 4256
spec 26 64 299
spec 4257 366 4258
spec 4252 4224 4259
subst 4230 4232 4212 4249 4260
* 8 3684
* 221 3684
+ 4262 4263
* 20 4220
* 220 4220
+ 4265 4266
= 4267 0
+ 4223 4263
+ 4227 4266
= 4270 4250
= 4266 0
+ 228 3082
+ 274 3101
= 4274 0
+ 3455 3082
+ 3463 3101
= 4277 3502
spec 3514 101 3515
refl 4276
law 4280
subst 4278 3082 315 4279 4281
+ 0 3101
= 4274 4283
refl 4273
law 4285
subst 4284 228 3455 3516 4286
subst 4275 4276 4224 4282 4287
* 220 11
+ 274 226
= 4289 4290
* 349 11
+ 2342 3504
= 4292 4293
all 4294
spec 74 221 299
spec 4295 0 4296
spec 4291 101 4297
subst 4272 4273 4224 4288 4298
refl 4269
law 4300
subst 4271 4263 4224 4299 4301
+ 0 4266
= 4267 4303
= 4265 0
+ 59 366
+ 69 275
= 4307 3154
= 70 3334
spec 66 8 299
spec 4309 0 4310
refl 4306
law 4312
subst 4308 59 64 4311 4313
* 101 11
* 101 0
+ 137 4316
= 4315 4317
all 4318
spec 74 8 299
spec 4319 0 4320
spec 72 101 4321
subst 4305 4306 4223 4314 4322
refl 4264
law 4324
subst 4304 4262 4223 4323 4325
subst 4268 4269 4225 4302 4326
* 4219 0
+ 70 226
= 4328 4329
* 124 0
+ 4316 59
= 4331 4332
all 4333
spec 80 8 299
spec 4334 221 4335
spec 4330 3684 4336
subst 4222 4264 4225 4327 4337
subst 4222 4225 4212 4261 4338
* 4217 102
* 4219 2238
= 4341 4328
refl 4340
law 4343
subst 4342 102 3684 3772 4344
* 0 2238
= 4214 4346
+ 0 220
= 265 4348
spec 18 221 299
spec 4349 8 4350
refl 4213
law 4352
subst 4347 4189 4217 4351 4353
subst 4216 4340 4218 4345 4354
subst 4216 4218 4212 4339 4355
subst 4215 4213 4212 4356 4353
+ 3455 366
+ 64 4358
+ 315 4359
+ 3463 275
+ 4226 4361
+ 331 4362
= 4363 0
+ 315 4358
+ 64 4365
+ 331 4361
+ 4226 4367
= 4368 4235
= 4367 0
+ 315 366
+ 3455 4371
+ 331 275
+ 3463 4373
= 4374 3502
+ 0 331
= 332 4376
spec 18 315 299
spec 4377 366 4378
refl 4372
law 4380
subst 4375 4371 4210 4379 4381
+ 331 3502
+ 3463 332
= 4383 4384
* 221 349
+ 4386 11
+ 4386 0
+ 8 4388
= 4387 4389
all 4390
spec 37 315 299
spec 4391 3455 4392
spec 4385 366 4393
subst 4370 4372 4211 4382 4394
refl 4366
law 4396
subst 4369 4365 4211 4395 4397
+ 331 4235
+ 4226 332
= 4399 4400
spec 4391 64 4392
spec 4401 4358 4402
subst 4364 4366 4212 4398 4403
* 4189 0
+ 366 4405
+ 315 4406
+ 331 4200
= 4408 332
= 4200 0
+ 64 3455
+ 366 4411
+ 4226 3463
+ 275 4413
= 4414 0
+ 366 3455
+ 64 4416
+ 275 3463
+ 4226 4418
= 4419 4235
spec 3155 3455 3156
refl 4417
law 4422
subst 4420 4416 4358 4421 4423
+ 275 4235
= 4425 4251
spec 4243 64 4244
spec 4426 3455 4427
subst 4415 4417 4359 4424 4428
= 4200 305
= 4199 0
* 4217 0
* 4219 8
= 4433 0
+ 59 228
+ 69 274
= 4436 0
+ 64 228
+ 4226 274
= 4439 4235
refl 4438
law 4441
subst 4440 228 3455 3516 4442
+ 0 274
= 4436 4444
refl 4435
law 4446
subst 4445 59 64 4311 4447
subst 4437 4438 4411 4443 4448
spec 4330 0 4336
subst 4434 4435 4411 4449 4450
= 4199 64
refl 4405
law 4453
subst 4452 4189 4217 4351 4454
subst 4431 4432 4411 4451 4455
refl 4406
law 4457
subst 4430 4405 4411 4456 4458
subst 4410 4412 4359 4429 4459
refl 4407
law 4461
subst 4409 4406 4359 4460 4462
+ 0 4200
= 4201 4464
+ 3082 4406
refl 4466
law 4467
subst 4465 3082 315 4279 4468
subst 4209 4407 4360 4463 4469
subst 4209 4360 4212 4404 4470
subst 4209 4212 4213 4357 4471
subst 4203 102 20 4208 4472
subst 4188 4189 116 4198 4473
mp 4183 4184 4474
intro 4475
mp 4180 299 4476
intro 4477
gen 4478
mp 105 299 4479
intro 4480
dne 4481
mp 4176 299 4482
intro 4483
gen 4484
mp 120 299 4485
intro 4486
dne 4487
intro 4488
intro 4489
gen 4490
gen 4491
gen 4492
gen 4493
mp 147 4172 4494
intro 4495
+ 221 101
+ 4497 0
= 4498 122
imp 4499 83
all 4500
imp 4501 83
+ 220 116
+ 4503 0
= 4504 4497
imp 4505 83
all 4506
imp 4507 83
+ 4497 11
= 4509 122
spec 4506 11 299
+ 4503 21
= 4512 3684
+ 4191 0
= 4512 4514
= 4512 0
+ 8 389
+ 0 4517
+ 4189 102
+ 4191 2238
= 0 4520
= 4520 0
+ 4217 3684
+ 4219 4220
= 4524 0
+ 0 389
+ 8 4526
spec 4038 0 4039
spec 35 389 4528
+ 221 3684
+ 8 4530
+ 220 4220
+ 20 4532
= 4533 28
= 4532 0
+ 0 4497
+ 8 4503
= 4537 11
spec 4349 101 4350
refl 4536
law 4540
subst 4538 4497 389 4539 4541
+ 349 11
+ 8 2321
= 4543 4544
all 4545
spec 37 221 299
spec 4546 0 4547
spec 3583 101 4548
subst 4535 4536 4526 4542 4549
refl 4531
law 4551
subst 4534 4530 4526 4550 4552
+ 4219 0
+ 20 265
= 4554 4555
+ 124 0
= 4557 4035
all 4558
spec 26 8 299
spec 4559 221 4560
spec 4556 3684 4561
subst 4525 4531 4527 4553 4562
subst 4525 4527 4518 4529 4563
+ 4217 102
+ 4219 2238
= 4566 4554
refl 4565
law 4568
subst 4567 102 3684 3772 4569
+ 0 2238
= 4520 4571
refl 4519
law 4573
subst 4572 4189 4217 4351 4574
subst 4522 4565 4523 4570 4575
subst 4522 4523 4518 4564 4576
subst 4521 4519 4518 4577 4574
+ 389 16
+ 442 3678
= 4580 0
+ 0 4217
+ 101 4582
+ 8 4219
+ 116 4584
= 4585 0
+ 101 4217
+ 0 4587
+ 116 4219
+ 8 4589
= 4590 11
+ 116 28
+ 20 117
= 4592 4593
spec 3782 8 3783
spec 4594 221 4595
refl 4588
law 4597
subst 4591 4587 4517 4596 4598
+ 116 11
+ 8 117
= 4600 4601
spec 3782 0 3783
spec 4602 4217 4603
subst 4586 4588 4518 4599 4604
+ 221 16
+ 101 4606
+ 220 3678
+ 116 4608
= 4609 117
= 4608 0
+ 0 4189
+ 8 4191
= 4613 11
refl 4612
law 4615
subst 4614 4189 4217 4351 4616
spec 3583 8 4548
subst 4611 4612 4582 4617 4618
refl 4607
law 4620
subst 4610 4606 4582 4619 4621
+ 116 265
= 2209 4623
+ 4189 0
= 4625 3779
all 4626
spec 26 101 299
spec 4627 221 4628
spec 4624 16 4629
subst 4581 4607 4583 4622 4630
subst 4581 4583 4518 4605 4631
+ 389 11
+ 442 21
= 4634 2209
refl 4633
law 4636
subst 4635 11 16 3997 4637
+ 0 21
= 4512 4639
refl 4509
law 4641
subst 4640 4497 389 4539 4642
subst 4516 4633 4579 4638 4643
subst 4516 4579 4518 4632 4644
subst 4516 4518 4519 4578 4645
subst 4515 102 20 4208 4646
subst 4513 4189 116 4198 4647
mp 4510 4511 4648
intro 4649
mp 4508 299 4650
intro 4651
gen 4652
mp 105 299 4653
intro 4654
dne 4655
mp 4502 299 4656
intro 4657
gen 4658
mp 120 299 4659
intro 4660
dne 4661
intro 4662
intro 4663
gen 4664
gen 4665
gen 4666
gen 4667
mp 134 4496 4668
intro 4669
= 117 20
imp 4671 83
all 4672
imp 4673 83
= 4600 20
spec 2299 11 299
+ 221 21
= 4677 0
= 4677 16
= 0 116
+ 221 20
= 0 4681
refl 2238
law 4683
subst 4682 2238 101 299 4684
refl 101
law 4686
subst 4680 101 2238 4685 4687
+ 0 4220
+ 2238 0
+ 4681 8
= 0 4691
= 4691 0
+ 4220 0
+ 20 221
+ 4695 8
= 4696 0
+ 8 3337
spec 35 116 4528
+ 20 4189
= 4700 28
spec 3483 0 3484
refl 4601
law 4703
subst 4701 117 3337 4702 4704
+ 4695 0
+ 20 2275
= 4706 4707
spec 4559 116 4560
spec 4708 0 4709
subst 4697 4601 4698 4705 4710
subst 4697 4698 4689 4699 4711
= 4691 16
spec 3483 8 3484
refl 4690
law 4715
subst 4713 2238 4220 4714 4716
subst 4693 4694 4689 4712 4717
subst 4692 4690 4689 4718 4716
+ 116 16
+ 221 3678
= 4721 0
+ 8 4681
= 4723 11
refl 4571
law 4725
subst 4724 2238 4220 4714 4726
spec 3584 0 3585
spec 3781 8 4728
subst 4722 4571 4689 4727 4729
= 4677 2275
refl 4600
law 4732
subst 4731 11 16 3997 4733
subst 4678 4720 4689 4730 4734
subst 4678 4689 4690 4719 4735
subst 4679 2238 101 4688 4736
subst 4678 102 20 4208 4737
mp 4675 4676 4738
intro 4739
mp 2301 299 4740
intro 4741
gen 4742
mp 105 299 4743
intro 4744
dne 4745
mp 4674 299 4746
intro 4747
gen 4748
mp 105 299 4749
intro 4750
dne 4751
intro 4752
intro 4753
gen 4754
gen 4755
gen 4756
mp 115 4670 4757
intro 4758
= 1551 0
spec 95 1 299
= 1047 0
subst 4762 8 0 299 1553
mp 4760 4761 4763
intro 4764
intro 4765
gen 4766
gen 4767
mp 100 4759 4768
intro 4769
spec 89 0 299
mp 6 4771 3641
intro 4772
gen 4773
mp 92 4770 4774
intro 4775
spec 84 1 299
mp 3 4777 978
intro 4778
gen 4779
mp 87 4776 4780
intro 4781
* 202 8
= 4783 0
* 0 21
* 8 202
= 4786 0
+ 3334 64
+ 366 4226
= 4789 0
+ 70 64
+ 137 4226
= 4792 3444
spec 66 0 299
spec 65 8 4794
refl 4791
law 4796
subst 4793 64 59 4795 4797
+ 0 4226
= 4789 4799
spec 65 20 4794
refl 4788
law 4802
subst 4800 3334 70 4801 4803
subst 4790 4791 77 4798 4804
* 8 102
+ 366 59
= 4806 4807
spec 74 0 299
spec 73 20 4809
spec 4808 8 4810
subst 4787 4788 77 4805 4811
* 202 0
* 0 202
= 4813 4814
spec 66 21 299
spec 4815 0 4816
subst 4784 4785 77 4812 4817
gen 4818
gen 4819
gen 4820
mp 81 4782 4821
intro 4822
* 20 3967
* 20 165
+ 69 4825
= 4824 4826
imp 72 4827
all 4828
* 8 2
* 8 1
+ 59 4831
= 4830 4832
ind 72
* 20 1551
= 4835 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 4839 4840
* 20 1
= 0 4842
mul0 8
law 4844
refl 4831
law 4846
subst 4843 4831 1 4845 4847
refl 4838
law 4849
subst 4841 1 4831 4848 4850
= 0 4839
add0 59
law 4853
subst 4852 4838 59 4854 4850
subst 4837 4838 4832 4851 4855
= 4835 70
refl 4830
law 4858
subst 4857 2 0 978 4859
subst 4836 59 4832 4856 4860
mp 4833 4834 4861
* 101 3980
= 4863 0
* 20 12
s 21
* 101 4866
= 4867 0
+ 68 20
* 101 21
+ 4870 101
= 4871 0
+ 71 20
* 101 20
+ 4874 137
+ 4875 101
= 4876 0
+ 70 20
+ 69 4878
+ 137 101
+ 4874 4880
+ 4874 0
= 4881 4882
* 101 9
= 0 4884
mulS 20 0
law 4886
refl 4825
law 4888
subst 4885 4825 4878 4887 4889
refl 4879
law 4891
subst 4883 4878 4825 4890 4892
+ 4875 0
+ 4874 3444
= 4894 4895
* 116 101
+ 4897 8
+ 4898 0
+ 4897 11
= 4899 4900
all 4901
spec 26 69 299
spec 4902 70 4903
spec 4896 20 4904
subst 4877 4879 4826 4893 4905
= 4871 3684
refl 4869
law 4908
subst 4907 68 71 299 4909
subst 4872 4873 4826 4906 4910
mulS 20 11
law 4912
subst 4868 4869 4826 4911 4913
= 4863 4316
addS 8 0
law 4916
refl 4824
law 4918
subst 4915 3967 12 4917 4919
subst 4864 4865 4826 4914 4920
intro 4921
gen 4922
mp 4829 4862 4923
gen 4924
gen 4925
mp 75 4823 4926
intro 4927
* 8 165
* 165 8
= 4929 4930
imp 65 4931
all 4932
* 0 1
= 4934 51
ind 65
= 4831 0
= 0 477
refl 51
law 4939
subst 4938 51 1 1078 4940
mul0 0
law 4942
subst 4937 1 51 4941 4943
mp 4935 4936 4944
* 20 9
= 4946 0
+ 59 8
+ 69 20
= 4949 0
+ 64 8
* 9 20
= 0 4952
spec 62 0 299
spec 61 8 4954
refl 4930
law 4956
subst 4953 4930 4951 4955 4957
= 4949 45
refl 4948
law 4960
subst 4959 59 64 299 4961
subst 4950 4951 4930 4958 4962
mulS 8 0
law 4964
subst 4947 4948 4930 4963 4965
intro 4966
gen 4967
mp 4933 4945 4968
gen 4969
mp 67 4928 4970
intro 4971
* 9 165
+ 4929 165
= 4973 4974
imp 61 4975
all 4976
* 165 1
+ 4934 1
= 4978 4979
ind 61
* 9 1
= 4982 0
+ 4831 1
= 0 4984
add0 4934
law 4986
refl 4979
law 4988
subst 4985 4979 4934 4987 4989
= 0 4831
refl 4934
law 4992
subst 4991 4934 1 4943 4993
subst 1816 4934 4979 4990 4994
mul0 165
law 4996
subst 4983 1 4979 4995 4997
mp 4980 4981 4998
* 148 9
= 5000 0
+ 58 9
* 148 8
+ 5003 148
= 5004 0
+ 60 9
+ 69 8
+ 5007 148
= 5008 0
+ 60 8
s 5010
+ 5007 20
s 5012
= 5013 0
+ 4948 0
s 5015
+ 4949 8
s 5017
= 5018 0
+ 4948 165
+ 4949 9
= 5021 3969
= 0 4946
refl 4929
law 5024
subst 5023 4929 4948 4965 5025
refl 5020
law 5027
subst 5022 4948 4929 5026 5028
= 0 5021
addS 4948 0
law 5031
subst 5030 5020 5016 5032 5028
subst 5019 5020 4974 5029 5033
= 5013 165
+ 5007 0
+ 4840 8
= 5036 5037
+ 4874 8
+ 5039 0
+ 4882 8
= 5040 5041
all 5042
spec 32 59 299
spec 5043 0 5044
spec 5038 8 5045
refl 5011
law 5047
subst 5035 5010 5015 5046 5048
subst 5014 5016 4974 5034 5049
addS 60 8
law 5051
subst 5009 5011 4974 5050 5052
= 5004 2481
refl 5002
law 5055
subst 5054 58 60 299 5056
subst 5005 5006 4974 5053 5057
mulS 9 0
law 5059
subst 5001 5002 4974 5058 5060
intro 5061
gen 5062
mp 4977 4999 5063
gen 5064
mp 63 4972 5065
intro 5066
* 54 165
= 5068 165
imp 56 5069
all 5070
* 54 1
= 5072 1
ind 56
mul0 54
law 5075
mp 5073 5074 5076
* 54 9
= 5078 0
+ 468 54
= 5080 0
s 1257
+ 468 1
s 5083
= 5084 0
s 55
s 468
= 5087 165
refl 5086
law 5089
subst 5088 55 0 299 5090
= 5084 165
add0 55
law 5093
refl 5082
law 5095
subst 5092 1257 55 5094 5096
subst 5085 5086 165 5091 5097
addS 55 1
law 5099
subst 5081 5082 165 5098 5100
mulS 54 0
law 5102
subst 5079 711 165 5101 5103
intro 5104
gen 5105
mp 5071 5077 5106
mp 57 5067 5107
intro 5108
* 1 165
= 5110 1
imp 52 5111
all 5112
* 1 1
= 5114 1
ind 52
mul0 1
law 5117
mp 5115 5116 5118
* 1 9
= 5120 0
+ 477 1
= 5122 0
add0 51
law 5124
subst 5123 51 1 299 5125
mulS 1 0
law 5127
subst 5121 710 1 5126 5128
intro 5129
gen 5130
mp 5113 5119 5131
mp 53 5109 5132
intro 5133
= 102 28
= 101 20
imp 5135 5136
= 117 11
imp 5138 1533
all 5139
spec 43 20 299
spec 5140 8 5141
spec 5137 0 5142
= 124 0
spec 17 8 3656
subst 771 16 11 5145 299
subst 5144 45 11 5146 4122
mp 39 5143 5147
intro 5148
gen 5149
gen 5150
gen 5151
mp 50 5134 5152
intro 5153
+ 20 165
= 5155 3967
imp 5156 40
imp 41 5157
all 5158
= 1551 2
imp 5160 93
ind 41
subst 4762 2 0 978 299
subst 201 1551 0 5163 3987
intro 5164
mp 5161 5162 5165
= 4076 12
inj 28 11
law 5168
+ 101 9
= 5170 0
subst 5171 3967 12 4917 299
= 0 5170
addS 20 0
law 5174
refl 5155
law 5176
subst 5173 5155 4076 5175 5177
subst 4079 5155 12 5172 5178
mp 5167 5169 5179
mp 39 299 5180
intro 5181
intro 5182
gen 5183
mp 5159 5166 5184
gen 5185
gen 5186
mp 44 5154 5187
intro 5188
+ 101 21
= 5190 0
+ 202 8
= 5192 0
+ 3678 0
+ 3679 0
+ 20 102
= 5195 5196
spec 4559 20 4560
spec 5197 0 5198
= 5192 16
spec 4091 8 4092
refl 22
law 5202
subst 5200 21 3678 5201 5203
subst 5193 5194 34 5199 5204
= 0 5192
+ 101 28
= 2237 5207
= 4690 4600
all 5209
spec 26 20 299
spec 5210 8 5211
spec 5208 0 5212
subst 5206 22 23 5213 5203
subst 5191 22 34 5205 5214
gen 5215
gen 5216
gen 5217
mp 38 5189 5218
intro 5219
+ 20 16
+ 124 20
= 0 5222
spec 5210 0 5211
spec 4558 8 5224
refl 29
law 5226
subst 5223 29 5221 5225 5227
= 5190 102
refl 23
law 5230
subst 5229 11 16 3997 5231
subst 5191 5221 29 5228 5232
subst 5193 23 29 5233 5213
gen 5234
gen 5235
gen 5236
mp 33 5220 5237
intro 5238
+ 21 165
+ 20 3967
= 5240 5241
imp 24 5242
all 5243
+ 11 1
+ 8 2
= 5245 5246
ind 24
+ 21 1
= 5249 0
= 21 28
= 0 1551
refl 2
law 5253
subst 5252 2 0 978 5254
refl 11
law 5256
subst 5251 0 2 5255 5257
add0 11
law 5259
subst 5250 11 5246 5258 5260
mp 5247 5248 5261
+ 202 9
= 5263 0
s 22
s 5192
= 5266 0
s 23
s 5190
= 5269 0
+ 20 12
+ 101 4866
= 5272 102
= 0 3980
subst 5274 3967 12 4917 4045
refl 5271
law 5276
subst 5273 12 3967 5275 5277
= 0 5272
addS 20 11
law 5280
subst 5279 5271 5268 5281 5277
subst 5270 5271 5241 5278 5282
= 5266 165
refl 5265
law 5285
subst 5284 22 23 299 5286
subst 5267 5268 5241 5283 5287
addS 21 0
law 5289
subst 5264 5265 5241 5288 5290
intro 5291
gen 5292
mp 5244 5262 5293
gen 5294
gen 5295
mp 27 5239 5296
intro 5297
+ 165 8
= 3967 5299
imp 17 5300
all 5301
= 2 5
ind 17
= 0 1545
refl 5
law 5306
subst 5305 5 0 3641 5307
subst 4760 0 5 5308 978
mp 5303 5304 5309
= 4866 0
s 16
+ 9 20
= 0 5313
spec 14 0 299
spec 13 8 5315
refl 5299
law 5317
subst 5314 5299 5312 5316 5318
= 4866 165
refl 12
law 5321
subst 5320 11 16 299 5322
subst 5311 5312 5299 5319 5323
subst 3981 12 5299 5324 4917
intro 5325
gen 5326
mp 5302 5310 5327
gen 5328
mp 19 5298 5329
intro 5330
+ 9 165
s 3967
= 5332 5333
imp 13 5334
all 5335
+ 165 1
= 5337 3661
ind 13
+ 9 1
= 5340 0
subst 3934 0 2 5255 3956
add0 165
law 5343
subst 5341 165 3661 5342 5344
mp 5338 5339 5345
+ 148 9
= 5347 0
s 10
s 3982
= 5350 0
s 12
s 4866
= 5353 165
refl 5352
law 5355
subst 5354 12 3967 5275 5356
= 5350 165
refl 5349
law 5359
subst 5358 10 12 299 5360
subst 5351 5352 5333 5357 5361
addS 9 0
law 5363
subst 5348 5349 5333 5362 5364
intro 5365
gen 5366
mp 5336 5346 5367
gen 5368
mp 15 5331 5369
intro 5370
+ 1 165
= 5372 165
imp 6 5373
all 5374
ind 6
mp 833 5376 984
+ 1 9
= 5378 0
s 5
s 1545
= 5381 165
refl 5380
law 5383
subst 5382 5 0 299 5384
addS 1 0
law 5386
subst 5379 5380 165 5385 5387
intro 5388
gen 5389
mp 5375 5377 5390
mp 7 5371 5391
intro 5392
gen 978
mp 4 5393 5394"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 11 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n5) → False)) → False) → (((((∀ n6 : Nat, (((n0 + n6) = n1) → False)) → False) → (((∀ n6 : Nat, (((n4 + n6) = n3) → False)) → False) → ((∀ n6 : Nat, (((((n0 * n5) + (n4 * n2)) + n6) = ((n1 * n5) + (n3 * n2))) → False)) → False))) → ((((∀ n6 : Nat, (((n0 + n6) = n1) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n3) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ ((n0 * n5) + (n4 * n2))) + n6) = ((n1 * n5) + (n3 * n2))) → False)) → False))) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n5)) → (((∃ n6 : Nat, ((n0 + n6) = n1)) → ((∃ n6 : Nat, ((n4 + n6) = n3)) → (∃ n6 : Nat, ((((n0 * n5) + (n4 * n2)) + n6) = ((n1 * n5) + (n3 * n2)))))) ∧ ((∃ n6 : Nat, ((n0 + n6) = n1)) → ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n3)) → (∃ n6 : Nat, (((Nat.succ ((n0 * n5) + (n4 * n2))) + n6) = ((n1 * n5) + (n3 * n2))))))))))))))) :=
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
