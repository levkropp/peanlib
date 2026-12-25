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
v n11
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n9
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
v n10
= 2 20
imp 21 5
all 22
imp 23 5
v n8
= 2 25
imp 26 5
all 27
imp 28 5
imp 29 16
imp 24 30
all 31
v n6
* 33 1
= 34 20
imp 35 5
all 36
imp 37 5
v n7
= 34 39
imp 40 5
all 41
imp 42 5
= 2 39
imp 44 5
all 45
imp 46 5
imp 29 47
imp 8 48
all 49
imp 50 5
imp 43 51
imp 52 5
imp 53 5
imp 38 54
imp 55 5
v n5
* 57 1
= 58 9
imp 59 5
all 60
imp 61 5
= 58 25
imp 63 5
all 64
imp 65 5
= 2 33
imp 67 5
all 68
imp 69 5
imp 13 70
imp 24 71
all 72
imp 73 5
imp 66 74
imp 75 5
imp 76 5
imp 62 77
imp 78 5
+ 15 1
= 80 33
imp 81 5
all 82
imp 83 5
= 80 57
imp 85 5
all 86
imp 87 5
v n3
* 57 89
= 90 9
v n4
v n2
* 92 93
= 94 25
* 92 0
= 96 39
= 58 33
* 57 92
= 2 99
imp 100 5
all 101
imp 102 5
* 89 93
= 2 104
imp 105 5
all 106
imp 107 5
imp 108 16
imp 103 109
all 110
* 33 57
* 112 1
* 20 9
= 113 114
imp 115 5
all 116
imp 117 5
* 25 39
= 113 119
imp 120 5
all 121
imp 122 5
* 3 20
= 2 124
imp 125 5
all 126
imp 127 5
* 9 25
= 2 129
imp 130 5
all 131
imp 132 5
* 39 33
= 2 134
imp 135 5
all 136
imp 137 5
imp 133 138
imp 128 139
all 140
imp 141 5
imp 123 142
imp 143 5
imp 144 5
imp 118 145
imp 146 5
imp 147 5
imp 111 148
imp 149 5
imp 98 150
imp 97 151
imp 95 152
imp 91 153
imp 88 154
imp 84 155
imp 79 156
imp 56 157
imp 32 158
imp 19 159
all 160
all 161
all 162
all 163
all 164
all 165
all 166
all 167
all 168
all 169
* 57 93
= 171 25
* 92 1
= 173 33
= 2 57
imp 175 5
all 176
imp 177 5
= 2 92
imp 179 5
all 180
imp 181 5
imp 182 16
imp 178 183
all 184
= 2 89
imp 186 5
all 187
imp 188 5
= 2 93
imp 190 5
all 191
imp 192 5
imp 193 16
imp 189 194
all 195
= 80 89
imp 197 5
all 198
imp 199 5
= 80 0
imp 201 5
all 202
imp 203 5
* 9 33
* 39 25
= 205 206
= 89 0
= 93 1
imp 209 5
imp 208 210
imp 211 5
imp 207 212
imp 212 207
imp 214 5
imp 213 215
imp 216 5
imp 204 217
imp 200 218
imp 196 219
imp 185 220
imp 174 221
imp 97 222
imp 172 223
imp 91 224
imp 88 225
imp 84 226
all 227
all 228
all 229
all 230
all 231
all 232
all 233
all 234
all 235
all 236
imp 237 5
imp 170 238
imp 239 5"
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
imp 196 89
imp 858 214
all 859
all 860
= 568 122
imp 862 89
all 863
imp 864 89
s 156
+ 866 1
= 867 158
imp 868 89
all 869
imp 870 89
imp 118 871
imp 340 872
imp 865 873
all 874
all 875
all 876
all 877
imp 507 813
all 879
= 158 70
= 469 5
imp 882 89
all 883
imp 884 89
imp 881 885
imp 880 886
all 887
all 888
all 889
all 890
= 260 69
imp 892 89
all 893
imp 894 89
imp 264 895
imp 340 896
all 897
all 898
imp 507 797
all 900
imp 826 901
imp 429 902
imp 494 903
all 904
all 905
all 906
all 907
= 70 137
imp 909 89
all 910
imp 911 89
= 70 122
imp 913 89
all 914
imp 915 89
imp 372 368
imp 507 917
all 918
imp 919 89
imp 916 920
imp 921 89
imp 922 89
imp 912 923
imp 924 89
* 5 17
* 926 1
* 5 137
= 927 928
imp 929 89
all 930
imp 931 89
* 5 122
= 927 933
imp 934 89
all 935
imp 936 89
all 755
imp 938 89
imp 937 939
imp 940 89
imp 941 89
imp 932 942
imp 943 89
imp 925 944
all 945
all 946
all 947
all 948
= 59 594
imp 950 89
all 951
imp 952 89
imp 953 766
all 954
imp 768 955
imp 826 956
all 957
all 958
all 959
imp 372 797
all 961
imp 507 766
all 963
* 433 137
= 59 965
imp 966 89
all 967
imp 968 89
imp 803 765
imp 969 970
all 971
imp 826 972
imp 964 973
imp 962 974
imp 901 975
all 976
all 977
all 978
all 979
= 69 137
imp 913 768
imp 981 982
imp 315 983
imp 738 984
all 985
all 986
all 987
all 988
all 989
= 69 70
imp 991 114
imp 315 992
all 993
all 994
all 995
= 316 926
imp 997 613
imp 264 998
imp 315 999
imp 768 1000
imp 880 1001
all 1002
all 1003
all 1004
all 1005
= 260 725
imp 1007 89
all 1008
imp 1009 89
= 260 433
imp 1011 89
all 1012
imp 1013 89
* 433 122
v n9
= 1015 1016
* 433 17
v n8
= 1018 1019
v n7
= 467 1021
= 469 725
* 1016 725
* 1021 1019
= 1024 1025
imp 1026 997
imp 997 1026
imp 1028 89
imp 1027 1029
imp 1030 89
imp 1023 1031
imp 1022 1032
imp 1020 1033
imp 1017 1034
imp 1014 1035
imp 1010 1036
all 1037
all 1038
all 1039
all 1040
all 1041
all 1042
all 1043
all 1044
all 1045
all 1046
imp 1026 613
imp 613 1026
imp 1049 89
imp 1048 1050
imp 1051 89
imp 264 1052
imp 315 1053
imp 768 1054
imp 880 1055
imp 1023 1056
imp 1022 1057
imp 1020 1058
imp 1017 1059
imp 1014 1060
imp 1010 1061
all 1062
all 1063
all 1064
all 1065
all 1066
all 1067
all 1068
all 1069
all 1070
all 1071
v n11
= 59 1073
imp 1074 89
all 1075
imp 1076 89
= 59 1016
imp 1078 89
all 1079
imp 1080 89
imp 1081 765
imp 1077 1082
all 1083
v n10
= 59 1085
imp 1086 89
all 1087
imp 1088 89
= 59 1019
imp 1090 89
all 1091
imp 1092 89
imp 1093 765
imp 1089 1094
all 1095
* 725 1
= 1097 1085
imp 1098 89
all 1099
imp 1100 89
= 1097 1021
imp 1102 89
all 1103
imp 1104 89
= 59 1021
imp 1106 89
all 1107
imp 1108 89
imp 1093 1109
imp 1077 1110
all 1111
imp 1112 89
imp 1105 1113
imp 1114 89
imp 1115 89
imp 1101 1116
imp 1117 89
= 436 1016
imp 1119 89
all 1120
imp 1121 89
= 436 1019
imp 1123 89
all 1124
imp 1125 89
imp 1081 729
imp 1089 1127
all 1128
imp 1129 89
imp 1126 1130
imp 1131 89
imp 1132 89
imp 1122 1133
imp 1134 89
= 156 1019
= 436 725
* 725 433
* 1138 1
* 1085 1016
= 1139 1140
imp 1141 89
all 1142
imp 1143 89
* 1019 1021
= 1139 1145
imp 1146 89
all 1147
imp 1148 89
* 1073 1085
= 59 1150
imp 1151 89
all 1152
imp 1153 89
* 1016 1019
= 59 1155
imp 1156 89
all 1157
imp 1158 89
* 1021 725
= 59 1160
imp 1161 89
all 1162
imp 1163 89
imp 1159 1164
imp 1154 1165
all 1166
imp 1167 89
imp 1149 1168
imp 1169 89
imp 1170 89
imp 1144 1171
imp 1172 89
imp 1173 89
imp 972 1174
imp 1175 89
imp 1137 1176
imp 1022 1177
imp 1136 1178
imp 1017 1179
imp 1014 1180
imp 1010 1181
imp 1135 1182
imp 1118 1183
imp 1096 1184
imp 1084 1185
all 1186
all 1187
all 1188
all 1189
all 1190
all 1191
all 1192
all 1193
all 1194
all 1195
hyp
imp 729 813
all 1198
imp 729 766
all 1200
= 59 1138
imp 1202 89
all 1203
imp 1204 89
= 59 156
imp 1206 89
all 1207
imp 1208 89
imp 1209 765
imp 1205 1210
all 1211
imp 964 1212
imp 1201 1213
imp 880 1214
imp 1199 1215
imp 1109 797
all 1217
imp 729 797
all 1219
imp 1109 766
all 1221
imp 1164 970
all 1223
imp 1201 1224
imp 1222 1225
imp 1220 1226
imp 1218 1227
all 1228
imp 1093 797
all 1230
imp 1093 766
all 1232
* 1019 137
= 59 1234
imp 1235 89
all 1236
imp 1237 89
imp 1238 970
all 1239
imp 826 1240
imp 1233 1241
imp 962 1242
imp 1231 1243
all 1244
all 1245
spec 979 122 1197
spec 1246 17 1247
spec 1229 5 1248
spec 1216 1 1249
= 70 1019
imp 1251 89
all 1252
imp 1253 89
= 469 1085
imp 1255 89
all 1256
imp 1257 89
= 436 1073
imp 1259 89
all 1260
imp 1261 89
v n12
= 59 1263
imp 1264 89
all 1265
imp 1266 89
imp 1267 766
all 1268
imp 1269 1199
imp 406 1270
imp 1262 1271
= 1097 1263
imp 1273 89
all 1274
imp 1275 89
v n13
= 59 1277
imp 1278 89
all 1279
imp 1280 89
imp 1281 766
all 1282
imp 1283 1218
imp 429 1284
imp 1276 1285
all 1286
* 1021 1
= 1288 122
imp 1289 89
all 1290
imp 1291 89
imp 826 1231
imp 429 1293
imp 1292 1294
all 1295
all 1296
spec 907 122 1197
spec 1297 1016 1298
spec 1287 5 1299
spec 1272 1021 1300
* 122 433
= 1302 1016
spec 1256 433 1197
* 137 725
= 1305 1
* 725 137
= 1 1307
* 1 725
= 1097 1309
spec 66 433 1197
spec 1310 122 1311
refl 1015
law 1313
subst 1308 1015 1302 1312 1314
subst 1306 1015 1016 1197 1315
mp 1303 1304 1316
intro 1317
mp 1258 1301 1318
= 928 1021
spec 1252 137 1197
= 739 1
= 1 1018
* 1 433
= 436 1324
spec 66 137 1197
spec 1325 5 1326
refl 467
law 1328
subst 1323 467 928 1327 1329
subst 1322 467 1021 1197 1330
mp 1320 1321 1331
intro 1332
mp 1254 1319 1333
mp 1084 1334 1197
mp 901 1250 1335
= 1097 1016
imp 1337 89
all 1338
imp 1339 89
imp 1089 1109
imp 1077 1341
all 1342
imp 1343 89
imp 1340 1344
imp 1345 89
imp 1346 89
imp 1101 1347
imp 1348 89
imp 1123 964
imp 1017 1350
imp 1010 1351
imp 1349 1352
= 1288 1073
imp 1354 89
all 1355
imp 1356 89
= 1288 1085
imp 1358 89
all 1359
imp 1360 89
imp 1077 1093
imp 1267 1362
all 1363
imp 1364 89
imp 1361 1365
imp 1366 89
imp 1367 89
imp 1357 1368
imp 1369 89
= 260 1021
imp 1371 89
all 1372
imp 1373 89
* 725 5
= 1375 1085
imp 1337 768
imp 1376 1377
imp 1374 1378
imp 1370 1379
all 1380
= 316 1263
imp 1382 89
all 1383
imp 1384 89
= 316 1073
imp 1386 89
all 1387
imp 1388 89
imp 1267 372
imp 1281 1390
all 1391
imp 1392 89
imp 1389 1393
imp 1394 89
imp 1395 89
imp 1385 1396
imp 1397 89
= 69 1073
= 70 1085
imp 1400 768
imp 1399 1401
imp 315 1402
imp 1398 1403
all 1404
all 1405
= 316 1277
imp 1407 89
all 1408
imp 1409 89
v n14
= 59 1411
imp 1412 89
all 1413
imp 1414 89
imp 1415 730
all 1416
imp 1417 89
imp 724 1418
imp 1419 89
imp 1420 89
imp 1410 1421
imp 1422 89
= 69 1263
imp 1424 982
imp 315 1425
imp 1423 1426
all 1427
all 1428
all 1429
spec 989 1019 1197
spec 1430 1021 1431
spec 1406 137 1432
spec 1381 17 1433
spec 1353 5 1434
mp 1135 1435 1197
mp 1014 1436 1197
mp 1136 1437 1197
mp 1022 1438 1197
mp 962 1336 1439
= 1288 1019
imp 1441 89
all 1442
imp 1443 89
imp 1081 1093
imp 1267 1445
all 1446
imp 1447 89
imp 1444 1448
imp 1449 89
imp 1450 89
imp 1357 1451
imp 1452 89
= 1307 1085
imp 1102 1201
imp 1454 1455
imp 1374 1456
imp 1453 1457
* 1019 1
= 1459 1263
imp 1460 89
all 1461
imp 1462 89
= 1459 1016
imp 1464 89
all 1465
imp 1466 89
imp 1089 1081
imp 1281 1468
all 1469
imp 1470 89
imp 1467 1471
imp 1472 89
imp 1473 89
imp 1463 1474
imp 1475 89
= 260 1019
imp 1477 89
all 1478
imp 1479 89
* 1021 5
= 1481 1073
imp 1441 768
imp 1482 1483
imp 1480 1484
imp 1476 1485
all 1486
= 316 1085
imp 1488 89
all 1489
imp 1490 89
imp 1077 372
imp 1415 1492
all 1493
imp 1494 89
imp 1491 1495
imp 1496 89
imp 1497 89
imp 1410 1498
imp 1499 89
= 70 1016
imp 1501 768
imp 1424 1502
imp 315 1503
imp 1500 1504
all 1505
all 1506
= 316 1411
imp 1508 89
all 1509
imp 1510 89
v n15
= 59 1512
imp 1513 89
all 1514
imp 1515 89
imp 1516 730
all 1517
imp 1518 89
imp 724 1519
imp 1520 89
imp 1521 89
imp 1511 1522
imp 1523 89
= 69 1277
imp 1525 982
imp 315 1526
imp 1524 1527
all 1528
all 1529
all 1530
spec 989 1016 1197
spec 1531 725 1532
spec 1507 433 1533
spec 1487 122 1534
spec 1458 1 1535
mp 1118 1536 1197
mp 1010 1537 1197
mp 1017 1538 1197
mp 1137 1539 1197
mp 964 1440 1540
= 316 1016
imp 1542 89
all 1543
imp 1544 89
imp 1077 766
all 1546
imp 1547 901
imp 429 1548
imp 1258 1549
imp 1269 1220
imp 429 1551
imp 1262 1552
all 1553
= 1097 122
imp 1555 89
all 1556
imp 1557 89
imp 826 1218
imp 429 1559
imp 1558 1560
all 1561
all 1562
spec 907 17 1197
spec 1563 1019 1564
spec 1554 1 1565
spec 1550 725 1566
= 744 1019
spec 1543 137 1197
= 1302 1
= 1 1015
spec 1325 17 1326
refl 156
law 1573
subst 1571 156 744 1572 1574
subst 1570 156 1019 1197 1575
mp 1568 1569 1576
intro 1577
mp 1545 1567 1578
= 1324 725
spec 1107 433 1197
* 5 725
= 1582 1
= 1 1375
spec 1310 1 1311
refl 436
law 1586
subst 1584 436 1324 1585 1587
subst 1583 436 725 1197 1588
mp 1580 1581 1589
intro 1590
mp 1109 1579 1591
mp 1096 1592 1197
mp 826 1541 1593
mp 972 1197 1594
* 1263 1073
= 59 1596
imp 1597 89
all 1598
imp 1599 89
= 59 1140
imp 1601 89
all 1602
imp 1603 89
imp 1604 249
imp 1600 1605
all 1606
imp 1607 89
imp 1159 1608
imp 1609 89
imp 1610 89
imp 1154 1611
imp 1612 89
* 965 51
* 1138 51
= 1615 1
* 137 433
= 1 1138
spec 1310 137 1311
refl 965
law 1620
subst 1618 965 1617 1619 1621
* 1617 51
spec 53 1617 1197
= 1615 52
refl 1614
law 1626
subst 1625 965 1617 1619 1627
subst 1616 1623 1617 1624 1628
subst 1616 1617 965 1622 1629
* 1160 51
* 1631 1
= 1632 1150
imp 1633 89
all 1634
imp 1635 89
= 1632 5
imp 1637 89
all 1638
imp 1639 89
* 1145 51
= 59 1641
imp 1642 89
all 1643
imp 1644 89
imp 249 1645
imp 1600 1646
all 1647
imp 1648 89
imp 1640 1649
imp 1650 89
imp 1651 89
imp 1636 1652
imp 1653 89
* 965 59
* 1138 69
= 1656 1
* 467 436
* 1018 1375
= 1659 1
* 1021 436
* 1019 1375
= 1662 1459
refl 1661
law 1664
subst 1663 436 725 1197 1665
* 1 1375
= 1659 1667
refl 1658
law 1669
subst 1668 467 1021 1197 1670
subst 1660 1661 1160 1666 1671
* 5 1617
* 1 1673
= 1 1659
* 928 1324
* 739 1582
= 1677 1
* 1 1617
* 5 1679
* 433 725
* 5 1681
* 17 1682
= 1683 1
* 64 1617
* 5 70
= 927 1686
spec 86 1 1197
spec 85 5 1688
spec 1687 1617 1689
* 59 1617
* 69 1681
* 1 1681
= 1692 1693
* 1 17
= 70 1695
spec 66 5 1197
spec 1696 1 1697
refl 1691
law 1699
subst 1694 59 64 1698 1700
= 1 1692
* 158 1
* 122 59
= 1703 1704
all 1705
spec 86 5 1197
spec 1706 1 1707
spec 84 1617 1708
subst 1702 1691 1680 1709 1700
subst 1684 1691 1685 1701 1710
subst 1684 1685 1674 1690 1711
* 137 1324
* 5 1713
* 433 1582
* 17 1715
= 1716 70
= 1715 1
* 1 137
* 1719 433
* 5 433
* 1721 1
* 5 436
= 1722 1723
spec 85 137 1688
spec 1724 433 1725
* 469 433
* 434 725
= 1728 1309
spec 1325 1 1326
refl 1727
law 1731
subst 1729 469 1719 1730 1732
= 1 1728
* 434 1
* 433 59
= 1735 1736
* 1375 1
* 725 59
= 1738 1739
all 1740
spec 86 137 1197
spec 1741 1 1742
spec 1737 433 1743
subst 1734 1727 1713 1744 1732
subst 1718 1727 1720 1733 1745
subst 1718 1720 1679 1726 1746
refl 1714
law 1748
subst 1717 1713 1679 1747 1749
* 739 1
* 17 436
= 1751 1752
spec 1706 137 1707
spec 1753 1324 1754
subst 1678 1714 1680 1750 1755
subst 1678 1680 1674 1712 1756
* 928 436
* 739 1375
= 1759 1751
refl 1758
law 1761
subst 1760 436 1324 1585 1762
subst 1668 467 928 1327 1670
subst 1660 1758 1676 1763 1764
subst 1660 1676 1674 1757 1765
subst 1675 1658 1674 1766 1670
* 1617 64
* 1681 926
= 1769 1
* 1 1721
* 137 1771
* 17 725
* 5 1773
* 433 1774
= 1775 1
* 137 1721
* 1 1777
* 433 1773
* 5 1779
= 1780 59
= 1779 1
* 928 433
spec 1753 433 1754
* 467 433
* 1018 725
= 1786 1309
refl 1785
law 1788
subst 1787 467 928 1327 1789
= 1 1786
* 1018 1
* 433 70
= 1792 1793
spec 1741 5 1742
spec 1794 433 1795
subst 1791 1785 1777 1796 1789
subst 1782 1785 1783 1790 1797
subst 1782 1783 1673 1784 1798
refl 1778
law 1800
subst 1781 1777 1673 1799 1801
* 1719 1721
spec 1724 1721 1725
* 469 1721
* 434 1773
* 1 1773
= 1806 1807
refl 1805
law 1809
subst 1808 469 1719 1730 1810
= 1 1806
spec 1737 1721 1743
subst 1812 1805 1772 1813 1810
subst 1776 1805 1803 1811 1814
subst 1776 1803 1778 1804 1815
subst 1776 1778 1674 1802 1816
* 433 64
* 137 1818
* 725 926
* 433 1820
= 1821 436
= 1820 1
* 1 434
* 725 17
* 5 1825
= 1826 59
spec 1310 5 1311
refl 1824
law 1829
subst 1827 434 1721 1828 1830
* 1324 5
* 1582 1
* 5 1097
= 1833 1834
spec 85 433 1688
spec 1835 5 1836
* 436 5
* 1375 17
= 1839 1695
refl 1838
law 1841
subst 1840 436 1324 1585 1842
= 1 1839
* 1481 1
* 1021 59
= 1845 1846
all 1847
spec 86 433 1197
spec 1848 1 1849
spec 1740 5 1850
subst 1844 1838 1818 1851 1842
subst 1823 1838 1832 1843 1852
subst 1823 1832 1824 1837 1853
subst 1823 1824 1771 1831 1854
refl 1819
law 1856
subst 1822 1818 1771 1855 1857
* 1681 1
* 433 1097
= 1859 1860
spec 1741 433 1742
spec 1861 64 1862
subst 1770 1819 1772 1858 1863
subst 1770 1772 1674 1817 1864
* 1617 59
* 1681 69
= 1867 1859
refl 1866
law 1869
subst 1868 59 64 1698 1870
* 1 69
= 1656 1872
refl 1655
law 1874
subst 1873 965 1617 1619 1875
subst 1657 1866 1768 1871 1876
subst 1657 1768 1674 1865 1877
subst 1657 1674 1658 1767 1878
subst 1657 1658 1160 1672 1879
* 1160 536
= 1632 1881
imp 1882 89
all 1883
imp 1884 89
* 1145 594
= 59 1886
imp 1887 89
all 1888
imp 1889 89
imp 1890 1645
imp 249 1891
all 1892
imp 1893 89
imp 1885 1894
imp 1895 89
imp 1896 89
imp 1640 1897
imp 1898 89
* 965 536
* 1138 594
= 1901 1
* 1015 156
* 1307 1015
= 1904 1
* 1016 156
* 1085 1015
* 1085 1
= 1907 1908
refl 1906
law 1910
subst 1909 156 1019 1197 1911
* 1 1015
= 1904 1913
refl 1903
law 1915
subst 1914 1015 1016 1197 1916
subst 1905 1906 1155 1912 1917
* 122 1617
* 17 1919
= 1 1904
* 1302 744
* 1305 1302
= 1923 1
* 17 1617
* 122 1925
* 122 1681
* 137 1927
= 1928 1
* 749 1617
* 122 137
* 1931 1
* 122 469
= 1932 1933
* 467 1
* 137 59
= 1935 1936
all 1937
spec 86 17 1197
spec 1938 122 1939
spec 1934 1617 1940
* 536 1617
* 594 1681
= 1943 1693
= 469 1719
spec 66 122 1197
spec 1945 17 1946
refl 1942
law 1948
subst 1944 536 749 1947 1949
= 1 1943
* 594 1
* 137 316
= 1952 1953
all 1737
spec 86 122 1197
spec 1955 17 1956
spec 1954 1617 1957
subst 1951 1942 1926 1958 1949
subst 1929 1942 1930 1950 1959
subst 1929 1930 1920 1941 1960
* 433 744
* 122 1962
* 725 1302
* 137 1964
= 1965 469
= 1964 1
* 17 965
* 122 1138
= 1969 316
refl 1968
law 1971
subst 1970 965 1617 1619 1972
* 739 137
* 122 725
* 1975 1
* 122 1097
= 1976 1977
spec 1938 433 1939
spec 1978 137 1979
* 1018 137
* 725 122
* 1982 433
= 1983 1324
spec 1310 17 1311
refl 1981
law 1986
subst 1984 1018 739 1985 1987
= 1 1983
* 1982 1
* 725 316
= 1990 1991
spec 1848 17 1849
spec 1992 137 1993
subst 1989 1981 1962 1994 1987
subst 1967 1981 1974 1988 1995
subst 1967 1974 1968 1980 1996
subst 1967 1968 1925 1973 1997
refl 1963
law 1999
subst 1966 1962 1925 1998 2000
* 1305 1
* 137 1097
= 2002 2003
spec 1955 433 1956
spec 2004 744 2005
subst 1924 1963 1926 2001 2006
subst 1924 1926 1920 1961 2007
* 1302 156
* 1305 1015
= 2010 2002
refl 2009
law 2012
subst 2011 156 744 1572 2013
subst 1914 1015 1302 1312 1916
subst 1905 2009 1922 2014 2015
subst 1905 1922 1920 2008 2016
subst 1921 1903 1920 2017 1916
* 1617 749
* 1681 1931
= 2020 1
* 17 1302
* 137 2022
* 122 1305
* 433 2024
= 2025 1
* 137 1302
* 17 2027
* 433 1305
* 122 2029
= 2030 316
= 2029 1
* 1931 433
* 1617 1
* 137 436
= 2034 2035
spec 1955 137 1956
spec 2036 433 2037
* 594 433
* 965 725
= 2040 1309
spec 1325 122 1326
refl 2039
law 2043
subst 2041 594 1931 2042 2044
= 1 2040
* 965 1
* 433 469
= 2047 2048
spec 1741 122 1742
spec 2049 433 2050
subst 2046 2039 2027 2051 2044
subst 2032 2039 2033 2045 2052
subst 2032 2033 1919 2038 2053
refl 2028
law 2055
subst 2031 2027 1919 2054 2056
* 744 1302
* 1302 1
* 122 436
= 2059 2060
spec 1938 137 1939
spec 2061 1302 2062
* 156 1302
* 1015 1305
* 1 1305
= 2065 2066
refl 2064
law 2068
subst 2067 156 744 1572 2069
= 1 2065
* 1015 1
* 433 316
= 2072 2073
spec 1741 17 1742
spec 2074 1302 2075
subst 2071 2064 2023 2076 2069
subst 2026 2064 2058 2070 2077
subst 2026 2058 2028 2063 2078
subst 2026 2028 1920 2057 2079
* 433 749
* 137 2081
* 725 1931
* 433 2083
= 2084 436
= 2083 1
* 17 1015
* 122 1307
= 2088 316
refl 2087
law 2090
subst 2089 1015 1302 1312 2091
* 739 122
spec 1978 122 1979
* 1018 122
* 1982 137
= 2096 1719
refl 2095
law 2098
subst 2097 1018 739 1985 2099
= 1 2096
spec 1992 122 1993
subst 2101 2095 2081 2102 2099
subst 2086 2095 2093 2100 2103
subst 2086 2093 2087 2094 2104
subst 2086 2087 2022 2092 2105
refl 2082
law 2107
subst 2085 2081 2022 2106 2108
spec 1861 749 1862
subst 2021 2082 2023 2109 2110
subst 2021 2023 1920 2080 2111
* 1617 536
* 1681 594
= 2114 1859
refl 2113
law 2116
subst 2115 536 749 1947 2117
* 1 594
= 1901 2119
refl 1900
law 2121
subst 2120 965 1617 1619 2122
subst 1902 2113 2019 2118 2123
subst 1902 2019 1920 2112 2124
subst 1902 1920 1903 2018 2125
subst 1902 1903 1155 1918 2126
= 55 594
imp 2128 89
all 2129
imp 2130 89
= 55 69
imp 2132 89
all 2133
imp 2134 89
imp 803 776
imp 969 2136
all 2137
imp 2138 89
imp 2135 2139
imp 2140 89
imp 2141 89
imp 2131 2142
imp 2143 89
= 55 965
imp 2145 89
all 2146
imp 2147 89
= 55 536
imp 2149 89
all 2150
imp 2151 89
imp 953 776
imp 1205 2153
all 2154
imp 2155 89
imp 2152 2156
imp 2157 89
imp 2158 89
imp 2148 2159
imp 2160 89
* 5 51
* 2162 1
* 5 965
= 2163 2164
imp 2165 89
all 2166
imp 2167 89
* 5 536
= 2163 2169
imp 2170 89
all 2171
imp 2172 89
* 17 1138
= 59 2174
imp 2175 89
all 2176
imp 2177 89
* 17 594
= 59 2179
imp 2180 89
all 2181
imp 2182 89
* 17 51
= 59 2184
imp 2185 89
all 2186
imp 2187 89
imp 2183 2188
imp 2178 2189
all 2190
imp 2191 89
imp 2173 2192
imp 2193 89
imp 2194 89
imp 2168 2195
imp 2196 89
imp 2161 2197
= 70 1138
imp 2199 89
all 2200
imp 2201 89
= 70 594
imp 2203 89
all 2204
imp 2205 89
imp 969 368
imp 1164 2207
all 2208
imp 2209 89
imp 2206 2210
imp 2211 89
imp 2212 89
imp 2202 2213
imp 2214 89
* 5 1138
= 927 2216
imp 2217 89
all 2218
imp 2219 89
* 5 594
= 927 2221
imp 2222 89
all 2223
imp 2224 89
* 17 1160
= 59 2226
imp 2227 89
all 2228
imp 2229 89
= 59 1968
imp 2231 89
all 2232
imp 2233 89
imp 2234 753
imp 2230 2235
all 2236
imp 2237 89
imp 2225 2238
imp 2239 89
imp 2240 89
imp 2220 2241
imp 2242 89
imp 2215 2243
all 2244
= 70 1160
imp 2246 89
all 2247
imp 2248 89
= 59 1145
imp 2250 89
all 2251
imp 2252 89
imp 2253 917
all 2254
imp 2255 89
imp 916 2256
imp 2257 89
imp 2258 89
imp 2249 2259
imp 2260 89
* 5 1160
= 927 2262
imp 2263 89
all 2264
imp 2265 89
* 17 1145
= 59 2267
imp 2268 89
all 2269
imp 2270 89
imp 2271 754
all 2272
imp 2273 89
imp 937 2274
imp 2275 89
imp 2276 89
imp 2266 2277
imp 2278 89
imp 2261 2279
all 2280
all 2281
spec 948 536 1197
spec 2282 59 2283
spec 2245 51 2284
spec 2198 965 2285
imp 1205 766
all 2287
imp 1205 777
all 2289
imp 2290 89
imp 97 2291
imp 2292 89
imp 2293 89
imp 2148 2294
imp 2295 89
imp 2288 2296
spec 787 536 1197
spec 2297 59 2298
mp 972 2299 1594
mp 2144 2286 2300
subst 1899 1900 1155 2127 2301
subst 1654 1655 1160 1880 2302
subst 1613 1614 965 1630 2303
mp 1173 1595 2304
intro 2305
intro 2306
intro 2307
intro 2308
intro 2309
intro 2310
intro 2311
intro 2312
intro 2313
intro 2314
intro 2315
gen 2316
gen 2317
gen 2318
gen 2319
gen 2320
gen 2321
gen 2322
gen 2323
gen 2324
gen 2325
mp 1196 1197 2326
imp 507 765
imp 729 2328
all 2329
= 469 749
= 137 17
= 122 1
imp 2333 89
imp 2332 2334
imp 2335 89
imp 2331 2336
imp 264 2337
imp 653 2338
imp 826 2339
imp 2330 2340
imp 729 765
imp 1109 2342
all 2343
= 436 928
= 433 5
= 137 1
imp 2347 89
imp 2346 2348
imp 2349 89
imp 2345 2350
imp 264 2351
imp 1014 2352
imp 768 2353
imp 2344 2354
all 2355
imp 1093 813
all 2357
= 1097 926
= 725 5
imp 2360 611
imp 2361 89
imp 2359 2362
imp 264 2363
imp 315 2364
imp 768 2365
imp 2358 2366
all 2367
all 2368
spec 1005 122 1197
spec 2369 17 2370
spec 2356 5 2371
spec 2341 1 2372
mp 880 2373 1197
mp 768 2374 1197
mp 315 2375 1197
mp 264 2376 1197
= 1982 1016
= 436 1021
* 1085 1021
* 1019 1016
= 2380 2381
imp 2382 2331
imp 2331 2382
imp 2384 89
imp 2383 2385
imp 2386 89
imp 2379 2387
imp 1020 2388
imp 2378 2389
imp 1454 2390
imp 1010 2391
imp 1374 2392
* 1021 433
= 2394 1073
* 1021 137
= 2396 1085
= 1375 1016
= 1097 1019
* 1073 1019
* 1016 1085
= 2400 2401
imp 2402 2345
imp 2345 2402
imp 2404 89
imp 2403 2405
imp 2406 89
imp 2399 2407
imp 2398 2408
imp 2397 2409
imp 2395 2410
imp 1374 2411
imp 1480 2412
all 2413
= 260 1016
imp 2415 89
all 2416
imp 2417 89
* 1019 725
= 2419 1263
* 1019 17
= 2421 1073
= 1481 1085
= 1288 1016
* 1263 1016
* 1085 1073
= 2425 2426
imp 2427 2359
imp 2359 2427
imp 2429 89
imp 2428 2430
imp 2431 89
imp 2424 2432
imp 2423 2433
imp 2422 2434
imp 2420 2435
imp 1480 2436
imp 2418 2437
all 2438
all 2439
= 260 1085
imp 2441 89
all 2442
imp 2443 89
* 1016 122
= 2445 1277
* 1016 17
= 2447 1263
* 1019 5
= 2449 1073
= 1459 1085
* 1277 1085
* 1073 1263
= 2452 2453
imp 2454 997
imp 997 2454
imp 2456 89
imp 2455 2457
imp 2458 89
imp 2451 2459
imp 2450 2460
imp 2448 2461
imp 2446 2462
imp 2418 2463
imp 2444 2464
all 2465
all 2466
all 2467
= 260 1073
imp 2469 89
all 2470
imp 2471 89
* 1085 122
= 2473 1411
* 1085 17
= 2475 1277
= 467 1263
= 469 1073
* 1411 1073
* 1263 1277
= 2479 2480
imp 2481 997
imp 997 2481
imp 2483 89
imp 2482 2484
imp 2485 89
imp 2478 2486
imp 2477 2487
imp 2476 2488
imp 2474 2489
imp 1014 2490
imp 2472 2491
all 2492
all 2493
all 2494
all 2495
= 1015 1512
= 1018 1411
= 467 1277
= 469 1263
* 1512 1263
* 1277 1411
= 2501 2502
imp 2503 997
imp 997 2503
imp 2505 89
imp 2504 2506
imp 2507 89
imp 2500 2508
imp 2499 2509
imp 2498 2510
imp 2497 2511
imp 1014 2512
imp 1010 2513
all 2514
all 2515
all 2516
all 2517
all 2518
v n16
= 1015 2520
= 1018 1512
= 467 1411
* 2520 725
* 1411 1512
= 2524 2525
imp 2526 997
imp 997 2526
imp 2528 89
imp 2527 2529
imp 2530 89
imp 1023 2531
imp 2523 2532
imp 2522 2533
imp 2521 2534
imp 1014 2535
imp 1010 2536
all 2537
all 2538
all 2539
all 2540
all 2541
all 2542
v n17
= 1015 2544
= 1018 2520
* 2544 725
* 1021 2520
= 2547 2548
imp 2549 997
imp 997 2549
imp 2551 89
imp 2550 2552
imp 2553 89
imp 1023 2554
imp 1022 2555
imp 2546 2556
imp 2545 2557
imp 1014 2558
imp 1010 2559
all 2560
all 2561
all 2562
all 2563
all 2564
all 2565
all 2566
v n18
= 1015 2568
* 2568 725
= 2570 1025
imp 2571 997
imp 997 2571
imp 2573 89
imp 2572 2574
imp 2575 89
imp 1023 2576
imp 1022 2577
imp 1020 2578
imp 2569 2579
imp 1014 2580
imp 1010 2581
all 2582
all 2583
all 2584
all 2585
all 2586
all 2587
all 2588
all 2589
spec 1046 1016 1197
spec 2590 1019 2591
spec 2567 1021 2592
spec 2543 725 2593
spec 2519 433 2594
spec 2496 137 2595
spec 2468 122 2596
spec 2440 17 2597
spec 2414 5 2598
spec 2393 1 2599
mp 1010 2600 1197
mp 1014 2601 1197
mp 1017 2602 1197
mp 1020 2603 1197
mp 1022 2604 1197
mp 1023 2605 1197
mp 1027 1197 1197
intro 2607
intro 2608
mp 1030 2606 2609
intro 2610
dne 2611
mp 1026 2612 1197
mp 997 2377 2613
intro 2614
mp 1048 1197 2615
mp 1028 1197 1197
intro 2617
intro 2618
mp 1030 2606 2619
intro 2620
dne 2621
= 467 1
mp 610 1197 1197
intro 2624
intro 2625
mp 612 1197 2626
intro 2627
dne 2628
refl 17
law 2630
subst 310 17 1 2629 2631
refl 59
law 2633
subst 991 1 17 2632 2634
= 467 64
mp 609 1197 1197
intro 2637
intro 2638
mp 612 1197 2639
intro 2640
dne 2641
refl 316
law 2643
subst 2636 122 5 2642 2644
subst 2623 59 926 2635 2645
mp 997 2622 2646
intro 2647
mp 1049 2616 2648
intro 2649
intro 2650
intro 2651
intro 2652
intro 2653
intro 2654
intro 2655
intro 2656
intro 2657
intro 2658
intro 2659
gen 2660
gen 2661
gen 2662
gen 2663
gen 2664
gen 2665
gen 2666
gen 2667
gen 2668
gen 2669
mp 1072 2327 2670
intro 2671
intro 2672
* 965 316
* 965 926
= 2674 2675
= 260 1138
imp 2677 89
all 2678
imp 2679 89
= 260 1160
imp 2681 89
all 2682
imp 2683 89
* 1138 467
= 2685 1139
imp 2686 2623
imp 2684 2687
= 260 1145
imp 2689 89
all 2690
imp 2691 89
* 1160 5
* 1160 1
= 2693 2694
imp 2695 114
imp 2692 2696
all 2697
spec 995 965 1197
spec 2698 316 2699
spec 2688 926 2700
= 260 1481
imp 2702 89
all 2703
imp 2704 89
imp 264 2705
imp 1374 2706
spec 898 433 1197
spec 2707 137 2708
mp 1010 2709 1197
mp 1014 2710 1197
mp 2680 2701 2711
= 2685 1
= 2380 1
* 1138 749
= 1 2715
= 2715 1
* 467 1018
* 1018 1982
= 2719 1
* 1021 1018
* 1019 1982
= 2722 1459
refl 2721
law 2724
subst 2723 1018 1019 1197 2725
* 1 1982
= 2719 2727
refl 2718
law 2729
subst 2728 467 1021 1197 2730
subst 2720 2721 1025 2726 2731
* 5 1925
= 1 2719
* 928 739
* 739 1975
= 2736 1
* 137 739
* 5 2738
* 433 1975
* 17 2740
= 2741 70
= 2740 1
* 744 433
spec 2061 433 2062
* 156 433
* 1015 725
= 2747 1309
refl 2746
law 2749
subst 2748 156 744 1572 2750
= 1 2747
spec 2074 433 2075
subst 2752 2746 2738 2753 2750
subst 2743 2746 2744 2751 2754
subst 2743 2744 1925 2745 2755
refl 2739
law 2757
subst 2742 2738 1925 2756 2758
spec 1753 739 1754
subst 2737 2739 2733 2759 2760
* 928 1018
* 739 1982
= 2763 1751
refl 2762
law 2765
subst 2764 1018 739 1985 2766
subst 2728 467 928 1327 2730
subst 2720 2762 2735 2767 2768
subst 2720 2735 2733 2761 2769
subst 2734 2718 2733 2770 2730
* 1617 926
* 1681 749
= 2773 1
* 5 739
* 137 2775
* 17 1975
* 433 2777
= 2778 1
* 467 739
* 1018 1975
* 1 1975
= 2781 2782
refl 2780
law 2784
subst 2783 467 928 1327 2785
= 1 2781
spec 1794 739 1795
subst 2787 2780 2776 2788 2785
subst 2779 2780 2735 2786 2789
subst 2779 2735 2739 2760 2790
subst 2779 2739 2733 2759 2791
* 433 926
* 137 2793
* 725 749
* 433 2795
= 2796 436
= 2795 1
* 5 1018
* 17 1982
= 2800 70
refl 2799
law 2802
subst 2801 1018 739 1985 2803
* 1721 17
* 1773 1
* 17 1097
= 2806 2807
spec 1706 433 1707
spec 2808 17 2809
* 434 17
* 1825 122
* 1 122
= 2812 2813
refl 2811
law 2815
subst 2814 434 1721 1828 2816
= 1 2812
* 1825 1
* 725 70
= 2819 2820
spec 1848 5 1849
spec 2821 17 2822
subst 2818 2811 2793 2823 2816
subst 2798 2811 2805 2817 2824
subst 2798 2805 2799 2810 2825
subst 2798 2799 2775 2804 2826
refl 2794
law 2828
subst 2797 2793 2775 2827 2829
spec 1861 926 1862
subst 2774 2794 2776 2830 2831
subst 2774 2776 2733 2792 2832
* 1 749
= 2715 2834
refl 2675
law 2836
subst 2835 965 1617 1619 2837
subst 2717 2772 2733 2833 2838
subst 2717 2733 2718 2771 2839
subst 2717 2718 1025 2732 2840
subst 2716 2675 1025 2841 2837
subst 2714 1025 2675 2842 1197
* 1015 469
* 1307 434
= 2845 1
* 1016 469
* 1085 434
= 2848 1908
refl 2847
law 2850
subst 2849 469 725 1197 2851
= 2845 1824
refl 2844
law 2854
subst 2853 1015 1016 1197 2855
subst 2846 2847 1024 2852 2856
* 1 1919
= 1 2845
* 1302 1719
* 1305 1721
= 2861 1
* 122 1679
* 137 1682
= 2864 1
* 2813 1617
* 928 1
* 5 469
= 2867 2868
spec 85 122 1688
spec 2869 1617 2870
* 316 1617
* 467 1681
= 2873 1693
spec 1945 1 1946
refl 2872
law 2876
subst 2874 316 2813 2875 2877
= 1 2873
spec 1955 1 1956
spec 1937 1617 2880
subst 2879 2872 2863 2881 2877
subst 2865 2872 2866 2878 2882
subst 2865 2866 2858 2871 2883
* 433 1719
* 122 2885
* 725 1721
* 137 2887
= 2888 469
= 2887 1
* 1 965
= 2216 59
refl 2891
law 2893
subst 2892 965 1617 1619 2894
* 1324 137
spec 1835 137 1836
* 436 137
* 1375 433
= 2899 1324
refl 2898
law 2901
subst 2900 436 1324 1585 2902
= 1 2899
spec 1740 137 1850
subst 2904 2898 2885 2905 2902
subst 2890 2898 2896 2903 2906
subst 2890 2896 2891 2897 2907
subst 2890 2891 1679 2895 2908
refl 2886
law 2910
subst 2889 2885 1679 2909 2911
spec 2004 1719 2005
subst 2862 2886 2863 2912 2913
subst 2862 2863 2858 2884 2914
* 1302 469
* 1305 434
= 2917 2002
refl 2916
law 2919
subst 2918 469 1719 1730 2920
subst 2853 1015 1302 1312 2855
subst 2846 2916 2860 2921 2922
subst 2846 2860 2858 2915 2923
subst 2859 2844 2858 2924 2855
* 1617 2813
* 1681 928
= 2927 1
* 1 1302
* 137 2929
* 5 1305
* 433 2931
= 2932 1
* 1 2027
* 5 2029
= 2935 59
refl 2934
law 2937
subst 2936 2027 1919 2054 2938
* 1719 1302
spec 1724 1302 1725
* 469 1302
* 434 1305
= 2943 2066
refl 2942
law 2945
subst 2944 469 1719 1730 2946
= 1 2943
spec 1737 1302 1743
subst 2948 2942 2930 2949 2946
subst 2933 2942 2940 2947 2950
subst 2933 2940 2934 2941 2951
subst 2933 2934 2858 2939 2952
* 433 2813
* 137 2954
* 725 928
* 433 2956
= 2957 436
= 2956 1
* 5 1307
= 2960 59
refl 1913
law 2962
subst 2961 1015 1302 1312 2963
* 1324 122
spec 1835 122 1836
* 436 122
* 1375 137
= 2968 1719
refl 2967
law 2970
subst 2969 436 1324 1585 2971
= 1 2968
spec 1740 122 1850
subst 2973 2967 2954 2974 2971
subst 2959 2967 2965 2972 2975
subst 2959 2965 1913 2966 2976
subst 2959 1913 2929 2964 2977
refl 2955
law 2979
subst 2958 2954 2929 2978 2980
spec 1861 2813 1862
subst 2928 2955 2930 2981 2982
subst 2928 2930 2858 2953 2983
* 1617 316
* 1681 467
= 2986 1859
refl 2985
law 2988
subst 2987 316 2813 2875 2989
* 1 467
= 2685 2991
refl 2674
law 2993
subst 2992 965 1617 1619 2994
subst 2713 2985 2926 2990 2995
subst 2713 2926 2858 2984 2996
subst 2713 2858 2844 2925 2997
subst 2713 2844 1024 2857 2998
subst 2713 1024 2675 2843 2999
mp 2676 2712 3000
intro 3001
mp 1027 1197 3002
subst 2686 316 926 1197 2994
subst 2713 2675 1025 2841 3004
= 1 2685
subst 3006 2674 1024 2999 2994
subst 2714 2674 1025 3005 3007
intro 3008
mp 1028 3003 3009
intro 3010
intro 3011
intro 3012
intro 3013
intro 3014
intro 3015
intro 3016
gen 3017
gen 3018
gen 3019
gen 3020
gen 3021
gen 3022
gen 3023
gen 3024
gen 3025
gen 3026
mp 1047 2673 3027
intro 3028
= 749 69
= 1931 316
imp 3031 2347
imp 653 3032
= 467 469
imp 3034 114
imp 1014 3035
all 3036
spec 995 17 1197
spec 3037 122 3038
spec 3033 5 3039
mp 315 3040 1197
= 1931 1
= 594 1
= 1 536
= 316 2813
spec 66 17 1197
spec 3045 5 3046
refl 69
law 3048
subst 3044 69 926 3047 3049
= 594 469
imp 372 2333
imp 885 3052
spec 854 17 1197
spec 3053 1 3054
= 69 316
imp 372 2328
all 3057
imp 507 2342
all 3059
= 536 469
imp 3061 885
imp 3060 3062
imp 1109 765
imp 729 3064
all 3065
= 467 436
= 436 5
imp 3068 89
all 3069
imp 3070 89
imp 3067 3071
imp 3066 3072
all 3073
imp 1109 813
all 3075
= 434 70
= 1097 5
imp 3078 89
all 3079
imp 3080 89
imp 3077 3081
imp 3076 3082
all 3083
all 3084
spec 890 17 1197
spec 3085 122 3086
spec 3074 5 3087
spec 3063 1 3088
imp 249 2342
all 3090
imp 1201 3091
spec 833 122 1197
spec 3092 17 3093
mp 880 3094 1197
mp 3058 3089 3095
= 536 1
= 1 467
subst 3098 316 926 1197 2644
subst 3097 926 316 3099 3047
mp 3056 3096 3100
mp 406 3055 3101
= 2813 926
imp 368 813
all 3104
= 928 70
imp 3106 429
imp 3105 3107
imp 3056 406
imp 3058 3109
all 3110
spec 890 1 1197
spec 889 5 3112
spec 3111 122 3113
spec 3108 17 3114
imp 826 815
spec 833 5 1197
spec 3116 1 3117
mp 768 3118 1197
mp 799 3115 3119
= 928 1
subst 3098 316 2813 2875 2644
subst 3121 316 926 1197 3122
mp 3103 3120 3123
mp 368 3102 3124
refl 536
law 3126
subst 3051 17 1 3125 3127
subst 3043 316 926 1197 3128
subst 3043 926 69 3050 3129
= 1 594
subst 3131 536 749 1947 3127
subst 3042 536 69 3130 3132
mp 3030 3041 3133
mp 609 1197 3134
mp 610 3135 3125
intro 3136
intro 3137
intro 3138
intro 3139
intro 3140
intro 3141
gen 3142
gen 3143
gen 3144
gen 3145
mp 1006 3029 3146
intro 3147
= 8 122
imp 3149 89
all 3150
imp 3151 89
imp 3152 610
imp 131 3153
spec 224 5 1197
spec 3154 1 3155
imp 344 89
spec 860 1 1197
spec 859 5 3158
= 1695 926
s 933
+ 3161 1
= 3162 749
imp 3163 89
all 3164
imp 3165 89
s 744
+ 3167 1
= 3168 5
imp 3169 89
all 3170
imp 3171 89
= 933 1
imp 3173 89
imp 3172 3174
spec 199 1695 1197
spec 3175 926 3176
= 123 122
imp 3178 89
all 3179
imp 3180 89
= 179 122
imp 3182 89
all 3183
imp 3184 89
= 138 5
imp 3186 89
all 3187
imp 3188 89
= 3168 158
imp 3190 89
all 3191
imp 3192 89
imp 3189 3193
imp 653 3194
imp 3185 3195
= 589 137
imp 3197 89
all 3198
imp 3199 89
s 536
+ 3201 1
= 3202 467
imp 3203 89
all 3204
imp 3205 89
imp 118 3206
imp 340 3207
imp 3200 3208
all 3209
spec 877 1 1197
spec 876 5 3211
spec 3210 17 3212
spec 3196 17 3213
mp 344 3214 1197
mp 315 3215 1197
spec 107 17 1197
mp 3181 3216 3217
mp 3166 3177 3218
= 1 749
= 749 1
spec 3045 1 3046
subst 3097 70 1695 3222 1197
subst 3221 69 1695 3223 3050
refl 926
law 3225
subst 3220 926 1695 3224 3226
mp 3160 3219 3227
intro 3228
mp 3157 3159 3229
mp 118 3156 3230
= 589 5
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
imp 3236 3152
spec 860 5 1197
spec 3237 1 3238
= 926 1695
s 749
+ 3241 1
= 3242 933
imp 3243 89
all 3244
imp 3245 89
s 1931
+ 3247 1
= 3248 5
imp 3249 89
all 3250
imp 3251 89
imp 3221 89
imp 3252 3253
spec 199 926 1197
spec 3254 1695 3255
= 589 17
imp 3257 89
all 3258
imp 3259 89
= 3248 69
imp 3261 89
all 3262
imp 3263 89
imp 3189 3264
imp 653 3265
imp 3260 3266
+ 569 1
= 3268 122
imp 3269 89
all 3270
imp 3271 89
s 1018
+ 3273 1
= 3274 158
imp 3275 89
all 3276
imp 3277 89
imp 118 3278
imp 340 3279
imp 3272 3280
all 3281
all 3282
spec 877 5 1197
spec 3283 1 3284
spec 875 17 3285
spec 3267 17 3286
mp 196 3287 1197
mp 315 3288 1197
mp 3181 3289 3217
mp 3246 3256 3290
mp 3240 3291 3224
intro 3292
mp 858 3239 3293
mp 214 3231 3294
intro 3295
intro 3296
gen 3297
gen 3298
gen 3299
mp 996 3148 3300
intro 3301
spec 856 1 1197
* 137 51
= 1935 3304
imp 3305 89
all 3306
imp 3307 89
imp 647 89
= 137 0
imp 3310 89
= 1792 434
imp 3312 89
all 3313
imp 3314 89
imp 3315 429
imp 3311 3316
= 433 0
imp 3318 89
= 2819 1375
imp 3320 89
all 3321
imp 3322 89
imp 3323 429
imp 3319 3324
all 3325
spec 715 122 1197
spec 3326 1 3327
spec 3317 51 3328
= 0 122
= 0 1
imp 3331 89
imp 264 3332
spec 199 0 1197
spec 3333 122 3334
mp 653 3335 1197
= 1 137
refl 122
law 3338
subst 3337 122 0 1197 3339
mp 3330 3336 3340
intro 3341
mp 3309 3329 3342
= 1792 5
imp 3344 89
all 3345
imp 3346 89
* 122 51
= 1 3304
spec 53 122 1197
refl 3348
law 3351
subst 3349 3348 122 3350 3352
= 1935 433
imp 3354 89
all 3355
imp 3356 89
= 1935 725
imp 3358 89
all 3359
imp 3360 89
imp 729 507
imp 1109 3362
= 469 433
imp 3364 89
all 3365
imp 3366 89
all 3363
imp 3368 89
imp 3367 3369
imp 1023 89
all 3371
imp 3372 89
imp 3370 89
imp 3374 89
imp 3373 3375
mp 3374 1197 1197
intro 3377
intro 3378
mp 3376 1197 3379
intro 3380
dne 3381
mp 3368 1197 1197
intro 3383
intro 3384
mp 3370 3382 3385
intro 3386
dne 3387
spec 3363 316 3388
imp 429 3315
imp 429 3323
all 3391
spec 709 122 1197
spec 3392 1 3393
spec 3390 17 3394
mp 368 3395 1197
subst 3347 536 433 1197 3396
mp 3361 3389 3397
spec 3390 5 3394
mp 249 3399 1197
subst 3347 158 137 1197 3400
mp 3357 3398 3401
subst 3347 122 3348 3353 3402
mp 3308 3343 3403
mp 776 3303 3404
intro 3405
intro 3406
gen 3407
intro 3408
intro 3409
intro 3410
intro 3411
gen 3412
gen 3413
gen 3414
gen 3415
gen 3416
mp 990 3302 3417
intro 3418
imp 969 765
imp 803 3420
all 3421
imp 953 765
imp 249 3423
all 3424
imp 955 3425
spec 833 59 1197
spec 3426 536 3427
imp 249 3420
all 3429
imp 368 3420
all 3431
= 59 1015
imp 3433 89
all 3434
imp 3435 89
imp 3436 766
all 3437
imp 768 3438
imp 964 3439
all 3440
spec 959 5 1197
spec 3441 1 3442
spec 957 536 3443
imp 969 797
all 3445
imp 1205 765
imp 249 3447
all 3448
imp 2288 3449
spec 833 536 1197
spec 3450 5 3451
imp 964 2288
imp 1201 3453
* 1021 122
= 59 3455
imp 3456 89
all 3457
imp 3458 89
imp 3459 766
all 3460
imp 768 3461
imp 1222 3462
all 3463
spec 959 122 1197
spec 3464 17 3465
spec 3454 5 3466
mp 901 3467 1197
mp 962 3468 1197
mp 3446 3452 3469
mp 3432 3444 3470
imp 969 766
all 3472
spec 3450 1 3451
spec 3454 1 3466
mp 964 3475 1197
mp 826 3476 1197
mp 3473 3474 3477
mp 3430 3471 3478
mp 3422 3428 3479
intro 3480
intro 3481
intro 3482
intro 3483
gen 3484
gen 3485
gen 3486
gen 3487
mp 980 3419 3488
intro 3489
spec 961 1 1197
imp 953 368
imp 368 953
imp 3493 89
imp 3492 3494
imp 249 2328
all 3496
imp 969 372
imp 372 969
imp 3499 89
imp 3498 3500
imp 3501 89
imp 3091 3502
imp 249 3064
all 3504
= 59 1825
imp 3506 89
all 3507
imp 3508 89
imp 3509 249
imp 249 3509
imp 3511 89
imp 3510 3512
imp 3513 89
imp 3505 3514
all 3515
spec 823 122 1197
spec 3516 17 3517
spec 3503 1 3518
imp 368 2328
all 3520
imp 826 768
imp 916 3522
spec 830 1 1197
spec 829 5 3524
spec 3523 122 3525
mp 249 3526 1197
spec 3092 5 3093
mp 901 3528 1197
mp 3521 3527 3529
mp 3497 3519 3530
mp 3492 1197 1197
intro 3532
intro 3533
mp 3495 3531 3534
intro 3535
dne 3536
mp 953 3537 1197
mp 368 3491 3538
mp 249 3539 1197
intro 3540
intro 3541
gen 3542
intro 3543
intro 3544
gen 3545
gen 3546
gen 3547
mp 960 3490 3548
intro 3549
* 749 1
= 3551 69
imp 3552 89
all 3553
imp 3554 89
imp 406 3555
spec 709 1 1197
spec 708 5 3557
spec 3556 122 3558
mp 912 1197 1197
intro 3560
intro 3561
mp 924 1197 3562
intro 3563
dne 3564
mp 912 3559 3565
mp 932 1197 3566
spec 3556 17 3558
mp 922 1197 1197
intro 3569
intro 3570
mp 924 1197 3571
intro 3572
dne 3573
mp 916 1197 1197
intro 3575
intro 3576
mp 921 3574 3577
intro 3578
dne 3579
mp 916 3568 3580
mp 937 1197 3581
imp 3376 89
= 59 1975
imp 3584 89
all 3585
imp 3586 89
= 59 1302
imp 3588 89
all 3589
imp 3590 89
= 59 1931
imp 3592 89
all 3593
imp 3594 89
imp 3591 3595
imp 3587 3596
imp 3583 3597
imp 2379 89
all 3599
imp 3600 89
imp 1137 89
all 3602
imp 3603 89
imp 1109 729
imp 1093 3605
all 3606
imp 3607 89
imp 3604 3608
imp 3609 89
imp 3610 89
imp 3601 3611
imp 3612 89
* 17 1021
= 59 3614
imp 3615 89
all 3616
imp 3617 89
= 59 1773
imp 3619 89
all 3620
imp 3621 89
imp 3622 743
imp 3618 3623
imp 3613 3624
all 3625
= 316 1019
imp 3627 89
all 3628
imp 3629 89
= 316 1021
imp 3631 89
all 3632
imp 3633 89
imp 1093 372
imp 1081 3635
all 3636
imp 3637 89
imp 3634 3638
imp 3639 89
imp 3640 89
imp 3630 3641
imp 3642 89
* 17 1019
= 59 3644
imp 3645 89
all 3646
imp 3647 89
imp 3618 753
imp 3648 3649
imp 3643 3650
all 3651
all 3652
imp 1089 730
all 3654
imp 3655 89
imp 724 3656
imp 3657 89
imp 3658 89
imp 1545 3659
imp 3660 89
* 17 1016
= 59 3662
imp 3663 89
all 3664
imp 3665 89
imp 3666 754
imp 3661 3667
all 3668
all 3669
all 3670
spec 760 137 1197
spec 3671 122 3672
spec 3653 17 3673
spec 3626 5 3674
spec 3598 1 3675
mp 738 3676 1197
mp 743 3677 1197
mp 748 3678 1197
intro 3679
intro 3680
gen 3681
mp 938 3582 3682
intro 3683
mp 941 3567 3684
intro 3685
intro 3686
gen 3687
gen 3688
gen 3689
gen 3690
mp 949 3550 3691
intro 3692
spec 900 1 1197
= 436 137
imp 3695 89
all 3696
imp 3697 89
= 70 725
imp 3699 89
all 3700
imp 3701 89
imp 3081 429
imp 3702 3703
spec 700 1 1197
spec 699 137 3705
spec 3704 122 3706
mp 507 3707 1197
mp 3698 3708 1197
mp 372 3694 3709
imp 885 429
imp 912 3711
spec 699 17 3705
spec 3712 5 3713
mp 368 3714 1197
mp 398 3715 1197
mp 249 3710 3716
intro 3717
intro 3718
gen 3719
intro 3720
intro 3721
intro 3722
gen 3723
gen 3724
gen 3725
gen 3726
mp 908 3693 3727
intro 3728
* 51 51
+ 3730 1
= 3731 69
imp 3732 89
all 3733
imp 3734 89
= 260 3730
imp 3736 89
all 3737
imp 3738 89
= 3731 5
imp 3740 89
all 3741
imp 3742 89
imp 3743 264
imp 3739 3744
imp 118 264
imp 340 3746
all 3747
spec 135 51 1197
spec 3748 3730 3749
spec 3745 59 3750
= 51 3730
= 51 1
imp 3753 264
spec 120 51 1197
spec 3754 3730 3755
= 1 3730
spec 56 51 1197
refl 3730
law 3759
subst 3757 3730 51 3758 3760
mp 3752 3756 3761
mp 3739 3751 3762
= 3731 158
imp 3764 89
all 3765
imp 3766 89
imp 264 3767
imp 315 3768
* 51 17
+ 3770 1
= 3771 467
imp 3772 89
all 3773
imp 3774 89
imp 118 3775
imp 653 3776
all 3777
= 3771 158
imp 3779 89
all 3780
imp 3781 89
imp 118 3782
imp 315 3783
all 3784
all 3785
spec 167 51 1197
spec 3786 5 3787
spec 3778 51 3788
spec 3769 1 3789
mp 340 3790 1197
mp 264 3791 1197
mp 3735 3763 3792
intro 3793
intro 3794
gen 3795
gen 3796
mp 899 3729 3797
intro 3798
= 469 933
imp 3800 89
all 3801
imp 3802 89
imp 3803 885
imp 885 3803
imp 3805 89
imp 3804 3806
imp 748 249
imp 249 748
imp 3809 89
imp 3808 3810
imp 3811 89
imp 3497 3812
spec 811 1 1197
spec 810 17 3814
spec 3813 122 3815
mp 880 3816 1197
mp 3804 1197 1197
intro 3818
intro 3819
mp 3807 3817 3820
intro 3821
dne 3822
= 158 1695
spec 3801 5 1197
= 156 1
subst 3826 70 1695 3222 1197
mp 3824 3825 3827
intro 3828
mp 3803 3823 3829
intro 3830
intro 3831
gen 3832
gen 3833
gen 3834
gen 3835
mp 891 3799 3836
intro 3837
* 567 17
+ 3839 1
= 3840 158
imp 3841 89
all 3842
imp 3843 89
= 867 3839
imp 3845 89
all 3846
imp 3847 89
s 1015
+ 3849 1
* 569 122
= 3850 3851
imp 3852 89
all 3853
imp 3854 89
+ 3851 1
= 3856 5
imp 3857 89
all 3858
imp 3859 89
= 3850 5
imp 3861 89
all 3862
imp 3863 89
imp 3860 3864
imp 3855 3865
s 1307
+ 3867 1
= 3868 17
imp 3869 89
all 3870
imp 3871 89
= 3868 5
imp 3873 89
all 3874
imp 3875 89
imp 118 3876
imp 3872 3877
all 3878
* 272 5
s 158
spec 135 3881 1197
spec 3879 3880 3882
spec 3866 70 3883
+ 156 51
+ 3885 1
= 3886 3839
imp 3887 89
all 3888
imp 3889 89
= 867 3885
imp 3891 89
all 3892
imp 3893 89
+ 1015 51
= 3850 3895
imp 3896 89
all 3897
imp 3898 89
+ 3895 1
= 3900 5
imp 3901 89
all 3902
imp 3903 89
imp 3904 3864
imp 3899 3905
+ 158 51
spec 3879 3907 3882
spec 3906 3880 3908
= 3881 3907
= 866 1
imp 3911 3864
spec 120 3881 1197
spec 3912 3907 3913
+ 51 933
= 1 3885
= 3885 1
+ 933 51
+ 744 1
+ 1 744
= 3919 3920
spec 15 933 1197
spec 3921 51 3922
+ 1 51
= 3885 3924
spec 1945 5 1946
refl 3907
law 3927
subst 3925 158 933 3926 3928
subst 3917 3918 3915 3923 3929
subst 3916 3907 3915 3930 3928
+ 744 51
= 1 3932
= 3932 1
+ 933 0
s 3935
+ 744 0
s 3937
= 3938 203
add0 933
law 3940
refl 3936
law 3942
subst 3939 3935 933 3941 3943
addS 933 0
law 3945
subst 3934 3936 3161 3944 3946
refl 3918
law 3948
subst 3933 3918 3161 3947 3949
= 866 203
refl 3881
law 3952
subst 3951 158 933 3926 3953
subst 3911 3161 3918 3950 3954
subst 3911 3918 3915 3923 3955
subst 3911 3915 3907 3931 3956
mp 3910 3914 3957
mp 3894 3909 3958
+ 156 17
+ 3960 1
= 3961 3839
imp 3962 89
all 3963
imp 3964 89
= 3886 3960
imp 3966 89
all 3967
imp 3968 89
+ 1015 122
= 3900 3970
imp 3971 89
all 3972
imp 3973 89
+ 3970 1
= 3975 5
imp 3976 89
all 3977
imp 3978 89
imp 3979 3904
imp 3974 3980
+ 1307 51
+ 3982 1
= 3983 17
imp 3984 89
all 3985
imp 3986 89
= 3983 5
imp 3988 89
all 3989
imp 3990 89
imp 118 3991
imp 3987 3992
all 3993
+ 158 5
spec 135 3907 1197
spec 3994 3995 3996
spec 3981 3880 3997
= 157 156
imp 3999 89
all 4000
imp 4001 89
+ 1015 1
= 4003 1015
imp 4004 89
all 4005
imp 4006 89
+ 1015 5
= 3900 4008
imp 4009 89
all 4010
imp 4011 89
imp 264 4012
imp 4007 4013
+ 1307 1
= 4015 1307
imp 4016 89
all 4017
imp 4018 89
+ 1307 17
+ 4020 1
+ 1307 5
= 4021 4022
imp 4023 89
all 4024
imp 4025 89
imp 118 4026
imp 4019 4027
all 4028
+ 2394 1
= 4030 122
imp 4031 89
all 4032
imp 4033 89
+ 2394 17
+ 4035 1
= 4036 145
imp 4037 89
all 4038
imp 4039 89
imp 118 4040
imp 4034 4041
all 4042
all 4043
spec 154 158 1197
spec 4044 158 4045
spec 4029 51 4046
spec 4014 5 4047
spec 107 158 1197
mp 4002 4048 4049
mp 340 4050 1197
mp 3969 3998 4051
= 3995 3880
= 3960 1
imp 4054 3979
spec 120 3995 1197
spec 4055 3880 4056
+ 5 933
= 1 3839
= 3839 1
+ 51 122
* 4061 5
+ 51 137
* 4063 17
= 4064 1
* 51 5
+ 4066 158
+ 3770 156
= 4068 1
+ 5 158
+ 17 156
= 4071 25
refl 4070
law 4073
subst 4072 158 933 3926 4074
+ 1 156
= 4068 4076
spec 56 5 1197
refl 4067
law 4079
subst 4077 4066 5 4078 4080
subst 4069 4070 4058 4075 4081
* 4063 1
+ 55 469
= 4083 4084
+ 51 5
* 4086 1
+ 55 59
= 4087 4088
all 4089
spec 80 51 1197
spec 4090 122 4091
spec 4085 5 4092
subst 4065 4067 4058 4082 4093
= 3839 1695
= 567 1
+ 122 51
+ 1 137
= 138 4098
spec 15 122 1197
spec 4099 51 4100
+ 137 51
= 1 4102
= 4102 1
+ 122 0
s 4105
+ 137 0
s 4107
= 4108 203
add0 122
law 4110
refl 4106
law 4112
subst 4109 4105 122 4111 4113
addS 122 0
law 4115
subst 4104 4106 272 4114 4116
refl 4097
law 4118
subst 4103 4097 272 4117 4119
subst 4096 4097 4061 4101 4120
refl 3880
law 4122
subst 4095 272 4061 4121 4123
subst 4060 4062 4058 4094 4124
subst 4059 3880 4058 4125 4123
+ 933 5
spec 3921 5 3922
= 3960 42
refl 3995
law 4130
subst 4129 158 933 3926 4131
subst 4054 4127 4058 4128 4132
subst 4054 4058 3880 4126 4133
mp 4053 4057 4134
mp 3965 4052 4135
mp 3890 3959 4136
mp 3848 3884 4137
= 3268 137
imp 4139 89
all 4140
imp 4141 89
= 3856 467
imp 4143 89
all 4144
imp 4145 89
imp 131 4146
imp 4142 4147
s 725
+ 4149 1
= 4150 433
imp 4151 89
all 4152
imp 4153 89
* 4149 17
+ 4155 1
= 4156 434
imp 4157 89
all 4158
imp 4159 89
imp 118 4160
imp 4154 4161
all 4162
s 1021
+ 4164 1
= 4165 122
imp 4166 89
all 4167
imp 4168 89
* 4164 17
+ 4170 1
= 4171 158
imp 4172 89
all 4173
imp 4174 89
imp 118 4175
imp 4169 4176
all 4177
all 4178
spec 167 272 1197
spec 4179 17 4180
spec 4163 5 4181
spec 4148 1 4182
mp 865 4183 1197
mp 118 4184 1197
mp 3844 4138 4185
intro 4186
intro 4187
intro 4188
gen 4189
gen 4190
gen 4191
gen 4192
mp 878 3838 4193
intro 4194
imp 214 89
spec 565 1 1197
spec 564 5 4197
mp 4196 4198 1197
mp 196 1197 4199
intro 4200
dne 4201
intro 4202
gen 4203
gen 4204
mp 861 4195 4205
intro 4206
spec 854 1 1197
spec 853 51 4208
mp 776 4209 1197
spec 97 1 1197
mp 97 4210 4211
intro 4212
gen 4213
mp 857 4207 4214
intro 4215
imp 334 89
imp 202 131
imp 406 4218
spec 844 5 1197
spec 4219 1 4220
mp 429 4221 1197
mp 202 4222 1197
mp 118 3156 4223
spec 844 1 1197
spec 843 5 4225
mp 249 4226 1197
mp 4217 4227 1197
mp 214 4224 4228
mp 114 1197 4229
intro 4230
= 1 5
refl 5
law 4233
subst 335 5 0 1197 4234
subst 114 0 5 4235 1197
intro 4236
= 48 17
imp 4238 89
all 4239
imp 4240 89
spec 850 5 1197
subst 368 1 0 1197 1197
mp 4241 4242 4243
mp 334 4237 4244
refl 1
law 4246
subst 4232 1 5 4245 4247
mp 114 1197 4248
intro 4249
mp 202 4231 4250
intro 4251
dne 4252
mp 114 1197 4253
intro 4254
subst 4232 1 0 1197 4247
subst 610 0 1 4256 1197
intro 4257
spec 850 1 1197
subst 249 5 0 1197 1197
mp 849 4259 4260
mp 201 4258 4261
mp 114 1197 4262
intro 4263
mp 4217 4255 4264
intro 4265
dne 4266
intro 4267
intro 4268
gen 4269
gen 4270
mp 855 4216 4271
intro 4272
spec 49 1 1197
* 0 5
= 1 4275
refl 48
law 4277
subst 4276 48 5 1197 4278
subst 610 48 0 4274 4279
mp 334 1197 4280
intro 4281
gen 4282
mp 848 1197 4283
intro 4284
dne 4285
intro 4286
gen 4287
mp 851 4273 4288
intro 4289
+ 158 1
= 4291 17
imp 4292 89
all 4293
imp 4294 89
= 123 158
imp 4296 89
all 4297
imp 4298 89
= 138 156
imp 4300 89
all 4301
imp 4302 89
= 157 5
imp 4304 89
all 4305
imp 4306 89
imp 4307 3189
imp 4303 4308
+ 433 1
= 4310 17
imp 4311 89
all 4312
imp 4313 89
= 4310 5
imp 4315 89
all 4316
imp 4317 89
imp 118 4318
imp 4314 4319
all 4320
spec 135 17 1197
spec 4321 70 4322
spec 4309 5 4323
= 138 467
imp 4325 89
all 4326
imp 4327 89
imp 264 4328
spec 840 17 1197
spec 4329 1 4330
imp 3332 264
imp 112 4332
spec 220 0 1197
spec 4333 1 4334
spec 112 1 1197
mp 112 4335 4336
refl 0
law 4338
subst 201 0 1 1197 4339
mp 201 1197 4340
intro 4341
mp 3332 4337 4342
mp 264 4331 4343
mp 4299 4324 4344
= 158 1
imp 4346 4307
spec 120 70 1197
spec 4347 5 4348
mp 426 4349 1197
mp 4295 4345 4350
intro 4351
* 17 0
mul0 17
law 4354
= 158 316
refl 70
law 4357
subst 4356 1 0 1197 4358
subst 4346 4353 0 4355 4359
= 1 158
subst 4361 70 5 1197 4358
subst 610 70 0 4360 4362
mp 334 1197 4363
intro 4364
mp 202 4352 4365
mp 127 1197 4366
intro 4367
gen 4368
mp 428 1197 4369
intro 4370
dne 4371
intro 4372
intro 4373
gen 4374
gen 4375
mp 845 4290 4376
intro 4377
+ 2184 1
= 4379 69
imp 4380 89
all 4381
imp 4382 89
= 25 2184
imp 4384 89
all 4385
imp 4386 89
= 123 3348
imp 4388 89
all 4389
imp 4390 89
+ 3348 1
= 4392 5
imp 4393 89
all 4394
imp 4395 89
imp 4396 131
imp 4391 4397
= 138 17
imp 4399 89
all 4400
imp 4401 89
imp 118 3189
imp 4402 4403
all 4404
spec 135 5 1197
spec 4405 2162 4406
spec 4398 59 4407
= 5 2162
imp 610 131
spec 120 5 1197
spec 4410 2162 4411
= 1 2184
spec 53 5 1197
refl 2162
law 4415
subst 4413 2162 5 4414 4416
mp 4409 4412 4417
mp 4387 4408 4418
= 25 17
imp 4420 89
all 4421
imp 4422 89
= 4392 158
imp 4424 89
all 4425
imp 4426 89
imp 264 4427
imp 3181 4428
= 138 137
imp 4430 89
all 4431
imp 4432 89
= 157 467
imp 4434 89
all 4435
imp 4436 89
imp 118 4437
imp 4433 4438
all 4439
= 4310 122
imp 4441 89
all 4442
imp 4443 89
+ 1018 1
= 4445 158
imp 4446 89
all 4447
imp 4448 89
imp 118 4449
imp 4444 4450
all 4451
all 4452
spec 167 5 1197
spec 4453 5 4454
spec 4440 51 4455
spec 4429 1 4456
spec 107 5 1197
mp 4423 4457 4458
mp 264 4459 1197
mp 4383 4419 4460
intro 4461
gen 4462
gen 4463
mp 841 4378 4464
intro 4465
mp 368 3491 1197
mp 249 4467 1197
intro 4468
intro 4469
gen 4470
intro 4471
gen 4472
gen 4473
mp 834 4466 4474
intro 4475
= 70 433
imp 4477 89
all 4478
imp 4479 89
imp 3071 429
imp 4480 4481
spec 699 122 3705
spec 4482 17 4483
mp 372 4484 1197
mp 494 4485 1197
mp 368 3491 4486
mp 249 4487 1197
intro 4488
intro 4489
gen 4490
intro 4491
intro 4492
gen 4493
gen 4494
gen 4495
mp 831 4476 4496
intro 4497
imp 753 249
imp 249 753
imp 4500 89
imp 4499 4501
imp 3595 368
imp 368 3595
imp 4504 89
imp 4503 4505
imp 4506 89
imp 3497 4507
imp 1209 372
imp 372 1209
imp 4510 89
imp 4509 4511
imp 4512 89
imp 799 4513
all 4514
spec 811 5 1197
spec 4515 17 4516
spec 4508 1 4517
mp 815 4518 1197
mp 4499 1197 1197
intro 4520
intro 4521
mp 4502 4519 4522
intro 4523
dne 4524
subst 429 69 926 3047 1197
mp 753 4525 4526
intro 4527
mp 816 1197 4528
= 70 158
imp 4530 89
all 4531
imp 4532 89
imp 916 4533
spec 795 1 1197
spec 794 5 4535
spec 4534 17 4536
mp 249 4537 1197
subst 429 926 69 3050 4538
intro 4539
mp 817 4529 4540
intro 4541
intro 4542
gen 4543
gen 4544
gen 4545
mp 824 4498 4546
intro 4547
spec 53 17 1197
= 59 158
imp 4550 89
all 4551
imp 4552 89
imp 368 776
imp 249 4554
all 4555
imp 4556 89
imp 772 4557
imp 4558 89
imp 4559 89
imp 97 4560
imp 4561 89
= 55 122
imp 4563 89
all 4564
imp 4565 89
imp 372 776
imp 368 4567
all 4568
imp 4569 89
imp 4566 4570
imp 4571 89
imp 4572 89
imp 772 4573
imp 4574 89
= 59 3304
imp 4576 89
all 4577
imp 4578 89
imp 953 4579
imp 1209 4580
imp 4575 4581
= 55 137
imp 4583 89
all 4584
imp 4585 89
imp 507 776
imp 372 4587
all 4588
imp 4589 89
imp 4586 4590
imp 4591 89
imp 4592 89
imp 4566 4593
imp 4594 89
imp 748 2188
imp 753 4596
imp 4595 4597
all 4598
imp 729 372
imp 507 4600
all 4601
imp 4602 89
imp 720 4603
imp 4604 89
imp 4605 89
imp 724 4606
imp 4607 89
imp 743 753
imp 748 4609
imp 4608 4610
all 4611
all 4612
spec 760 1 1197
spec 759 5 4614
spec 4613 51 4615
spec 4599 17 4616
spec 4582 1 4617
spec 787 1 1197
spec 786 5 4619
mp 799 4620 1197
mp 4562 4618 4621
= 1695 70
spec 4551 17 1197
subst 4361 70 1695 3222 4358
mp 4623 4624 4625
intro 4626
mp 4553 4622 4627
mp 803 4628 1197
subst 429 2184 17 4549 4629
intro 4630
mp 804 1197 4631
= 70 467
imp 4633 89
all 4634
imp 4635 89
imp 912 4636
spec 794 17 4535
spec 4637 5 4638
mp 368 4639 1197
intro 4640
mp 805 4632 4641
intro 4642
intro 4643
gen 4644
gen 4645
gen 4646
mp 812 4548 4647
intro 4648
= 469 536
imp 4650 89
all 4651
imp 4652 89
* 122 64
= 4654 69
spec 4651 64 1197
* 137 926
= 4657 1
* 316 5
* 467 17
= 4660 1695
refl 4659
law 4662
subst 4661 316 17 1197 4663
= 1 4660
spec 1937 5 2880
subst 4665 4659 4654 4666 4663
subst 4658 4659 69 4664 4667
mp 4655 4656 4668
intro 4669
mp 4653 1197 4670
intro 4671
gen 4672
mp 397 1197 4673
intro 4674
dne 4675
intro 4676
gen 4677
gen 4678
gen 4679
mp 796 4649 4680
intro 4681
spec 97 5 1197
mp 772 1197 4683
mp 97 1197 4211
spec 763 1 1197
spec 762 51 4686
mp 765 4687 4468
intro 4688
intro 4689
gen 4690
mp 779 4685 4691
intro 4692
mp 782 4684 4693
intro 4694
intro 4695
gen 4696
gen 4697
mp 788 4682 4698
intro 4699
spec 92 5 1197
subst 406 5 1 1197 4701
intro 4702
gen 4703
gen 4704
mp 764 4700 4705
intro 4706
* 137 1021
= 59 4708
imp 4709 89
all 4710
imp 4711 89
= 59 1305
imp 4713 89
all 4714
imp 4715 89
imp 4716 249
imp 4712 4717
all 4718
imp 4719 89
imp 3591 4720
imp 4721 89
imp 4722 89
imp 3587 4723
imp 4724 89
imp 4725 89
all 4726
* 433 1019
= 59 4728
imp 4729 89
all 4730
imp 4731 89
imp 4732 373
all 4733
imp 4734 89
imp 249 4735
imp 4736 89
imp 4737 89
imp 4712 4738
imp 4739 89
imp 4740 89
all 4741
imp 4742 89
spec 695 928 1197
spec 4743 933 4744
= 70 1931
imp 4746 89
all 4747
imp 4748 89
= 316 1302
imp 4750 89
all 4751
imp 4752 89
= 316 1975
imp 4754 89
all 4755
imp 4756 89
mp 4722 1197 1197
intro 4758
intro 4759
mp 4724 1197 4760
intro 4761
dne 4762
mp 4719 1197 1197
intro 4764
intro 4765
mp 4721 4763 4766
intro 4767
dne 4768
spec 4718 17 4769
= 739 739
spec 4755 433 1197
refl 739
law 4773
mp 4771 4772 4774
intro 4775
mp 4757 4770 4776
= 744 744
spec 4751 137 1197
refl 744
law 4780
mp 4778 4779 4781
intro 4782
mp 4753 4777 4783
= 316 1617
imp 4785 89
all 4786
imp 4787 89
= 70 1617
imp 4789 89
all 4790
imp 4791 89
imp 406 885
imp 494 4793
= 436 17
imp 4795 89
all 4796
imp 4797 89
imp 429 3071
imp 4798 4799
all 4800
spec 700 17 1197
spec 4801 5 4802
spec 4794 1931 4803
= 316 1305
imp 4805 89
all 4806
imp 4807 89
= 316 4708
imp 4809 89
all 4810
imp 4811 89
* 433 1021
= 59 4813
imp 4814 89
all 4815
imp 4816 89
imp 4817 368
imp 4732 4818
= 70 1305
imp 4820 89
all 4821
imp 4822 89
all 4819
imp 4824 89
imp 4823 4825
= 70 4708
imp 4827 89
all 4828
imp 4829 89
imp 4826 89
imp 4831 89
imp 4830 4832
mp 4831 1197 1197
intro 4834
intro 4835
mp 4833 1197 4836
intro 4837
dne 4838
mp 4824 1197 1197
intro 4840
intro 4841
mp 4826 4839 4842
intro 4843
dne 4844
spec 4819 17 4845
mp 4812 4846 1197
mp 4808 4847 1197
mp 398 4804 4848
= 59 1681
imp 4850 89
all 4851
imp 4852 89
spec 3390 137 3394
mp 3610 1197 1197
intro 4855
intro 4856
mp 3612 1197 4857
intro 4858
dne 4859
mp 3607 1197 1197
intro 4861
intro 4862
mp 3609 4860 4863
intro 4864
dne 4865
spec 3606 1 4866
= 1935 4708
imp 4868 89
all 4869
imp 4870 89
spec 3317 725 3328
mp 3309 4872 1197
subst 3098 316 5 1197 2644
mp 4830 1197 1197
intro 4875
intro 4876
mp 4833 1197 4877
intro 4878
dne 4879
subst 4732 5 316 4874 4880
mp 4871 4873 4881
mp 1109 4867 4882
= 1935 1305
imp 4884 89
all 4885
imp 4886 89
spec 3317 433 3328
mp 3309 4888 1197
mp 4823 1197 1197
intro 4890
intro 4891
mp 4826 4839 4892
intro 4893
dne 4894
subst 4817 5 316 4874 4895
mp 4887 4889 4896
mp 729 4883 4897
mp 507 4854 4898
subst 4853 316 5 1197 4899
mp 4792 4849 4900
mp 4788 1197 4901
intro 4902
gen 4903
mp 405 4784 4904
intro 4905
dne 4906
mp 4749 1197 4907
intro 4908
gen 4909
mp 4727 4745 4910
intro 4911
dne 4912
mp 753 1197 4913
intro 4914
= 2813 0
spec 49 17 1197
subst 4916 0 5 4235 4917
subst 3220 926 0 4918 3226
spec 102 1 1197
subst 429 0 926 4919 4920
mp 753 1197 4921
intro 4922
mp 4217 4915 4923
intro 4924
dne 4925
intro 4926
intro 4927
intro 4928
gen 4929
gen 4930
gen 4931
gen 4932
gen 4933
mp 761 4707 4934
intro 4935
spec 396 1 1197
= 137 203
imp 4938 89
all 4939
spec 208 122 1197
mp 3309 4941 1197
= 158 17
* 158 203
= 4944 230
* 156 203
* 122 203
= 4946 4947
= 156 122
imp 4948 4949
* 1015 203
= 4951 231
= 1015 5
imp 4952 4953
all 4954
spec 239 158 1197
spec 4955 17 4956
spec 4950 1 4957
* 156 1
= 4959 316
= 2746 1
* 594 5
* 965 17
= 4963 1
subst 4964 156 744 1572 1197
* 5 1931
= 1 4963
* 1931 5
* 1617 17
= 4969 1
* 122 928
= 2738 1
* 933 137
* 744 1
* 17 469
= 4974 4975
spec 1706 122 1707
spec 4976 137 4977
* 158 137
= 2746 1324
refl 4979
law 4981
subst 4980 158 933 3926 4982
= 1 2746
* 137 70
= 4959 4985
spec 1955 5 1956
spec 4986 137 4987
subst 4984 4979 4971 4988 4982
subst 4972 4979 4973 4983 4989
subst 4972 4973 4966 4978 4990
* 122 467
* 137 1018
= 4993 469
refl 4992
law 4995
subst 4994 467 928 1327 4996
spec 2036 5 2037
subst 4970 4992 4971 4997 4998
subst 4970 4971 4966 4991 4999
= 4963 1695
refl 4962
law 5002
subst 5001 594 1931 2042 5003
subst 4964 4968 4966 5000 5004
subst 4967 4962 4966 5005 5003
subst 4961 4973 4966 4978 4983
subst 4961 4966 4962 5006 5007
subst 4961 4962 744 4965 5008
subst 4960 137 203 1197 5009
mp 4945 4958 5010
mp 4943 1197 5011
intro 5012
gen 5013
mp 4940 4942 5014
intro 5015
dne 5016
mp 426 4937 5017
intro 5018
mp 398 1197 5019
intro 5020
gen 5021
mp 705 1197 5022
intro 5023
dne 5024
intro 5025
intro 5026
gen 5027
gen 5028
gen 5029
mp 716 4936 5030
intro 5031
= 1952 156
imp 5033 89
all 5034
imp 5035 89
spec 5034 1 1197
= 4962 1
* 122 70
* 137 158
= 5040 469
refl 5039
law 5042
subst 5041 70 5 1197 5043
= 1 5040
= 5040 1
* 122 1695
* 137 933
= 5048 1
* 1 536
= 2221 59
refl 5050
law 5052
subst 5051 536 749 1947 5053
* 2813 17
spec 2869 17 2870
* 316 17
* 467 122
= 5058 2813
refl 5057
law 5060
subst 5059 316 2813 2875 5061
= 1 5058
spec 1937 17 2880
subst 5063 5057 5047 5064 5061
subst 5049 5057 5055 5062 5065
subst 5049 5055 5050 5056 5066
subst 5049 5050 2834 5054 5067
subst 5041 70 1695 3222 5043
subst 5046 5047 2834 5068 5069
subst 5045 5039 2834 5070 5043
= 4968 1
* 17 2813
= 4971 1
* 1695 122
* 933 1
* 5 316
= 5076 5077
spec 85 17 1688
spec 5078 122 5079
* 70 122
= 4979 1719
refl 5081
law 5083
subst 5082 70 1695 3222 5084
= 1 4979
spec 1938 1 1939
spec 1705 122 5087
subst 5086 5081 5073 5088 5084
subst 5074 5081 5075 5085 5089
subst 5074 5075 2834 5080 5090
* 17 316
= 4992 316
refl 5092
law 5094
subst 5093 316 2813 2875 5095
spec 1934 1 1940
subst 5072 5092 5073 5096 5097
subst 5072 5073 2834 5091 5098
= 4962 64
refl 702
law 5101
subst 5100 536 749 1947 5102
subst 5038 3551 2834 5099 5103
subst 5038 2834 5039 5071 5104
subst 5038 5039 158 5044 5105
mp 703 5037 5106
intro 5107
mp 5036 1197 5108
intro 5109
gen 5110
mp 428 1197 5111
intro 5112
dne 5113
intro 5114
gen 5115
gen 5116
gen 5117
mp 710 5032 5118
intro 5119
= 469 17
imp 5121 89
all 5122
imp 5123 89
= 436 122
imp 5125 89
all 5126
imp 5127 89
= 1936 17
spec 5126 59 1197
* 433 69
= 5131 1
* 1018 5
= 5133 1
= 5133 64
refl 1935
law 5136
subst 5135 467 122 1197 5137
subst 5134 316 17 1197 5138
= 1 5133
spec 1794 1 1795
subst 5140 1935 1936 5141 5137
subst 5132 1935 17 5139 5142
mp 5129 5130 5143
intro 5144
mp 5128 1197 5145
intro 5146
gen 5147
mp 397 1197 5148
intro 5149
dne 5150
mp 5124 1197 5151
intro 5152
gen 5153
mp 397 1197 5154
intro 5155
dne 5156
intro 5157
intro 5158
gen 5159
gen 5160
gen 5161
mp 701 5120 5162
intro 5163
imp 507 373
all 5165
imp 5166 89
imp 249 5167
imp 5168 89
imp 5169 89
imp 372 5170
imp 5171 89
imp 5172 89
all 5173
imp 5174 89
imp 3181 5175
= 25 137
imp 5177 89
all 5178
imp 5179 89
imp 5180 690
all 5181
spec 693 5 1197
spec 5182 5 5183
spec 5176 1 5184
mp 4423 5185 4458
gen 5186
gen 5187
mp 696 5164 5188
intro 5189
= 25 272
imp 5191 89
all 5192
imp 5193 89
imp 5194 690
all 5195
all 5196
imp 693 5197
all 5198
= 25 0
imp 5200 89
all 5201
imp 5202 89
imp 5203 690
all 5204
all 5205
ind 693
imp 368 250
all 5208
imp 5209 89
imp 92 5210
imp 5211 89
imp 5212 89
imp 249 5213
imp 5214 89
spec 688 1 1197
= 70 17
imp 5217 89
all 5218
imp 5219 89
imp 368 368
imp 249 5221
all 5222
imp 5223 89
imp 5220 5224
imp 5225 89
imp 5226 89
imp 429 5227
imp 5228 89
spec 244 5 1197
mp 5203 5230 1197
subst 335 5 0 5231 4234
spec 258 1 1197
subst 5229 0 5 5232 5233
mp 5215 5216 5234
intro 5235
intro 5236
gen 5237
gen 5238
mp 5206 5207 5239
imp 309 4232
= 317 17
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
imp 294 5246
imp 5247 89
imp 315 5248
imp 5249 89
imp 5241 5250
imp 5251 89
imp 5252 89
all 5253
spec 360 1 1197
spec 359 5 5255
imp 677 89
all 5257
imp 5258 89
imp 524 89
all 5260
= 8 137
imp 5262 89
all 5263
imp 5264 89
= 25 433
imp 5266 89
all 5267
imp 5268 89
imp 5269 690
= 25 725
imp 5271 89
all 5272
imp 5273 89
imp 5274 690
all 5275
spec 5276 1 1197
spec 5270 17 5277
= 7 567
imp 5279 89
all 5280
imp 5281 89
spec 363 1 1197
spec 362 122 5283
= 123 567
imp 5285 89
all 5286
imp 5287 89
imp 3189 196
imp 657 5289
imp 118 3235
imp 3260 5291
all 5292
spec 135 203 1197
spec 5293 17 5294
spec 5290 272 5295
mp 5249 1197 1197
intro 5297
intro 5298
mp 5251 1197 5299
intro 5300
dne 5301
= 0 17
imp 5303 89
= 2 122
imp 5305 89
all 5306
imp 5307 89
spec 4333 17 4334
spec 112 17 1197
mp 5308 5309 5310
subst 201 0 17 1197 4339
mp 309 1197 5312
intro 5313
mp 5304 5311 5314
mp 315 5302 5315
mp 294 1197 1197
intro 5317
intro 5318
mp 5247 5316 5319
intro 5320
dne 5321
mp 294 5296 5322
mp 5288 5323 1197
mp 5282 5284 5324
mp 5265 5278 5325
imp 729 508
all 5327
imp 5328 89
imp 372 5329
imp 5330 89
imp 5331 89
imp 507 5332
imp 5333 89
imp 5334 89
all 5335
imp 5336 89
spec 5335 1 1197
= 17 122
imp 3310 5339
+ 436 122
= 5341 137
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
imp 593 5346
imp 5347 89
imp 1014 5348
imp 5349 89
imp 5340 5350
imp 5351 89
imp 729 249
imp 372 5353
all 5354
imp 5355 89
imp 507 5356
imp 5357 89
imp 5358 89
imp 368 5359
imp 5360 89
imp 5361 5334
imp 5352 5362
= 5 137
imp 3318 5364
= 179 725
imp 5366 89
all 5367
imp 5368 89
+ 1097 17
= 5370 433
imp 5371 89
all 5372
imp 5373 89
imp 5374 89
imp 5369 5375
imp 5376 89
imp 1010 5377
imp 5378 89
imp 5365 5379
imp 5380 89
imp 1109 249
imp 368 5382
all 5383
imp 5384 89
imp 729 5385
imp 5386 89
imp 5387 89
imp 249 5388
imp 5389 89
imp 1109 5353
all 5391
imp 5392 89
imp 507 5393
imp 5394 89
imp 5395 89
imp 729 5396
imp 5397 89
imp 5390 5398
imp 5381 5399
all 5400
= 725 0
imp 5402 648
= 179 1021
imp 5404 89
all 5405
imp 5406 89
+ 1288 17
= 5408 122
imp 5409 89
all 5410
imp 5411 89
imp 5412 89
imp 5407 5413
imp 5414 89
imp 1374 5415
imp 5416 89
imp 5403 5417
imp 5418 89
imp 1093 249
imp 368 5420
all 5421
imp 5422 89
imp 1109 5423
imp 5424 89
imp 5425 89
imp 249 5426
imp 5427 89
imp 1093 382
all 5429
imp 5430 89
imp 368 5431
imp 5432 89
imp 5433 89
imp 1109 5434
imp 5435 89
imp 5428 5436
imp 5419 5437
all 5438
all 5439
spec 682 122 1197
spec 5440 17 5441
spec 5401 5 5442
spec 5363 1 5443
mp 669 5444 1197
mp 524 5445 1197
mp 677 5338 5446
intro 5447
mp 5337 1197 5448
intro 5449
gen 5450
mp 5261 5326 5451
intro 5452
dne 5453
mp 5259 1197 5454
intro 5455
gen 5456
mp 5254 5256 5457
intro 5458
dne 5459
mp 690 1197 5460
intro 5461
subst 5229 0 5 4235 5233
mp 5215 5216 5463
intro 5464
mp 690 1197 5465
intro 5466
mp 4217 5462 5467
intro 5468
dne 5469
intro 5470
gen 5471
gen 5472
intro 5473
gen 5474
mp 5199 5240 5475
mp 694 5190 5476
intro 5477
imp 507 5353
all 5479
imp 5480 89
imp 507 5481
imp 5482 89
imp 5483 89
imp 372 5484
imp 5485 89
imp 5486 5334
imp 729 373
all 5488
imp 5489 89
imp 249 5490
imp 5491 89
imp 5492 89
imp 507 5493
imp 5494 89
imp 368 5353
all 5496
imp 5497 89
imp 507 5498
imp 5499 89
imp 5500 89
imp 249 5501
imp 5502 89
imp 5495 5503
all 5504
spec 393 17 1197
spec 5505 122 5506
spec 5487 1 5507
+ 137 436
= 445 5509
imp 5510 89
all 5511
imp 5512 89
imp 5513 89
all 5514
imp 5515 89
+ 137 1375
+ 433 1097
= 5517 5518
imp 5519 89
all 5520
imp 5521 89
imp 5522 89
all 5523
imp 5524 89
imp 5361 5486
imp 5525 5526
+ 433 1481
+ 122 1288
= 5528 5529
imp 5530 89
all 5531
imp 5532 89
imp 5533 89
all 5534
imp 5535 89
imp 507 5382
all 5537
imp 5538 89
imp 729 5539
imp 5540 89
imp 5541 89
imp 372 5542
imp 5543 89
imp 5544 5390
imp 5536 5545
all 5546
+ 137 2449
+ 122 1459
= 5548 5549
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
imp 372 5420
all 5557
imp 5558 89
imp 1109 5559
imp 5560 89
imp 5561 89
imp 368 5562
imp 5563 89
imp 5564 5428
imp 5556 5565
all 5566
all 5567
spec 529 122 1197
spec 5568 5 5569
spec 5547 17 5570
spec 5527 1 5571
imp 3310 310
+ 436 5
= 5574 137
imp 5575 89
all 5576
imp 5577 89
imp 5578 89
imp 603 5579
imp 5580 89
imp 1014 5581
imp 5582 89
imp 5573 5583
imp 5584 89
+ 17 1375
= 5586 5518
imp 5587 89
all 5588
imp 5589 89
imp 5590 89
all 5591
imp 5592 89
imp 5585 5593
imp 334 3337
= 345 433
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
imp 344 5600
imp 5601 89
imp 340 5602
imp 5603 89
imp 5595 5604
imp 5605 89
+ 725 316
= 417 5607
imp 5608 89
all 5609
imp 5610 89
imp 5611 89
all 5612
imp 5613 89
imp 5606 5614
all 5615
spec 645 17 1197
spec 5616 122 5617
spec 5594 5 5618
mp 669 5619 1197
mp 5516 5572 5620
mp 524 5621 1197
mp 516 5508 5622
intro 5623
intro 5624
gen 5625
gen 5626
gen 5627
gen 5628
mp 683 5478 5629
intro 5630
imp 309 201
= 4291 137
imp 5633 89
imp 535 5634
imp 5635 89
imp 5636 89
all 5637
imp 5638 89
imp 315 5639
imp 5640 89
imp 5632 5641
imp 5642 89
imp 5643 89
all 5644
= 295 433
imp 5646 89
imp 294 5647
imp 5648 89
imp 5649 89
all 5650
imp 5651 89
imp 340 5652
imp 5653 89
imp 554 5654
imp 5655 89
imp 5656 89
all 5657
imp 5658 89
spec 562 17 1197
spec 5659 5 5660
+ 433 469
= 468 5662
imp 5663 89
all 5664
imp 5665 89
imp 5666 89
all 5667
imp 5668 89
spec 5667 1 1197
+ 5 70
+ 122 4353
= 5671 5672
spec 637 0 1197
= 417 1
+ 158 17
= 5676 1
* 122 0
+ 137 5678
= 1 5679
= 5679 1
= 5679 138
refl 5672
law 5683
subst 5682 4353 0 4355 5684
subst 5681 4105 122 4111 5685
subst 5680 5672 122 5686 5684
= 5 122
imp 309 5688
+ 316 17
= 5690 137
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
imp 3185 5695
imp 5696 89
imp 315 5697
imp 5698 89
imp 5689 5699
imp 5700 89
imp 647 334
= 157 433
imp 5703 89
imp 603 5704
imp 5705 89
imp 5706 89
all 5707
imp 5708 89
imp 653 5709
imp 5710 89
imp 5702 5711
imp 5712 89
imp 647 3337
+ 469 5
= 5715 433
imp 5716 89
all 5717
imp 5718 89
imp 5719 89
imp 535 5720
imp 5721 89
imp 653 5722
imp 5723 89
imp 5714 5724
imp 5725 89
imp 5726 5633
imp 5713 5727
imp 3310 334
= 7 725
imp 5730 89
all 5731
imp 5732 89
= 4445 725
imp 5734 89
imp 5733 5735
imp 5736 89
imp 5737 89
all 5738
imp 5739 89
imp 1014 5740
imp 5741 89
imp 5729 5742
imp 5743 89
= 1 433
imp 3310 5745
= 5574 725
imp 5747 89
all 5748
imp 5749 89
imp 5750 89
imp 603 5751
imp 5752 89
imp 1014 5753
imp 5754 89
imp 5746 5755
imp 5756 89
imp 5757 605
imp 5744 5758
all 5759
= 537 1021
imp 5761 89
imp 535 5762
imp 5763 89
imp 5764 89
all 5765
imp 5766 89
imp 315 5767
imp 5768 89
imp 531 5769
imp 5770 89
= 1 725
imp 309 5772
= 317 1021
imp 5774 89
all 5775
imp 5776 89
imp 5777 89
imp 294 5778
imp 5779 89
imp 315 5780
imp 5781 89
imp 5773 5782
imp 5783 89
= 295 725
imp 5784 5785
imp 5771 5786
all 5787
all 5788
spec 633 122 1197
spec 5789 17 5790
spec 5760 1 5791
spec 5728 5 5792
mp 5643 5793 1197
mp 5701 5794 1197
subst 5677 122 5672 5687 5795
+ 1695 5
= 1 5676
= 5676 42
refl 345
law 5800
subst 5799 70 1695 3222 5801
subst 5798 345 5797 5802 5801
+ 5 1695
= 25 42
spec 15 5 1197
spec 5805 1695 5806
= 417 25
refl 5671
law 5809
subst 5808 70 1695 3222 5810
subst 5675 5804 5797 5807 5811
subst 5675 5797 345 5803 5812
subst 5675 345 5672 5796 5813
mp 5673 5674 5814
intro 5815
mp 639 5670 5816
intro 5817
mp 5669 1197 5818
intro 5819
gen 5820
mp 5645 5661 5821
intro 5822
dne 5823
intro 5824
gen 5825
gen 5826
gen 5827
mp 646 5631 5828
intro 5829
imp 647 309
+ 594 1
= 5832 433
imp 5833 89
imp 603 5834
imp 5835 89
imp 5836 89
all 5837
imp 5838 89
imp 653 5839
imp 5840 89
imp 5831 5841
imp 5842 89
imp 5726 541
imp 5843 5844
imp 653 5845
imp 5757 608
imp 5744 5847
imp 1014 5848
all 5849
imp 5785 89
imp 294 5851
imp 5852 89
imp 5784 5853
imp 5771 5854
imp 315 5855
all 5856
all 5857
spec 627 122 1197
spec 5858 17 5859
spec 5850 5 5860
spec 5846 1 5861
mp 315 5862 5315
mp 548 5863 1197
mp 328 5864 1197
mp 296 1197 1197
intro 5866
intro 5867
mp 298 5865 5868
intro 5869
dne 5870
mp 296 1197 5871
intro 5872
+ 536 5
= 5874 1
mp 311 1197 1197
intro 5876
intro 5877
mp 327 1197 5878
intro 5879
dne 5880
mp 309 5881 1197
spec 3 1 1197
= 5874 13
spec 49 5 1197
= 536 1695
subst 5886 17 0 1197 3049
subst 3097 4275 0 5885 5887
refl 295
law 5889
subst 5884 69 0 5888 5890
subst 5875 2 1 5883 5891
subst 5875 1 122 5882 5892
mp 296 1197 5893
intro 5894
mp 711 5873 5895
intro 5896
dne 5897
intro 5898
intro 5899
gen 5900
gen 5901
gen 5902
gen 5903
mp 634 5830 5904
intro 5905
mp 545 1197 1197
intro 5907
intro 5908
mp 547 1197 5909
intro 5910
dne 5911
mp 315 5912 1197
= 5874 137
imp 5914 89
imp 657 5915
imp 5916 89
= 658 433
imp 5918 89
all 5919
imp 5920 89
imp 5921 89
imp 657 5922
imp 5923 89
imp 593 5919
imp 5925 89
+ 965 1
= 5927 725
imp 5928 89
imp 5733 5929
imp 5930 89
imp 648 89
imp 2333 5932
= 179 433
imp 5934 89
all 5935
imp 5936 89
+ 594 5
= 5938 433
imp 5939 89
imp 5937 5940
imp 5941 89
= 589 725
imp 5943 89
all 5944
imp 5945 89
+ 965 17
= 5947 725
imp 5948 89
imp 5946 5949
imp 5950 89
+ 434 1
= 5952 725
imp 5953 89
imp 5733 5954
imp 5955 89
= 137 5
imp 5957 611
imp 5958 89
imp 5956 5959
imp 5951 5960
= 568 1021
imp 5962 89
all 5963
imp 5964 89
+ 1138 122
= 5966 1021
imp 5967 89
imp 5965 5968
imp 5969 89
= 7 1021
imp 5971 89
all 5972
imp 5973 89
+ 1375 1
= 5975 1021
imp 5976 89
imp 5974 5977
imp 5978 89
imp 2346 2334
imp 5980 89
imp 5979 5981
imp 5970 5982
all 5983
= 589 1019
imp 5985 89
all 5986
imp 5987 89
+ 1160 17
= 5989 1019
imp 5990 89
imp 5988 5991
imp 5992 89
= 7 1019
imp 5994 89
all 5995
imp 5996 89
+ 1481 1
= 5998 1019
imp 5999 89
imp 5997 6000
imp 6001 89
imp 6002 2362
imp 5993 6003
all 6004
all 6005
= 589 1016
imp 6007 89
all 6008
imp 6009 89
* 1019 122
+ 6011 17
= 6012 1016
imp 6013 89
imp 6010 6014
imp 6015 89
= 7 1016
imp 6017 89
all 6018
imp 6019 89
+ 2449 1
= 6021 1016
imp 6022 89
imp 6020 6023
imp 6024 89
imp 6025 613
imp 6016 6026
all 6027
all 6028
all 6029
= 595 1085
imp 6031 89
imp 593 6032
imp 6033 89
= 604 1085
imp 6035 89
imp 603 6036
imp 6037 89
imp 6038 613
imp 6034 6039
all 6040
all 6041
all 6042
all 6043
spec 620 433 1197
spec 6044 137 6045
spec 6030 122 6046
spec 6006 5 6047
spec 5984 1 6048
spec 5961 17 6049
mp 5942 6050 1197
mp 5926 6051 1197
mp 648 1197 1197
intro 6053
intro 6054
mp 5933 6052 6055
intro 6056
dne 6057
subst 5931 5 17 6058 1197
intro 6059
mp 593 1197 1197
mp 5918 6061 1197
intro 6062
mp 5926 6060 6063
mp 599 1197 6064
intro 6065
gen 6066
mp 5920 1197 6067
intro 6068
dne 6069
intro 6070
mp 5921 1197 1197
intro 6072
intro 6073
mp 5923 1197 6074
intro 6075
dne 6076
mp 5921 6071 6077
intro 6078
mp 657 1197 1197
intro 6080
intro 6081
mp 5923 1197 6082
intro 6083
dne 6084
mp 657 6079 6085
intro 6086
imp 647 5364
imp 653 5924
imp 6089 89
imp 6088 6090
mp 6089 1197 1197
intro 6092
intro 6093
mp 6091 1197 6094
intro 6095
dne 6096
mp 653 6097 1197
mp 5924 6087 6098
intro 6099
mp 538 1197 1197
intro 6101
intro 6102
mp 540 1197 6103
intro 6104
dne 6105
mp 538 6100 6106
intro 6107
mp 535 1197 1197
intro 6109
intro 6110
mp 540 1197 6111
intro 6112
dne 6113
mp 535 6108 6114
intro 6115
mp 541 6116 1197
mp 5917 1197 6117
intro 6118
gen 6119
mp 543 5913 6120
intro 6121
dne 6122
intro 6123
intro 6124
intro 6125
gen 6126
gen 6127
gen 6128
gen 6129
mp 628 5906 6130
intro 6131
= 433 203
imp 6133 89
all 6134
spec 265 137 1197
= 260 272
imp 6137 89
all 6138
imp 6139 89
= 260 567
imp 6141 89
all 6142
imp 6143 89
= 568 5
imp 6145 89
all 6146
imp 6147 89
imp 6148 264
imp 6144 6149
spec 3748 178 3749
spec 6150 137 6151
imp 112 270
spec 185 0 1197
spec 6153 17 6154
mp 5308 6155 5310
mp 6140 6152 6156
intro 6061
intro 6158
mp 598 1197 6159
intro 6160
dne 6161
mp 593 6157 6162
mp 1014 6136 6163
imp 609 89
imp 2332 6165
imp 6166 89
= 568 6
imp 6168 89
all 6169
imp 6170 89
* 203 137
+ 6172 122
= 6173 725
imp 6174 89
imp 6171 6175
imp 6176 89
* 203 17
+ 6178 5
= 6179 725
imp 6180 89
imp 183 6181
imp 6182 89
= 123 433
imp 6184 89
all 6185
imp 6186 89
+ 725 1
= 6188 5
imp 6189 89
all 6190
imp 6191 89
= 8 725
imp 6193 89
all 6194
imp 6195 89
= 433 1
imp 6196 6197
imp 6192 6198
spec 224 137 1197
spec 6199 17 6200
= 589 178
imp 6202 89
all 6203
imp 6204 89
* 6 122
+ 6206 17
= 6207 1021
+ 58 137
= 6209 1021
imp 6210 5265
imp 6208 6211
imp 6205 6212
= 568 272
imp 6214 89
all 6215
imp 6216 89
* 178 5
+ 6218 122
= 6219 1019
* 178 1
+ 6221 433
= 6222 1019
imp 6223 214
imp 6220 6224
imp 6217 6225
all 6226
= 3268 567
imp 6228 89
all 6229
imp 6230 89
+ 3880 137
= 6232 1016
+ 277 17
= 6234 1016
imp 6235 214
imp 6233 6236
imp 6231 6237
all 6238
all 6239
= 575 1085
= 578 1085
imp 6242 214
imp 6241 6243
imp 573 6244
all 6245
all 6246
all 6247
= 575 1073
= 578 1073
imp 6250 214
imp 6249 6251
imp 573 6252
all 6253
all 6254
all 6255
all 6256
spec 587 725 1197
spec 6257 1 6258
spec 6248 5 6259
spec 6240 122 6260
spec 6227 17 6261
spec 6213 137 6262
mp 183 6263 1197
mp 6180 6264 1197
mp 6174 6265 1197
mp 4444 6201 6266
= 3268 178
imp 6268 89
all 6269
imp 6270 89
* 6 433
+ 6272 137
= 6273 1021
+ 58 17
= 6275 1021
imp 6276 6196
imp 6274 6277
imp 6271 6278
= 4150 272
imp 6280 89
all 6281
imp 6282 89
+ 6218 433
= 6284 1019
+ 6221 122
= 6286 1019
imp 6287 214
imp 6285 6288
imp 6283 6289
all 6290
= 4165 567
imp 6292 89
all 6293
imp 6294 89
+ 3880 725
= 6296 1016
imp 6297 6236
imp 6295 6298
all 6299
all 6300
spec 6248 122 6259
spec 6301 5 6302
spec 6291 137 6303
spec 6279 17 6304
mp 6171 6305 1197
mp 6174 6306 1197
mp 6180 6307 1197
mp 6187 6267 6308
mp 2332 1197 6309
+ 6172 5
= 6173 6311
= 4098 42
imp 6313 2332
+ 1 433
= 6315 13
imp 6316 2346
all 6317
spec 46 122 1197
spec 6318 5 6319
spec 6314 6172 6320
= 6273 1
= 1021 1
= 6207 6275
refl 137
law 6325
subst 5745 137 17 6309 6326
refl 6179
law 6328
subst 6324 17 137 6327 6329
= 1 6207
subst 6331 6179 725 1197 6329
subst 6323 6179 6311 6330 6332
subst 6322 725 6311 6333 1197
mp 6312 6321 6334
mp 609 6310 6335
intro 6336
intro 6337
mp 6180 1197 1197
intro 6339
intro 6340
mp 6182 1197 6341
intro 6342
dne 6343
mp 6180 6338 6344
intro 6345
mp 183 1197 1197
intro 6347
intro 6348
mp 6182 1197 6349
intro 6350
dne 6351
mp 183 6346 6352
intro 6353
+ 2813 17
= 6355 1021
imp 6356 89
imp 3235 6357
imp 6358 89
subst 6359 433 203 1197 1197
mp 6183 6354 6360
intro 6361
mp 6174 1197 1197
intro 6363
intro 6364
mp 6176 1197 6365
intro 6366
dne 6367
mp 6174 6362 6368
intro 6369
mp 6171 1197 1197
intro 6371
intro 6372
mp 6176 1197 6373
intro 6374
dne 6375
mp 6171 6370 6376
intro 6377
= 3268 5
imp 6379 89
all 6380
imp 6381 89
+ 1324 137
= 6383 1021
imp 6384 89
imp 6382 6385
imp 6386 89
subst 6387 433 203 1197 1197
mp 6177 6378 6388
mp 6167 1197 6389
intro 6390
gen 6391
mp 6135 6164 6392
intro 6393
dne 6394
intro 6395
intro 6396
gen 6397
gen 6398
gen 6399
gen 6400
gen 6401
gen 6402
mp 621 6132 6403
intro 6404
* 569 17
+ 6406 137
s 6407
+ 6408 1
= 6409 6407
imp 6410 89
all 6411
imp 6412 89
spec 191 575 1197
* 569 5
+ 6415 122
+ 6416 1
= 6417 6407
imp 6418 89
all 6419
imp 6420 89
= 6409 6416
imp 6422 89
all 6423
imp 6424 89
* 4149 122
+ 6426 433
s 6427
+ 6428 1
+ 4155 137
= 6429 6430
imp 6431 89
all 6432
imp 6433 89
+ 6430 1
= 6435 5
imp 6436 89
all 6437
imp 6438 89
= 6429 5
imp 6440 89
all 6441
imp 6442 89
imp 6439 6443
imp 6434 6444
* 4164 137
+ 6446 725
s 6447
+ 6448 1
= 6449 17
imp 6450 89
all 6451
imp 6452 89
= 6449 5
imp 6454 89
all 6455
imp 6456 89
imp 118 6457
imp 6453 6458
all 6459
s 575
spec 135 6461 1197
spec 6460 578 6462
spec 6445 575 6463
+ 6406 569
+ 6465 1
= 6466 6416
imp 6467 89
all 6468
imp 6469 89
= 6409 6465
imp 6471 89
all 6472
imp 6473 89
+ 6426 4149
= 6429 6475
imp 6476 89
all 6477
imp 6478 89
+ 6475 1
= 6480 5
imp 6481 89
all 6482
imp 6483 89
imp 6484 6443
imp 6479 6485
+ 574 567
spec 6460 6487 6462
spec 6486 578 6488
+ 6406 567
+ 6490 1
= 6491 6465
imp 6492 89
all 6493
imp 6494 89
= 6409 6490
imp 6496 89
all 6497
imp 6498 89
+ 6426 569
= 6429 6500
imp 6501 89
all 6502
imp 6503 89
+ 6500 1
= 6505 5
imp 6506 89
all 6507
imp 6508 89
imp 6509 6443
imp 6504 6510
+ 574 272
spec 6460 6512 6462
spec 6511 6487 6513
= 6461 6512
= 6408 1
imp 6516 6443
spec 120 6461 1197
spec 6517 6512 6518
= 1 6490
addS 574 122
law 6521
refl 6512
law 6523
subst 6520 6512 6461 6522 6524
mp 6515 6519 6525
mp 6499 6514 6526
+ 6406 1
= 6528 6406
imp 6529 89
all 6530
imp 6531 89
+ 6426 1
= 6533 6426
imp 6534 89
all 6535
imp 6536 89
+ 6426 5
= 6505 6538
imp 6539 89
all 6540
imp 6541 89
imp 6382 6542
imp 6537 6543
+ 6446 1
= 6545 6446
imp 6546 89
all 6547
imp 6548 89
+ 6446 17
+ 6550 1
+ 6446 5
= 6551 6552
imp 6553 89
all 6554
imp 6555 89
imp 118 6556
imp 6549 6557
all 6558
s 1019
* 6560 433
+ 6561 1
= 6562 122
imp 6563 89
all 6564
imp 6565 89
+ 6561 17
+ 6567 1
= 6568 145
imp 6569 89
all 6570
imp 6571 89
imp 118 6572
imp 6566 6573
all 6574
all 6575
spec 154 574 1197
spec 6576 574 6577
spec 6559 272 6578
spec 6544 567 6579
spec 107 574 1197
mp 6532 6580 6581
mp 573 6582 1197
mp 6495 6527 6583
mp 6474 6489 6584
+ 6415 1
= 6586 6416
imp 6587 89
all 6588
imp 6589 89
= 6466 6415
imp 6591 89
all 6592
imp 6593 89
= 6480 4155
imp 6595 89
all 6596
imp 6597 89
= 4156 5
imp 6599 89
all 6600
imp 6601 89
imp 6602 6484
imp 6598 6603
+ 6446 4164
+ 6605 1
= 6606 17
imp 6607 89
all 6608
imp 6609 89
= 6606 5
imp 6611 89
all 6612
imp 6613 89
imp 118 6614
imp 6610 6615
all 6616
spec 135 6487 1197
spec 6617 577 6618
spec 6604 578 6619
* 569 178
+ 6621 1
= 6622 6415
imp 6623 89
all 6624
imp 6625 89
= 6466 6621
imp 6627 89
all 6628
imp 6629 89
* 4149 272
= 6480 6631
imp 6632 89
all 6633
imp 6634 89
+ 6631 1
= 6636 5
imp 6637 89
all 6638
imp 6639 89
imp 6640 6484
imp 6635 6641
* 567 6
spec 6617 6643 6618
spec 6642 577 6644
= 6487 6643
= 6465 1
imp 6647 6484
spec 120 6487 1197
spec 6648 6643 6649
= 1 6621
mulS 567 5
law 6652
refl 6643
law 6654
subst 6651 6643 6487 6653 6655
mp 6646 6650 6656
mp 6630 6645 6657
= 3268 569
imp 6659 89
all 6660
imp 6661 89
= 4150 4149
imp 6663 89
all 6664
imp 6665 89
* 4149 5
= 6636 6667
imp 6668 89
all 6669
imp 6670 89
imp 3235 6671
imp 6666 6672
= 4165 4164
imp 6674 89
all 6675
imp 6676 89
* 4164 5
= 4171 6678
imp 6679 89
all 6680
imp 6681 89
imp 118 6682
imp 6677 6683
all 6684
+ 6560 1
= 6686 122
imp 6687 89
all 6688
imp 6689 89
* 6560 17
+ 6691 1
= 6692 158
imp 6693 89
all 6694
imp 6695 89
imp 118 6696
imp 6690 6697
all 6698
all 6699
spec 167 567 1197
spec 6700 567 6701
spec 6685 6 6702
spec 6673 1 6703
spec 107 567 1197
mp 6662 6704 6705
mp 196 6706 1197
mp 6626 6658 6707
mp 6594 6620 6708
= 578 578
spec 6588 17 1197
refl 578
law 6712
mp 6710 6711 6713
intro 6714
mp 6590 6709 6715
mp 6470 6585 6716
mp 6425 6464 6717
= 578 575
= 6416 1
imp 6720 6439
spec 120 578 1197
spec 6721 575 6722
= 1 6407
refl 575
law 6725
subst 6724 575 433 1197 6726
subst 6720 433 575 6727 1197
mp 6719 6723 6728
mp 6421 6718 6729
mp 6413 6414 6730
intro 6731
mp 196 6732 4199
intro 6733
dne 6734
intro 6735
intro 6736
intro 6737
gen 6738
gen 6739
gen 6740
gen 6741
gen 6742
gen 6743
mp 588 6405 6744
intro 6745
imp 4232 89
spec 220 1 1197
spec 219 5 6748
imp 131 89
imp 6750 3152
spec 216 5 1197
spec 6751 1 6752
mp 210 6753 1197
mp 214 6749 6754
spec 4410 1 4411
subst 4232 1 5 1197 4247
mp 114 6756 6757
mp 118 1197 6758
intro 6759
mp 6747 6755 6760
intro 6761
gen 6762
gen 6763
mp 566 6746 6764
intro 6765
= 295 137
imp 6767 89
imp 294 6768
imp 6769 89
imp 6770 89
all 6771
imp 6772 89
imp 6773 89
all 6774
imp 6775 89
imp 264 6776
spec 307 5 1197
spec 6777 1 6778
mp 264 6779 4343
imp 5645 89
imp 647 201
imp 608 89
all 6783
imp 6784 89
imp 653 6785
imp 6786 89
imp 6782 6787
imp 6788 89
imp 6789 89
all 6790
imp 6791 89
spec 6790 5 1197
imp 541 5843
imp 608 5744
all 6795
imp 5853 5771
all 6797
all 6798
spec 552 122 1197
spec 6799 17 6800
spec 6796 5 6801
spec 6794 1 6802
mp 299 6803 1197
mp 548 6793 6804
intro 6805
mp 6792 1197 6806
intro 6807
gen 6808
mp 301 1197 6809
intro 6810
dne 6811
mp 6781 1197 6812
intro 6813
gen 6814
mp 304 6780 6815
intro 6816
dne 6817
mp 561 1197 6818
intro 6819
= 0 0
imp 201 6821
* 5 0
+ 6823 1
= 6824 17
imp 6825 89
imp 344 6826
imp 6827 89
imp 6828 89
all 6829
imp 6830 89
imp 264 6831
imp 6832 89
imp 6822 6833
imp 6834 89
spec 559 0 1197
intro 4339
mp 6822 1197 6837
spec 3333 1 3334
mp 264 6839 1197
mp 3331 6840 4256
intro 6841
dne 6842
intro 6843
mp 6832 6838 6844
intro 6845
mp 6835 6836 6846
intro 6847
mp 561 1197 6848
intro 6849
mp 202 6820 6850
intro 6851
dne 6852
gen 6853
gen 6854
mp 563 6766 6855
intro 6856
spec 3333 17 3334
= 260 178
imp 6859 89
all 6860
imp 6861 89
imp 196 264
imp 6862 6863
spec 3748 203 3749
spec 6864 17 6865
spec 6153 1 6154
mp 112 6867 4336
mp 270 6866 6868
mp 298 1197 5319
intro 6870
dne 6871
mp 294 6869 6872
mp 315 6858 6873
subst 310 17 0 1197 2631
mp 5303 6874 6875
intro 6876
dne 6877
intro 6878
mp 531 1197 6879
spec 542 1 1197
mp 299 6881 1197
intro 6882
intro 6883
mp 545 6880 6884
intro 6885
intro 6886
gen 6887
gen 6888
gen 6889
gen 6890
mp 553 6857 6891
intro 6892
+ 122 69
+ 0 70
= 6894 6895
imp 6896 89
all 6897
imp 6898 89
imp 6899 89
all 6900
imp 6901 89
spec 431 1 1197
spec 430 5 6903
+ 137 69
= 6905 6895
imp 6906 89
all 6907
imp 6908 89
imp 6909 89
all 6910
imp 6911 89
+ 137 70
= 6894 6913
imp 6914 89
all 6915
imp 6916 89
imp 6917 89
all 6918
imp 6919 89
+ 137 158
+ 433 316
= 6921 6922
imp 6923 89
all 6924
imp 6925 89
imp 6926 89
all 6927
imp 6928 89
+ 433 158
+ 17 316
= 6930 6931
imp 6932 89
all 6933
imp 6934 89
imp 6935 89
all 6936
imp 6937 89
= 6921 6931
imp 6939 89
all 6940
imp 6941 89
imp 6942 89
all 6943
imp 6944 89
imp 6938 6945
imp 6929 6946
+ 433 467
= 6948 479
imp 6949 89
all 6950
imp 6951 89
imp 6952 89
all 6953
imp 6954 89
= 6948 470
imp 6956 89
all 6957
imp 6958 89
imp 6959 89
all 6960
imp 6961 89
imp 477 6962
imp 6955 6963
all 6964
spec 465 1 1197
spec 464 5 6966
spec 6965 17 6967
spec 6947 0 6968
+ 122 70
= 6905 6970
imp 6971 89
all 6972
imp 6973 89
imp 6974 89
all 6975
imp 6976 89
= 417 6922
imp 6978 89
all 6979
imp 6980 89
imp 6981 89
all 6982
imp 6983 89
imp 6938 6984
spec 489 1 1197
spec 488 17 6986
spec 6985 5 6987
+ 433 1375
+ 17 1097
= 6989 6990
imp 6991 89
all 6992
imp 6993 89
imp 6994 89
all 6995
imp 6996 89
imp 6997 6938
imp 4480 6998
= 316 725
imp 7000 89
all 7001
imp 7002 89
+ 122 1481
+ 17 1288
= 7004 7005
imp 7006 89
all 7007
imp 7008 89
imp 7009 89
all 7010
imp 7011 89
imp 7012 477
imp 7003 7013
all 7014
spec 499 1 1197
spec 498 122 7016
spec 7015 17 7017
spec 6999 5 7018
mp 513 1197 1197
intro 7020
intro 7021
mp 515 1197 7022
intro 7023
dne 7024
mp 372 1197 1197
intro 7026
intro 7027
mp 512 7025 7028
intro 7029
dne 7030
mp 372 7019 7031
mp 444 7032 1197
mp 6977 6988 7033
mp 6920 6969 7034
spec 502 1 1197
spec 501 17 7036
mp 368 1197 1197
intro 7038
intro 7039
mp 515 1197 7040
intro 7041
dne 7042
mp 368 7037 7043
mp 6912 7035 7044
mp 6902 6904 7045
mp 249 1197 7046
mp 372 1197 7031
imp 729 368
imp 507 7049
all 7050
imp 7051 89
imp 4480 7052
imp 7053 89
imp 7054 89
imp 912 7055
mp 7054 1197 1197
intro 7057
intro 7058
mp 7056 1197 7059
intro 7060
dne 7061
mp 7051 1197 1197
intro 7063
intro 7064
mp 7053 7062 7065
intro 7066
dne 7067
spec 7050 1 7068
+ 433 69
= 7070 6895
imp 7071 89
all 7072
imp 7073 89
imp 7074 89
all 7075
imp 7076 89
spec 430 122 6903
= 7070 6913
imp 7079 89
all 7080
imp 7081 89
imp 7082 89
all 7083
imp 7084 89
+ 725 158
= 7086 6922
imp 7087 89
all 7088
imp 7089 89
imp 7090 89
all 7091
imp 7092 89
= 7086 6931
imp 7094 89
all 7095
imp 7096 89
imp 7097 89
all 7098
imp 7099 89
imp 6938 7100
imp 7093 7101
+ 1021 467
= 7103 479
imp 7104 89
all 7105
imp 7106 89
imp 7107 89
all 7108
imp 7109 89
= 7103 470
imp 7111 89
all 7112
imp 7113 89
imp 7114 89
all 7115
imp 7116 89
imp 477 7117
imp 7110 7118
all 7119
spec 464 122 6966
spec 7120 17 7121
spec 7102 0 7122
+ 433 70
= 6905 7124
imp 7125 89
all 7126
imp 7127 89
imp 7128 89
all 7129
imp 7130 89
spec 6985 122 6987
= 5528 7005
imp 7133 89
all 7134
imp 7135 89
imp 7136 89
all 7137
imp 7138 89
imp 7139 6938
imp 3702 7140
+ 122 2449
+ 17 1459
= 7142 7143
imp 7144 89
all 7145
imp 7146 89
imp 7147 89
all 7148
imp 7149 89
imp 7150 477
imp 3634 7151
all 7152
spec 498 137 7016
spec 7153 17 7154
spec 7141 122 7155
mp 507 7156 1197
+ 137 1097
= 6989 7158
imp 7159 89
all 7160
imp 7161 89
imp 7162 89
all 7163
imp 7164 89
+ 725 1481
= 7166 7005
imp 7167 89
all 7168
imp 7169 89
imp 7170 89
all 7171
imp 7172 89
+ 17 1481
+ 725 1288
= 7174 7175
imp 7176 89
all 7177
imp 7178 89
imp 7179 89
all 7180
imp 7181 89
imp 7173 7182
+ 17 2449
= 7184 5549
imp 7185 89
all 7186
imp 7187 89
imp 7188 89
all 7189
imp 7190 89
imp 7150 7191
all 7192
spec 489 137 1197
spec 7193 122 7194
spec 7183 17 7195
mp 7165 7196 1197
mp 5525 7157 7197
mp 7131 7132 7198
mp 7085 7123 7199
mp 368 7037 1197
mp 6912 7200 7201
mp 7077 7078 7202
mp 372 7069 7203
mp 507 7204 1197
intro 7205
intro 7206
gen 7207
mp 518 7048 7208
intro 7209
mp 521 7047 7210
intro 7211
intro 7212
intro 7213
gen 7214
gen 7215
gen 7216
gen 7217
mp 530 6893 7218
intro 7219
+ 0 469
= 468 7221
imp 7222 89
all 7223
imp 7224 89
imp 7225 89
all 7226
imp 7227 89
+ 17 5678
= 7229 418
imp 7230 89
all 7231
imp 7232 89
spec 7226 0 1197
+ 5 4353
= 7235 6895
spec 7231 1 1197
= 7229 1
+ 0 158
= 1 7239
= 7239 1
+ 0 1695
spec 3 1695 1197
= 7239 2
refl 6895
law 7245
subst 7244 70 1695 3222 7246
subst 7241 7242 1695 7243 7247
subst 7240 6895 1695 7248 7246
subst 4346 1695 6895 7249 3222
subst 610 70 6895 7250 4362
+ 5 0
add0 5
law 7253
= 7229 25
refl 7235
law 7256
subst 7255 4353 0 4355 7257
subst 7238 7252 5 7254 7258
subst 7238 5 6895 7251 7259
mp 7236 7237 7260
intro 7261
mp 7233 7234 7262
intro 7263
mp 7228 1197 7264
intro 7265
gen 7266
mp 428 1197 7267
intro 7268
dne 7269
intro 7270
gen 7271
gen 7272
mp 503 7220 7273
intro 7274
+ 122 1097
= 5517 7276
imp 7277 89
all 7278
imp 7279 89
imp 7280 89
all 7281
imp 7282 89
+ 137 1288
= 5528 7284
imp 7285 89
all 7286
imp 7287 89
imp 7288 89
all 7289
imp 7290 89
+ 725 2449
+ 433 1459
= 7292 7293
imp 7294 89
all 7295
imp 7296 89
imp 7297 89
all 7298
imp 7299 89
* 1021 536
+ 433 7301
= 7302 7284
imp 7303 89
all 7304
imp 7305 89
spec 7298 69 1197
* 725 69
+ 137 7308
+ 122 2820
= 7309 7310
spec 7304 70 1197
= 7302 1
* 1825 5
+ 137 7314
* 3455 17
+ 433 7316
= 7317 1
+ 433 1825
= 7319 1
= 5517 1
+ 122 2819
* 3455 5
+ 137 7323
= 7324 1
+ 1807 122
* 1021 158
+ 137 7327
= 1 7328
= 7328 1
+ 122 1807
spec 4099 1807 4100
= 7328 138
= 7327 1
* 725 1695
* 1021 933
= 7336 1
* 1 1825
* 5 3455
= 7339 59
* 1 1021
= 1288 7341
spec 66 725 1197
spec 7342 17 7343
refl 7338
law 7345
subst 7340 1825 1773 7344 7346
* 1309 17
* 5 1021
* 7349 1
* 5 1288
= 7350 7351
spec 85 725 1688
spec 7352 17 7353
* 1097 17
* 1481 122
= 7356 2813
spec 7342 1 7343
refl 7355
law 7359
subst 7357 1097 1309 7358 7360
= 1 7356
* 2449 1
* 1019 59
= 7363 7364
all 7365
spec 86 725 1197
spec 7366 1 7367
spec 1847 17 7368
subst 7362 7355 7335 7369 7360
subst 7337 7355 7348 7361 7370
subst 7337 7348 7338 7354 7371
subst 7337 7338 1807 7347 7372
= 7327 1288
refl 2820
law 7375
subst 7374 70 1695 3222 7376
subst 7334 7335 1807 7373 7377
refl 7310
law 7379
subst 7333 2820 1807 7378 7380
subst 7330 7331 7326 7332 7381
subst 7329 7310 7326 7382 7380
= 7324 138
= 7323 1
* 122 1021
* 7386 5
= 7387 1
* 17 1309
* 122 7349
= 7390 1
* 1695 725
spec 5078 725 5079
* 70 725
* 158 1021
= 7395 7341
refl 7394
law 7397
subst 7396 70 1695 3222 7398
= 1 7395
spec 1705 725 5087
subst 7400 7394 7389 7401 7398
subst 7391 7394 7392 7399 7402
subst 7391 7392 1807 7393 7403
* 122 1481
= 7405 316
refl 2807
law 7407
subst 7406 1097 1309 7358 7408
* 7386 1
* 122 1288
= 7410 7411
spec 1938 725 1939
spec 7412 1 7413
subst 7388 2807 7389 7409 7414
subst 7388 7389 1807 7404 7415
= 7323 64
refl 2819
law 7418
subst 7417 1825 1773 7344 7419
subst 7385 2806 1807 7416 7420
refl 7322
law 7422
subst 7384 2819 1807 7421 7423
subst 7325 7331 7326 7332 7424
subst 7325 7326 7310 7383 7425
+ 137 64
= 5517 7427
= 1 3455
refl 1825
law 7430
subst 7429 1825 433 1197 7431
refl 437
law 7433
subst 7428 433 1825 7432 7434
subst 7321 7322 7310 7426 7435
subst 7320 437 7310 7436 1197
+ 433 1695
= 7317 7438
refl 7315
law 7440
subst 7439 1825 433 1197 7441
subst 7318 435 7310 7437 7442
+ 1774 137
= 1 7317
+ 137 1774
= 4310 6315
spec 15 137 1197
spec 7447 1774 7448
= 7317 4310
= 7316 1
* 1773 5
* 7386 17
= 7453 1
* 17 1582
* 122 3614
= 7456 1
* 926 725
= 3551 5092
spec 1706 17 1707
spec 7459 725 7460
* 69 725
* 536 1021
= 7463 7341
refl 7462
law 7465
subst 7464 69 926 3047 7466
= 1 7463
= 702 5039
spec 1938 5 1939
spec 7469 725 7470
subst 7468 7462 7455 7471 7466
subst 7457 7462 7458 7467 7472
subst 7457 7458 1774 7461 7473
* 17 1375
* 1021 17
* 122 7476
= 7477 316
spec 7342 5 7343
refl 7475
law 7480
subst 7478 1375 1582 7479 7481
spec 7412 5 7413
subst 7454 7475 7455 7482 7483
subst 7454 7455 1774 7474 7484
= 7316 1695
refl 7314
law 7487
subst 7486 1825 1773 7344 7488
subst 7451 7452 1774 7485 7489
subst 7450 7314 1774 7490 7441
subst 7318 7446 7444 7449 7491
subst 7445 7315 7444 7492 7441
= 7302 4310
= 7301 1
* 1021 749
= 7496 1
* 17 3455
= 7498 70
refl 1826
law 7500
subst 7499 1825 1773 7344 7501
* 1582 17
* 3614 1
* 17 1288
= 7504 7505
spec 1706 725 1707
spec 7506 17 7507
* 7476 122
= 7509 2813
refl 1839
law 7511
subst 7510 1375 1582 7479 7512
= 1 7509
* 7476 1
* 1021 70
= 7515 7516
spec 7366 5 7367
spec 7517 17 7518
subst 7514 1839 1820 7519 7512
subst 7497 1839 7503 7513 7520
subst 7497 7503 1826 7508 7521
subst 7497 1826 1774 7502 7522
= 7301 1288
refl 7308
law 7525
subst 7524 69 926 3047 7526
subst 7495 1820 1774 7523 7527
refl 7309
law 7529
subst 7494 7308 1774 7528 7530
subst 7313 7446 7444 7449 7531
subst 7313 7444 7315 7493 7532
subst 7313 7315 7310 7443 7533
mp 7311 7312 7534
intro 7535
mp 7306 7307 7536
intro 7537
mp 7300 1197 7538
intro 7539
gen 7540
mp 440 1197 7541
intro 7542
dne 7543
mp 7291 1197 7544
intro 7545
gen 7546
mp 443 1197 7547
intro 7548
dne 7549
mp 7283 1197 7550
intro 7551
gen 7552
mp 493 1197 7553
intro 7554
dne 7555
intro 7556
intro 7557
gen 7558
gen 7559
gen 7560
gen 7561
mp 500 7275 7562
intro 7563
spec 5523 1 1197
= 470 468
spec 5511 5 1197
+ 137 1018
= 1 7568
refl 468
law 7570
subst 7569 468 470 1197 7571
mp 7566 7567 7572
intro 7573
mp 5513 7565 7574
intro 7575
mp 5525 1197 7576
intro 7577
gen 7578
mp 473 1197 7579
intro 7580
dne 7581
mp 5516 1197 7582
intro 7583
gen 7584
mp 476 1197 7585
intro 7586
dne 7587
intro 7588
gen 7589
gen 7590
gen 7591
mp 490 7564 7592
intro 7593
= 6989 7276
imp 7595 89
all 7596
imp 7597 89
imp 7598 89
all 7599
imp 7600 89
= 7166 7284
imp 7602 89
all 7603
imp 7604 89
imp 7605 89
all 7606
imp 7607 89
+ 1021 2449
= 7609 7293
imp 7610 89
all 7611
imp 7612 89
imp 7613 89
all 7614
imp 7615 89
* 1016 5
+ 1019 7617
* 1016 1
+ 725 7619
= 7618 7620
imp 7621 89
all 7622
imp 7623 89
imp 7624 89
all 7625
imp 7626 89
* 1019 143
+ 1021 7628
= 7629 7293
imp 7630 89
all 7631
imp 7632 89
spec 7625 145 1197
* 1021 145
+ 725 7635
* 1021 25
+ 137 7637
= 7636 7638
spec 7631 25 1197
= 7629 1
+ 725 3455
+ 7642 1481
+ 1021 1234
+ 7644 2421
= 7645 1
+ 433 7476
+ 7647 1481
+ 725 6011
+ 7649 2421
= 7650 1
+ 5528 7476
+ 725 2421
+ 7653 6011
= 7654 1
+ 7284 7476
+ 433 2449
+ 7657 6011
= 7658 1
+ 3614 137
+ 7341 7660
* 1019 145
+ 433 7662
= 1 7663
= 7663 1
+ 7341 3614
+ 137 7666
* 5 1019
* 122 1019
+ 7668 7669
+ 433 7670
= 7671 1
+ 137 3614
+ 7341 7673
+ 433 7669
+ 7668 7675
+ 7668 1
= 7676 7677
spec 7447 3614 7448
refl 7674
law 7680
subst 7678 7673 7660 7679 7681
+ 433 7677
+ 7668 4310
= 7683 7684
+ 725 8
+ 5 6188
= 7686 7687
all 7688
spec 34 137 1197
spec 7689 7341 7690
spec 7685 3614 7691
subst 7672 7674 7661 7682 7692
= 7663 4310
= 7662 1
* 1021 42
+ 5 122
* 1019 7697
= 7698 1
+ 1288 7476
+ 2449 6011
= 7701 1
+ 7341 7476
+ 7668 6011
= 7704 7677
* 1 1019
= 1459 7706
spec 66 1021 1197
spec 7707 17 7708
refl 7703
law 7710
subst 7705 7476 3614 7709 7711
+ 1 6011
= 7701 7713
spec 7707 1 7708
refl 7700
law 7716
subst 7714 1288 7341 7715 7717
subst 7702 7703 7666 7712 7718
* 1019 8
+ 2449 1459
= 7720 7721
* 1016 8
+ 7617 7619
= 7723 7724
all 7725
spec 74 1021 1197
spec 7726 1 7727
spec 7722 17 7728
subst 7699 7700 7666 7719 7729
= 7662 1459
+ 1 122
= 123 7732
spec 15 17 1197
spec 7733 1 7734
refl 7637
law 7736
subst 7731 25 42 7735 7737
subst 7695 7696 7666 7730 7738
refl 7638
law 7740
subst 7694 7637 7666 7739 7741
subst 7665 7667 7661 7693 7742
subst 7664 7638 7661 7743 7741
+ 7341 137
+ 7745 3614
+ 7668 433
+ 7747 7669
= 7748 1
+ 7747 1
= 7750 7684
+ 3662 5
+ 7752 1
+ 3662 8
= 7753 7754
all 7755
spec 23 7341 1197
spec 7756 137 7757
spec 7751 3614 7758
subst 7749 7674 7661 7682 7759
+ 7745 7476
+ 7747 6011
= 7762 7750
refl 7761
law 7764
subst 7763 7476 3614 7709 7765
= 7658 7713
= 7657 1
+ 137 7341
spec 7447 7341 7448
= 7657 4310
refl 7284
law 7772
subst 7771 1288 7341 7715 7773
subst 7768 7769 7745 7770 7774
refl 7656
law 7776
subst 7767 7284 7745 7775 7777
subst 7659 7761 7746 7766 7778
subst 7659 7746 7661 7760 7779
subst 7659 7661 7638 7744 7780
= 7654 7713
refl 7652
law 7783
subst 7782 5528 7284 1197 7784
subst 7655 7656 7638 7781 7785
+ 3614 433
+ 7349 7787
= 1 7654
+ 7349 433
+ 7790 3614
+ 3644 725
+ 7792 7669
= 7793 1
+ 433 3614
+ 7349 7795
+ 725 7669
+ 3644 7797
+ 3644 1
= 7798 7799
+ 1 725
= 6188 7801
spec 15 433 1197
spec 7802 3614 7803
refl 7796
law 7805
subst 7800 7795 7787 7804 7806
+ 7792 1
+ 3644 6188
= 7808 7809
* 122 1016
+ 7811 5
+ 7812 1
+ 7811 8
= 7813 7814
all 7815
spec 23 7349 1197
spec 7816 433 7817
spec 7810 3614 7818
subst 7794 7796 7788 7807 7819
+ 7790 7476
+ 7792 6011
= 7822 7808
refl 7821
law 7824
subst 7823 7476 3614 7709 7825
= 7653 1
+ 433 7349
spec 7802 7349 7803
= 7653 6188
spec 7707 5 7708
refl 5528
law 7832
subst 7830 1481 7349 7831 7833
subst 7827 7828 7790 7829 7834
subst 7782 5528 7790 7835 7784
subst 7655 7821 7791 7826 7836
subst 7655 7791 7788 7820 7837
subst 7789 7652 7788 7838 7784
+ 7787 7349
+ 7669 725
+ 7841 3644
= 7842 1
+ 3614 7790
+ 7669 7799
+ 7669 1
+ 3644 7846
= 7845 7847
* 137 1016
+ 7849 8
+ 7849 1
+ 5 7851
= 7850 7852
all 7853
spec 34 3614 1197
spec 7854 7349 7855
spec 7848 433 7856
+ 3614 7828
+ 725 3644
+ 7669 7859
= 7860 7846
refl 7858
law 7862
subst 7861 7828 7790 7829 7863
+ 7841 1
+ 7669 6188
= 7865 7866
+ 7849 5
+ 7868 1
= 7869 7850
all 7870
spec 23 3614 1197
spec 7871 433 7872
spec 7867 7349 7873
subst 7843 7858 7844 7864 7874
subst 7843 7844 7788 7857 7875
+ 7787 1481
+ 7841 2421
= 7878 7865
refl 7877
law 7880
subst 7879 1481 7349 7831 7881
+ 1 2421
= 7650 7883
= 7649 1
= 7649 6188
refl 7647
law 7887
subst 7886 7476 3614 7709 7888
subst 7885 7795 7787 7804 7889
refl 7648
law 7891
subst 7884 7647 7787 7890 7892
subst 7651 7877 7840 7882 7893
subst 7651 7840 7788 7876 7894
subst 7651 7788 7652 7839 7895
subst 7651 7652 7638 7786 7896
= 7645 7883
refl 7643
law 7899
subst 7898 7642 7647 1197 7900
subst 7646 7648 7638 7897 7901
+ 7386 725
+ 7349 7903
= 1 7645
+ 7903 7349
* 137 1019
+ 7907 1021
+ 7908 3644
= 7909 1
+ 7349 725
+ 7386 7911
+ 7907 7799
+ 7907 1
+ 3644 7914
= 7913 7915
* 433 1016
+ 7917 8
+ 7917 1
+ 5 7919
= 7918 7920
all 7921
spec 34 7386 1197
spec 7922 7349 7923
spec 7916 725 7924
+ 725 7349
+ 7386 7926
+ 1021 3644
+ 7907 7928
= 7929 7914
+ 1021 1
+ 1 1021
= 7931 7932
spec 15 725 1197
spec 7933 7349 7934
refl 7927
law 7936
subst 7930 7926 7911 7935 7937
+ 7908 1
+ 7907 7931
= 7939 7940
+ 7917 5
+ 7942 1
= 7943 7918
all 7944
spec 23 7386 1197
spec 7945 725 7946
spec 7941 7349 7947
subst 7910 7927 7912 7938 7948
subst 7910 7912 7904 7925 7949
+ 7903 1481
+ 7908 2421
= 7952 7939
refl 7951
law 7954
subst 7953 1481 7349 7831 7955
= 7644 1
+ 725 7386
spec 7933 7386 7934
= 7644 7931
spec 7707 122 7708
refl 7642
law 7962
subst 7960 3455 7386 7961 7963
subst 7957 7958 7903 7959 7964
subst 7898 7642 7903 7965 7900
subst 7646 7951 7906 7956 7966
subst 7646 7906 7904 7950 7967
subst 7905 7643 7904 7968 7900
+ 7349 7386
+ 725 7970
+ 3644 7907
+ 1021 7972
= 7973 1
+ 7349 7958
+ 1021 7907
+ 3644 7976
= 7977 7799
refl 7975
law 7979
subst 7978 7958 7903 7959 7980
+ 1021 7799
+ 3644 7931
= 7982 7983
+ 1019 8
+ 1019 1
+ 5 7986
= 7985 7987
all 7988
spec 34 725 1197
spec 7989 7349 7990
spec 7984 7386 7991
subst 7974 7975 7904 7981 7992
= 7629 7931
= 7628 1
* 1021 7697
+ 17 137
* 1019 7997
= 7998 1
+ 1481 3455
+ 2421 1234
= 8001 1
+ 7349 3455
+ 3644 1234
= 8004 7799
refl 8003
law 8006
subst 8005 3455 7386 7961 8007
+ 1 1234
= 8001 8009
refl 8000
law 8011
subst 8010 1481 7349 7831 8012
subst 8002 8003 7970 8008 8013
* 1019 25
+ 2421 1459
= 8015 8016
spec 7726 5 7727
spec 8017 122 8018
subst 7999 8000 7970 8014 8019
= 7628 1459
spec 4099 5 4100
refl 7635
law 8023
subst 8021 145 7697 8022 8024
subst 7995 7996 7970 8020 8025
refl 7636
law 8027
subst 7994 7635 7970 8026 8028
subst 7641 7971 7904 7993 8029
subst 7641 7904 7643 7969 8030
subst 7641 7643 7638 7902 8031
mp 7639 7640 8032
intro 8033
mp 7633 7634 8034
intro 8035
mp 7627 1197 8036
intro 8037
gen 8038
mp 7287 1197 8039
intro 8040
dne 8041
mp 7616 1197 8042
intro 8043
gen 8044
mp 7290 1197 8045
intro 8046
dne 8047
mp 7608 1197 8048
intro 8049
gen 8050
mp 440 1197 8051
intro 8052
dne 8053
mp 7601 1197 8054
intro 8055
gen 8056
mp 443 1197 8057
intro 8058
dne 8059
intro 8060
intro 8061
gen 8062
gen 8063
gen 8064
gen 8065
mp 466 7594 8066
intro 8067
+ 122 156
= 469 8069
imp 8070 89
all 8071
imp 8072 89
= 469 156
imp 8074 89
all 8075
imp 8076 89
+ 137 5
= 436 8078
imp 8079 89
all 8080
imp 8081 89
imp 8082 3698
imp 3071 8083
= 1097 18
imp 8085 89
all 8086
imp 8087 89
= 1097 17
imp 8089 89
all 8090
imp 8091 89
imp 8088 8092
imp 3081 8093
all 8094
spec 415 122 1197
spec 8095 17 8096
spec 8084 158 8097
= 158 158
spec 8075 5 1197
refl 158
law 8101
mp 8099 8100 8102
intro 8103
mp 8077 8098 8104
= 316 417
spec 8071 1 1197
= 1 8069
refl 417
law 8109
subst 8108 417 418 1197 8110
+ 0 467
= 1 8112
= 8112 1
+ 0 2813
spec 3 2813 1197
= 8112 2
refl 418
law 8118
subst 8117 316 2813 2875 8119
subst 8114 8115 2813 8116 8120
subst 8113 418 2813 8121 8119
subst 2623 2813 418 8122 2875
subst 2623 418 417 8111 8123
mp 8106 8107 8124
intro 8125
mp 8073 8105 8126
mp 494 1197 8127
intro 8128
gen 8129
mp 421 1197 8130
intro 8131
dne 8132
mp 398 1197 8133
intro 8134
gen 8135
mp 424 1197 8136
intro 8137
dne 8138
intro 8139
gen 8140
gen 8141
mp 432 8068 8142
intro 8143
+ 5 17
= 316 8145
imp 8146 89
all 8147
imp 8148 89
= 469 18
imp 8150 89
all 8151
imp 8152 89
imp 8153 885
imp 5124 8154
= 436 18
imp 8156 89
all 8157
imp 8158 89
imp 8159 3071
imp 4798 8160
all 8161
spec 410 17 1197
spec 8162 1 8163
spec 8155 5 8164
mp 406 8165 1197
spec 5805 1 5806
subst 885 8 13 8167 1197
mp 8149 8166 8168
intro 8169
intro 8170
gen 8171
gen 8172
gen 8173
mp 416 8144 8174
intro 8175
+ 122 17
= 469 8177
imp 8178 89
all 8179
+ 137 122
+ 8181 1
= 8182 137
imp 8183 89
all 8184
imp 8185 89
spec 102 137 1197
subst 3081 0 17 6875 8187
intro 8188
= 123 0
imp 8190 89
all 8191
imp 8192 89
spec 244 17 1197
+ 122 137
+ 8195 1
+ 0 137
= 8196 8197
imp 8198 89
all 8199
imp 8200 89
+ 8078 1
+ 0 5
= 8202 8203
imp 8204 89
all 8205
imp 8206 89
= 138 0
imp 8208 89
all 8209
imp 8210 89
imp 8207 8211
+ 433 5
+ 8213 1
= 8214 18
imp 8215 89
all 8216
imp 8217 89
imp 8218 4314
all 8219
spec 176 17 1197
spec 8220 0 8221
spec 8212 122 8222
= 8182 8197
imp 8224 89
all 8225
imp 8226 89
= 8196 8181
imp 8228 89
all 8229
imp 8230 89
+ 137 433
+ 8232 1
+ 433 137
= 8233 8234
imp 8235 89
all 8236
imp 8237 89
+ 8234 1
= 8239 5
imp 8240 89
all 8241
imp 8242 89
= 8233 5
imp 8244 89
all 8245
imp 8246 89
imp 8243 8247
imp 8238 8248
+ 0 122
+ 433 725
+ 8251 1
= 8252 17
imp 8253 89
all 8254
imp 8255 89
= 8252 5
imp 8257 89
all 8258
imp 8259 89
imp 118 8260
imp 8256 8261
all 8262
+ 17 122
spec 135 8264 1197
spec 8263 8177 8265
spec 8249 8250 8266
= 8264 8177
= 8195 1
imp 8269 8247
spec 120 8264 1197
spec 8270 8177 8271
= 1 8181
spec 4099 17 4100
refl 8177
law 8275
subst 8273 8177 8264 8274 8276
mp 8268 8272 8277
mp 8231 8267 8278
= 138 8197
imp 8280 89
all 8281
imp 8282 89
= 8239 433
imp 8284 89
all 8285
imp 8286 89
imp 4318 8243
imp 8287 8288
+ 725 433
+ 8290 1
= 8291 17
imp 8292 89
all 8293
imp 8294 89
= 8291 5
imp 8296 89
all 8297
imp 8298 89
imp 118 8299
imp 8295 8300
all 8301
spec 135 8177 1197
spec 8302 122 8303
spec 8289 8250 8304
mp 8186 8305 1197
= 122 8250
imp 2347 4318
spec 120 122 1197
spec 8308 8250 8309
= 1 8197
spec 3 122 1197
refl 8250
law 8313
subst 8311 8250 122 8312 8314
mp 8307 8310 8315
mp 8283 8306 8316
mp 8227 8279 8317
mp 8201 8223 8318
mp 8193 8194 8319
mp 309 8189 8320
intro 8321
= 5952 137
imp 8323 89
all 8324
imp 8325 89
= 8182 434
imp 8327 89
all 8328
imp 8329 89
= 8239 1825
imp 8331 89
all 8332
imp 8333 89
+ 1825 1
= 8335 5
imp 8336 89
all 8337
imp 8338 89
imp 8339 8243
imp 8334 8340
spec 8302 469 8303
spec 8341 122 8342
= 8177 469
= 8181 1
imp 8345 8243
spec 120 8177 1197
spec 8346 469 8347
= 1 434
refl 469
law 8350
subst 8349 469 8177 1197 8351
mp 8344 8348 8352
mp 8330 8343 8353
= 4445 137
imp 8355 89
all 8356
imp 8357 89
= 5952 1018
imp 8359 89
all 8360
imp 8361 89
= 8335 1982
imp 8363 89
all 8364
imp 8365 89
+ 1982 1
= 8367 5
imp 8368 89
all 8369
imp 8370 89
imp 8371 8339
imp 8366 8372
+ 3455 1
= 8374 17
imp 8375 89
all 8376
imp 8377 89
= 8374 5
imp 8379 89
all 8380
imp 8381 89
imp 118 8382
imp 8378 8383
all 8384
spec 135 469 1197
spec 8385 467 8386
spec 8373 122 8387
= 4310 433
imp 8389 89
all 8390
imp 8391 89
= 6188 725
imp 8393 89
all 8394
imp 8395 89
= 8335 1375
imp 8397 89
all 8398
imp 8399 89
imp 118 8400
imp 8396 8401
= 7931 1021
imp 8403 89
all 8404
imp 8405 89
+ 7476 1
= 8407 1481
imp 8408 89
all 8409
imp 8410 89
imp 118 8411
imp 8406 8412
all 8413
= 7986 122
imp 8415 89
all 8416
imp 8417 89
+ 2421 1
= 8419 158
imp 8420 89
all 8421
imp 8422 89
imp 118 8423
imp 8418 8424
all 8425
all 8426
spec 167 137 1197
spec 8427 137 8428
spec 8414 1 8429
spec 8402 5 8430
spec 107 137 1197
mp 8392 8431 8432
mp 214 8433 6754
mp 8362 8388 8434
= 467 122
= 1018 1
imp 8437 8371
spec 120 467 1197
spec 8438 122 8439
mp 8436 8440 1197
mp 8358 8435 8441
mp 8326 8354 8442
mp 8186 8322 8443
mp 5128 1197 8444
intro 8445
= 1097 137
imp 8447 89
all 8448
imp 8449 89
spec 8448 1 1197
= 5509 8181
+ 1 1375
= 8453 4098
= 1375 137
imp 8454 8455
+ 1 7476
= 8457 13
= 7476 5
imp 8458 8459
all 8460
spec 46 436 1197
spec 8461 122 8462
spec 8456 137 8463
= 6989 1
+ 1018 436
+ 1982 1375
= 8467 1
* 433 25
* 725 145
= 8470 1
= 8470 1097
refl 8469
law 8473
subst 8472 25 5 1197 8474
subst 8471 434 8181 1197 8475
= 1 8470
* 725 123
+ 1982 1097
= 8478 8479
* 1021 8
+ 1481 1288
= 8481 8482
all 8483
spec 74 433 1197
spec 8484 17 8485
spec 8480 1 8486
subst 8477 8469 8466 8487 8474
subst 8468 8469 8181 8476 8488
= 6989 8453
= 1 1982
refl 1018
law 8492
subst 8491 1018 137 1197 8493
refl 5509
law 8495
subst 8490 137 1018 8494 8496
subst 8465 8466 8181 8489 8497
mp 8452 8464 8498
mp 5125 8451 8499
intro 8500
mp 8450 1197 8501
intro 8502
gen 8503
mp 117 1197 8504
intro 8505
dne 8506
mp 5128 1197 8507
intro 8508
mp 210 8446 8509
intro 8510
dne 8511
mp 5128 1197 8512
intro 8513
gen 8514
mp 8180 1197 8515
intro 8516
dne 8517
mp 5124 1197 8518
intro 8519
gen 8520
mp 397 1197 8521
intro 8522
dne 8523
intro 8524
intro 8525
gen 8526
gen 8527
gen 8528
mp 411 8176 8529
intro 8530
mp 378 1197 1197
intro 8532
intro 8533
mp 380 1197 8534
intro 8535
dne 8536
mp 249 1197 1197
intro 8538
intro 8539
mp 377 8537 8540
intro 8541
dne 8542
mp 249 1197 8543
mp 380 1197 7040
intro 8545
dne 8546
mp 368 1197 8547
mp 919 1197 1197
intro 8549
intro 8550
mp 921 3574 8551
intro 8552
dne 8553
spec 918 1 8554
mp 372 8555 1197
mp 368 8556 1197
intro 8557
intro 8558
gen 8559
mp 384 8548 8560
intro 8561
mp 387 8544 8562
intro 8563
intro 8564
gen 8565
gen 8566
gen 8567
mp 394 8531 8568
intro 8569
+ 17 51
+ 8571 1
+ 5 51
= 8572 8573
imp 8574 89
all 8575
imp 8576 89
= 8202 18
imp 8578 89
all 8579
imp 8580 89
imp 8581 4402
all 8582
spec 176 5 1197
spec 8583 1 8584
spec 174 51 8585
= 179 8573
imp 8587 89
all 8588
imp 8589 89
= 8572 178
imp 8591 89
all 8592
imp 8593 89
+ 4097 1
= 8595 272
imp 8596 89
all 8597
imp 8598 89
= 8595 5
imp 8600 89
all 8601
imp 8602 89
imp 3235 8603
imp 8599 8604
+ 4102 1
= 8606 17
imp 8607 89
all 8608
imp 8609 89
= 8606 5
imp 8611 89
all 8612
imp 8613 89
imp 118 8614
imp 8610 8615
all 8616
spec 135 8573 1197
spec 8617 6 8618
spec 8605 3924 8619
= 8573 6
= 8571 1
imp 8622 8603
spec 120 8573 1197
spec 8623 6 8624
= 1 178
= 178 1
spec 5805 51 5806
= 1 8571
s 7252
+ 17 0
s 8631
= 8632 203
refl 8630
law 8634
subst 8633 7252 5 7254 8635
addS 5 0
law 8637
subst 8622 8630 6 8636 8638
refl 8573
law 8640
subst 8629 8573 6 8639 8641
subst 8627 8573 4086 8628 8642
refl 6
law 8644
subst 8626 6 4086 8643 8645
subst 8622 4086 6 8646 8628
mp 8621 8625 8647
mp 8594 8620 8648
= 7 8573
imp 8650 89
all 8651
imp 8652 89
imp 196 3235
imp 6205 8654
= 568 17
imp 8656 89
all 8657
imp 8658 89
imp 118 6148
imp 8659 8660
all 8661
spec 135 6 1197
spec 8662 203 8663
spec 8655 3924 8664
mp 183 8665 1197
= 203 3924
= 6 1
imp 8668 196
spec 120 203 1197
spec 8669 3924 8670
= 1 8573
spec 15 1 1197
spec 14 51 8673
refl 3924
law 8675
subst 8672 3924 260 8674 8676
= 8573 1
+ 1 0
s 8679
= 8630 203
add0 1
law 8682
refl 8680
law 8684
subst 8681 8679 1 8683 8685
addS 1 0
law 8687
subst 8678 8680 203 8686 8688
subst 8672 3924 203 8689 8676
subst 8668 3924 260 8674 8690
subst 8668 260 3924 8677 8691
mp 8667 8671 8692
mp 8653 8666 8693
mp 8590 8649 8694
mp 8577 8586 8695
intro 8696
gen 8697
gen 8698
mp 364 8570 8699
intro 8700
imp 328 89
all 8702
imp 8703 89
imp 5726 89
all 8705
imp 8706 89
spec 8705 1 1197
imp 541 5726
imp 608 5757
all 8710
imp 5853 5784
all 8712
all 8713
spec 332 122 1197
spec 8714 17 8715
spec 8711 5 8716
spec 8709 1 8717
mp 299 8718 1197
mp 328 8708 8719
intro 8720
mp 8707 1197 8721
intro 8722
gen 8723
mp 301 1197 8724
intro 8725
dne 8726
mp 8704 1197 8727
intro 8728
gen 8729
mp 304 6780 8730
intro 8731
dne 8732
mp 359 1197 8733
intro 8734
= 5 5
imp 201 8736
+ 59 17
= 8738 17
imp 8739 89
all 8740
imp 8741 89
imp 8742 89
imp 196 8743
imp 8744 89
imp 264 8745
imp 8746 89
imp 8737 8747
imp 8748 89
spec 357 5 1197
intro 4234
mp 8737 1197 8751
mp 8746 8752 6844
intro 8753
mp 8749 8750 8754
intro 8755
mp 359 1197 8756
intro 8757
mp 202 8735 8758
intro 8759
dne 8760
gen 8761
gen 8762
mp 361 8701 8763
intro 8764
mp 311 1197 6879
mp 294 1197 6872
spec 319 5 1197
mp 298 1197 5868
intro 8769
dne 8770
mp 296 8768 8771
intro 8772
mp 321 8767 8773
intro 8774
intro 8775
mp 325 8766 8776
intro 8777
intro 8778
gen 8779
gen 8780
gen 8781
gen 8782
mp 333 8765 8783
intro 8784
spec 265 1 1197
mp 264 8786 1197
imp 5639 89
all 8788
imp 8789 89
imp 5652 89
all 8791
imp 8792 89
subst 335 5 203 1197 4234
= 7 178
imp 8795 89
all 8796
imp 8797 89
+ 6221 5
= 8799 137
imp 8800 89
all 8801
imp 8802 89
imp 8803 89
imp 8798 8804
imp 8805 89
imp 8806 89
all 8807
spec 289 1 1197
spec 288 17 8809
+ 3880 1
= 8811 433
imp 8812 89
imp 5282 8813
imp 8814 89
imp 8815 89
all 8816
imp 8817 89
imp 8818 89
all 8819
imp 8820 89
= 7 569
imp 8822 89
all 8823
imp 8824 89
+ 574 1
= 8826 725
imp 8827 89
imp 8825 8828
imp 8829 89
imp 8830 89
all 8831
imp 8832 89
imp 8833 89
all 8834
imp 8835 89
spec 8834 1 1197
= 179 272
imp 8838 89
all 8839
imp 8840 89
imp 8841 8801
imp 8842 89
spec 8816 5 1197
mp 8841 1197 1197
mp 8800 8845 1197
intro 8846
mp 8843 8844 8847
intro 8848
mp 8818 8837 8849
intro 8850
mp 8836 1197 8851
intro 8852
gen 8853
mp 8802 1197 8854
intro 8855
dne 8856
intro 8857
mp 8803 1197 1197
intro 8859
intro 8860
mp 8805 1197 8861
intro 8862
dne 8863
mp 8803 8858 8864
intro 8865
mp 8798 1197 1197
intro 8867
intro 8868
mp 8805 1197 8869
intro 8870
dne 8871
mp 8798 8866 8872
intro 8873
mp 8806 8874 1197
mp 8821 1197 8875
intro 8876
gen 8877
mp 8808 8810 8878
intro 8879
dne 8880
subst 8793 203 5 8794 8881
mp 8790 1197 8882
intro 8883
gen 8884
mp 206 8787 8885
intro 8886
dne 8887
intro 8888
gen 8889
gen 8890
mp 308 8785 8891
intro 8892
= 278 178
imp 8894 89
all 8895
imp 8896 89
imp 8897 89
imp 276 8898
imp 8899 89
imp 8900 89
all 8901
imp 8902 89
imp 288 8903
all 8904
= 8799 0
imp 8906 89
all 8907
imp 8908 89
imp 8909 89
imp 8798 8910
imp 8911 89
imp 8912 89
all 8913
imp 8914 89
ind 288
+ 58 0
= 8917 0
imp 8918 89
all 8919
imp 8920 89
imp 8921 89
imp 270 8922
imp 8923 89
spec 8913 0 1197
spec 270 1 1197
mp 270 1197 8926
* 203 0
+ 8928 0
= 8929 0
spec 8919 0 1197
* 6 0
+ 8932 0
= 8933 1
mul0 203
law 8935
add0 8928
law 8937
subst 8934 8928 0 8936 8938
mp 8930 8931 8939
intro 8940
mp 8921 8927 8941
intro 8942
mp 8924 8925 8943
intro 8944
mp 8915 8916 8945
+ 577 5
= 8947 272
imp 8948 89
all 8949
imp 8950 89
imp 8951 89
imp 5282 8952
imp 8953 89
imp 8954 89
all 8955
imp 8956 89
mp 282 1197 1197
intro 8958
intro 8959
mp 284 1197 8960
intro 8961
dne 8962
* 569 1
+ 8964 5
= 8965 567
imp 8966 89
all 8967
imp 8968 89
imp 8969 89
imp 8825 8970
imp 8971 89
imp 8972 89
all 8973
imp 8974 89
= 6 272
imp 8976 89
s 178
+ 8978 1
= 8979 567
imp 8980 89
all 8981
imp 8982 89
+ 577 178
= 8984 272
imp 8985 89
all 8986
imp 8987 89
imp 8988 89
imp 8983 8989
imp 8990 89
spec 8973 6 1197
= 179 567
imp 8993 89
all 8994
imp 8995 89
imp 8627 89
s 272
+ 8998 1
= 8999 5
imp 9000 89
all 9001
imp 9002 89
imp 8997 9003
imp 3235 9004
spec 220 6 1197
spec 9005 272 9006
mp 8996 9007 1197
mp 8977 9008 1197
mp 8983 1197 9009
+ 277 6
= 9011 178
spec 8986 1 1197
+ 574 178
= 9014 1
s 278
+ 574 17
s 9017
= 9018 203
refl 9016
law 9020
subst 9019 278 17 1197 9021
addS 277 5
law 9023
subst 9015 9016 178 9022 9024
mp 9012 9013 9025
intro 9026
mp 8988 9010 9027
intro 9028
mp 8991 8992 9029
intro 9030
mp 8975 1197 9031
intro 9032
+ 577 0
= 9034 272
imp 9035 89
all 9036
imp 9037 89
imp 9038 89
imp 6144 9039
imp 9040 89
spec 8973 0 1197
spec 270 122 1197
mp 6144 1197 9043
* 272 203
+ 9045 0
= 9046 178
spec 9036 203 1197
+ 6643 0
= 9049 1
+ 277 272
= 6487 1
+ 64 1
+ 64 178
= 9053 9054
= 1 567
subst 8626 6 272 1197 8645
refl 272
law 9058
subst 9056 272 6 9057 9059
+ 58 6
refl 9061
law 9062
subst 9055 6 272 9060 9063
subst 9052 9011 178 9025 9064
mulS 272 1
law 9066
add0 9045
law 9068
subst 9050 9045 9051 9067 9069
subst 9050 9051 178 9065 9070
mp 9047 9048 9071
intro 9072
mp 9038 9044 9073
intro 9074
mp 9041 9042 9075
intro 9076
mp 8975 1197 9077
intro 9078
mp 8977 9033 9079
intro 9080
dne 9081
mp 8975 1197 9082
intro 9083
gen 9084
mp 281 8963 9085
intro 9086
dne 9087
intro 9088
mp 276 1197 1197
intro 9090
intro 9091
mp 284 1197 9092
intro 9093
dne 9094
mp 276 9089 9095
mp 8957 1197 9096
intro 9097
gen 9098
mp 287 1197 9099
intro 9100
dne 9101
intro 9102
gen 9103
mp 8905 8946 9104
gen 9105
mp 290 8893 9106
intro 9107
gen 6868
mp 271 9108 9109
intro 9110
spec 208 1 1197
mp 202 9112 6842
intro 9113
gen 9114
mp 266 9111 9115
intro 9116
mp 102 1197 4920
spec 92 1 1197
mp 92 1197 9119
intro 1197
intro 9121
gen 9122
mp 252 9120 9123
intro 9124
mp 255 9118 9125
intro 9126
gen 9127
mp 259 9117 9128
intro 9129
spec 224 1 1197
spec 223 0 9131
mp 243 9132 1197
mp 112 9133 4336
intro 9134
gen 9135
mp 245 9130 9136
intro 9137
imp 127 89
= 231 230
= 123 137
imp 9141 89
all 9142
imp 9143 89
= 230 4947
imp 9145 5339
imp 9144 9146
= 4947 231
imp 9148 609
imp 4402 9149
all 9150
spec 236 5 1197
spec 9151 17 9152
spec 9147 1 9153
imp 3189 89
imp 9155 5265
spec 216 17 1197
spec 9156 5 9157
mp 9139 9158 1197
mp 687 9154 9159
* 122 6
= 1 9161
refl 230
law 9163
subst 9162 230 231 1197 9164
mp 9140 9160 9165
subst 335 5 17 9166 4234
mp 37 1197 9167
intro 9168
= 4947 230
= 122 17
imp 9170 9171
imp 142 9172
* 137 203
= 9174 231
imp 9175 5957
imp 4314 9176
all 9177
spec 236 17 1197
spec 9178 5 9179
spec 9173 1 9180
mp 127 9181 1197
mp 232 9182 1197
mp 37 1197 9183
intro 9184
mp 9139 9169 9185
intro 9186
dne 9187
intro 9188
gen 9189
gen 9190
gen 9191
mp 240 9138 9192
intro 9193
* 1 6
= 9195 0
= 137 138
= 1 4107
refl 4105
law 9199
subst 9198 4105 122 4111 9200
subst 9197 0 1 4256 9201
subst 2347 123 17 1197 9202
intro 9203
= 9053 0
+ 926 1
= 9206 0
imp 9207 201
spec 228 64 1197
spec 9208 1 9209
+ 926 5
= 9211 1
* 5 178
= 1 9213
mulS 1 5
law 9215
refl 9195
law 9217
subst 9214 9195 9053 9216 9218
subst 9212 9195 0 1197 9219
mp 9205 9210 9220
mp 201 9204 9221
intro 9222
+ 9161 9195
+ 9161 0
= 9224 9225
+ 1 9213
= 9227 8679
= 9213 0
imp 9228 9229
* 17 272
+ 1 9231
= 9232 13
= 9231 5
imp 9233 9234
all 9235
spec 46 9195 1197
spec 9236 0 9237
spec 9230 9161 9238
* 137 178
+ 9240 9213
= 9241 1
* 123 6
* 8078 178
= 9244 1
* 17 6
* 122 178
= 9247 1
+ 9240 0
= 1 9249
add0 9161
law 9251
refl 9225
law 9253
subst 9250 9225 9161 9252 9254
= 1 9240
refl 9161
law 9257
subst 9256 9161 9246 1197 9258
subst 9248 9161 9225 9255 9259
* 1 178
= 9244 9261
refl 9243
law 9263
subst 9262 123 17 1197 9264
subst 9245 9246 9225 9260 9265
+ 933 122
+ 64 9267
+ 1 9268
= 1 9244
* 7732 4086
+ 5 137
+ 51 17
* 9272 9273
= 9274 1
+ 1 64
+ 9276 9267
+ 5 926
+ 9278 1
+ 5 9206
= 9279 9280
spec 23 1 1197
spec 22 64 9282
spec 9281 9267 9283
* 1 4086
* 122 4086
+ 9285 9286
* 5 9273
* 137 9273
+ 9288 9289
= 9290 1
+ 9276 9286
+ 9278 9289
= 9293 9279
= 9289 1
+ 122 933
spec 4099 933 4100
+ 3348 158
+ 3304 156
= 9299 1
+ 122 158
+ 137 156
= 9302 138
refl 9301
law 9304
subst 9303 158 933 3926 9305
= 9299 4076
refl 9298
law 9308
subst 9307 3348 122 3350 9309
subst 9300 9301 9296 9306 9310
* 137 260
+ 3304 469
= 9312 9313
* 433 8
+ 434 436
= 9315 9316
all 9317
spec 74 122 1197
spec 9318 51 9319
spec 9314 5 9320
subst 9295 9298 9296 9311 9321
subst 9295 9296 9267 9297 9322
refl 9292
law 9324
subst 9294 9286 9267 9323 9325
+ 1 9289
= 9290 9327
= 9288 1
+ 52 64
+ 2162 926
+ 1 926
= 9331 9332
spec 53 1 1197
refl 9330
law 9335
subst 9333 52 1 9334 9336
* 5 260
+ 2162 59
= 9338 9339
spec 74 1 1197
spec 73 51 9341
spec 9340 5 9342
subst 9329 9330 9276 9337 9343
refl 9287
law 9345
subst 9328 9285 9276 9344 9346
subst 9291 9292 9277 9326 9347
* 9272 1
+ 59 469
= 9349 9350
spec 80 1 1197
spec 79 122 9352
spec 9351 4086 9353
subst 9275 9287 9277 9348 9354
subst 9275 9277 9269 9284 9355
* 7732 6
* 9272 178
= 9358 9349
refl 9357
law 9360
subst 9359 6 4086 8643 9361
spec 4099 1 4100
subst 9262 123 7732 9363 9264
subst 9245 9357 9271 9362 9364
subst 9245 9271 9269 9356 9365
subst 9270 9243 9269 9366 9264
+ 9267 9276
+ 744 137
+ 9369 9278
= 9370 1
+ 64 122
+ 1 9372
+ 933 9373
+ 926 137
+ 5 9375
+ 744 9376
= 9377 1
+ 933 9372
+ 1 9379
+ 744 9375
+ 5 9381
= 9382 8
+ 744 9206
+ 926 3919
= 9384 9385
+ 1302 8
+ 1302 1
+ 5 9388
= 9387 9389
all 9390
spec 34 933 1197
spec 9391 64 9392
spec 9386 122 9393
refl 9380
law 9395
subst 9383 9379 9268 9394 9396
+ 744 8
+ 5 3919
= 9398 9399
spec 9391 1 9392
spec 9400 9372 9401
subst 9378 9380 9269 9397 9402
+ 122 9276
+ 933 9404
+ 137 9278
+ 744 9406
= 9407 3919
= 9406 1
+ 122 64
+ 1 9410
+ 137 926
+ 5 9412
= 9413 8
spec 4099 64 4100
refl 9411
law 9416
subst 9414 9410 9372 9415 9417
+ 137 8
+ 5 138
= 9419 9420
+ 433 8
+ 5 4310
= 9422 9423
all 9424
spec 34 122 1197
spec 9425 1 9426
spec 9421 64 9427
subst 9409 9411 9373 9418 9428
refl 9405
law 9430
subst 9408 9404 9373 9429 9431
+ 9369 1
+ 744 138
= 9433 9434
+ 1302 5
+ 9436 1
= 9437 9387
all 9438
spec 23 933 1197
spec 9439 122 9440
spec 9435 9276 9441
subst 9371 9405 9374 9432 9442
subst 9371 9374 9269 9403 9443
+ 9267 9195
+ 9369 9213
= 9446 9433
= 9213 1
= 9213 59
subst 9449 6 4086 8643 9218
subst 9448 9285 9276 9344 9450
refl 9445
law 9452
subst 9447 9195 9276 9451 9453
= 9241 9227
= 9240 1
= 9240 469
subst 9457 6 4086 8643 9258
subst 9456 9286 9267 9323 9458
refl 9224
law 9460
subst 9455 9161 9267 9459 9461
subst 9242 9445 9368 9454 9462
subst 9242 9368 9269 9444 9463
subst 9242 9269 9243 9367 9464
subst 9242 9243 9225 9266 9465
mp 9226 9239 9466
mp 9196 9223 9467
mp 9171 1197 9468
intro 9469
gen 9470
mp 126 1197 9471
intro 9472
dne 9473
intro 9474
intro 9475
gen 9476
gen 9477
gen 9478
mp 237 9194 9479
intro 9480
+ 5 203
= 9482 0
= 203 0
imp 9483 9484
imp 227 9485
all 9486
= 8679 0
imp 9488 6821
ind 227
mp 9489 9490 6837
= 9 0
nz 8
law 9493
s 18
= 9495 1
+ 17 6
= 1 9497
addS 5 1
law 9499
refl 9482
law 9501
subst 9498 9482 9 9500 9502
subst 9496 9482 0 1197 9503
mp 9492 9494 9504
intro 9505
dne 9506
intro 9507
intro 9508
gen 9509
mp 9487 9491 9510
gen 9511
mp 229 9481 9512
intro 9513
= 179 17
imp 9515 89
all 9516
imp 9517 89
spec 191 5 1197
spec 8662 1 8663
spec 5292 5 9520
imp 611 3235
imp 131 9522
spec 220 5 1197
spec 9523 1 9524
mp 118 9525 1197
mp 197 9526 1197
mp 196 9521 9527
mp 214 9528 1197
mp 9518 9519 9529
intro 9530
dne 9531
intro 9532
intro 9533
gen 9534
gen 9535
mp 225 9514 9536
intro 9537
mp 202 9112 1197
spec 863 1 1197
+ 567 5
= 9541 1
= 1 143
refl 145
law 9544
subst 9543 145 17 1197 9545
subst 310 17 145 9546 2631
= 9541 138
+ 51 7732
+ 122 203
+ 137 6
= 1 9551
= 9551 1
+ 122 260
+ 137 4086
= 9555 1
+ 51 123
+ 51 8078
= 9558 260
refl 9557
law 9560
subst 9559 123 7732 9363 9561
+ 137 260
+ 51 138
= 9563 9564
spec 9425 51 9426
spec 9565 1 9566
subst 9556 9557 9549 9562 9567
= 9551 138
refl 9550
law 9570
subst 9569 203 260 8691 9571
subst 9553 9554 9549 9568 9572
subst 9552 9550 9549 9573 9571
+ 4061 1
+ 4063 5
= 9576 1
+ 4063 1
= 9578 9564
+ 4086 1
+ 51 8
= 9580 9581
all 9582
spec 23 51 1197
spec 9583 122 9584
spec 9579 1 9585
subst 9577 9557 9549 9562 9586
= 9541 13
refl 589
law 9589
subst 9588 272 4061 4121 9590
subst 9542 9575 9549 9587 9591
subst 9542 9549 9550 9574 9592
subst 9548 203 5 8794 9593
subst 9542 145 17 9547 9594
mp 3257 9540 9595
intro 9596
mp 865 1197 9597
intro 9598
gen 9599
mp 206 9539 9600
intro 9601
dne 9602
mp 3260 1197 9603
intro 9604
= 122 123
= 1 4105
add0 17
law 9608
refl 8631
law 9610
subst 9607 8631 17 9609 9611
subst 9606 0 1 4256 9612
subst 2333 25 5 1197 9613
mp 37 1197 9614
intro 9615
dne 9616
mp 3260 1197 9617
intro 9618
mp 202 9605 9619
intro 9620
dne 9621
mp 3260 1197 9622
intro 9623
gen 9624
mp 117 1197 9625
intro 9626
dne 9627
intro 9628
intro 9629
gen 9630
gen 9631
mp 221 9538 9632
intro 9633
= 8 178
imp 9635 89
all 9636
imp 9637 89
imp 858 9638
all 9639
imp 216 9640
all 9641
imp 112 89
imp 9643 243
all 9644
ind 216
mp 112 1197 4336
intro 9647
dne 9648
intro 9649
gen 9650
mp 9645 9646 9651
= 8 567
imp 9653 89
all 9654
imp 9655 89
spec 185 1 1197
spec 184 17 9657
spec 9156 1 1197
imp 3189 6171
spec 185 17 1197
spec 9660 1 9661
mp 131 9662 1197
subst 6148 203 5 8794 9663
mp 3260 1197 9664
intro 9665
mp 6750 9659 9666
mp 3152 9658 9667
subst 9656 203 5 8794 9668
mp 5194 1197 9669
intro 9670
gen 9671
mp 206 9539 9672
intro 9673
dne 9674
mp 9638 1197 9675
intro 9676
= 8 272
imp 9678 89
all 9679
imp 9680 89
spec 112 6 1197
subst 9681 0 1 4256 9682
mp 9638 1197 9683
intro 9684
mp 202 9677 9685
intro 9686
dne 9687
intro 9688
gen 9689
intro 9690
gen 9691
mp 9642 9652 9692
mp 217 9634 9693
intro 9694
imp 9484 89
= 6 203
imp 9697 89
all 9698
imp 9699 89
imp 9696 9700
imp 208 9701
all 9702
imp 6821 89
= 0 203
imp 9705 89
all 9706
imp 9707 89
imp 9704 9708
ind 208
mp 6821 1197 4339
intro 9711
dne 9712
intro 9713
mp 9709 9710 9714
= 203 203
spec 9698 1 1197
refl 203
law 9718
mp 9716 9717 9719
intro 9720
intro 9721
intro 9722
gen 9723
mp 9703 9715 9724
mp 209 9695 9725
intro 9726
mp 196 9521 1197
spec 120 1 1197
spec 119 5 9729
subst 335 5 1 1197 4234
mp 4232 9730 9731
mp 214 9728 9732
mp 9518 9519 9733
intro 9734
intro 9735
gen 9736
gen 9737
mp 200 9727 9738
intro 9739
nz 1
law 9741
= 9482 7252
+ 1 6
= 9744 8679
= 6 0
imp 9745 9746
+ 1 178
= 9748 13
= 178 5
imp 9749 9750
all 9751
spec 46 203 1197
spec 9752 0 9753
spec 9747 5 9754
= 9497 1
+ 178 5
= 9757 1
= 1 8631
refl 7252
law 9760
subst 9759 7252 5 7254 9761
subst 9758 5 7252 9762 1197
+ 51 13
= 1 9757
+ 9273 5
= 9766 1
+ 51 18
= 9768 260
refl 9581
law 9770
subst 9769 8 13 8167 9771
+ 9273 1
+ 51 25
= 9773 9774
spec 9583 5 9584
spec 9775 1 9776
subst 9767 9581 9764 9772 9777
= 9757 13
refl 7
law 9780
subst 9779 6 4086 8643 9781
subst 9758 9580 9764 9778 9782
subst 9765 7 9764 9783 9781
+ 5 260
+ 17 4086
= 9786 1
+ 17 260
= 9788 9774
+ 122 8
+ 5 123
= 9790 9791
all 9792
spec 34 5 1197
spec 9793 51 9794
spec 9789 1 9795
subst 9787 9581 9764 9772 9796
= 9497 25
subst 9798 203 260 8691 9502
subst 9756 9785 9764 9797 9799
subst 9756 9764 7 9784 9800
subst 9756 7 7252 9763 9801
mp 9743 9755 9802
mp 9484 9742 9803
mp 89 1197 9804
intro 9805
gen 9806
mp 189 1197 9807
intro 9808
dne 9809
intro 9810
gen 9811
mp 192 9740 9812
intro 9813
spec 6203 1 1197
+ 272 5
= 9816 203
= 1 145
refl 25
law 9819
subst 9818 25 5 1197 9820
subst 335 5 25 9821 4234
= 9816 1
+ 51 42
s 25
s 145
= 1 9826
= 9826 1
+ 42 51
+ 7697 51
= 9830 1
+ 1 9273
= 9785 9581
spec 34 1 1197
spec 33 51 9834
spec 9833 17 9835
+ 1 8571
+ 5 4097
= 9838 8
spec 7733 51 7734
refl 9837
law 9841
subst 9839 8571 9273 9840 9842
+ 7697 1
= 9844 9791
spec 22 17 9282
spec 9845 51 9846
subst 9831 9837 9832 9843 9847
subst 9831 9832 9824 9836 9848
s 42
= 1 9830
+ 42 0
s 9852
+ 7697 0
s 9854
= 9855 203
add0 42
law 9857
refl 9853
law 9859
subst 9856 9852 42 9858 9860
addS 42 0
law 9862
subst 9831 9853 9850 9861 9863
refl 9829
law 9865
subst 9851 9829 9850 9864 9866
= 9826 203
refl 9825
law 9869
subst 9868 25 42 7735 9870
subst 9828 9850 9829 9867 9871
subst 9828 9829 9824 9849 9872
subst 9827 9825 9824 9873 9870
+ 4061 5
= 9875 1
+ 51 145
= 9877 260
refl 9774
law 9879
subst 9878 25 42 7735 9880
= 9575 9557
spec 9583 17 9584
spec 9882 1 9883
subst 9876 9774 9824 9881 9884
= 9816 13
= 272 1
= 1 4097
= 4097 1
= 4106 203
refl 8632
law 9891
subst 9890 8631 17 9609 9892
addS 17 0
law 9894
subst 9889 8632 178 9893 9895
refl 8571
law 9897
subst 9888 8571 178 9896 9898
subst 9887 8571 9273 9840 9899
refl 179
law 9901
subst 9886 178 9273 9900 9902
subst 9823 9773 9824 9885 9903
subst 9823 9824 9825 9874 9904
subst 9817 25 5 9822 9905
mp 180 9815 9906
intro 9907
mp 6205 1197 9908
intro 9909
gen 9910
mp 117 1197 9911
intro 9912
dne 9913
intro 9914
gen 9915
gen 9916
mp 186 9814 9917
intro 9918
spec 140 1 1197
+ 123 5
= 9921 18
= 8202 123
= 8078 122
imp 9923 9924
+ 433 17
+ 9926 1
= 9927 8
= 9926 5
imp 9928 9929
all 9930
spec 40 123 1197
spec 9931 17 9932
spec 9925 5 9933
+ 8078 17
= 9935 1
+ 1 7697
+ 143 5
= 1 9938
= 9938 1
+ 7997 5
= 9941 1
+ 5 7732
spec 9793 1 9794
spec 32 122 9944
+ 17 8078
= 9946 25
refl 9791
law 9948
subst 9947 123 7732 9363 9949
+ 7997 1
+ 17 138
= 9951 9952
= 169 9790
all 9954
spec 23 5 1197
spec 9955 122 9956
spec 9953 1 9957
subst 9942 9791 9943 9950 9958
subst 9942 9943 9937 9945 9959
= 9938 13
refl 169
law 9962
subst 9961 145 7697 8022 9963
subst 9940 9844 9937 9960 9964
subst 9939 169 9937 9965 9963
+ 7732 5
+ 9272 17
= 9968 1
+ 1 145
+ 5 143
= 9971 8
refl 9970
law 9973
subst 9972 145 7697 8022 9974
+ 9272 1
= 9976 9420
spec 22 122 9282
spec 9977 5 9978
subst 9969 9970 9937 9975 9979
= 9935 42
refl 9921
law 9982
subst 9981 123 7732 9363 9983
subst 9936 9967 9937 9980 9984
subst 9936 9937 169 9966 9985
subst 9936 169 18 1197 9986
mp 9922 9934 9987
mp 124 9920 9988
intro 9989
mp 142 1197 9990
intro 9991
gen 9992
mp 172 1197 9993
intro 9994
dne 9995
intro 9996
gen 9997
gen 9998
gen 9999
mp 177 9919 10000
intro 10001
= 4003 156
imp 10003 89
all 10004
imp 10005 89
= 4015 1015
imp 10007 89
all 10008
imp 10009 89
+ 933 469
+ 1015 10011
= 10012 156
spec 10008 10011 1197
+ 744 64
+ 1307 10015
= 10016 2813
+ 725 17
= 1 10018
refl 8213
law 10020
subst 10019 8213 137 1197 10021
subst 5745 137 8213 10022 6326
* 10018 5
+ 744 10024
+ 1307 10025
* 10018 1
= 10026 10027
= 1 8078
refl 123
law 10030
subst 10029 123 17 1197 10031
subst 310 17 123 10032 2631
= 10026 1
+ 933 1302
+ 1324 10035
+ 64 10036
* 8213 123
* 10018 8078
= 1 10039
= 10039 1
+ 5 433
* 10042 7732
+ 17 725
* 10044 9272
= 10045 1
+ 64 933
+ 1324 1302
+ 10047 10048
+ 926 744
+ 1582 1305
+ 10050 10051
= 10052 1
+ 933 10048
+ 64 10054
+ 744 10051
+ 926 10056
= 10057 9206
+ 1582 1
+ 744 10059
+ 1582 3919
= 10060 10061
spec 9391 1324 9392
spec 10062 1302 10063
refl 10055
law 10065
subst 10058 10054 10036 10064 10066
+ 10050 1
= 10068 9385
+ 749 5
+ 10070 1
+ 749 8
= 10071 10072
all 10073
spec 23 64 1197
spec 10074 933 10075
spec 10069 10048 10076
subst 10053 10055 10037 10067 10077
* 5 7732
* 433 7732
+ 10079 10080
* 17 9272
* 725 9272
+ 10082 10083
= 10084 1
+ 10047 10080
+ 10050 10083
= 10087 10068
= 10083 1
+ 436 1015
+ 1375 1307
= 10091 1
+ 1324 1015
+ 1582 1307
= 10094 10059
refl 10093
law 10096
subst 10095 1015 1302 1312 10097
+ 1 1307
= 10091 10099
refl 10090
law 10101
subst 10100 436 1324 1585 10102
subst 10092 10093 10048 10098 10103
* 725 8
+ 1375 1097
= 10105 10106
spec 8484 1 8485
spec 10107 122 10108
subst 10089 10090 10048 10104 10109
refl 10086
law 10111
subst 10088 10080 10048 10110 10112
+ 1 10083
= 10084 10114
= 10082 1
+ 59 933
+ 69 744
= 10118 3920
refl 10117
law 10120
subst 10119 59 64 1698 10121
* 122 8
+ 158 316
= 10123 10124
all 10125
spec 74 5 1197
spec 10126 1 10127
spec 72 122 10128
subst 10116 10117 10047 10122 10129
refl 10081
law 10131
subst 10115 10079 10047 10130 10132
subst 10085 10086 10049 10113 10133
* 10044 1
+ 70 1097
= 10135 10136
* 145 1
+ 316 59
= 10138 10139
all 10140
spec 80 5 1197
spec 10141 433 10142
spec 10137 7732 10143
subst 10046 10081 10049 10134 10144
subst 10046 10049 10037 10078 10145
* 10042 123
* 10044 8078
= 10148 10135
refl 10147
law 10150
subst 10149 123 7732 9363 10151
* 1 8078
= 10039 10153
spec 7802 5 7803
refl 10038
law 10156
subst 10154 8213 10042 10155 10157
subst 10041 10147 10043 10152 10158
subst 10041 10043 10037 10146 10159
subst 10040 10038 10037 10160 10157
+ 1324 933
+ 64 10162
+ 1302 10163
+ 1582 744
+ 926 10165
+ 1305 10166
= 10167 1
+ 1302 10162
+ 64 10169
+ 1305 10165
+ 926 10171
= 10172 9206
= 10171 1
+ 1302 933
+ 1324 10175
+ 1305 744
+ 1582 10177
= 10178 10059
+ 1305 1
+ 1 1305
= 10180 10181
spec 15 1302 1197
spec 10182 933 10183
refl 10176
law 10185
subst 10179 10175 10035 10184 10186
+ 1305 10059
+ 1582 10180
= 10188 10189
+ 4813 8
+ 4813 1
+ 5 10192
= 10191 10193
all 10194
spec 34 1302 1197
spec 10195 1324 10196
spec 10190 933 10197
subst 10174 10176 10036 10187 10198
refl 10170
law 10200
subst 10173 10169 10036 10199 10201
+ 1305 9206
+ 926 10180
= 10203 10204
spec 10195 64 10196
spec 10205 10162 10206
subst 10168 10170 10037 10202 10207
* 8213 1
+ 933 10209
+ 1302 10210
+ 1305 10025
= 10212 10180
= 10025 1
+ 64 1324
+ 933 10215
+ 926 1582
+ 744 10217
= 10218 1
+ 933 1324
+ 64 10220
+ 744 1582
+ 926 10222
= 10223 9206
spec 3921 1324 3922
refl 10221
law 10226
subst 10224 10220 10162 10225 10227
spec 9386 1324 9393
subst 10219 10221 10163 10228 10229
= 10025 3919
= 10024 1
* 10042 1
* 10044 5
= 10234 1
+ 59 436
+ 69 1375
= 10237 1
+ 64 436
+ 926 1375
= 10240 9206
refl 10239
law 10242
subst 10241 436 1324 1585 10243
= 10237 8453
refl 10236
law 10246
subst 10245 59 64 1698 10247
subst 10238 10239 10215 10244 10248
spec 10137 1 10143
subst 10235 10236 10215 10249 10250
= 10024 64
refl 10209
law 10253
subst 10252 8213 10042 10155 10254
subst 10232 10233 10215 10251 10255
refl 10210
law 10257
subst 10231 10209 10215 10256 10258
subst 10214 10216 10163 10230 10259
refl 10211
law 10261
subst 10213 10210 10163 10260 10262
+ 1 10025
= 10026 10264
+ 1015 10210
refl 10266
law 10267
subst 10265 1015 1302 1312 10268
subst 10034 10211 10164 10263 10269
subst 10034 10164 10037 10208 10270
subst 10034 10037 10038 10161 10271
subst 10028 123 17 10033 10272
subst 10017 8213 137 10023 10273
mp 10013 10014 10274
intro 10275
mp 10010 1197 10276
intro 10277
gen 10278
mp 126 1197 10279
intro 10280
dne 10281
mp 10006 1197 10282
intro 10283
gen 10284
mp 141 1197 10285
intro 10286
dne 10287
intro 10288
intro 10289
gen 10290
gen 10291
gen 10292
gen 10293
mp 168 10002 10294
intro 10295
+ 433 122
+ 10297 1
= 10298 143
imp 10299 89
all 10300
imp 10301 89
+ 725 137
+ 10303 1
= 10304 10297
imp 10305 89
all 10306
imp 10307 89
+ 10297 8
= 10309 143
spec 10306 8 1197
+ 10303 18
= 10312 7732
+ 10018 1
= 10312 10314
= 10312 1
+ 122 433
+ 5 10317
+ 1 10318
+ 8213 123
+ 10018 8078
= 1 10321
= 10321 1
+ 10042 7732
+ 10044 9272
= 10325 1
+ 1 10317
+ 5 10327
spec 32 10317 9944
+ 433 7732
+ 5 10330
+ 725 9272
+ 17 10332
= 10333 25
= 10332 1
+ 1 10297
+ 5 10303
= 10337 8
spec 7802 122 7803
refl 10336
law 10340
subst 10338 10297 10317 10339 10341
+ 1021 8
+ 5 7931
= 10343 10344
all 10345
spec 34 433 1197
spec 10346 1 10347
spec 7688 122 10348
subst 10335 10336 10327 10342 10349
refl 10331
law 10351
subst 10334 10330 10327 10350 10352
+ 10044 1
+ 17 6188
= 10354 10355
spec 9955 433 9956
spec 10356 7732 10357
subst 10326 10331 10328 10353 10358
subst 10326 10328 10319 10329 10359
+ 10042 123
+ 10044 8078
= 10362 10354
refl 10361
law 10364
subst 10363 123 7732 9363 10365
+ 1 8078
= 10321 10367
refl 10320
law 10369
subst 10368 8213 10042 10155 10370
subst 10323 10361 10324 10366 10371
subst 10323 10324 10319 10360 10372
subst 10322 10320 10319 10373 10370
+ 10317 13
+ 137 725
+ 10376 8145
= 10377 1
+ 1 10042
+ 122 10379
+ 5 10044
+ 137 10381
= 10382 1
+ 122 10042
+ 1 10384
+ 137 10044
+ 5 10386
= 10387 8
+ 137 25
= 10389 9952
spec 9425 5 9426
spec 10390 433 10391
refl 10385
law 10393
subst 10388 10384 10318 10392 10394
spec 9421 10042 9427
subst 10383 10385 10319 10395 10396
+ 433 13
+ 122 10398
+ 725 8145
+ 137 10400
= 10401 138
= 10400 1
+ 1 8213
+ 5 10018
= 10405 8
refl 10404
law 10407
subst 10406 8213 10042 10155 10408
spec 7688 5 10348
subst 10403 10404 10379 10409 10410
refl 10399
law 10412
subst 10402 10398 10379 10411 10413
+ 10376 1
+ 137 6188
= 10415 10416
= 8214 9422
all 10418
spec 23 122 1197
spec 10419 433 10420
spec 10417 13 10421
subst 10378 10399 10380 10414 10422
subst 10378 10380 10319 10397 10423
+ 10317 8
+ 10376 18
= 10426 10415
refl 10425
law 10428
subst 10427 8 13 8167 10429
+ 1 18
= 10312 10431
refl 10309
law 10433
subst 10432 10297 10317 10339 10434
subst 10316 10425 10375 10430 10435
subst 10316 10375 10319 10424 10436
subst 10316 10319 10320 10374 10437
subst 10315 123 17 10033 10438
subst 10313 8213 137 10023 10439
mp 10310 10311 10440
intro 10441
mp 10308 1197 10442
intro 10443
gen 10444
mp 126 1197 10445
intro 10446
dne 10447
mp 10302 1197 10448
intro 10449
gen 10450
mp 141 1197 10451
intro 10452
dne 10453
intro 10454
intro 10455
gen 10456
gen 10457
gen 10458
gen 10459
mp 155 10296 10460
intro 10461
= 9419 17
spec 4442 8 1197
+ 433 18
= 10465 1
= 10465 13
= 1 9926
refl 8078
law 10469
subst 10468 8078 122 1197 10470
subst 3337 122 8078 10471 3339
+ 1 9272
+ 9926 5
= 1 10474
= 10474 1
+ 17 433
+ 10477 5
= 10478 1
+ 5 4098
spec 32 137 9944
+ 17 8213
= 10482 25
spec 7447 1 7448
refl 9420
law 10485
subst 10483 138 4098 10484 10486
+ 10477 1
+ 17 4310
= 10488 10489
spec 9955 137 9956
spec 10490 1 10491
subst 10479 9420 10480 10487 10492
subst 10479 10480 10473 10481 10493
= 10474 13
spec 7447 5 7448
refl 8202
law 10497
subst 10495 8078 9272 10496 10498
subst 10476 9976 10473 10494 10499
subst 10475 8202 10473 10500 10498
+ 137 13
+ 433 8145
= 10503 1
+ 5 9926
= 10505 8
refl 10367
law 10507
subst 10506 8078 9272 10496 10508
spec 7689 1 7690
spec 9424 5 10510
subst 10504 10367 10473 10509 10511
= 10465 4310
refl 9419
law 10514
subst 10513 8 13 8167 10515
subst 10466 10502 10473 10512 10516
subst 10466 10473 8202 10501 10517
subst 10467 8078 122 10472 10518
subst 10466 123 17 10033 10519
mp 10463 10464 10520
intro 10521
mp 4444 1197 10522
intro 10523
gen 10524
mp 126 1197 10525
intro 10526
dne 10527
mp 4402 1197 10528
intro 10529
gen 10530
mp 126 1197 10531
intro 10532
dne 10533
intro 10534
intro 10535
gen 10536
gen 10537
gen 10538
mp 136 10462 10539
intro 10540
= 7252 1
spec 116 0 1197
= 8631 1
subst 10544 5 1 1197 7254
mp 10542 10543 10545
intro 10546
intro 10547
gen 10548
gen 10549
mp 121 10541 10550
intro 10551
spec 110 1 1197
mp 3 10553 5883
intro 10554
gen 10555
mp 113 10552 10556
intro 10557
= 8679 1
spec 105 0 1197
mp 10559 10560 8683
intro 10561
gen 10562
mp 108 10558 10563
intro 10564
* 1 0
= 10566 0
spec 100 0 1197
mul0 1
law 10569
mp 10567 10568 10570
intro 10571
gen 10572
mp 103 10565 10573
intro 10574
spec 95 1 1197
spec 56 1 1197
mp 56 10576 10577
intro 10578
gen 10579
mp 98 10575 10580
intro 10581
spec 90 51 1197
mp 53 10583 9334
intro 10584
gen 10585
mp 93 10582 10586
intro 10587
* 69 203
* 17 231
= 10589 10590
imp 84 10591
all 10592
* 59 0
* 5 10566
= 10594 10595
ind 84
* 69 0
= 10598 1
= 4353 70
= 1 6823
refl 10566
law 10602
subst 10601 10566 0 10570 10603
refl 6823
law 10605
subst 10600 0 10566 10604 10606
= 1 4353
mul0 5
law 10609
subst 10608 6823 0 10610 10606
subst 3331 6823 10595 10607 10611
mul0 59
law 10613
subst 10599 0 10595 10612 10614
mp 10596 10597 10615
* 536 6
= 10617 1
+ 82 69
* 536 5
+ 10620 536
= 10621 1
+ 83 69
* 122 69
+ 10624 536
= 10625 1
+ 59 5
* 17 10627
+ 69 17
* 122 10629
= 10630 316
= 1 9246
mulS 5 1
law 10633
refl 231
law 10635
subst 10632 231 10627 10634 10636
refl 10628
law 10638
subst 10631 10627 231 10637 10639
= 1 10630
* 122 295
+ 10624 316
= 10642 10643
* 137 8
+ 467 469
= 10645 10646
all 10647
spec 74 17 1197
spec 10648 59 10649
spec 10644 5 10650
subst 10641 10628 10623 10651 10639
subst 10626 10628 10590 10640 10652
+ 1 536
= 10621 10654
refl 10619
law 10656
subst 10655 82 83 1197 10657
subst 10622 10623 10590 10653 10658
mulS 69 1
law 10660
subst 10618 10619 10590 10659 10661
intro 10662
gen 10663
mp 10593 10616 10664
gen 10665
gen 10666
mp 87 10588 10667
intro 10668
* 8177 5
= 10670 1
* 1 18
* 5 8177
= 10673 1
+ 1695 64
+ 933 926
= 10676 1
+ 70 64
+ 158 926
= 10679 4291
spec 66 1 1197
spec 65 5 10681
refl 10678
law 10683
subst 10680 64 59 10682 10684
= 10676 9332
spec 65 17 10681
refl 10675
law 10688
subst 10686 1695 70 10687 10689
subst 10677 10678 77 10685 10690
* 5 123
+ 933 59
= 10692 10693
spec 73 17 9341
spec 10694 5 10695
subst 10674 10675 77 10691 10696
* 8177 1
* 1 8177
= 10698 10699
spec 66 18 1197
spec 10700 1 10701
subst 10671 10672 77 10697 10702
gen 10703
gen 10704
gen 10705
mp 81 10669 10706
intro 10707
* 17 9482
+ 69 230
= 10709 10710
imp 72 10711
all 10712
* 5 8679
+ 59 6823
= 10714 10715
ind 72
* 17 7252
= 10718 1
= 69 1
+ 59 0
+ 69 0
= 10722 295
refl 10721
law 10724
subst 10723 0 6823 10611 10725
= 1 10722
add0 59
law 10728
subst 10727 10721 59 10729 10725
subst 10720 10721 10715 10726 10730
= 10718 70
refl 10714
law 10733
subst 10732 8679 1 8683 10734
subst 10719 59 10715 10731 10735
mp 10716 10717 10736
* 122 9497
= 10738 1
* 17 9
* 122 9495
= 10741 1
+ 68 17
* 122 18
+ 10744 122
= 10745 1
+ 71 17
+ 536 158
+ 10748 122
= 10749 1
+ 70 17
+ 69 10751
+ 158 122
+ 536 10753
= 10754 537
mulS 17 1
law 10756
subst 9162 230 10751 10757 9164
refl 10752
law 10759
subst 10755 10751 230 10758 10760
+ 10748 1
+ 536 4291
= 10762 10763
+ 5938 1
+ 594 8
= 10765 10766
all 10767
spec 23 69 1197
spec 10768 70 10769
spec 10764 17 10770
subst 10750 10752 10710 10761 10771
= 10745 7732
refl 10743
law 10774
subst 10773 68 71 1197 10775
subst 10746 10747 10710 10772 10776
mulS 17 8
law 10778
subst 10742 10743 10710 10777 10779
= 10738 316
refl 10709
law 10782
subst 10781 9482 9 9500 10783
subst 10739 10740 10710 10780 10784
intro 10785
gen 10786
mp 10713 10737 10787
gen 10788
gen 10789
mp 75 10708 10790
intro 10791
* 203 5
= 231 10793
imp 65 10794
all 10795
= 10566 48
ind 65
= 6823 1
subst 4276 48 0 4274 4278
subst 10799 0 48 10800 10570
mp 10797 10798 10801
= 9246 1
= 10629 1
+ 64 5
* 6 17
= 1 10806
spec 62 1 1197
spec 61 5 10808
refl 10793
law 10810
subst 10807 10793 10805 10809 10811
= 10629 42
refl 10627
law 10814
subst 10813 59 64 1197 10815
subst 10804 10805 10793 10812 10816
subst 10803 10627 10793 10817 10634
intro 10818
gen 10819
mp 10796 10802 10820
gen 10821
mp 67 10792 10822
intro 10823
* 6 203
+ 231 203
= 10825 10826
imp 61 10827
all 10828
+ 10566 0
= 8928 10830
ind 61
= 8932 1
+ 6823 0
= 1 10834
add0 10566
law 10836
refl 10830
law 10838
subst 10835 10830 10566 10837 10839
subst 3331 10566 10830 10840 10604
subst 10833 0 10830 10841 8936
mp 10831 10832 10842
* 178 6
= 10844 1
+ 6218 178
= 10846 1
+ 60 6
+ 69 5
+ 10849 178
= 10850 1
+ 60 5
s 10852
+ 10849 17
s 10854
= 10855 1
+ 10627 1
s 10857
+ 10629 5
s 10859
= 10860 1
+ 10627 203
+ 10629 6
= 10863 9744
refl 10862
law 10865
subst 10864 10627 231 10637 10866
= 1 10863
addS 10627 1
law 10869
subst 10868 10862 10858 10870 10866
subst 10861 10862 10826 10867 10871
= 10855 203
+ 10849 1
+ 295 5
= 10874 10875
+ 5874 1
+ 537 5
= 10877 10878
all 10879
spec 29 59 1197
spec 10880 1 10881
spec 10876 5 10882
refl 10853
law 10884
subst 10873 10852 10857 10883 10885
subst 10856 10858 10826 10872 10886
addS 60 5
law 10888
subst 10851 10853 10826 10887 10889
= 10846 9748
subst 10891 58 60 1197 9063
subst 10847 10848 10826 10890 10892
mulS 6 1
law 10894
subst 10845 9061 10826 10893 10895
intro 10896
gen 10897
mp 10829 10843 10898
gen 10899
mp 63 10824 10900
intro 10901
* 51 203
= 10903 203
imp 56 10904
all 10905
* 51 0
= 10907 0
ind 56
mul0 51
law 10910
mp 10908 10909 10911
* 51 6
= 10913 1
+ 55 51
+ 4066 51
= 10916 1
+ 55 0
s 10918
+ 4066 0
s 10920
= 10921 1
s 55
s 4066
= 10924 203
refl 10923
law 10926
subst 10925 55 1 1197 10927
= 10921 203
add0 55
law 10930
refl 10919
law 10932
subst 10929 10918 55 10931 10933
subst 10922 10923 203 10928 10934
addS 55 0
law 10936
subst 10917 10919 203 10935 10937
mulS 51 1
law 10939
subst 10914 10915 203 10938 10940
intro 10941
gen 10942
mp 10906 10912 10943
mp 57 10902 10944
intro 10945
= 2162 1
+ 10566 1
+ 6823 5
= 10949 1
= 10949 13
refl 10948
law 10952
subst 10951 10566 0 10570 10953
subst 10950 2 1 5883 10954
mulS 1 0
law 10956
subst 10947 10948 1 10955 10957
gen 10958
mp 54 10946 10959
intro 10960
* 0 203
= 10962 0
imp 49 10963
all 10964
* 0 0
= 10966 0
ind 49
mul0 0
law 10969
mp 10967 10968 10970
* 0 6
= 10972 1
+ 48 0
+ 4275 0
= 10975 1
add0 48
law 10977
subst 10976 48 0 1197 10978
mulS 0 1
law 10980
subst 10973 10974 0 10979 10981
intro 10982
gen 10983
mp 10965 10971 10984
mp 50 10961 10985
intro 10986
= 123 25
imp 10988 9171
= 138 8
imp 10990 5957
all 10991
spec 40 17 1197
spec 10992 5 10993
spec 10989 1 10994
= 145 1
= 7697 1
spec 14 5 8673
subst 10997 13 8 10998 1197
subst 10996 42 8 10999 7735
mp 36 10995 11000
intro 11001
gen 11002
gen 11003
gen 11004
mp 47 10987 11005
intro 11006
+ 17 203
= 11008 9482
imp 11009 37
imp 38 11010
all 11011
= 7252 8679
imp 11013 114
ind 38
subst 10544 8679 1 8683 1197
subst 610 7252 1 11016 9762
intro 11017
mp 11014 11015 11018
= 9825 9
inj 25 8
law 11021
+ 122 6
= 11023 1
subst 11024 9482 9 9500 1197
= 1 11023
addS 17 1
law 11027
refl 11008
law 11029
subst 11026 11008 9825 11028 11030
subst 9828 11008 9 11025 11031
mp 11020 11022 11032
mp 36 1197 11033
intro 11034
intro 11035
gen 11036
mp 11012 11019 11037
gen 11038
gen 11039
mp 41 11007 11040
intro 11041
+ 122 18
= 11043 1
+ 8177 5
= 11045 1
+ 8145 1
+ 8264 1
+ 17 123
= 11048 11049
spec 9955 17 9956
spec 11050 1 11051
= 11045 13
spec 7733 5 7734
refl 19
law 11055
subst 11053 18 8145 11054 11056
subst 11046 11047 31 11052 11057
= 1 11045
+ 8177 1
+ 122 25
= 11060 11061
= 8202 9419
all 11063
spec 23 17 1197
spec 11064 5 11065
spec 11062 1 11066
subst 11059 19 20 11067 11056
subst 11044 19 31 11058 11068
gen 11069
gen 11070
gen 11071
mp 35 11042 11072
intro 11073
+ 17 13
+ 145 17
= 1 11076
spec 11064 1 11065
spec 9954 5 11078
refl 26
law 11080
subst 11077 26 11075 11079 11081
= 11043 123
refl 20
law 11084
subst 11083 8 13 8167 11085
subst 11044 11075 26 11082 11086
subst 11046 20 26 11087 11067
gen 11088
gen 11089
gen 11090
mp 30 11074 11091
intro 11092
+ 18 203
+ 17 9482
= 11094 11095
imp 21 11096
all 11097
+ 8 0
+ 5 8679
= 11099 11100
ind 21
+ 18 0
= 11103 1
= 18 25
= 1 7252
refl 8679
law 11107
subst 11106 8679 1 8683 11108
refl 8
law 11110
subst 11105 1 8679 11109 11111
add0 8
law 11113
subst 11104 8 11100 11112 11114
mp 11101 11102 11115
+ 8177 6
= 11117 1
s 19
s 11045
= 11120 1
s 20
s 11043
= 11123 1
+ 17 9
+ 122 9495
= 11126 123
refl 11125
law 11128
subst 11127 9 9482 9503 11129
= 1 11126
addS 17 8
law 11132
subst 11131 11125 11122 11133 11129
subst 11124 11125 11095 11130 11134
= 11120 203
refl 11119
law 11137
subst 11136 19 20 1197 11138
subst 11121 11122 11095 11135 11139
addS 18 1
law 11141
subst 11118 11119 11095 11140 11142
intro 11143
gen 11144
mp 11098 11116 11145
gen 11146
gen 11147
mp 24 11093 11148
intro 11149
+ 203 5
= 9482 11151
imp 14 11152
all 11153
= 8679 2
ind 14
= 1 8203
refl 2
law 11158
subst 11157 2 1 5883 11159
subst 10542 1 2 11160 8683
mp 11155 11156 11161
s 13
+ 6 17
= 1 11164
spec 11 1 1197
spec 10 5 11166
refl 11151
law 11168
subst 11165 11151 11163 11167 11169
= 9495 203
refl 9
law 11172
subst 11171 8 13 1197 11173
subst 9496 11163 11151 11170 11174
subst 9756 9 11151 11175 9500
intro 11176
gen 11177
mp 11154 11162 11178
gen 11179
mp 16 11150 11180
intro 11181
+ 6 203
s 9482
= 11183 11184
imp 10 11185
all 11186
+ 203 0
= 11188 8680
ind 10
+ 6 0
= 11191 1
subst 9697 1 8679 11109 9719
add0 203
law 11194
subst 11192 203 8680 11193 11195
mp 11189 11190 11196
+ 178 6
= 11198 1
s 7
s 9757
= 11201 1
s 9
s 9495
= 11204 203
refl 11203
law 11206
subst 11205 9 9482 9503 11207
= 11201 203
refl 11200
law 11210
subst 11209 7 9 1197 11211
subst 11202 11203 11184 11208 11212
addS 6 1
law 11214
subst 11199 11200 11184 11213 11215
intro 11216
gen 11217
mp 11187 11197 11218
gen 11219
mp 12 11182 11220
intro 11221
+ 0 203
= 11223 203
imp 3 11224
all 11225
+ 0 0
= 11227 0
ind 3
add0 0
law 11230
mp 11228 11229 11231
+ 0 6
= 11233 1
s 2
s 8203
= 11236 203
refl 11235
law 11238
subst 11237 2 1 1197 11239
addS 0 1
law 11241
subst 11234 11235 203 11240 11242
intro 11243
gen 11244
mp 11226 11232 11245
mp 4 11222 11246"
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
noncomputable def part6 := take Peanis.Theory.pa part5.rest 15
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 2
theorem result7 : part7.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 15 result5
    (link Peanis.Theory.pa target part5.rest 15 result6
    (link Peanis.Theory.pa target part6.rest 2 result7 bodyOk))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n0) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n2) → False)) → False) → (n10 = (Nat.succ 0))))) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n1) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n3) → False)) → False) → (n10 = (Nat.succ 0))))) → (((((∀ n10 : Nat, (((n4 * n10) = n0) → False)) → False) → (((((∀ n10 : Nat, (((n4 * n10) = n3) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n0) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n3) → False)) → False) → ((∀ n11 : Nat, (((n10 * n11) = n4) → False)) → False)))) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((n5 * n10) = n1) → False)) → False) → (((((∀ n10 : Nat, (((n5 * n10) = n2) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n1) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n2) → False)) → False) → ((∀ n11 : Nat, (((n10 * n11) = n5) → False)) → False)))) → False)) → False) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n4) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n5) → False)) → False) → (((n4 * n6) = n0) → (((n5 * n7) = n1) → (((n5 * n8) = n2) → (((n4 * n9) = n3) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = (n6 * n7)) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = (n8 * n9)) → False)) → False) → (n10 = (Nat.succ 0))))) → (((((∀ n10 : Nat, ((((n4 * n5) * n10) = (n0 * n1)) → False)) → False) → (((((∀ n10 : Nat, ((((n4 * n5) * n10) = (n2 * n3)) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = (n0 * n1)) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = (n2 * n3)) → False)) → False) → ((∀ n11 : Nat, (((n10 * n11) = (n4 * n5)) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n4) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n5) → False)) → False) → (((n4 * n6) = n0) → (((n4 * n7) = n1) → (((n5 * n8) = n2) → (((n5 * n9) = n3) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n6) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n7) → False)) → False) → (n10 = (Nat.succ 0))))) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n8) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n9) → False)) → False) → (n10 = (Nat.succ 0))))) → (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n7) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n9) → False)) → False) → (((((n0 * n3) = (n2 * n1)) → (((n6 = n8) → ((n7 = n9) → False)) → False)) → (((((n6 = n8) → ((n7 = n9) → False)) → False) → ((n0 * n3) = (n2 * n1))) → False)) → False))))))))))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n0)) → ((∃ n11 : Nat, ((n10 * n11) = n2)) → (n10 = (Nat.succ 0))))) → ((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n1)) → ((∃ n11 : Nat, ((n10 * n11) = n3)) → (n10 = (Nat.succ 0))))) → (((∃ n10 : Nat, ((n4 * n10) = n0)) ∧ ((∃ n10 : Nat, ((n4 * n10) = n3)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n0)) → ((∃ n11 : Nat, ((n10 * n11) = n3)) → (∃ n11 : Nat, ((n10 * n11) = n4))))))) → (((∃ n10 : Nat, ((n5 * n10) = n1)) ∧ ((∃ n10 : Nat, ((n5 * n10) = n2)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n1)) → ((∃ n11 : Nat, ((n10 * n11) = n2)) → (∃ n11 : Nat, ((n10 * n11) = n5))))))) → ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n4)) → ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n5)) → (((n4 * n6) = n0) → (((n5 * n7) = n1) → (((n5 * n8) = n2) → (((n4 * n9) = n3) → ((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = (n6 * n7))) → ((∃ n11 : Nat, ((n10 * n11) = (n8 * n9))) → (n10 = (Nat.succ 0))))) ∧ ((∃ n10 : Nat, (((n4 * n5) * n10) = (n0 * n1))) ∧ ((∃ n10 : Nat, (((n4 * n5) * n10) = (n2 * n3))) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = (n0 * n1))) → ((∃ n11 : Nat, ((n10 * n11) = (n2 * n3))) → (∃ n11 : Nat, ((n10 * n11) = (n4 * n5))))))))))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n4)) → ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n5)) → (((n4 * n6) = n0) → (((n4 * n7) = n1) → (((n5 * n8) = n2) → (((n5 * n9) = n3) → ((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n6)) → ((∃ n11 : Nat, ((n10 * n11) = n7)) → (n10 = (Nat.succ 0))))) → ((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n8)) → ((∃ n11 : Nat, ((n10 * n11) = n9)) → (n10 = (Nat.succ 0))))) → ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n7)) → ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n9)) → ((((n0 * n3) = (n2 * n1)) → ((n6 = n8) ∧ (n7 = n9))) ∧ (((n6 = n8) ∧ (n7 = n9)) → ((n0 * n3) = (n2 * n1))))))))))))))))))))))))) :=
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
