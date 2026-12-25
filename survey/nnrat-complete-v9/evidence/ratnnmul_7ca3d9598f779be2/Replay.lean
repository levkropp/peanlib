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
= 2 89
imp 171 5
all 172
imp 173 5
= 2 93
imp 175 5
all 176
imp 177 5
imp 178 16
imp 174 179
all 180
* 93 15
* 14 0
+ 182 183
+ 184 1
* 14 15
+ 186 183
= 185 187
imp 188 5
all 189
imp 190 5
= 0 14
imp 16 5
imp 192 193
imp 194 5
imp 191 195
imp 181 196
all 197
all 198
= 80 93
imp 200 5
all 201
imp 202 5
= 2 14
= 1 14
imp 204 205
imp 203 206
all 207
all 208
imp 209 5
imp 199 210
imp 211 5
imp 212 5
imp 170 213
imp 214 5"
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
= 65 8
bot
imp 94 95
all 96
imp 97 95
all 98
= 61 8
imp 100 95
all 101
imp 102 95
all 103
= 65 1
imp 105 95
all 106
imp 107 95
all 108
= 11 8
imp 110 95
all 111
imp 112 95
all 113
= 5 8
imp 115 95
all 116
imp 117 95
all 118
= 8 0
= 28 8
imp 121 95
all 122
imp 123 95
imp 120 124
all 125
all 126
v n3
+ 128 0
= 129 20
imp 130 95
all 131
imp 132 95
= 129 8
imp 134 95
all 135
imp 136 95
imp 124 137
imp 133 138
all 139
all 140
all 141
v n4
+ 143 0
= 144 128
imp 145 95
all 146
imp 147 95
+ 143 20
+ 149 0
+ 128 8
= 150 151
imp 152 95
all 153
imp 154 95
imp 124 155
imp 148 156
all 157
all 158
all 159
all 160
* 143 20
+ 162 0
* 128 8
= 163 164
imp 165 95
all 166
imp 167 95
imp 124 168
imp 148 169
all 170
all 171
all 172
all 173
+ 151 0
= 175 21
imp 176 95
all 177
imp 178 95
imp 179 133
all 180
all 181
all 182
s 20
+ 184 0
= 185 9
imp 186 95
all 187
imp 188 95
imp 124 189
all 190
all 191
= 10 8
imp 193 95
all 194
imp 195 95
imp 196 95
all 197
= 185 8
imp 199 95
all 200
imp 201 95
imp 120 95
imp 202 203
all 204
all 205
= 0 1
imp 207 95
s 0
= 8 209
imp 210 95
all 211
imp 212 95
imp 208 213
all 214
imp 124 95
= 11 20
imp 217 95
all 218
imp 219 95
imp 216 220
all 221
all 222
imp 203 202
imp 124 224
all 225
all 226
imp 220 120
imp 124 228
all 229
all 230
= 11 1
imp 232 207
all 233
all 234
* 20 209
* 8 209
= 236 237
imp 238 40
imp 133 239
all 240
all 241
all 242
all 239
all 244
all 245
imp 232 95
all 247
imp 248 95
imp 249 207
all 250
= 65 20
imp 252 95
all 253
imp 254 95
imp 255 255
imp 108 256
all 257
imp 258 95
imp 98 259
imp 260 95
imp 261 95
imp 108 262
imp 263 95
all 264
+ 57 0
= 266 8
imp 267 95
all 268
imp 269 95
imp 270 213
all 271
= 266 9
imp 273 95
all 274
imp 275 95
all 276
s 128
= 10 278
imp 279 95
all 280
imp 281 95
* 278 0
+ 283 8
= 284 20
imp 285 95
all 286
imp 287 95
imp 288 95
imp 282 289
imp 290 95
imp 291 95
all 292
imp 293 95
all 294
all 295
= 10 128
imp 297 95
all 298
imp 299 95
+ 75 0
= 301 128
imp 302 95
imp 300 303
imp 304 95
imp 305 95
all 306
imp 307 95
imp 308 95
all 309
imp 310 95
imp 270 311
all 312
all 313
= 20 1
= 0 128
imp 315 316
= 266 128
imp 318 95
all 319
imp 320 95
* 128 0
+ 322 8
= 323 143
imp 324 95
all 325
imp 326 95
imp 327 95
imp 300 328
imp 329 95
imp 321 330
imp 331 95
imp 317 332
imp 333 95
imp 305 334
all 335
all 336
all 337
all 338
= 8 1
= 0 20
imp 340 341
= 266 20
imp 343 95
all 344
imp 345 95
= 10 20
imp 347 95
all 348
imp 349 95
+ 76 8
= 351 128
imp 352 95
all 353
imp 354 95
imp 355 95
imp 350 356
imp 357 95
imp 346 358
imp 359 95
imp 342 360
imp 361 95
imp 362 95
all 363
imp 364 95
all 365
all 366
imp 189 124
all 368
all 369
= 65 128
imp 371 95
all 372
imp 373 95
= 65 143
imp 375 95
all 376
imp 377 95
imp 374 255
imp 378 379
all 380
imp 381 95
imp 255 382
imp 383 95
imp 384 95
imp 374 385
imp 386 95
imp 378 255
imp 374 388
all 389
imp 390 95
imp 374 391
imp 392 95
imp 393 95
imp 255 394
imp 395 95
imp 387 396
all 397
all 398
all 399
= 322 20
imp 401 95
all 402
imp 403 95
= 322 21
imp 405 95
all 406
imp 407 95
= 322 8
imp 409 95
all 410
imp 411 95
imp 408 412
imp 404 413
all 414
all 415
all 416
imp 408 404
imp 412 418
all 419
all 420
all 421
+ 20 164
+ 1 322
= 423 424
imp 425 95
all 426
imp 427 95
imp 428 95
all 429
imp 430 95
= 76 8
imp 432 95
all 433
imp 434 95
imp 431 435
all 436
all 437
v n5
* 439 8
+ 143 440
* 439 0
+ 128 442
= 441 443
imp 444 95
all 445
imp 446 95
imp 447 95
all 448
imp 449 95
+ 128 440
+ 20 442
= 451 452
imp 453 95
all 454
imp 455 95
imp 456 95
all 457
imp 458 95
= 441 452
imp 460 95
all 461
imp 462 95
imp 463 95
all 464
imp 465 95
imp 459 466
imp 450 467
all 468
all 469
all 470
all 471
* 143 8
+ 128 473
* 143 0
+ 20 475
= 474 476
imp 477 95
all 478
imp 479 95
imp 480 95
all 481
imp 482 95
+ 20 473
+ 128 475
= 484 485
imp 486 95
all 487
imp 488 95
imp 489 95
all 490
imp 491 95
imp 483 492
all 493
all 494
all 495
= 475 128
imp 497 95
all 498
imp 499 95
imp 483 459
imp 500 501
all 502
all 503
all 504
all 505
imp 435 431
all 507
all 508
= 65 439
imp 510 95
all 511
imp 512 95
imp 513 255
imp 378 514
all 515
imp 516 95
imp 378 517
imp 518 95
imp 519 95
imp 374 520
imp 521 95
imp 374 514
all 523
imp 524 95
imp 378 525
imp 526 95
imp 527 95
imp 255 528
imp 529 95
imp 522 530
imp 450 531
all 532
all 533
all 534
all 535
imp 315 340
= 10 143
imp 538 95
all 539
imp 540 95
* 128 20
+ 542 0
= 543 143
imp 544 95
imp 541 545
imp 546 95
imp 547 95
all 548
imp 549 95
imp 321 550
imp 551 95
imp 537 552
imp 553 95
imp 305 554
all 555
all 556
all 557
all 558
imp 340 207
imp 346 308
imp 561 95
imp 560 562
imp 563 95
imp 564 95
all 565
imp 566 95
all 567
all 568
imp 216 350
all 570
all 571
s 143
+ 573 0
s 439
= 574 575
imp 576 95
all 577
imp 578 95
* 573 8
+ 580 128
= 581 439
* 573 0
+ 583 20
= 584 439
imp 585 220
imp 582 586
imp 579 587
all 588
all 589
all 590
all 591
all 592
all 593
+ 278 0
= 595 439
imp 596 95
all 597
imp 598 95
* 143 128
+ 600 20
= 601 439
imp 602 95
imp 599 603
imp 604 95
= 10 439
imp 606 95
all 607
imp 608 95
+ 473 0
= 610 439
imp 611 95
imp 609 612
imp 613 95
= 128 8
= 20 0
imp 616 95
imp 615 617
imp 618 95
imp 614 619
imp 605 620
all 621
all 622
all 623
all 624
all 625
all 626
imp 334 305
imp 554 628
imp 321 629
all 630
all 631
all 632
all 633
imp 334 302
imp 554 635
all 636
all 637
all 638
all 639
+ 143 322
= 423 641
imp 642 95
all 643
imp 644 95
imp 645 95
all 646
imp 647 95
imp 362 648
all 649
all 650
all 651
= 128 1
= 8 20
imp 653 654
= 266 143
imp 656 95
all 657
imp 658 95
= 185 143
imp 660 95
all 661
imp 662 95
+ 475 20
= 664 128
imp 665 95
all 666
imp 667 95
imp 668 95
imp 663 669
imp 670 95
imp 659 671
imp 672 95
imp 655 673
imp 674 95
imp 513 388
all 676
imp 677 95
imp 374 678
imp 679 95
imp 680 95
imp 378 681
imp 682 95
imp 530 683
imp 675 684
all 685
all 686
all 687
all 688
= 28 128
imp 690 95
all 691
imp 692 95
imp 387 95
all 694
imp 695 95
imp 693 696
all 697
all 698
all 699
all 696
all 701
imp 435 412
imp 404 703
all 704
all 705
all 706
* 542 0
= 708 164
imp 709 95
all 710
imp 711 95
imp 435 712
all 713
all 714
all 715
imp 315 95
imp 712 435
imp 717 718
all 719
all 720
all 721
= 322 439
imp 723 95
all 724
imp 725 95
= 322 143
imp 727 95
all 728
imp 729 95
v n6
= 65 731
imp 732 95
all 733
imp 734 95
imp 513 378
imp 735 736
all 737
imp 738 95
imp 730 739
imp 740 95
imp 741 95
imp 726 742
imp 743 95
* 20 439
= 65 745
imp 746 95
all 747
imp 748 95
* 20 143
= 65 750
imp 751 95
all 752
imp 753 95
* 20 128
= 65 755
imp 756 95
all 757
imp 758 95
imp 754 759
imp 749 760
imp 744 761
all 762
all 763
all 764
all 765
all 766
imp 120 435
all 768
all 769
= 0 57
imp 255 771
imp 374 772
all 773
= 61 20
imp 775 95
all 776
imp 777 95
= 65 57
imp 779 95
all 780
imp 781 95
imp 255 782
imp 374 783
all 784
imp 785 95
imp 103 786
imp 787 95
imp 788 95
imp 778 789
imp 790 95
imp 774 791
all 792
all 793
= 322 75
imp 795 95
all 796
imp 797 95
imp 404 798
all 799
all 800
all 801
imp 374 771
imp 255 803
all 804
= 65 542
imp 806 95
all 807
imp 808 95
imp 809 374
imp 374 809
imp 811 95
imp 810 812
imp 813 95
imp 805 814
all 815
all 816
all 817
imp 378 771
imp 255 819
all 820
imp 809 255
imp 255 809
imp 823 95
imp 822 824
imp 825 95
imp 821 826
all 827
all 828
all 829
imp 378 772
all 831
imp 774 832
imp 404 833
all 834
all 835
all 836
imp 774 805
all 838
all 839
= 28 75
imp 841 95
all 842
imp 843 95
imp 270 844
all 845
all 846
imp 208 124
imp 435 848
all 849
all 850
= 54 8
imp 852 95
all 853
imp 854 95
imp 855 207
all 856
imp 255 120
imp 435 858
all 859
all 860
imp 782 771
all 862
imp 513 803
all 864
imp 832 865
imp 435 866
imp 500 867
all 868
all 869
all 870
all 871
= 76 143
imp 873 95
all 874
imp 875 95
= 76 128
imp 877 95
all 878
imp 879 95
imp 378 374
imp 513 881
all 882
imp 883 95
imp 880 884
imp 885 95
imp 886 95
imp 876 887
imp 888 95
* 8 20
* 890 0
* 8 143
= 891 892
imp 893 95
all 894
imp 895 95
* 8 128
= 891 897
imp 898 95
all 899
imp 900 95
all 761
imp 902 95
imp 901 903
imp 904 95
imp 905 95
imp 896 906
imp 907 95
imp 889 908
all 909
all 910
all 911
all 912
imp 202 95
imp 914 220
all 915
all 916
+ 128 20
= 918 11
imp 616 919
imp 615 920
all 921
all 922
all 923
all 924
= 209 266
all 926
* 1 20
+ 928 0
= 8 929
imp 120 930
all 931
all 932
all 933
= 542 65
imp 616 935
imp 615 936
all 937
all 938
all 939
all 940
* 439 143
= 942 20
* 439 128
= 944 8
+ 475 128
* 439 946
= 947 351
imp 945 948
imp 943 949
all 950
all 951
all 952
all 953
all 954
all 955
+ 731 439
= 957 20
+ 143 128
= 959 8
* 731 0
+ 961 143
+ 442 128
+ 962 963
= 964 351
imp 960 965
imp 958 966
all 967
all 968
all 969
all 970
all 971
all 972
all 973
= 266 75
imp 975 95
all 976
imp 977 95
imp 270 978
imp 346 979
all 980
all 981
= 65 600
imp 983 95
all 984
imp 985 95
imp 986 772
all 987
imp 774 988
imp 832 989
all 990
all 991
all 992
imp 378 803
all 994
imp 513 772
all 996
= 65 942
imp 998 95
all 999
imp 1000 95
imp 809 771
imp 1001 1002
all 1003
imp 832 1004
imp 997 1005
imp 995 1006
imp 865 1007
all 1008
all 1009
all 1010
all 1011
= 75 143
imp 877 774
imp 1013 1014
imp 321 1015
imp 744 1016
all 1017
all 1018
all 1019
all 1020
all 1021
* 20 57
* 1 8
+ 1023 1024
+ 1025 0
* 1 57
+ 1027 1024
= 1026 1028
imp 1029 95
all 1030
imp 1031 95
imp 771 95
imp 340 1033
imp 1034 95
imp 1032 1035
imp 774 1036
all 1037
all 1038
imp 105 207
imp 346 1040
all 1041
all 1042
imp 1043 95
imp 1039 1044
imp 1045 95
v n11
= 65 1047
imp 1048 95
all 1049
imp 1050 95
v n9
= 65 1052
imp 1053 95
all 1054
imp 1055 95
imp 1056 771
imp 1051 1057
all 1058
v n10
= 65 1060
imp 1061 95
all 1062
imp 1063 95
v n8
= 65 1065
imp 1066 95
all 1067
imp 1068 95
imp 1069 771
imp 1064 1070
all 1071
= 961 1060
imp 1073 95
all 1074
imp 1075 95
v n7
= 961 1077
imp 1078 95
all 1079
imp 1080 95
= 65 1077
imp 1082 95
all 1083
imp 1084 95
imp 1069 1085
imp 1051 1086
all 1087
imp 1088 95
imp 1081 1089
imp 1090 95
imp 1091 95
imp 1076 1092
imp 1093 95
= 442 1052
imp 1095 95
all 1096
imp 1097 95
= 442 1065
imp 1099 95
all 1100
imp 1101 95
imp 1056 735
imp 1064 1103
all 1104
imp 1105 95
imp 1102 1106
imp 1107 95
imp 1108 95
imp 1098 1109
imp 1110 95
= 266 731
imp 1112 95
all 1113
imp 1114 95
= 266 439
imp 1116 95
all 1117
imp 1118 95
= 944 1052
= 162 1065
= 473 1077
= 442 731
* 731 439
* 1124 0
* 1060 1052
= 1125 1126
imp 1127 95
all 1128
imp 1129 95
* 1065 1077
= 1125 1131
imp 1132 95
all 1133
imp 1134 95
* 1047 1060
= 65 1136
imp 1137 95
all 1138
imp 1139 95
* 1052 1065
= 65 1141
imp 1142 95
all 1143
imp 1144 95
* 1077 731
= 65 1146
imp 1147 95
all 1148
imp 1149 95
imp 1145 1150
imp 1140 1151
all 1152
imp 1153 95
imp 1135 1154
imp 1155 95
imp 1156 95
imp 1130 1157
imp 1158 95
imp 1159 95
imp 1004 1160
imp 1161 95
imp 1123 1162
imp 1122 1163
imp 1121 1164
imp 1120 1165
imp 1119 1166
imp 1115 1167
imp 1111 1168
imp 1094 1169
imp 1072 1170
imp 1059 1171
all 1172
all 1173
all 1174
all 1175
all 1176
all 1177
all 1178
all 1179
all 1180
all 1181
hyp
imp 735 819
all 1184
imp 513 819
all 1186
imp 735 772
all 1188
= 65 1124
imp 1190 95
all 1191
imp 1192 95
= 65 162
imp 1194 95
all 1195
imp 1196 95
imp 1197 771
imp 1193 1198
all 1199
imp 997 1200
imp 1189 1201
imp 1187 1202
imp 1185 1203
imp 1085 803
all 1205
imp 735 803
all 1207
imp 1085 772
all 1209
imp 1150 1002
all 1211
imp 1189 1212
imp 1210 1213
imp 1208 1214
imp 1206 1215
all 1216
imp 1069 803
all 1218
imp 1069 772
all 1220
* 1065 143
= 65 1222
imp 1223 95
all 1224
imp 1225 95
imp 1226 1002
all 1227
imp 832 1228
imp 1221 1229
imp 995 1230
imp 1219 1231
all 1232
all 1233
spec 1011 128 1183
spec 1234 20 1235
spec 1217 8 1236
spec 1204 0 1237
= 76 1065
imp 1239 95
all 1240
imp 1241 95
= 475 1060
imp 1243 95
all 1244
imp 1245 95
= 442 1047
imp 1247 95
all 1248
imp 1249 95
v n12
= 65 1251
imp 1252 95
all 1253
imp 1254 95
imp 1255 772
all 1256
imp 1257 1185
imp 412 1258
imp 1250 1259
= 961 1251
imp 1261 95
all 1262
imp 1263 95
v n13
= 65 1265
imp 1266 95
all 1267
imp 1268 95
imp 1269 772
all 1270
imp 1271 1206
imp 435 1272
imp 1264 1273
all 1274
* 1077 0
= 1276 128
imp 1277 95
all 1278
imp 1279 95
imp 832 1219
imp 435 1281
imp 1280 1282
all 1283
all 1284
spec 871 128 1183
spec 1285 1052 1286
spec 1275 8 1287
spec 1260 1077 1288
* 128 439
= 1290 1052
spec 1244 439 1183
* 143 731
= 1293 0
* 731 143
= 0 1295
* 0 731
= 961 1297
spec 72 439 1183
spec 1298 128 1299
refl 944
law 1301
subst 1296 944 1290 1300 1302
subst 1294 944 1052 1183 1303
mp 1291 1292 1304
intro 1305
mp 1246 1289 1306
= 892 1077
spec 1240 143 1183
= 745 0
* 439 20
= 0 1311
* 0 439
= 442 1313
spec 72 143 1183
spec 1314 8 1315
refl 473
law 1317
subst 1312 473 892 1316 1318
subst 1310 473 1077 1183 1319
mp 1308 1309 1320
intro 1321
mp 1242 1307 1322
mp 1059 1323 1183
mp 865 1238 1324
= 961 1052
imp 1326 95
all 1327
imp 1328 95
imp 1064 1085
imp 1051 1330
all 1331
imp 1332 95
imp 1329 1333
imp 1334 95
imp 1335 95
imp 1076 1336
imp 1337 95
imp 1099 997
imp 1120 1339
imp 1115 1340
imp 1338 1341
= 1276 1047
imp 1343 95
all 1344
imp 1345 95
= 1276 1060
imp 1347 95
all 1348
imp 1349 95
imp 1051 1069
imp 1255 1351
all 1352
imp 1353 95
imp 1350 1354
imp 1355 95
imp 1356 95
imp 1346 1357
imp 1358 95
= 266 1077
imp 1360 95
all 1361
imp 1362 95
* 731 8
= 1364 1060
imp 1326 774
imp 1365 1366
imp 1363 1367
imp 1359 1368
all 1369
= 322 1251
imp 1371 95
all 1372
imp 1373 95
= 322 1047
imp 1375 95
all 1376
imp 1377 95
imp 1255 378
imp 1269 1379
all 1380
imp 1381 95
imp 1378 1382
imp 1383 95
imp 1384 95
imp 1374 1385
imp 1386 95
= 75 1047
= 76 1060
imp 1389 774
imp 1388 1390
imp 321 1391
imp 1387 1392
all 1393
all 1394
= 322 1265
imp 1396 95
all 1397
imp 1398 95
v n14
= 65 1400
imp 1401 95
all 1402
imp 1403 95
imp 1404 736
all 1405
imp 1406 95
imp 730 1407
imp 1408 95
imp 1409 95
imp 1399 1410
imp 1411 95
= 75 1251
imp 1413 1014
imp 321 1414
imp 1412 1415
all 1416
all 1417
all 1418
spec 1021 1065 1183
spec 1419 1077 1420
spec 1395 143 1421
spec 1370 20 1422
spec 1342 8 1423
mp 1111 1424 1183
mp 1119 1425 1183
mp 1121 1426 1183
mp 1122 1427 1183
mp 995 1325 1428
= 1276 1065
imp 1430 95
all 1431
imp 1432 95
imp 1056 1069
imp 1255 1434
all 1435
imp 1436 95
imp 1433 1437
imp 1438 95
imp 1439 95
imp 1346 1440
imp 1441 95
= 1295 1060
imp 1078 1189
imp 1443 1444
imp 1363 1445
imp 1442 1446
* 1065 0
= 1448 1251
imp 1449 95
all 1450
imp 1451 95
= 1448 1052
imp 1453 95
all 1454
imp 1455 95
imp 1064 1056
imp 1269 1457
all 1458
imp 1459 95
imp 1456 1460
imp 1461 95
imp 1462 95
imp 1452 1463
imp 1464 95
= 266 1065
imp 1466 95
all 1467
imp 1468 95
* 1077 8
= 1470 1047
imp 1430 774
imp 1471 1472
imp 1469 1473
imp 1465 1474
all 1475
= 322 1060
imp 1477 95
all 1478
imp 1479 95
imp 1051 378
imp 1404 1481
all 1482
imp 1483 95
imp 1480 1484
imp 1485 95
imp 1486 95
imp 1399 1487
imp 1488 95
= 76 1052
imp 1490 774
imp 1413 1491
imp 321 1492
imp 1489 1493
all 1494
all 1495
= 322 1400
imp 1497 95
all 1498
imp 1499 95
v n15
= 65 1501
imp 1502 95
all 1503
imp 1504 95
imp 1505 736
all 1506
imp 1507 95
imp 730 1508
imp 1509 95
imp 1510 95
imp 1500 1511
imp 1512 95
= 75 1265
imp 1514 1014
imp 321 1515
imp 1513 1516
all 1517
all 1518
all 1519
spec 1021 1052 1183
spec 1520 731 1521
spec 1496 439 1522
spec 1476 128 1523
spec 1447 0 1524
mp 1094 1525 1183
mp 1115 1526 1183
mp 1120 1527 1183
mp 1123 1528 1183
mp 997 1429 1529
= 322 1052
imp 1531 95
all 1532
imp 1533 95
imp 1051 772
all 1535
imp 1536 865
imp 435 1537
imp 1246 1538
imp 1257 1208
imp 435 1540
imp 1250 1541
all 1542
= 961 128
imp 1544 95
all 1545
imp 1546 95
imp 832 1206
imp 435 1548
imp 1547 1549
all 1550
all 1551
spec 871 20 1183
spec 1552 1065 1553
spec 1543 0 1554
spec 1539 731 1555
= 750 1065
spec 1532 143 1183
= 1290 0
= 0 944
spec 1314 20 1315
refl 162
law 1562
subst 1560 162 750 1561 1563
subst 1559 162 1065 1183 1564
mp 1557 1558 1565
intro 1566
mp 1534 1556 1567
= 1313 731
spec 1083 439 1183
* 8 731
= 1571 0
= 0 1364
spec 1298 0 1299
refl 442
law 1575
subst 1573 442 1313 1574 1576
subst 1572 442 731 1183 1577
mp 1569 1570 1578
intro 1579
mp 1085 1568 1580
mp 1072 1581 1183
mp 832 1530 1582
mp 1004 1183 1583
* 1251 1047
= 65 1585
imp 1586 95
all 1587
imp 1588 95
= 65 1126
imp 1590 95
all 1591
imp 1592 95
imp 1593 255
imp 1589 1594
all 1595
imp 1596 95
imp 1145 1597
imp 1598 95
imp 1599 95
imp 1140 1600
imp 1601 95
* 942 57
* 1124 57
= 1604 0
* 143 439
= 0 1124
spec 1298 143 1299
refl 942
law 1609
subst 1607 942 1606 1608 1610
* 1606 57
spec 59 1606 1183
= 1604 58
refl 1603
law 1615
subst 1614 942 1606 1608 1616
subst 1605 1612 1606 1613 1617
subst 1605 1606 942 1611 1618
* 1146 57
* 1620 0
= 1621 1136
imp 1622 95
all 1623
imp 1624 95
= 1621 8
imp 1626 95
all 1627
imp 1628 95
* 1131 57
= 65 1630
imp 1631 95
all 1632
imp 1633 95
imp 255 1634
imp 1589 1635
all 1636
imp 1637 95
imp 1629 1638
imp 1639 95
imp 1640 95
imp 1625 1641
imp 1642 95
* 942 65
* 1124 75
= 1645 0
* 473 442
* 1311 1364
= 1648 0
* 1077 442
* 1065 1364
= 1651 1448
refl 1650
law 1653
subst 1652 442 731 1183 1654
* 0 1364
= 1648 1656
refl 1647
law 1658
subst 1657 473 1077 1183 1659
subst 1649 1650 1146 1655 1660
* 8 1606
* 0 1662
= 0 1648
* 892 1313
* 745 1571
= 1666 0
* 0 1606
* 8 1668
* 439 731
* 8 1670
* 20 1671
= 1672 0
* 70 1606
* 8 76
= 891 1675
spec 92 0 1183
spec 91 8 1677
spec 1676 1606 1678
* 65 1606
* 75 1670
* 0 1670
= 1681 1682
* 0 20
= 76 1684
spec 72 8 1183
spec 1685 0 1686
refl 1680
law 1688
subst 1683 65 70 1687 1689
= 0 1681
* 164 0
* 128 65
= 1692 1693
all 1694
spec 92 8 1183
spec 1695 0 1696
spec 90 1606 1697
subst 1691 1680 1669 1698 1689
subst 1673 1680 1674 1690 1699
subst 1673 1674 1663 1679 1700
* 143 1313
* 8 1702
* 439 1571
* 20 1704
= 1705 76
= 1704 0
* 0 143
* 1708 439
* 8 439
* 1710 0
* 8 442
= 1711 1712
spec 91 143 1677
spec 1713 439 1714
* 475 439
* 440 731
= 1717 1297
spec 1314 0 1315
refl 1716
law 1720
subst 1718 475 1708 1719 1721
= 0 1717
* 440 0
* 439 65
= 1724 1725
* 1364 0
* 731 65
= 1727 1728
all 1729
spec 92 143 1183
spec 1730 0 1731
spec 1726 439 1732
subst 1723 1716 1702 1733 1721
subst 1707 1716 1709 1722 1734
subst 1707 1709 1668 1715 1735
refl 1703
law 1737
subst 1706 1702 1668 1736 1738
* 745 0
* 20 442
= 1740 1741
spec 1695 143 1696
spec 1742 1313 1743
subst 1667 1703 1669 1739 1744
subst 1667 1669 1663 1701 1745
* 892 442
* 745 1364
= 1748 1740
refl 1747
law 1750
subst 1749 442 1313 1574 1751
subst 1657 473 892 1316 1659
subst 1649 1747 1665 1752 1753
subst 1649 1665 1663 1746 1754
subst 1664 1647 1663 1755 1659
* 1606 70
* 1670 890
= 1758 0
* 0 1710
* 143 1760
* 20 731
* 8 1762
* 439 1763
= 1764 0
* 143 1710
* 0 1766
* 439 1762
* 8 1768
= 1769 65
= 1768 0
* 892 439
spec 1742 439 1743
* 473 439
* 1311 731
= 1775 1297
refl 1774
law 1777
subst 1776 473 892 1316 1778
= 0 1775
* 1311 0
* 439 76
= 1781 1782
spec 1730 8 1731
spec 1783 439 1784
subst 1780 1774 1766 1785 1778
subst 1771 1774 1772 1779 1786
subst 1771 1772 1662 1773 1787
refl 1767
law 1789
subst 1770 1766 1662 1788 1790
* 1708 1710
spec 1713 1710 1714
* 475 1710
* 440 1762
* 0 1762
= 1795 1796
refl 1794
law 1798
subst 1797 475 1708 1719 1799
= 0 1795
spec 1726 1710 1732
subst 1801 1794 1761 1802 1799
subst 1765 1794 1792 1800 1803
subst 1765 1792 1767 1793 1804
subst 1765 1767 1663 1791 1805
* 439 70
* 143 1807
* 731 890
* 439 1809
= 1810 442
= 1809 0
* 0 440
* 731 20
* 8 1814
= 1815 65
spec 1298 8 1299
refl 1813
law 1818
subst 1816 440 1710 1817 1819
* 1313 8
* 1571 0
* 8 961
= 1822 1823
spec 91 439 1677
spec 1824 8 1825
* 442 8
* 1364 20
= 1828 1684
refl 1827
law 1830
subst 1829 442 1313 1574 1831
= 0 1828
* 1470 0
* 1077 65
= 1834 1835
all 1836
spec 92 439 1183
spec 1837 0 1838
spec 1729 8 1839
subst 1833 1827 1807 1840 1831
subst 1812 1827 1821 1832 1841
subst 1812 1821 1813 1826 1842
subst 1812 1813 1760 1820 1843
refl 1808
law 1845
subst 1811 1807 1760 1844 1846
* 1670 0
* 439 961
= 1848 1849
spec 1730 439 1731
spec 1850 70 1851
subst 1759 1808 1761 1847 1852
subst 1759 1761 1663 1806 1853
* 1606 65
* 1670 75
= 1856 1848
refl 1855
law 1858
subst 1857 65 70 1687 1859
* 0 75
= 1645 1861
refl 1644
law 1863
subst 1862 942 1606 1608 1864
subst 1646 1855 1757 1860 1865
subst 1646 1757 1663 1854 1866
subst 1646 1663 1647 1756 1867
subst 1646 1647 1146 1661 1868
* 1146 542
= 1621 1870
imp 1871 95
all 1872
imp 1873 95
* 1131 600
= 65 1875
imp 1876 95
all 1877
imp 1878 95
imp 1879 1634
imp 255 1880
all 1881
imp 1882 95
imp 1874 1883
imp 1884 95
imp 1885 95
imp 1629 1886
imp 1887 95
* 942 542
* 1124 600
= 1890 0
* 944 162
* 1295 944
= 1893 0
* 1052 162
* 1060 944
* 1060 0
= 1896 1897
refl 1895
law 1899
subst 1898 162 1065 1183 1900
* 0 944
= 1893 1902
refl 1892
law 1904
subst 1903 944 1052 1183 1905
subst 1894 1895 1141 1901 1906
* 128 1606
* 20 1908
= 0 1893
* 1290 750
* 1293 1290
= 1912 0
* 20 1606
* 128 1914
* 128 1670
* 143 1916
= 1917 0
* 755 1606
* 128 143
* 1920 0
* 128 475
= 1921 1922
* 473 0
* 143 65
= 1924 1925
all 1926
spec 92 20 1183
spec 1927 128 1928
spec 1923 1606 1929
* 542 1606
* 600 1670
= 1932 1682
= 475 1708
spec 72 128 1183
spec 1934 20 1935
refl 1931
law 1937
subst 1933 542 755 1936 1938
= 0 1932
* 600 0
* 143 322
= 1941 1942
all 1726
spec 92 128 1183
spec 1944 20 1945
spec 1943 1606 1946
subst 1940 1931 1915 1947 1938
subst 1918 1931 1919 1939 1948
subst 1918 1919 1909 1930 1949
* 439 750
* 128 1951
* 731 1290
* 143 1953
= 1954 475
= 1953 0
* 20 942
* 128 1124
= 1958 322
refl 1957
law 1960
subst 1959 942 1606 1608 1961
* 745 143
* 128 731
* 1964 0
* 128 961
= 1965 1966
spec 1927 439 1928
spec 1967 143 1968
* 1311 143
* 731 128
* 1971 439
= 1972 1313
spec 1298 20 1299
refl 1970
law 1975
subst 1973 1311 745 1974 1976
= 0 1972
* 1971 0
* 731 322
= 1979 1980
spec 1837 20 1838
spec 1981 143 1982
subst 1978 1970 1951 1983 1976
subst 1956 1970 1963 1977 1984
subst 1956 1963 1957 1969 1985
subst 1956 1957 1914 1962 1986
refl 1952
law 1988
subst 1955 1951 1914 1987 1989
* 1293 0
* 143 961
= 1991 1992
spec 1944 439 1945
spec 1993 750 1994
subst 1913 1952 1915 1990 1995
subst 1913 1915 1909 1950 1996
* 1290 162
* 1293 944
= 1999 1991
refl 1998
law 2001
subst 2000 162 750 1561 2002
subst 1903 944 1290 1300 1905
subst 1894 1998 1911 2003 2004
subst 1894 1911 1909 1997 2005
subst 1910 1892 1909 2006 1905
* 1606 755
* 1670 1920
= 2009 0
* 20 1290
* 143 2011
* 128 1293
* 439 2013
= 2014 0
* 143 1290
* 20 2016
* 439 1293
* 128 2018
= 2019 322
= 2018 0
* 1920 439
* 1606 0
* 143 442
= 2023 2024
spec 1944 143 1945
spec 2025 439 2026
* 600 439
* 942 731
= 2029 1297
spec 1314 128 1315
refl 2028
law 2032
subst 2030 600 1920 2031 2033
= 0 2029
* 942 0
* 439 475
= 2036 2037
spec 1730 128 1731
spec 2038 439 2039
subst 2035 2028 2016 2040 2033
subst 2021 2028 2022 2034 2041
subst 2021 2022 1908 2027 2042
refl 2017
law 2044
subst 2020 2016 1908 2043 2045
* 750 1290
* 1290 0
* 128 442
= 2048 2049
spec 1927 143 1928
spec 2050 1290 2051
* 162 1290
* 944 1293
* 0 1293
= 2054 2055
refl 2053
law 2057
subst 2056 162 750 1561 2058
= 0 2054
* 944 0
* 439 322
= 2061 2062
spec 1730 20 1731
spec 2063 1290 2064
subst 2060 2053 2012 2065 2058
subst 2015 2053 2047 2059 2066
subst 2015 2047 2017 2052 2067
subst 2015 2017 1909 2046 2068
* 439 755
* 143 2070
* 731 1920
* 439 2072
= 2073 442
= 2072 0
* 20 944
* 128 1295
= 2077 322
refl 2076
law 2079
subst 2078 944 1290 1300 2080
* 745 128
spec 1967 128 1968
* 1311 128
* 1971 143
= 2085 1708
refl 2084
law 2087
subst 2086 1311 745 1974 2088
= 0 2085
spec 1981 128 1982
subst 2090 2084 2070 2091 2088
subst 2075 2084 2082 2089 2092
subst 2075 2082 2076 2083 2093
subst 2075 2076 2011 2081 2094
refl 2071
law 2096
subst 2074 2070 2011 2095 2097
spec 1850 755 1851
subst 2010 2071 2012 2098 2099
subst 2010 2012 1909 2069 2100
* 1606 542
* 1670 600
= 2103 1848
refl 2102
law 2105
subst 2104 542 755 1936 2106
* 0 600
= 1890 2108
refl 1889
law 2110
subst 2109 942 1606 1608 2111
subst 1891 2102 2008 2107 2112
subst 1891 2008 1909 2101 2113
subst 1891 1909 1892 2007 2114
subst 1891 1892 1141 1907 2115
= 61 600
imp 2117 95
all 2118
imp 2119 95
= 61 75
imp 2121 95
all 2122
imp 2123 95
imp 809 782
imp 1001 2125
all 2126
imp 2127 95
imp 2124 2128
imp 2129 95
imp 2130 95
imp 2120 2131
imp 2132 95
= 61 942
imp 2134 95
all 2135
imp 2136 95
= 61 542
imp 2138 95
all 2139
imp 2140 95
imp 986 782
imp 1193 2142
all 2143
imp 2144 95
imp 2141 2145
imp 2146 95
imp 2147 95
imp 2137 2148
imp 2149 95
* 8 57
* 2151 0
* 8 942
= 2152 2153
imp 2154 95
all 2155
imp 2156 95
* 8 542
= 2152 2158
imp 2159 95
all 2160
imp 2161 95
* 20 1124
= 65 2163
imp 2164 95
all 2165
imp 2166 95
* 20 600
= 65 2168
imp 2169 95
all 2170
imp 2171 95
= 65 1023
imp 2173 95
all 2174
imp 2175 95
imp 2172 2176
imp 2167 2177
all 2178
imp 2179 95
imp 2162 2180
imp 2181 95
imp 2182 95
imp 2157 2183
imp 2184 95
imp 2150 2185
= 76 1124
imp 2187 95
all 2188
imp 2189 95
= 76 600
imp 2191 95
all 2192
imp 2193 95
imp 1001 374
imp 1150 2195
all 2196
imp 2197 95
imp 2194 2198
imp 2199 95
imp 2200 95
imp 2190 2201
imp 2202 95
* 8 1124
= 891 2204
imp 2205 95
all 2206
imp 2207 95
* 8 600
= 891 2209
imp 2210 95
all 2211
imp 2212 95
* 20 1146
= 65 2214
imp 2215 95
all 2216
imp 2217 95
= 65 1957
imp 2219 95
all 2220
imp 2221 95
imp 2222 759
imp 2218 2223
all 2224
imp 2225 95
imp 2213 2226
imp 2227 95
imp 2228 95
imp 2208 2229
imp 2230 95
imp 2203 2231
all 2232
= 76 1146
imp 2234 95
all 2235
imp 2236 95
= 65 1131
imp 2238 95
all 2239
imp 2240 95
imp 2241 881
all 2242
imp 2243 95
imp 880 2244
imp 2245 95
imp 2246 95
imp 2237 2247
imp 2248 95
* 8 1146
= 891 2250
imp 2251 95
all 2252
imp 2253 95
* 20 1131
= 65 2255
imp 2256 95
all 2257
imp 2258 95
imp 2259 760
all 2260
imp 2261 95
imp 901 2262
imp 2263 95
imp 2264 95
imp 2254 2265
imp 2266 95
imp 2249 2267
all 2268
all 2269
spec 912 542 1183
spec 2270 65 2271
spec 2233 57 2272
spec 2186 942 2273
imp 1193 772
all 2275
imp 1193 783
all 2277
imp 2278 95
imp 103 2279
imp 2280 95
imp 2281 95
imp 2137 2282
imp 2283 95
imp 2276 2284
spec 793 542 1183
spec 2285 65 2286
mp 1004 2287 1583
mp 2133 2274 2288
subst 1888 1889 1141 2116 2289
subst 1643 1644 1146 1869 2290
subst 1602 1603 942 1619 2291
mp 1159 1584 2292
intro 2293
intro 2294
intro 2295
intro 2296
intro 2297
intro 2298
intro 2299
intro 2300
intro 2301
intro 2302
intro 2303
gen 2304
gen 2305
gen 2306
gen 2307
gen 2308
gen 2309
gen 2310
gen 2311
gen 2312
gen 2313
mp 1182 1183 2314
mp 340 1183 1183
spec 773 0 1183
= 51 8
spec 253 1 1183
* 8 1
= 2320 0
refl 8
law 2322
subst 341 8 1 1183 2323
mul0 0
law 2325
subst 2321 1 8 2324 2326
mp 2318 2319 2327
intro 2328
mp 255 2317 2329
spec 96 57 1183
spec 59 0 1183
mp 59 2331 2332
intro 2333
mp 98 2330 2334
mp 771 2316 2335
intro 2336
intro 2337
= 5 20
imp 2339 95
all 2340
imp 2341 95
= 28 1
imp 2343 95
all 2344
imp 2345 95
= 11 128
imp 2347 95
all 2348
imp 2349 95
imp 2350 616
imp 137 2351
spec 230 8 1183
spec 2352 1 2353
imp 346 95
imp 270 95
imp 2356 249
spec 916 1 1183
spec 2357 8 2358
+ 1028 20
s 2360
+ 2361 0
= 2362 2360
imp 2363 95
all 2364
imp 2365 95
+ 1027 54
+ 2367 8
spec 197 2368 1183
+ 1025 57
+ 2370 0
= 2371 2360
imp 2372 95
all 2373
imp 2374 95
= 2362 2370
imp 2376 95
all 2377
imp 2378 95
+ 1027 928
+ 2380 128
s 2381
+ 2382 0
* 128 57
+ 2384 928
+ 2385 57
= 2383 2386
imp 2387 95
all 2388
imp 2389 95
+ 2386 0
= 2391 8
imp 2392 95
all 2393
imp 2394 95
= 2383 8
imp 2396 95
all 2397
imp 2398 95
imp 2395 2399
imp 2390 2400
* 1 128
+ 1027 2402
+ 2403 143
s 2404
+ 2405 0
= 2406 20
imp 2407 95
all 2408
imp 2409 95
= 2406 8
imp 2411 95
all 2412
imp 2413 95
imp 124 2414
imp 2410 2415
all 2416
+ 2151 54
+ 2418 57
s 2368
spec 141 2420 1183
spec 2417 2419 2421
spec 2401 2368 2422
+ 2420 1
= 2424 2419
spec 2377 1 1183
+ 2361 1
= 2427 0
* 57 8
+ 2429 57
+ 54 2430
= 0 2370
= 2370 0
+ 2429 1
+ 54 2434
+ 1024 57
+ 54 2436
+ 2435 2437
+ 2434 2436
= 2439 2430
+ 1 1
= 2441 1
* 57 20
+ 2443 1
+ 928 57
+ 2444 2445
+ 2443 57
= 2446 2447
+ 54 2444
+ 54 2445
+ 2449 2450
+ 54 2447
= 2451 2452
imp 2448 2453
imp 2442 2454
* 57 128
+ 2456 1
+ 2402 57
+ 2457 2458
= 2459 8
+ 54 2457
+ 54 2458
+ 2461 2462
+ 54 8
= 2463 2464
imp 2460 2465
imp 2442 2466
all 2467
= 2441 20
* 57 143
+ 2470 1
* 1 143
+ 2472 57
+ 2471 2473
= 2474 8
+ 54 2471
+ 54 2473
+ 2476 2477
= 2478 351
imp 2475 2479
imp 2469 2480
all 2481
all 2482
* 57 439
+ 2484 1
+ 2485 128
= 2486 8
+ 54 2485
+ 54 128
+ 2488 2489
= 2490 351
imp 2487 2491
imp 2469 2492
all 2493
all 2494
all 2495
+ 54 143
+ 2497 2489
= 2498 351
imp 960 2499
imp 2469 2500
all 2501
all 2502
all 2503
all 2504
+ 1 439
= 2506 20
+ 2497 963
= 2508 351
imp 960 2509
imp 2507 2510
all 2511
all 2512
all 2513
all 2514
all 2515
spec 973 1 1183
spec 2516 1 2517
spec 2505 2434 2518
spec 2496 2436 2519
spec 2483 1 2520
spec 2468 2430 2521
spec 2455 0 2522
spec 3 1 1183
mp 2442 2523 2524
+ 1 57
= 2526 57
+ 57 1
= 2528 57
+ 61 1
+ 54 57
+ 2530 2531
+ 61 57
= 2532 2533
imp 2527 2534
imp 2529 2535
= 2526 8
+ 61 8
= 2532 2538
imp 2537 2539
imp 2529 2540
all 2541
= 2528 20
= 2532 351
imp 2537 2544
imp 2543 2545
all 2546
all 2547
+ 1 128
= 2549 8
+ 2530 2489
= 2551 351
imp 2550 2552
imp 2543 2553
all 2554
all 2555
all 2556
+ 61 143
+ 2558 2489
= 2559 351
imp 960 2560
imp 2543 2561
all 2562
all 2563
all 2564
all 2565
+ 57 439
= 2567 20
+ 2558 963
= 2569 351
imp 960 2570
imp 2568 2571
all 2572
all 2573
all 2574
all 2575
all 2576
spec 973 57 1183
spec 2577 1 2578
spec 2566 1 2579
spec 2557 57 2580
spec 2548 57 2581
spec 2542 57 2582
spec 2536 8 2583
spec 3 57 1183
mp 2529 2584 2585
spec 6 57 1183
mp 2527 2586 2587
mp 2440 2525 2588
= 57 2437
= 2418 2435
+ 1024 2444
= 1025 2592
= 57 0
+ 2592 0
= 2370 2595
imp 2594 2596
imp 2593 2597
= 2385 8
= 2386 11
imp 2594 2600
imp 2599 2601
all 2602
* 143 57
+ 2604 2402
= 2605 8
+ 2605 20
= 2607 11
imp 616 2608
imp 2606 2609
all 2610
all 2611
spec 924 2418 1183
spec 2612 57 2613
spec 2603 2435 2614
spec 2598 2437 2615
= 1025 0
+ 1024 1
+ 54 2618
+ 2435 2619
+ 2434 2618
= 2621 2434
+ 928 1
+ 2444 2623
= 2624 2444
+ 54 2623
+ 2449 2626
= 2627 2449
imp 2625 2628
imp 2442 2629
+ 2402 1
+ 2457 2631
= 2632 8
+ 54 2631
+ 2461 2634
= 2635 2464
imp 2633 2636
imp 2442 2637
all 2638
+ 2472 1
+ 2471 2640
= 2641 8
+ 54 2640
+ 2476 2643
= 2644 351
imp 2642 2645
imp 2469 2646
all 2647
all 2648
spec 2496 2618 2519
spec 2649 1 2650
spec 2639 2434 2651
spec 2630 0 2652
mp 2442 2653 2524
+ 54 1
+ 2530 2655
= 2656 2530
imp 2442 2657
imp 2529 2658
= 2441 8
= 2656 2538
imp 2660 2661
imp 2529 2662
all 2663
= 2656 351
imp 2660 2665
imp 2543 2666
all 2667
all 2668
spec 2557 1 2580
spec 2669 57 2670
spec 2664 1 2671
spec 2659 8 2672
mp 2529 2673 2585
mp 2442 2674 2524
mp 2622 2654 2675
= 54 2619
= 2151 2435
= 1023 2592
= 1024 0
= 1025 2595
imp 2680 2681
imp 2679 2682
= 2384 8
= 928 0
= 2385 11
imp 2685 2686
imp 2684 2687
all 2688
= 2604 8
+ 2604 20
= 2691 11
imp 616 2692
imp 2690 2693
all 2694
all 2695
spec 924 2151 1183
spec 2696 54 2697
spec 2689 2435 2698
spec 2683 2619 2699
= 1023 0
= 2443 0
* 57 2435
* 57 2434
= 2704 2434
* 57 1
= 2706 1
* 57 2444
= 2708 2444
* 57 2449
= 2710 2449
imp 2709 2711
imp 2707 2712
* 57 2457
= 2714 8
* 57 2461
= 2716 2464
imp 2715 2717
imp 2707 2718
all 2719
= 2706 20
* 57 2471
= 2722 8
* 57 2476
= 2724 351
imp 2723 2725
imp 2721 2726
all 2727
all 2728
= 2456 8
* 57 2489
= 2731 351
imp 2730 2732
imp 2721 2733
all 2734
all 2735
all 2736
= 2470 20
* 57 946
= 2739 351
imp 2730 2740
imp 2738 2741
all 2742
all 2743
all 2744
all 2745
spec 955 57 1183
spec 2746 1 2747
spec 2737 2434 2748
spec 2729 1 2749
spec 2720 2434 2750
spec 2713 0 2751
spec 52 57 1183
mp 2707 2752 2753
* 57 57
= 2755 57
* 57 2530
= 2757 2530
imp 2707 2758
imp 2756 2759
= 2706 8
= 2757 2538
imp 2761 2762
imp 2756 2763
all 2764
= 2755 20
= 2757 351
imp 2761 2767
imp 2766 2768
all 2769
all 2770
+ 61 128
* 57 2772
= 2773 351
imp 2730 2774
imp 2766 2775
all 2776
all 2777
all 2778
spec 2746 57 2747
spec 2779 1 2780
spec 2771 57 2781
spec 2765 1 2782
spec 2760 8 2783
spec 59 57 1183
mp 2756 2784 2785
mp 2707 2786 2753
mp 2705 2754 2787
= 8 2435
= 57 57
= 2443 61
imp 616 2791
imp 2790 2792
= 57 8
= 128 0
= 2456 65
imp 2795 2796
imp 2794 2797
all 2798
= 2443 65
imp 616 2800
imp 2794 2801
all 2802
all 2803
spec 940 57 1183
spec 2804 8 2805
spec 2799 57 2806
spec 2793 2435 2807
refl 57
law 2809
mp 2790 2808 2810
= 0 2592
= 2592 0
+ 1 8
spec 6 8 1183
+ 1 2434
+ 1 2444
= 2817 5
= 2444 0
+ 8 1
add0 8
law 2821
= 2444 2
spec 62 8 1183
refl 2434
law 2825
subst 2823 2429 8 2824 2826
subst 2819 2820 8 2822 2827
refl 2816
law 2829
subst 2818 2434 8 2828 2830
+ 0 2444
= 2592 2832
spec 55 0 1183
refl 2435
law 2835
subst 2833 54 1 2834 2836
subst 2813 2816 2814 2831 2837
subst 2813 2814 8 2815 2838
subst 2812 2435 8 2839 2836
mp 2789 2811 2840
subst 2702 2703 2435 2788 2841
spec 1685 57 1686
subst 2701 2429 2435 2842 2843
mp 2678 2700 2844
+ 61 2618
* 1 2846
* 1 2618
= 2848 2618
= 1027 1
* 1 2623
= 2851 2623
+ 61 2623
* 1 2853
= 2854 2626
imp 2852 2855
imp 2850 2856
* 1 2631
= 2858 8
+ 61 2631
* 1 2860
= 2861 2464
imp 2859 2862
imp 2850 2863
all 2864
= 1027 20
* 1 2640
= 2867 8
+ 61 2640
* 1 2869
= 2870 351
imp 2868 2871
imp 2866 2872
all 2873
all 2874
= 2402 8
* 1 2772
= 2877 351
imp 2876 2878
imp 2866 2879
all 2880
all 2881
all 2882
= 2472 20
* 1 946
= 2885 351
imp 2876 2886
imp 2884 2887
all 2888
all 2889
all 2890
all 2891
spec 955 1 1183
spec 2892 57 2893
spec 2883 2618 2894
spec 2875 1 2895
spec 2865 2618 2896
spec 2857 0 2897
spec 55 57 1183
mp 2850 2898 2899
* 1 1
= 2901 1
* 1 2655
= 2903 2655
imp 2902 2904
imp 2902 2905
= 2901 8
= 2903 2464
imp 2907 2908
imp 2902 2909
all 2910
= 2901 20
= 2903 351
imp 2907 2913
imp 2912 2914
all 2915
all 2916
* 1 2489
= 2918 351
imp 2876 2919
imp 2912 2920
all 2921
all 2922
all 2923
spec 2892 1 2893
spec 2924 1 2925
spec 2917 1 2926
spec 2911 1 2927
spec 2906 8 2928
spec 52 1 1183
mp 2902 2929 2930
mp 2902 2931 2930
mp 2849 2900 2932
= 0 2846
= 1 1
= 1024 54
imp 120 2936
imp 2935 2937
= 1 8
= 928 65
imp 616 2940
imp 2939 2941
all 2942
all 2943
spec 940 1 1183
spec 2944 0 2945
spec 2943 1 2946
spec 2938 2846 2947
refl 1
law 2949
mp 2935 2948 2950
+ 2429 2623
= 0 2952
= 2952 0
add0 0
law 2955
+ 0 2618
+ 8 2623
= 2958 11
= 2623 0
add0 1
law 2961
= 2623 2
spec 55 8 1183
refl 2618
law 2965
subst 2963 1024 1 2964 2966
subst 2960 2441 1 2962 2967
refl 2957
law 2969
subst 2959 2618 1 2968 2970
+ 0 2623
= 2952 2972
spec 62 0 1183
refl 2846
law 2975
subst 2973 61 0 2974 2976
subst 2954 2957 2 2971 2977
subst 2954 2 0 2956 2978
subst 2953 2846 0 2979 2976
mp 2934 2951 2980
subst 2680 2847 2619 2933 2981
mp 2677 2845 2982
subst 2617 2620 2435 2676 2983
mp 2591 2616 2984
= 2528 0
+ 2437 2619
+ 2436 2618
= 2988 2436
+ 2445 2623
= 2990 2445
+ 2450 2626
= 2992 2450
imp 2991 2993
imp 2442 2994
+ 2458 2631
= 2996 8
+ 2462 2634
= 2998 2464
imp 2997 2999
imp 2442 3000
all 3001
+ 2473 2640
= 3003 8
+ 2477 2643
= 3005 351
imp 3004 3006
imp 2469 3007
all 3008
all 3009
* 1 439
+ 3011 57
+ 3012 128
= 3013 8
+ 54 3012
+ 3015 2489
= 3016 351
imp 3014 3017
imp 2469 3018
all 3019
all 3020
all 3021
spec 2505 2436 2518
spec 3022 2618 3023
spec 3010 1 3024
spec 3002 2436 3025
spec 2995 0 3026
mp 2442 3027 2524
+ 2531 2655
= 3029 2531
imp 2529 3030
imp 2442 3031
= 2528 8
= 3029 2464
imp 3033 3034
imp 2442 3035
all 3036
= 3029 351
imp 3033 3038
imp 2469 3039
all 3040
all 3041
+ 57 128
= 3043 8
+ 2531 2489
= 3045 351
imp 3044 3046
imp 2469 3047
all 3048
all 3049
all 3050
spec 2505 57 2518
spec 3051 1 3052
spec 3042 1 3053
spec 3037 57 3054
spec 3032 8 3055
mp 2442 3056 2524
mp 2529 3057 2585
mp 2989 3028 3058
= 1 2619
+ 1024 2445
= 57 3061
= 1 0
+ 3061 0
= 2528 3064
imp 3063 3065
imp 3062 3066
= 2528 11
imp 3063 3068
imp 2794 3069
all 3070
+ 57 20
= 3072 11
imp 616 3073
imp 2794 3074
all 3075
all 3076
spec 924 57 1183
spec 3077 1 3078
spec 3071 2437 3079
spec 3067 2619 3080
= 57 2436
+ 1024 0
= 57 3083
imp 2594 3084
spec 933 0 1183
spec 932 57 3086
spec 3085 2436 3087
= 57 929
imp 2594 3089
+ 2402 0
= 8 3091
imp 120 3092
all 3093
spec 933 8 1183
spec 3094 57 3095
spec 3090 57 3096
mp 2790 3097 2810
mp 3082 3088 3098
mp 2590 3081 3099
= 1 2618
= 1 3083
imp 3063 3102
spec 932 1 3086
spec 3103 2618 3104
= 1 929
imp 3063 3106
spec 3094 1 3095
spec 3107 1 3108
mp 2935 3109 2950
mp 3101 3105 3110
mp 3060 3100 3111
subst 2986 2987 2437 3059 3112
spec 926 1 1183
subst 2594 2528 2437 3113 3114
mp 2590 2985 3115
subst 2433 2438 2431 2589 3116
refl 2419
law 3118
subst 2432 2419 2431 3117 3119
+ 2431 2619
+ 2430 2618
= 3122 2430
+ 2447 2623
= 3124 2447
+ 2452 2626
= 3126 2452
imp 3125 3127
imp 2442 3128
+ 2456 57
+ 3130 2631
= 3131 8
+ 54 3130
+ 3133 2634
= 3134 2464
imp 3132 3135
imp 2442 3136
all 3137
+ 2470 57
+ 3139 2640
= 3140 8
+ 54 3139
+ 3142 2643
= 3143 351
imp 3141 3144
imp 2469 3145
all 3146
all 3147
+ 2484 57
+ 3149 128
= 3150 8
+ 54 3149
+ 3152 2489
= 3153 351
imp 3151 3154
imp 2469 3155
all 3156
all 3157
all 3158
spec 2505 2430 2518
spec 3159 2618 3160
spec 3148 1 3161
spec 3138 2430 3162
spec 3129 0 3163
mp 2442 3164 2524
+ 2533 2655
= 3166 2533
imp 2529 3167
imp 2529 3168
= 3166 2538
imp 3033 3170
imp 2529 3171
all 3172
= 3166 351
imp 3033 3174
imp 2543 3175
all 3176
all 3177
+ 2533 2489
= 3179 351
imp 3044 3180
imp 2543 3181
all 3182
all 3183
all 3184
spec 2566 57 2579
spec 3185 1 3186
spec 3178 57 3187
spec 3173 57 3188
spec 3169 8 3189
mp 2529 3190 2585
mp 2529 3191 2585
mp 3123 3165 3192
= 2420 2431
+ 1024 2447
= 2361 3195
+ 3195 0
= 2427 3197
imp 3063 3198
imp 3196 3199
= 2382 8
+ 2382 1
= 3202 11
imp 3063 3203
imp 3201 3204
all 3205
= 2405 8
+ 2405 20
= 3208 11
imp 616 3209
imp 3207 3210
all 3211
all 3212
spec 924 2420 1183
spec 3213 1 3214
spec 3206 2431 3215
spec 3200 2619 3216
= 2361 0
+ 57 2368
+ 57 2360
= 3220 0
+ 2437 2435
+ 2436 2434
= 3223 2430
+ 2445 2444
= 3225 2447
+ 2450 2449
= 3227 2452
imp 3226 3228
imp 2442 3229
+ 2458 2457
= 3231 8
+ 2462 2461
= 3233 2464
imp 3232 3234
imp 2442 3235
all 3236
+ 2473 2471
= 3238 8
+ 2477 2476
= 3240 351
imp 3239 3241
imp 2469 3242
all 3243
all 3244
spec 3022 2434 3023
spec 3245 1 3246
spec 3237 2430 3247
spec 3230 0 3248
mp 2442 3249 2524
+ 2531 2530
= 3251 2533
imp 2529 3252
imp 2527 3253
= 3251 2538
imp 3033 3255
imp 2527 3256
all 3257
= 2526 20
= 3251 351
imp 3033 3260
imp 3259 3261
all 3262
all 3263
+ 2531 2772
= 3265 351
imp 3044 3266
imp 3259 3267
all 3268
all 3269
all 3270
+ 2497 2772
= 3272 351
imp 960 3273
imp 3259 3274
all 3275
all 3276
all 3277
all 3278
spec 2516 57 2517
spec 3279 57 3280
spec 3271 1 3281
spec 3264 57 3282
spec 3258 57 3283
spec 3254 8 3284
mp 2527 3285 2587
mp 2529 3286 2585
mp 3224 3250 3287
= 2368 2435
= 2360 0
= 3220 3064
imp 3290 3291
imp 3062 3292
= 2381 0
+ 57 2381
= 3295 11
imp 3294 3296
imp 2794 3297
all 3298
spec 3077 2368 3078
spec 3299 2437 3300
spec 3293 2435 3301
mp 2590 3302 3099
+ 2619 2435
+ 2618 2434
= 3305 2434
+ 2623 2444
= 3307 2444
+ 2626 2449
= 3309 2449
imp 3308 3310
imp 2442 3311
+ 2631 2457
= 3313 8
+ 2634 2461
= 3315 2464
imp 3314 3316
imp 2442 3317
all 3318
+ 2640 2471
= 3320 8
+ 2643 2476
= 3322 351
imp 3321 3323
imp 2469 3324
all 3325
all 3326
+ 3011 1
+ 3328 128
= 3329 8
+ 54 3328
+ 3331 2489
= 3332 351
imp 3330 3333
imp 2469 3334
all 3335
all 3336
all 3337
spec 2505 2618 2518
spec 3338 2434 3339
spec 3327 1 3340
spec 3319 2434 3341
spec 3312 0 3342
mp 2442 3343 2524
+ 2655 2530
= 3345 2530
imp 2442 3346
imp 2527 3347
= 3345 2538
imp 2660 3349
imp 2527 3350
all 3351
= 3345 351
imp 2660 3353
imp 3259 3354
all 3355
all 3356
+ 2655 2772
= 3358 351
imp 2550 3359
imp 3259 3360
all 3361
all 3362
all 3363
spec 3279 1 3280
spec 3364 1 3365
spec 3357 57 3366
spec 3352 1 3367
spec 3348 8 3368
mp 2527 3369 2587
mp 2442 3370 2524
mp 3306 3344 3371
= 2367 2619
+ 1024 2623
= 1028 3374
+ 3374 0
= 2360 3376
imp 616 3377
imp 3375 3378
= 2380 8
= 2381 11
imp 2795 3381
imp 3380 3382
all 3383
= 2403 8
+ 2403 20
= 3386 11
imp 616 3387
imp 3385 3388
all 3389
all 3390
spec 924 2367 1183
spec 3391 8 3392
spec 3384 2619 3393
spec 3379 2435 3394
= 1028 0
+ 2619 2619
+ 2618 2618
= 3398 2618
+ 2623 2623
= 3400 2623
+ 2626 2626
= 3402 2626
imp 3401 3403
imp 2442 3404
+ 2631 2631
= 3406 8
+ 2634 2634
= 3408 2464
imp 3407 3409
imp 2442 3410
all 3411
+ 2640 2640
= 3413 8
+ 2643 2643
= 3415 351
imp 3414 3416
imp 2469 3417
all 3418
all 3419
spec 3338 2618 3339
spec 3420 1 3421
spec 3412 2618 3422
spec 3405 0 3423
mp 2442 3424 2524
+ 2655 2655
= 3426 2655
imp 2442 3427
imp 2442 3428
= 3426 2464
imp 2660 3430
imp 2442 3431
all 3432
= 3426 351
imp 2660 3434
imp 2469 3435
all 3436
all 3437
+ 2655 2489
= 3439 351
imp 2550 3440
imp 2469 3441
all 3442
all 3443
all 3444
spec 2505 1 2518
spec 3445 1 3446
spec 3438 1 3447
spec 3433 1 3448
spec 3429 8 3449
mp 2442 3450 2524
mp 2442 3451 2524
mp 3399 3425 3452
= 1027 2619
= 1027 3374
= 1028 3376
imp 2680 3456
imp 3455 3457
= 1027 8
= 2380 11
imp 2685 3460
imp 3459 3461
all 3462
+ 1027 20
= 3464 11
imp 616 3465
imp 3459 3466
all 3467
all 3468
spec 924 1027 1183
spec 3469 54 3470
spec 3463 2619 3471
spec 3458 2619 3472
= 1027 0
* 1 2437
* 1 2436
= 3476 2618
* 1 2445
= 3478 2623
* 1 2450
= 3480 2626
imp 3479 3481
imp 2902 3482
* 1 2458
= 3484 8
* 1 2462
= 3486 2464
imp 3485 3487
imp 2902 3488
all 3489
* 1 2473
= 3491 8
* 1 2477
= 3493 351
imp 3492 3494
imp 2912 3495
all 3496
all 3497
spec 2924 2436 2925
spec 3498 1 3499
spec 3490 2618 3500
spec 3483 0 3501
mp 2902 3502 2930
* 1 2531
= 3504 2655
imp 2850 3505
imp 2902 3506
= 3504 2464
imp 3459 3508
imp 2902 3509
all 3510
= 3504 351
imp 3459 3512
imp 2912 3513
all 3514
all 3515
spec 2924 57 2925
spec 3516 1 3517
spec 3511 1 3518
spec 3507 8 3519
mp 2902 3520 2930
mp 2850 3521 2899
mp 3477 3503 3522
= 1027 54
imp 2594 3524
imp 2935 3525
= 1027 65
imp 2594 3527
imp 2939 3528
all 3529
spec 2944 57 2945
spec 3530 1 3531
spec 3526 2437 3532
mp 2935 3533 2950
mp 2590 3534 3099
subst 3474 3475 2619 3523 3535
mp 3454 3473 3536
mp 2677 3537 2982
subst 3396 3397 2619 3453 3538
mp 3373 3395 3539
mp 2789 3540 2840
subst 3290 3304 2435 3372 3541
mp 3289 3303 3542
subst 3221 3222 2431 3288 3543
spec 926 2368 1183
subst 3218 3219 2431 3544 3545
mp 3194 3217 3546
mp 3060 3547 3111
subst 2428 3121 2431 3193 3548
subst 2428 2431 2419 3120 3549
mp 2425 2426 3550
intro 3551
mp 2379 2423 3552
+ 2385 0
= 3554 2380
imp 3555 95
all 3556
imp 3557 95
+ 2380 8
= 2391 3559
imp 3560 95
all 3561
imp 3562 95
imp 270 3563
imp 3558 3564
+ 2605 0
= 3566 2403
imp 3567 95
all 3568
imp 3569 95
+ 2607 0
+ 2403 8
= 3571 3572
imp 3573 95
all 3574
imp 3575 95
imp 124 3576
imp 3570 3577
all 3578
* 439 57
+ 3580 2472
+ 3581 0
= 3582 128
imp 3583 95
all 3584
imp 3585 95
+ 3581 20
+ 3587 0
= 3588 151
imp 3589 95
all 3590
imp 3591 95
imp 124 3592
imp 3586 3593
all 3594
all 3595
spec 160 2418 1183
spec 3596 2367 3597
spec 3579 57 3598
spec 3565 8 3599
mp 1032 3600 1183
mp 346 3601 1183
mp 2375 3553 3602
mp 2366 2369 3603
intro 3604
mp 2355 2359 3605
mp 2346 2354 3606
= 185 1
imp 3608 95
all 3609
imp 3610 95
imp 3611 95
= 595 8
imp 3613 95
all 3614
imp 3615 95
imp 3616 95
imp 3617 2350
spec 916 8 1183
spec 3618 1 3619
= 266 1
imp 3621 95
all 3622
imp 3623 95
spec 197 1 1183
= 266 184
imp 3626 95
all 3627
imp 3628 95
= 266 278
imp 3630 95
all 3631
imp 3632 95
imp 3616 270
imp 3633 3634
imp 124 270
imp 346 3636
all 3637
spec 141 57 1183
spec 3638 9 3639
spec 3635 1 3640
+ 57 8
= 3642 9
spec 3627 8 1183
= 3072 0
= 0 184
= 184 0
= 3072 3064
imp 616 3648
imp 3062 3649
= 3043 11
imp 2795 3651
imp 2794 3652
all 3653
spec 3077 8 3078
spec 3654 2437 3655
spec 3650 2435 3656
mp 2590 3657 3099
mp 2789 3658 2840
subst 3645 3222 2431 3288 3659
spec 926 8 1183
subst 3647 3642 2431 3660 3661
refl 9
law 3663
subst 3646 9 2431 3662 3664
mp 2590 3657 3115
mp 2789 3666 2840
subst 3645 3222 2431 3288 3667
subst 3645 2431 9 3665 3668
mp 3643 3644 3669
intro 3670
mp 3629 3641 3671
mp 3611 3672 1183
mp 3624 3625 3673
intro 3674
mp 3612 3620 3675
mp 2342 3607 3676
mp 340 2338 3677
intro 3678
intro 3679
gen 3680
gen 3681
mp 1039 1183 3682
imp 207 2356
s 2814
+ 3685 0
= 3686 2814
imp 3687 95
all 3688
imp 3689 95
spec 197 5 1183
+ 8 57
+ 3692 0
= 3693 2814
imp 3694 95
all 3695
imp 3696 95
= 3686 3692
imp 3698 95
all 3699
imp 3700 95
+ 1 20
s 3702
+ 3703 0
+ 20 57
= 3704 3705
imp 3706 95
all 3707
imp 3708 95
+ 3705 0
= 3710 8
imp 3711 95
all 3712
imp 3713 95
= 3704 8
imp 3715 95
all 3716
imp 3717 95
imp 3714 3718
imp 3709 3719
s 2549
+ 3721 0
= 3722 20
imp 3723 95
all 3724
imp 3725 95
= 3722 8
imp 3727 95
all 3728
imp 3729 95
imp 124 3730
imp 3726 3731
all 3732
+ 0 57
s 5
spec 141 3735 1183
spec 3733 3734 3736
spec 3720 5 3737
+ 3735 1
= 3739 3734
spec 3699 1 1183
+ 3685 1
= 3742 0
= 0 3692
= 3692 0
spec 2536 0 2583
mp 2529 3746 2585
mp 2527 3747 2587
= 57 2531
= 0 2530
= 8 2434
+ 2434 0
= 3692 3752
imp 2594 3753
imp 3751 3754
= 3705 11
imp 2594 3756
imp 40 3757
all 3758
spec 924 0 1183
spec 923 57 3760
spec 3759 2530 3761
spec 3755 2531 3762
= 0 2434
= 2434 0
= 2434 2
refl 2530
law 3767
subst 3766 61 0 2974 3768
subst 3765 2 0 2956 3769
subst 3764 2530 0 3770 3768
mp 3750 3763 3771
spec 3032 0 3055
mp 2442 3773 2524
mp 2529 3774 2585
= 1 2655
+ 2436 0
= 2528 3777
imp 3063 3778
imp 3082 3779
spec 3071 2531 3079
spec 3780 2655 3781
spec 3085 57 3087
mp 2790 3783 2810
mp 3749 3782 3784
spec 3103 1 3104
mp 2935 3786 2950
mp 3776 3785 3787
subst 2986 3029 2531 3775 3788
subst 2594 2528 2531 3789 3114
mp 3749 3772 3790
subst 3745 2532 2533 3748 3791
refl 3734
law 3793
subst 3744 3734 2533 3792 3794
spec 3169 0 3189
mp 2529 3796 2585
mp 2529 3797 2585
= 3735 2533
= 3685 2430
+ 2430 0
= 3742 3801
imp 3063 3802
imp 3800 3803
= 3703 8
+ 3703 1
= 3806 11
imp 3063 3807
imp 3805 3808
all 3809
= 3721 8
+ 3721 20
= 3812 11
imp 616 3813
imp 3811 3814
all 3815
all 3816
spec 924 3735 1183
spec 3817 1 3818
spec 3810 2533 3819
spec 3804 2655 3820
= 3685 0
+ 57 5
+ 57 2814
= 3824 0
spec 3254 0 3284
mp 2527 3826 2587
mp 2529 3827 2585
= 5 2530
= 2814 0
= 3824 3777
imp 3830 3831
imp 3082 3832
= 3702 0
+ 57 3702
= 3835 11
imp 3834 3836
imp 2794 3837
all 3838
spec 3077 5 3078
spec 3839 2531 3840
spec 3833 2530 3841
mp 3749 3842 3784
spec 3348 0 3368
mp 2527 3844 2587
mp 2442 3845 2524
+ 2618 0
= 2814 3847
imp 120 3848
imp 3101 3849
= 3702 11
imp 616 3851
imp 2939 3852
all 3853
all 3854
spec 924 1 1183
spec 3855 0 3856
spec 3854 2655 3857
spec 3850 2530 3858
mp 3776 3859 3787
mp 3750 3860 3771
subst 3830 3345 2530 3846 3861
mp 3829 3843 3862
subst 3825 3251 2533 3828 3863
spec 926 5 1183
subst 3822 3823 2533 3864 3865
mp 3799 3821 3866
mp 3776 3867 3787
subst 3743 3166 2533 3798 3868
subst 3743 2533 3734 3795 3869
mp 3740 3741 3870
intro 3871
mp 3701 3738 3872
= 3710 2814
imp 3874 95
all 3875
imp 3876 95
imp 270 3877
imp 2346 3878
= 129 1
imp 3880 95
all 3881
imp 3882 95
+ 918 0
= 3884 2814
imp 3885 95
all 3886
imp 3887 95
imp 124 3888
imp 3883 3889
all 3890
spec 160 0 1183
spec 159 1 3892
spec 3891 57 3893
spec 3879 0 3894
spec 126 0 1183
spec 125 1 3896
mp 207 3897 1183
mp 249 3895 3898
mp 270 3899 1183
mp 3697 3873 3900
mp 3690 3691 3901
intro 3902
intro 3903
gen 3904
spec 3684 65 3905
mp 105 3906 1183
mp 978 3907 1183
intro 3908
= 266 164
imp 3910 95
all 3911
imp 3912 95
imp 270 3913
imp 321 3914
spec 981 8 1183
spec 3915 0 3916
mp 346 3917 1183
mp 270 3918 1183
mp 978 3909 3919
intro 3920
imp 249 95
spec 571 0 1183
spec 570 1 3923
spec 230 0 1183
spec 229 1 3925
spec 2357 0 2358
mp 249 3895 1183
mp 270 3928 1183
mp 3697 3873 3929
mp 3690 3691 3930
intro 3931
mp 2356 3927 3932
mp 249 3926 3933
= 10 1
imp 3935 95
all 3936
imp 3937 95
imp 3938 95
spec 916 0 1183
spec 915 1 3940
imp 202 270
imp 3629 3942
spec 3638 209 3639
spec 3943 1 3944
= 266 209
spec 274 0 1183
= 3642 0
= 0 9
= 9 0
= 3642 3777
imp 120 3951
imp 3082 3952
spec 3077 0 3078
spec 3076 2531 3954
spec 3953 2530 3955
mp 3749 3956 3784
mp 3750 3957 3771
subst 3948 3251 2533 3828 3958
spec 926 0 1183
subst 3950 266 2533 3959 3960
refl 209
law 3962
subst 3949 209 2533 3961 3963
mp 3749 3956 3790
mp 3750 3965 3771
subst 3948 3251 2533 3828 3966
subst 3948 2533 209 3964 3967
mp 3946 3947 3968
intro 3969
mp 276 3945 3970
mp 3938 3971 1183
mp 3624 3625 3972
intro 3973
mp 3939 3941 3974
mp 118 3934 3975
intro 3976
gen 3977
spec 250 0 3978
mp 249 3979 1183
mp 207 1183 3980
intro 3981
mp 3922 3924 3982
mp 270 3921 3983
intro 3984
dne 3985
intro 3986
intro 3987
gen 3988
gen 3989
mp 1043 3683 3990
intro 3991
mp 1046 2315 3992
intro 3993
intro 3994
spec 862 0 1183
= 1924 2604
imp 3997 95
all 3998
imp 3999 95
imp 653 95
= 143 1
imp 4002 95
= 1781 440
imp 4004 95
all 4005
imp 4006 95
imp 4007 435
imp 4003 4008
= 439 1
imp 4010 95
* 1814 0
= 4012 1364
imp 4013 95
all 4014
imp 4015 95
imp 4016 435
imp 4011 4017
all 4018
spec 721 128 1183
spec 4019 0 4020
spec 4009 57 4021
= 1 128
imp 3063 95
imp 270 4024
spec 205 1 1183
spec 4025 128 4026
mp 659 4027 1183
= 0 143
refl 128
law 4030
subst 4029 128 1 1183 4031
mp 4023 4028 4032
intro 4033
mp 4001 4022 4034
= 1781 8
imp 4036 95
all 4037
imp 4038 95
= 0 2604
spec 59 128 1183
refl 2384
law 4042
subst 4040 2384 128 4041 4043
= 1924 439
imp 4045 95
all 4046
imp 4047 95
= 1924 731
imp 4049 95
all 4050
imp 4051 95
imp 735 513
imp 1085 4053
= 475 439
imp 4055 95
all 4056
imp 4057 95
all 4054
imp 4059 95
imp 4058 4060
= 475 731
imp 4062 95
all 4063
imp 4064 95
imp 4061 95
imp 4066 95
imp 4065 4067
mp 4066 1183 1183
intro 4069
intro 4070
mp 4068 1183 4071
intro 4072
dne 4073
mp 4059 1183 1183
intro 4075
intro 4076
mp 4061 4074 4077
intro 4078
dne 4079
spec 4054 322 4080
imp 435 4007
imp 435 4016
all 4083
spec 715 128 1183
spec 4084 0 4085
spec 4082 20 4086
mp 374 4087 1183
subst 4039 542 439 1183 4088
mp 4052 4081 4089
spec 4082 8 4086
mp 255 4091 1183
subst 4039 164 143 1183 4092
mp 4048 4090 4093
subst 4039 128 2384 4044 4094
mp 4000 4035 4095
mp 782 3996 4096
intro 4097
intro 4098
gen 4099
intro 4100
intro 4101
intro 4102
intro 4103
gen 4104
gen 4105
gen 4106
gen 4107
gen 4108
mp 1022 3995 4109
intro 4110
imp 1001 771
imp 809 4112
all 4113
imp 986 771
imp 255 4115
all 4116
imp 988 4117
spec 839 65 1183
spec 4118 542 4119
imp 255 4112
all 4121
imp 374 4112
all 4123
= 65 944
imp 4125 95
all 4126
imp 4127 95
imp 4128 772
all 4129
imp 774 4130
imp 997 4131
all 4132
spec 992 8 1183
spec 4133 0 4134
spec 990 542 4135
imp 1001 803
all 4137
imp 1193 771
imp 255 4139
all 4140
imp 2276 4141
spec 839 542 1183
spec 4142 8 4143
imp 997 2276
imp 1189 4145
* 1077 128
= 65 4147
imp 4148 95
all 4149
imp 4150 95
imp 4151 772
all 4152
imp 774 4153
imp 1210 4154
all 4155
spec 992 128 1183
spec 4156 20 4157
spec 4146 8 4158
mp 865 4159 1183
mp 995 4160 1183
mp 4138 4144 4161
mp 4124 4136 4162
imp 1001 772
all 4164
spec 4142 0 4143
spec 4146 0 4158
mp 997 4167 1183
mp 832 4168 1183
mp 4165 4166 4169
mp 4122 4163 4170
mp 4114 4120 4171
intro 4172
intro 4173
intro 4174
intro 4175
gen 4176
gen 4177
gen 4178
gen 4179
mp 1012 4111 4180
intro 4181
spec 994 0 1183
imp 986 374
imp 374 986
imp 4185 95
imp 4184 4186
imp 513 771
imp 255 4188
all 4189
imp 735 771
imp 255 4191
all 4192
imp 1001 378
imp 378 1001
imp 4195 95
imp 4194 4196
imp 4197 95
imp 4193 4198
imp 1085 771
imp 255 4200
all 4201
= 65 1814
imp 4203 95
all 4204
imp 4205 95
imp 4206 255
imp 255 4206
imp 4208 95
imp 4207 4209
imp 4210 95
imp 4202 4211
all 4212
spec 829 128 1183
spec 4213 20 4214
spec 4199 0 4215
imp 374 4188
all 4217
imp 832 774
imp 880 4219
spec 836 0 1183
spec 835 8 4221
spec 4220 128 4222
mp 255 4223 1183
imp 1189 4193
spec 839 128 1183
spec 4225 8 4226
mp 865 4227 1183
mp 4218 4224 4228
mp 4190 4216 4229
mp 4184 1183 1183
intro 4231
intro 4232
mp 4187 4230 4233
intro 4234
dne 4235
mp 986 4236 1183
mp 374 4183 4237
mp 255 4238 1183
intro 4239
intro 4240
gen 4241
intro 4242
intro 4243
gen 4244
gen 4245
gen 4246
mp 993 4182 4247
intro 4248
+ 2755 0
= 4250 75
imp 4251 95
all 4252
imp 4253 95
= 266 2755
imp 4255 95
all 4256
imp 4257 95
= 4250 8
imp 4259 95
all 4260
imp 4261 95
imp 4262 270
imp 4258 4263
spec 3638 2755 3639
spec 4264 65 4265
= 57 2755
imp 2594 270
spec 126 57 1183
spec 4268 2755 4269
= 0 2755
spec 62 57 1183
refl 2755
law 4273
subst 4271 2755 57 4272 4274
mp 4267 4270 4275
mp 4258 4266 4276
= 4250 164
imp 4278 95
all 4279
imp 4280 95
imp 270 4281
imp 321 4282
+ 2443 0
= 4284 473
imp 4285 95
all 4286
imp 4287 95
imp 124 4288
imp 659 4289
all 4290
= 4284 164
imp 4292 95
all 4293
imp 4294 95
imp 124 4295
imp 321 4296
all 4297
all 4298
spec 173 57 1183
spec 4299 8 4300
spec 4291 57 4301
spec 4283 0 4302
mp 346 4303 1183
mp 270 4304 1183
mp 4254 4277 4305
intro 4306
intro 4307
gen 4308
gen 4309
mp 982 4249 4310
intro 4311
+ 1470 439
+ 1364 143
+ 4313 4314
= 4315 0
* 957 0
+ 4317 959
+ 1077 731
* 4319 8
+ 439 143
+ 4320 4321
= 4322 0
+ 76 959
+ 164 4321
+ 164 0
= 4325 4326
refl 4324
law 4328
subst 4327 959 8 1183 4329
+ 70 4321
= 4322 4331
refl 4318
law 4333
subst 4332 957 20 1183 4334
subst 4323 4324 351 4330 4335
+ 128 143
+ 1297 4337
+ 1313 4338
= 0 4322
+ 1313 1297
+ 4341 4337
* 8 1077
+ 1571 4343
+ 4344 0
+ 4343 0
+ 1571 4346
= 4345 4347
* 20 1077
+ 4349 8
+ 4350 0
+ 4349 11
= 4351 4352
all 4353
spec 26 1313 1183
spec 4354 1297 4355
spec 4348 4337 4356
+ 4341 959
+ 4344 4321
= 4359 4345
+ 439 0
+ 0 439
= 4361 4362
spec 18 143 1183
spec 4363 128 4364
refl 4358
law 4366
subst 4360 959 4337 4365 4367
+ 0 4321
= 4322 4369
= 4320 0
+ 439 731
* 4372 0
+ 731 1077
* 4374 8
= 4375 0
+ 442 961
+ 1364 1470
= 4378 0
+ 1313 961
+ 1571 1470
+ 1571 0
= 4381 4382
* 0 1077
= 1276 4384
spec 72 731 1183
spec 4385 0 4386
refl 4380
law 4388
subst 4383 961 1297 4387 4389
+ 0 1470
= 4378 4391
refl 4377
law 4393
subst 4392 442 1313 1574 4394
subst 4379 4380 4341 4390 4395
* 4374 0
+ 961 1276
= 4397 4398
+ 1077 8
* 4400 0
+ 1276 65
= 4401 4402
all 4403
spec 86 439 1183
spec 4404 731 4405
spec 4399 0 4406
subst 4376 4377 4341 4396 4407
= 4320 70
+ 1077 0
+ 0 1077
= 4410 4411
spec 18 731 1183
spec 4412 439 4413
refl 4317
law 4415
subst 4409 957 4372 4414 4416
subst 4371 4373 4341 4408 4417
subst 4370 4317 4341 4418 4334
subst 4323 4358 4342 4368 4419
subst 4323 4342 4339 4357 4420
subst 4340 4318 4339 4421 4334
+ 1297 143
+ 1313 128
+ 4423 4424
+ 4343 439
+ 1571 143
+ 4426 4427
= 4428 0
+ 1313 4337
+ 1297 4430
+ 4343 4382
= 4432 4347
* 20 1065
+ 4434 11
+ 4434 0
+ 8 4436
= 4435 4437
all 4438
spec 37 1297 1183
spec 4439 1313 4440
spec 4433 4337 4441
+ 143 4424
+ 1297 4443
+ 439 4427
+ 4343 4445
= 4446 4346
= 4445 0
+ 1313 959
+ 1571 4321
= 4450 4382
refl 4449
law 4452
subst 4451 959 4337 4365 4453
+ 439 4382
+ 1571 4361
= 4455 4456
+ 731 11
+ 731 0
+ 8 4459
= 4458 4460
all 4461
spec 37 143 1183
spec 4462 1313 4463
spec 4457 128 4464
subst 4448 4449 4430 4454 4465
refl 4444
law 4467
subst 4447 4443 4430 4466 4468
+ 4426 0
+ 4343 4361
= 4470 4471
+ 4434 8
+ 4473 0
= 4474 4435
all 4475
spec 26 1297 1183
spec 4476 143 4477
spec 4472 4424 4478
subst 4429 4444 4431 4469 4479
subst 4429 4431 4339 4442 4480
+ 4423 963
+ 4426 4314
= 4483 4470
+ 0 143
= 4314 4485
refl 963
law 4487
subst 4486 442 1313 1574 4488
refl 4482
law 4490
subst 4484 963 4424 4489 4491
+ 0 4314
= 4315 4493
= 4313 4362
refl 962
law 4496
subst 4495 961 1297 4387 4497
refl 964
law 4499
subst 4494 962 4423 4498 4500
subst 4316 4482 4425 4492 4501
subst 4316 4425 4339 4481 4502
subst 4316 4339 4318 4422 4503
subst 4316 4318 351 4336 4504
intro 4505
intro 4506
gen 4507
gen 4508
gen 4509
gen 4510
gen 4511
gen 4512
gen 4513
mp 974 4312 4514
intro 4515
+ 440 143
* 731 4517
= 4518 0
+ 2036 944
* 1124 8
+ 4521 1295
= 4522 0
+ 76 944
+ 164 1295
= 4525 4326
refl 4524
law 4527
subst 4526 944 8 1183 4528
+ 70 1295
= 4522 4530
refl 4520
law 4532
subst 4531 942 20 1183 4533
subst 4523 4524 351 4529 4534
+ 1668 1290
= 0 4522
+ 1668 944
+ 1671 1295
+ 1671 0
= 4539 4540
refl 4538
law 4542
subst 4541 944 1290 1300 4543
+ 0 1295
= 4522 4545
= 4521 0
* 1670 8
= 4548 0
* 439 1364
= 4550 442
refl 2024
law 4552
subst 4551 442 1313 1574 4553
spec 1850 0 1851
subst 4549 2024 1702 4554 4555
subst 4549 1702 1668 1736 4556
= 4521 70
refl 2036
law 4559
subst 4558 942 1606 1608 4560
subst 4547 2023 1668 4557 4561
subst 4546 2036 1668 4562 4533
subst 4523 4538 4536 4544 4563
subst 4537 4520 4536 4564 4533
+ 1708 128
* 439 4566
+ 1710 143
* 731 4568
= 4569 0
* 439 1708
+ 4571 944
* 731 1710
+ 4573 1295
= 4574 0
= 4574 4545
= 4573 0
* 0 942
= 2204 65
refl 4578
law 4580
subst 4579 942 1606 1608 4581
* 1313 143
spec 1824 143 1825
* 442 143
* 1364 439
= 4586 1313
refl 4585
law 4588
subst 4587 442 1313 1574 4589
= 0 4586
spec 1729 143 1839
subst 4591 4585 4571 4592 4589
subst 4577 4585 4583 4590 4593
subst 4577 4583 4578 4584 4594
subst 4577 4578 1668 4582 4595
refl 4572
law 4597
subst 4576 4571 1668 4596 4598
subst 4575 4538 4536 4544 4599
+ 1710 0
* 731 4601
+ 4573 961
= 4602 4603
* 1077 11
+ 1470 1276
= 4605 4606
all 4607
spec 80 439 1183
spec 4608 1708 4609
spec 4604 128 4610
subst 4570 4572 4536 4600 4611
= 4518 961
= 4517 4485
refl 946
law 4615
subst 4614 475 1708 1719 4616
refl 947
law 4618
subst 4613 946 4566 4617 4619
subst 4519 4567 4536 4612 4620
subst 4519 4536 4520 4565 4621
subst 4519 4520 351 4535 4622
intro 4623
intro 4624
gen 4625
gen 4626
gen 4627
gen 4628
gen 4629
gen 4630
mp 956 4516 4631
intro 4632
= 600 0
= 755 76
refl 890
law 4636
subst 4635 20 0 1183 4637
* 0 128
= 600 4639
refl 542
law 4641
subst 4640 128 8 1183 4642
subst 4634 890 65 4638 4643
intro 4644
intro 4645
gen 4646
gen 4647
gen 4648
gen 4649
mp 941 4633 4650
intro 4651
+ 2402 8
= 0 4653
= 4653 0
spec 6 0 1183
= 4653 16
spec 55 20 1183
refl 929
law 4659
subst 4657 928 1 4658 4660
subst 4655 5 0 4656 4661
subst 4654 929 0 4662 4660
subst 616 0 929 4663 1183
intro 4664
gen 4665
gen 4666
gen 4667
mp 934 4652 4668
intro 4669
spec 18 0 1183
spec 17 57 4671
s 2
s 2820
= 4674 209
refl 4673
law 4676
subst 4675 2 0 2956 4677
addS 0 1
law 4679
subst 3745 4673 209 4678 4680
subst 3744 3734 209 4681 3794
subst 3950 3734 266 4672 4682
gen 4683
mp 927 4670 4684
intro 4685
= 959 0
+ 8 20
+ 20 128
= 4689 28
refl 4688
law 4691
subst 4690 20 0 1183 4692
+ 0 128
= 959 4694
refl 918
law 4696
subst 4695 128 8 1183 4697
subst 4687 4688 11 4693 4698
intro 4699
intro 4700
gen 4701
gen 4702
gen 4703
gen 4704
mp 925 4686 4705
intro 4706
imp 220 95
spec 570 8 3923
mp 4708 4709 1183
mp 202 1183 4710
intro 4711
dne 4712
intro 4713
gen 4714
gen 4715
mp 917 4707 4716
intro 4717
* 755 0
= 4719 75
imp 4720 95
all 4721
imp 4722 95
imp 412 4723
spec 715 0 1183
spec 714 8 4725
spec 4724 128 4726
mp 876 1183 1183
intro 4728
intro 4729
mp 888 1183 4730
intro 4731
dne 4732
mp 876 4727 4733
mp 896 1183 4734
spec 4724 20 4726
mp 886 1183 1183
intro 4737
intro 4738
mp 888 1183 4739
intro 4740
dne 4741
mp 880 1183 1183
intro 4743
intro 4744
mp 885 4742 4745
intro 4746
dne 4747
mp 880 4736 4748
mp 901 1183 4749
imp 4068 95
= 65 1964
imp 4752 95
all 4753
imp 4754 95
= 65 1290
imp 4756 95
all 4757
imp 4758 95
= 65 1920
imp 4760 95
all 4761
imp 4762 95
imp 4759 4763
imp 4755 4764
imp 4751 4765
= 442 1077
imp 4767 95
all 4768
imp 4769 95
imp 1123 95
all 4771
imp 4772 95
imp 1085 735
imp 1069 4774
all 4775
imp 4776 95
imp 4773 4777
imp 4778 95
imp 4779 95
imp 4770 4780
imp 4781 95
= 65 4349
imp 4783 95
all 4784
imp 4785 95
= 65 1762
imp 4787 95
all 4788
imp 4789 95
imp 4790 749
imp 4786 4791
imp 4782 4792
all 4793
= 322 1065
imp 4795 95
all 4796
imp 4797 95
= 322 1077
imp 4799 95
all 4800
imp 4801 95
imp 1069 378
imp 1056 4803
all 4804
imp 4805 95
imp 4802 4806
imp 4807 95
imp 4808 95
imp 4798 4809
imp 4810 95
= 65 4434
imp 4812 95
all 4813
imp 4814 95
imp 4786 759
imp 4815 4816
imp 4811 4817
all 4818
all 4819
imp 1064 736
all 4821
imp 4822 95
imp 730 4823
imp 4824 95
imp 4825 95
imp 1534 4826
imp 4827 95
* 20 1052
= 65 4829
imp 4830 95
all 4831
imp 4832 95
imp 4833 760
imp 4828 4834
all 4835
all 4836
all 4837
spec 766 143 1183
spec 4838 128 4839
spec 4820 20 4840
spec 4794 8 4841
spec 4766 0 4842
mp 744 4843 1183
mp 749 4844 1183
mp 754 4845 1183
intro 4846
intro 4847
gen 4848
mp 902 4750 4849
intro 4850
mp 905 4735 4851
intro 4852
intro 4853
gen 4854
gen 4855
gen 4856
gen 4857
mp 913 4718 4858
intro 4859
spec 864 0 1183
= 442 143
imp 4862 95
all 4863
imp 4864 95
= 76 731
imp 4866 95
all 4867
imp 4868 95
= 961 8
imp 4870 95
all 4871
imp 4872 95
imp 4873 435
imp 4869 4874
spec 706 0 1183
spec 705 143 4876
spec 4875 128 4877
mp 513 4878 1183
mp 4865 4879 1183
mp 378 4861 4880
= 475 8
imp 4882 95
all 4883
imp 4884 95
imp 4885 435
imp 876 4886
spec 705 20 4876
spec 4887 8 4888
mp 374 4889 1183
mp 404 4890 1183
mp 255 4881 4891
intro 4892
intro 4893
gen 4894
intro 4895
intro 4896
intro 4897
gen 4898
gen 4899
gen 4900
gen 4901
mp 872 4860 4902
intro 4903
spec 860 0 1183
spec 859 57 4905
mp 782 4906 1183
spec 103 0 1183
mp 103 4907 4908
intro 4909
gen 4910
mp 863 4904 4911
intro 4912
imp 340 95
spec 2352 0 2353
imp 208 137
imp 412 4916
spec 850 8 1183
spec 4917 0 4918
mp 435 4919 1183
mp 208 4920 1183
mp 124 4915 4921
spec 850 0 1183
spec 849 8 4923
mp 255 4924 1183
mp 4914 4925 1183
mp 220 4922 4926
mp 120 1183 4927
intro 4928
= 0 8
subst 120 1 8 2324 1183
intro 4931
= 54 20
imp 4933 95
all 4934
imp 4935 95
spec 856 8 1183
subst 374 0 1 1183 1183
mp 4936 4937 4938
mp 340 4932 4939
refl 0
law 4941
subst 4930 0 8 4940 4942
mp 120 1183 4943
intro 4944
mp 208 4929 4945
intro 4946
dne 4947
mp 120 1183 4948
intro 4949
subst 4930 0 1 1183 4942
subst 616 1 0 4951 1183
intro 4952
spec 856 0 1183
subst 255 8 1 1183 1183
mp 855 4954 4955
mp 207 4953 4956
mp 120 1183 4957
intro 4958
mp 4914 4950 4959
intro 4960
dne 4961
intro 4962
intro 4963
gen 4964
gen 4965
mp 861 4913 4966
intro 4967
= 0 1024
refl 54
law 4970
subst 4969 54 8 1183 4971
subst 616 54 1 2834 4972
mp 340 1183 4973
intro 4974
gen 4975
mp 854 1183 4976
intro 4977
dne 4978
intro 4979
gen 4980
mp 857 4968 4981
intro 4982
= 4326 20
imp 4984 95
all 4985
imp 4986 95
= 129 164
imp 4988 95
all 4989
imp 4990 95
= 144 162
imp 4992 95
all 4993
imp 4994 95
= 163 8
imp 4996 95
all 4997
imp 4998 95
= 144 8
imp 5000 95
all 5001
imp 5002 95
imp 4999 5003
imp 4995 5004
= 4361 20
imp 5006 95
all 5007
imp 5008 95
= 4361 8
imp 5010 95
all 5011
imp 5012 95
imp 124 5013
imp 5009 5014
all 5015
spec 141 20 1183
spec 5016 76 5017
spec 5005 8 5018
= 144 473
imp 5020 95
all 5021
imp 5022 95
imp 270 5023
spec 846 20 1183
spec 5024 0 5025
imp 4024 270
imp 118 5027
spec 226 1 1183
spec 5028 0 5029
spec 118 0 1183
mp 118 5030 5031
subst 207 1 0 1183 2950
mp 207 1183 5033
intro 5034
mp 4024 5032 5035
mp 270 5026 5036
mp 4991 5019 5037
= 164 0
imp 5039 4999
spec 126 76 1183
spec 5040 8 5041
mp 432 5042 1183
mp 4987 5038 5043
intro 5044
* 20 1
mul0 20
law 5047
= 164 322
refl 76
law 5050
subst 5049 0 1 1183 5051
subst 5039 5046 1 5048 5052
= 0 164
subst 5054 76 8 1183 5051
subst 616 76 1 5053 5055
mp 340 1183 5056
intro 5057
mp 208 5045 5058
mp 133 1183 5059
intro 5060
gen 5061
mp 434 1183 5062
intro 5063
dne 5064
intro 5065
intro 5066
gen 5067
gen 5068
mp 851 4983 5069
intro 5070
+ 1023 0
= 5072 75
imp 5073 95
all 5074
imp 5075 95
= 28 1023
imp 5077 95
all 5078
imp 5079 95
= 129 2384
imp 5081 95
all 5082
imp 5083 95
+ 2384 0
= 5085 8
imp 5086 95
all 5087
imp 5088 95
imp 5089 137
imp 5084 5090
= 144 20
imp 5092 95
all 5093
imp 5094 95
imp 124 5003
imp 5095 5096
all 5097
spec 141 8 1183
spec 5098 2151 5099
spec 5091 65 5100
= 8 2151
imp 616 137
spec 126 8 1183
spec 5103 2151 5104
= 0 1023
spec 59 8 1183
refl 2151
law 5108
subst 5106 2151 8 5107 5109
mp 5102 5105 5110
mp 5080 5101 5111
= 28 20
imp 5113 95
all 5114
imp 5115 95
= 129 128
imp 5117 95
all 5118
imp 5119 95
= 5085 164
imp 5121 95
all 5122
imp 5123 95
imp 270 5124
imp 5120 5125
= 144 143
imp 5127 95
all 5128
imp 5129 95
= 163 473
imp 5131 95
all 5132
imp 5133 95
imp 124 5134
imp 5130 5135
all 5136
= 4361 128
imp 5138 95
all 5139
imp 5140 95
+ 1311 0
= 5142 164
imp 5143 95
all 5144
imp 5145 95
imp 124 5146
imp 5141 5147
all 5148
all 5149
spec 173 8 1183
spec 5150 8 5151
spec 5137 57 5152
spec 5126 0 5153
spec 113 8 1183
mp 5116 5154 5155
mp 270 5156 1183
mp 5076 5112 5157
intro 5158
gen 5159
gen 5160
mp 847 5071 5161
intro 5162
mp 374 4183 1183
mp 255 5164 1183
intro 5165
intro 5166
gen 5167
intro 5168
gen 5169
gen 5170
mp 840 5163 5171
intro 5172
= 76 439
imp 5174 95
all 5175
imp 5176 95
= 442 8
imp 5178 95
all 5179
imp 5180 95
imp 5181 435
imp 5177 5182
spec 705 128 4876
spec 5183 20 5184
mp 378 5185 1183
mp 500 5186 1183
mp 374 4183 5187
mp 255 5188 1183
intro 5189
intro 5190
gen 5191
intro 5192
intro 5193
gen 5194
gen 5195
gen 5196
mp 837 5173 5197
intro 5198
imp 759 255
imp 255 759
imp 5201 95
imp 5200 5202
imp 4763 374
imp 374 4763
imp 5205 95
imp 5204 5206
imp 5207 95
imp 4190 5208
imp 1197 378
imp 378 1197
imp 5211 95
imp 5210 5212
imp 5213 95
imp 805 5214
all 5215
spec 817 8 1183
spec 5216 20 5217
spec 5209 0 5218
mp 821 5219 1183
mp 5200 1183 1183
intro 5221
intro 5222
mp 5203 5220 5223
intro 5224
dne 5225
= 322 4639
spec 72 20 1183
spec 5227 8 5228
subst 435 75 890 5229 1183
mp 759 5226 5230
intro 5231
mp 822 1183 5232
= 0 542
refl 75
law 5235
subst 5234 75 890 5229 5236
= 76 164
imp 5238 95
all 5239
imp 5240 95
imp 880 5241
spec 801 0 1183
spec 800 8 5243
spec 5242 20 5244
mp 255 5245 1183
subst 435 890 75 5237 5246
intro 5247
mp 823 5233 5248
intro 5249
intro 5250
gen 5251
gen 5252
gen 5253
mp 830 5199 5254
intro 5255
spec 59 20 1183
= 65 164
imp 5258 95
all 5259
imp 5260 95
imp 374 782
imp 255 5262
all 5263
imp 5264 95
imp 778 5265
imp 5266 95
imp 5267 95
imp 103 5268
imp 5269 95
= 61 128
imp 5271 95
all 5272
imp 5273 95
imp 378 782
imp 374 5275
all 5276
imp 5277 95
imp 5274 5278
imp 5279 95
imp 5280 95
imp 778 5281
imp 5282 95
= 65 2604
imp 5284 95
all 5285
imp 5286 95
imp 986 5287
imp 1197 5288
imp 5283 5289
= 61 143
imp 5291 95
all 5292
imp 5293 95
imp 513 782
imp 378 5295
all 5296
imp 5297 95
imp 5294 5298
imp 5299 95
imp 5300 95
imp 5274 5301
imp 5302 95
imp 754 2176
imp 759 5304
imp 5303 5305
all 5306
imp 735 378
imp 513 5308
all 5309
imp 5310 95
imp 726 5311
imp 5312 95
imp 5313 95
imp 730 5314
imp 5315 95
imp 749 759
imp 754 5317
imp 5316 5318
all 5319
all 5320
spec 766 0 1183
spec 765 8 5322
spec 5321 57 5323
spec 5307 20 5324
spec 5290 0 5325
spec 793 0 1183
spec 792 8 5327
mp 805 5328 1183
mp 5270 5326 5329
= 1684 76
spec 5259 20 1183
spec 5227 0 5228
subst 5054 76 1684 5333 5051
mp 5331 5332 5334
intro 5335
mp 5261 5330 5336
mp 809 5337 1183
subst 435 1023 20 5257 5338
intro 5339
mp 810 1183 5340
= 76 473
imp 5342 95
all 5343
imp 5344 95
imp 876 5345
spec 800 20 5243
spec 5346 8 5347
mp 374 5348 1183
intro 5349
mp 811 5341 5350
intro 5351
intro 5352
gen 5353
gen 5354
gen 5355
mp 818 5256 5356
intro 5357
= 475 542
imp 5359 95
all 5360
imp 5361 95
* 128 70
= 5363 75
spec 5360 70 1183
* 143 890
= 5366 0
* 322 8
* 473 20
= 5369 1684
refl 5368
law 5371
subst 5370 322 20 1183 5372
= 0 5369
spec 1944 0 1945
spec 1926 8 5375
subst 5374 5368 5363 5376 5372
subst 5367 5368 75 5373 5377
mp 5364 5365 5378
intro 5379
mp 5362 1183 5380
intro 5381
gen 5382
mp 403 1183 5383
intro 5384
dne 5385
intro 5386
gen 5387
gen 5388
gen 5389
mp 802 5358 5390
intro 5391
spec 103 8 1183
mp 778 1183 5393
mp 103 1183 4908
spec 769 0 1183
spec 768 57 5396
mp 771 5397 5165
intro 5398
intro 5399
gen 5400
mp 785 5395 5401
intro 5402
mp 788 5394 5403
intro 5404
intro 5405
gen 5406
gen 5407
mp 794 5392 5408
intro 5409
spec 98 8 1183
subst 412 8 0 1183 5411
intro 5412
gen 5413
gen 5414
mp 770 5410 5415
intro 5416
* 143 1077
= 65 5418
imp 5419 95
all 5420
imp 5421 95
= 65 1293
imp 5423 95
all 5424
imp 5425 95
imp 5426 255
imp 5422 5427
all 5428
imp 5429 95
imp 4759 5430
imp 5431 95
imp 5432 95
imp 4755 5433
imp 5434 95
imp 5435 95
all 5436
* 439 1065
= 65 5438
imp 5439 95
all 5440
imp 5441 95
imp 5442 379
all 5443
imp 5444 95
imp 255 5445
imp 5446 95
imp 5447 95
imp 5422 5448
imp 5449 95
imp 5450 95
all 5451
imp 5452 95
spec 701 892 1183
spec 5453 897 5454
= 76 1920
imp 5456 95
all 5457
imp 5458 95
= 322 1290
imp 5460 95
all 5461
imp 5462 95
= 322 1964
imp 5464 95
all 5465
imp 5466 95
mp 5432 1183 1183
intro 5468
intro 5469
mp 5434 1183 5470
intro 5471
dne 5472
mp 5429 1183 1183
intro 5474
intro 5475
mp 5431 5473 5476
intro 5477
dne 5478
spec 5428 20 5479
= 745 745
spec 5465 439 1183
refl 745
law 5483
mp 5481 5482 5484
intro 5485
mp 5467 5480 5486
= 750 750
spec 5461 143 1183
refl 750
law 5490
mp 5488 5489 5491
intro 5492
mp 5463 5487 5493
= 322 1606
imp 5495 95
all 5496
imp 5497 95
= 76 1606
imp 5499 95
all 5500
imp 5501 95
imp 412 4885
imp 500 5503
= 442 20
imp 5505 95
all 5506
imp 5507 95
imp 435 5181
imp 5508 5509
all 5510
spec 706 20 1183
spec 5511 8 5512
spec 5504 1920 5513
= 322 1293
imp 5515 95
all 5516
imp 5517 95
= 322 5418
imp 5519 95
all 5520
imp 5521 95
* 439 1077
= 65 5523
imp 5524 95
all 5525
imp 5526 95
imp 5527 374
imp 5442 5528
= 76 1293
imp 5530 95
all 5531
imp 5532 95
all 5529
imp 5534 95
imp 5533 5535
= 76 5418
imp 5537 95
all 5538
imp 5539 95
imp 5536 95
imp 5541 95
imp 5540 5542
mp 5541 1183 1183
intro 5544
intro 5545
mp 5543 1183 5546
intro 5547
dne 5548
mp 5534 1183 1183
intro 5550
intro 5551
mp 5536 5549 5552
intro 5553
dne 5554
spec 5529 20 5555
mp 5522 5556 1183
mp 5518 5557 1183
mp 404 5514 5558
= 65 1670
imp 5560 95
all 5561
imp 5562 95
spec 4082 143 4086
mp 4779 1183 1183
intro 5565
intro 5566
mp 4781 1183 5567
intro 5568
dne 5569
mp 4776 1183 1183
intro 5571
intro 5572
mp 4778 5570 5573
intro 5574
dne 5575
spec 4775 0 5576
= 1924 5418
imp 5578 95
all 5579
imp 5580 95
spec 4009 731 4021
mp 4001 5582 1183
= 0 473
refl 322
law 5585
subst 5584 322 8 1183 5586
mp 5540 1183 1183
intro 5588
intro 5589
mp 5543 1183 5590
intro 5591
dne 5592
subst 5442 8 322 5587 5593
mp 5581 5583 5594
mp 1085 5577 5595
= 1924 1293
imp 5597 95
all 5598
imp 5599 95
spec 4009 439 4021
mp 4001 5601 1183
mp 5533 1183 1183
intro 5603
intro 5604
mp 5536 5549 5605
intro 5606
dne 5607
subst 5527 8 322 5587 5608
mp 5600 5602 5609
mp 735 5596 5610
mp 513 5564 5611
subst 5563 322 8 1183 5612
mp 5502 5559 5613
mp 5498 1183 5614
intro 5615
gen 5616
mp 411 5494 5617
intro 5618
dne 5619
mp 5459 1183 5620
intro 5621
gen 5622
mp 5437 5455 5623
intro 5624
dne 5625
mp 759 1183 5626
intro 5627
= 0 755
= 4639 1
subst 5630 1 8 2324 4658
subst 5629 890 1 5631 4637
spec 108 0 1183
subst 435 1 890 5632 5633
mp 759 1183 5634
intro 5635
mp 4914 5628 5636
intro 5637
dne 5638
intro 5639
intro 5640
intro 5641
gen 5642
gen 5643
gen 5644
gen 5645
gen 5646
mp 767 5417 5647
intro 5648
spec 402 0 1183
= 143 209
imp 5651 95
all 5652
spec 214 128 1183
mp 4001 5654 1183
= 164 20
* 164 209
= 5657 236
* 162 209
* 128 209
= 5659 5660
= 162 128
imp 5661 5662
* 944 209
= 5664 237
imp 5665 945
all 5666
spec 245 164 1183
spec 5667 20 5668
spec 5663 0 5669
* 162 0
= 5671 322
* 162 439
= 5673 0
* 600 8
* 942 20
= 5676 0
subst 5677 162 750 1561 1183
* 8 1920
= 0 5676
* 1920 8
* 1606 20
= 5682 0
* 128 892
* 143 745
= 5685 0
* 897 143
* 750 0
* 20 475
= 5688 5689
spec 1695 128 1696
spec 5690 143 5691
* 164 143
= 5673 1313
spec 1934 8 1935
refl 5693
law 5696
subst 5694 164 897 5695 5697
= 0 5673
* 143 76
= 5671 5700
spec 1944 8 1945
spec 5701 143 5702
subst 5699 5693 5684 5703 5697
subst 5686 5693 5687 5698 5704
subst 5686 5687 5679 5692 5705
* 128 473
* 143 1311
= 5708 475
refl 5707
law 5710
subst 5709 473 892 1316 5711
spec 2025 8 2026
subst 5683 5707 5684 5712 5713
subst 5683 5684 5679 5706 5714
= 5676 1684
refl 5675
law 5717
subst 5716 600 1920 2031 5718
subst 5677 5681 5679 5715 5719
subst 5680 5675 5679 5720 5718
subst 5674 5687 5679 5692 5698
subst 5674 5679 5675 5721 5722
subst 5674 5675 750 5678 5723
subst 5672 143 209 1183 5724
mp 5658 5670 5725
mp 5656 1183 5726
intro 5727
gen 5728
mp 5653 5655 5729
intro 5730
dne 5731
mp 432 5650 5732
intro 5733
mp 404 1183 5734
intro 5735
gen 5736
mp 711 1183 5737
intro 5738
dne 5739
intro 5740
intro 5741
gen 5742
gen 5743
gen 5744
mp 722 5649 5745
intro 5746
= 1941 162
imp 5748 95
all 5749
imp 5750 95
spec 5749 0 1183
= 5675 0
* 128 76
* 143 164
= 5755 475
refl 5754
law 5757
subst 5756 76 8 1183 5758
* 0 755
= 0 5755
= 5755 0
* 128 1684
* 143 897
= 5764 0
* 0 542
= 2209 65
refl 5766
law 5768
subst 5767 542 755 1936 5769
* 4639 20
* 892 0
* 8 475
= 5772 5773
spec 91 128 1677
spec 5774 20 5775
* 322 20
* 473 128
= 5778 4639
spec 1934 0 1935
refl 5777
law 5781
subst 5779 322 4639 5780 5782
= 0 5778
spec 1926 20 5375
subst 5784 5777 5763 5785 5782
subst 5765 5777 5771 5783 5786
subst 5765 5771 5766 5776 5787
subst 5765 5766 5760 5770 5788
subst 5756 76 1684 5333 5758
subst 5762 5763 5760 5789 5790
subst 5761 5754 5760 5791 5758
= 5681 0
* 20 4639
= 5684 0
* 1684 128
* 897 0
* 8 322
= 5797 5798
spec 91 20 1677
spec 5799 128 5800
* 76 128
= 5693 1708
refl 5802
law 5804
subst 5803 76 1684 5333 5805
= 0 5693
spec 1927 0 1928
spec 1694 128 5808
subst 5807 5802 5794 5809 5805
subst 5795 5802 5796 5806 5810
subst 5795 5796 5760 5801 5811
* 20 322
= 5707 322
refl 5813
law 5815
subst 5814 322 4639 5780 5816
spec 1923 0 1929
subst 5793 5813 5794 5817 5818
subst 5793 5794 5760 5812 5819
= 5675 70
refl 708
law 5822
subst 5821 542 755 1936 5823
subst 5753 4719 5760 5820 5824
subst 5753 5760 5754 5792 5825
subst 5753 5754 164 5759 5826
mp 709 5752 5827
intro 5828
mp 5751 1183 5829
intro 5830
gen 5831
mp 434 1183 5832
intro 5833
dne 5834
intro 5835
gen 5836
gen 5837
gen 5838
mp 716 5747 5839
intro 5840
= 475 20
imp 5842 95
all 5843
imp 5844 95
= 442 128
imp 5846 95
all 5847
imp 5848 95
= 1925 20
spec 5847 65 1183
* 439 75
= 5852 0
* 1311 8
= 5854 0
= 5854 70
refl 1924
law 5857
subst 5856 473 128 1183 5858
subst 5855 322 20 1183 5859
= 0 5854
spec 1783 0 1784
subst 5861 1924 1925 5862 5858
subst 5853 1924 20 5860 5863
mp 5850 5851 5864
intro 5865
mp 5849 1183 5866
intro 5867
gen 5868
mp 403 1183 5869
intro 5870
dne 5871
mp 5845 1183 5872
intro 5873
gen 5874
mp 403 1183 5875
intro 5876
dne 5877
intro 5878
intro 5879
gen 5880
gen 5881
gen 5882
mp 707 5841 5883
intro 5884
imp 513 379
all 5886
imp 5887 95
imp 255 5888
imp 5889 95
imp 5890 95
imp 378 5891
imp 5892 95
imp 5893 95
all 5894
imp 5895 95
imp 5120 5896
= 28 143
imp 5898 95
all 5899
imp 5900 95
imp 5901 696
all 5902
spec 699 8 1183
spec 5903 8 5904
spec 5897 0 5905
mp 5116 5906 5155
gen 5907
gen 5908
mp 702 5885 5909
intro 5910
= 28 278
imp 5912 95
all 5913
imp 5914 95
imp 5915 696
all 5916
all 5917
imp 699 5918
all 5919
imp 2346 696
all 5921
all 5922
ind 699
imp 374 256
all 5925
imp 5926 95
imp 98 5927
imp 5928 95
imp 5929 95
imp 255 5930
imp 5931 95
spec 694 0 1183
= 76 20
imp 5934 95
all 5935
imp 5936 95
imp 374 374
imp 255 5938
all 5939
imp 5940 95
imp 5937 5941
imp 5942 95
imp 5943 95
imp 435 5944
imp 5945 95
spec 250 8 1183
mp 2346 5947 1183
subst 341 8 1 5948 2323
spec 264 0 1183
subst 5946 1 8 5949 5950
mp 5932 5933 5951
intro 5952
intro 5953
gen 5954
gen 5955
mp 5923 5924 5956
imp 315 4930
= 323 20
imp 5959 95
all 5960
imp 5961 95
imp 5962 95
imp 300 5963
imp 5964 95
imp 321 5965
imp 5966 95
imp 5958 5967
imp 5968 95
imp 5969 95
all 5970
spec 366 0 1183
spec 365 8 5972
imp 683 95
all 5974
imp 5975 95
imp 530 95
all 5977
= 11 143
imp 5979 95
all 5980
imp 5981 95
= 28 439
imp 5983 95
all 5984
imp 5985 95
imp 5986 696
= 28 731
imp 5988 95
all 5989
imp 5990 95
imp 5991 696
all 5992
spec 5993 0 1183
spec 5987 20 5994
= 10 573
imp 5996 95
all 5997
imp 5998 95
spec 369 0 1183
spec 368 128 6000
= 129 573
imp 6002 95
all 6003
imp 6004 95
imp 5003 202
imp 663 6006
= 595 20
imp 6008 95
all 6009
imp 6010 95
imp 124 3616
imp 6011 6012
all 6013
spec 141 209 1183
spec 6014 20 6015
spec 6007 278 6016
mp 5966 1183 1183
intro 6018
intro 6019
mp 5968 1183 6020
intro 6021
dne 6022
= 1 20
imp 6024 95
= 5 128
imp 6026 95
all 6027
imp 6028 95
spec 5028 20 5029
spec 118 20 1183
mp 6029 6030 6031
subst 207 1 20 1183 2950
mp 315 1183 6033
intro 6034
mp 6025 6032 6035
mp 321 6023 6036
mp 300 1183 1183
intro 6038
intro 6039
mp 5964 6037 6040
intro 6041
dne 6042
mp 300 6017 6043
mp 6005 6044 1183
mp 5999 6001 6045
mp 5982 5995 6046
imp 735 514
all 6048
imp 6049 95
imp 378 6050
imp 6051 95
imp 6052 95
imp 513 6053
imp 6054 95
imp 6055 95
all 6056
imp 6057 95
spec 6056 0 1183
= 20 128
imp 4002 6060
= 963 143
imp 6062 95
all 6063
imp 6064 95
imp 6065 95
imp 599 6066
imp 6067 95
imp 1119 6068
imp 6069 95
imp 6061 6070
imp 6071 95
imp 735 255
imp 378 6073
all 6074
imp 6075 95
imp 513 6076
imp 6077 95
imp 6078 95
imp 374 6079
imp 6080 95
imp 6081 6055
imp 6072 6082
= 8 143
imp 4010 6084
= 185 731
imp 6086 95
all 6087
imp 6088 95
+ 961 20
= 6090 439
imp 6091 95
all 6092
imp 6093 95
imp 6094 95
imp 6089 6095
imp 6096 95
imp 1115 6097
imp 6098 95
imp 6085 6099
imp 6100 95
imp 1085 255
imp 374 6102
all 6103
imp 6104 95
imp 735 6105
imp 6106 95
imp 6107 95
imp 255 6108
imp 6109 95
imp 1085 6073
all 6111
imp 6112 95
imp 513 6113
imp 6114 95
imp 6115 95
imp 735 6116
imp 6117 95
imp 6110 6118
imp 6101 6119
all 6120
= 731 1
imp 6122 654
= 185 1077
imp 6124 95
all 6125
imp 6126 95
+ 1276 20
= 6128 128
imp 6129 95
all 6130
imp 6131 95
imp 6132 95
imp 6127 6133
imp 6134 95
imp 1363 6135
imp 6136 95
imp 6123 6137
imp 6138 95
imp 1069 255
imp 374 6140
all 6141
imp 6142 95
imp 1085 6143
imp 6144 95
imp 6145 95
imp 255 6146
imp 6147 95
imp 1069 388
all 6149
imp 6150 95
imp 374 6151
imp 6152 95
imp 6153 95
imp 1085 6154
imp 6155 95
imp 6148 6156
imp 6139 6157
all 6158
all 6159
spec 688 128 1183
spec 6160 20 6161
spec 6121 8 6162
spec 6083 0 6163
mp 675 6164 1183
mp 530 6165 1183
mp 683 6059 6166
intro 6167
mp 6058 1183 6168
intro 6169
gen 6170
mp 5978 6047 6171
intro 6172
dne 6173
mp 5976 1183 6174
intro 6175
gen 6176
mp 5971 5973 6177
intro 6178
dne 6179
mp 696 1183 6180
intro 6181
subst 5946 1 8 2324 5950
mp 5932 5933 6183
intro 6184
mp 696 1183 6185
intro 6186
mp 4914 6182 6187
intro 6188
dne 6189
intro 6190
gen 6191
gen 6192
intro 6193
gen 6194
mp 5920 5957 6195
mp 700 5911 6196
intro 6197
imp 513 6073
all 6199
imp 6200 95
imp 513 6201
imp 6202 95
imp 6203 95
imp 378 6204
imp 6205 95
imp 6206 6055
imp 735 379
all 6208
imp 6209 95
imp 255 6210
imp 6211 95
imp 6212 95
imp 513 6213
imp 6214 95
imp 374 6073
all 6216
imp 6217 95
imp 513 6218
imp 6219 95
imp 6220 95
imp 255 6221
imp 6222 95
imp 6215 6223
all 6224
spec 399 20 1183
spec 6225 128 6226
spec 6207 0 6227
+ 143 442
= 451 6229
imp 6230 95
all 6231
imp 6232 95
imp 6233 95
all 6234
imp 6235 95
+ 143 1364
+ 439 961
= 6237 6238
imp 6239 95
all 6240
imp 6241 95
imp 6242 95
all 6243
imp 6244 95
imp 6081 6206
imp 6245 6246
+ 439 1470
+ 128 1276
= 6248 6249
imp 6250 95
all 6251
imp 6252 95
imp 6253 95
all 6254
imp 6255 95
imp 513 6102
all 6257
imp 6258 95
imp 735 6259
imp 6260 95
imp 6261 95
imp 378 6262
imp 6263 95
imp 6264 6110
imp 6256 6265
all 6266
* 1065 8
+ 143 6268
+ 128 1448
= 6269 6270
imp 6271 95
all 6272
imp 6273 95
imp 6274 95
all 6275
imp 6276 95
imp 378 6140
all 6278
imp 6279 95
imp 1085 6280
imp 6281 95
imp 6282 95
imp 374 6283
imp 6284 95
imp 6285 6148
imp 6277 6286
all 6287
all 6288
spec 535 128 1183
spec 6289 8 6290
spec 6267 20 6291
spec 6247 0 6292
imp 4002 316
+ 442 8
= 6295 143
imp 6296 95
all 6297
imp 6298 95
imp 6299 95
imp 609 6300
imp 6301 95
imp 1119 6302
imp 6303 95
imp 6294 6304
imp 6305 95
+ 20 1364
= 6307 6238
imp 6308 95
all 6309
imp 6310 95
imp 6311 95
all 6312
imp 6313 95
imp 6306 6314
imp 340 4029
= 351 439
imp 6317 95
all 6318
imp 6319 95
imp 6320 95
imp 350 6321
imp 6322 95
imp 346 6323
imp 6324 95
imp 6316 6325
imp 6326 95
+ 731 322
= 423 6328
imp 6329 95
all 6330
imp 6331 95
imp 6332 95
all 6333
imp 6334 95
imp 6327 6335
all 6336
spec 651 20 1183
spec 6337 128 6338
spec 6315 8 6339
mp 675 6340 1183
mp 6236 6293 6341
mp 530 6342 1183
mp 522 6228 6343
intro 6344
intro 6345
gen 6346
gen 6347
gen 6348
gen 6349
mp 689 6198 6350
intro 6351
imp 315 207
= 4326 143
imp 6354 95
imp 541 6355
imp 6356 95
imp 6357 95
all 6358
imp 6359 95
imp 321 6360
imp 6361 95
imp 6353 6362
imp 6363 95
imp 6364 95
all 6365
= 301 439
imp 6367 95
imp 300 6368
imp 6369 95
imp 6370 95
all 6371
imp 6372 95
imp 346 6373
imp 6374 95
imp 560 6375
imp 6376 95
imp 6377 95
all 6378
imp 6379 95
spec 568 20 1183
spec 6380 8 6381
+ 439 475
= 474 6383
imp 6384 95
all 6385
imp 6386 95
imp 6387 95
all 6388
imp 6389 95
spec 6388 0 1183
+ 8 76
+ 128 5046
= 6392 6393
spec 643 1 1183
= 423 0
+ 164 20
= 6397 0
* 128 1
+ 143 6399
= 0 6400
= 6400 0
+ 128 1
add0 128
law 6404
= 6400 144
refl 6393
law 6407
subst 6406 5046 1 5048 6408
subst 6402 6403 128 6405 6409
subst 6401 6393 128 6410 6408
= 8 128
imp 315 6412
= 185 128
imp 6414 95
all 6415
imp 6416 95
+ 322 20
= 6418 143
imp 6419 95
all 6420
imp 6421 95
imp 6422 95
imp 6417 6423
imp 6424 95
imp 321 6425
imp 6426 95
imp 6413 6427
imp 6428 95
imp 653 340
= 163 439
imp 6431 95
imp 609 6432
imp 6433 95
imp 6434 95
all 6435
imp 6436 95
imp 659 6437
imp 6438 95
imp 6430 6439
imp 6440 95
imp 653 4029
+ 475 8
= 6443 439
imp 6444 95
all 6445
imp 6446 95
imp 6447 95
imp 541 6448
imp 6449 95
imp 659 6450
imp 6451 95
imp 6442 6452
imp 6453 95
imp 6454 6354
imp 6441 6455
imp 4002 340
= 10 731
imp 6458 95
all 6459
imp 6460 95
= 5142 731
imp 6462 95
imp 6461 6463
imp 6464 95
imp 6465 95
all 6466
imp 6467 95
imp 1119 6468
imp 6469 95
imp 6457 6470
imp 6471 95
= 0 439
imp 4002 6473
= 6295 731
imp 6475 95
all 6476
imp 6477 95
imp 6478 95
imp 609 6479
imp 6480 95
imp 1119 6481
imp 6482 95
imp 6474 6483
imp 6484 95
imp 6485 611
imp 6472 6486
all 6487
= 543 1077
imp 6489 95
imp 541 6490
imp 6491 95
imp 6492 95
all 6493
imp 6494 95
imp 321 6495
imp 6496 95
imp 537 6497
imp 6498 95
= 0 731
imp 315 6500
= 323 1077
imp 6502 95
all 6503
imp 6504 95
imp 6505 95
imp 300 6506
imp 6507 95
imp 321 6508
imp 6509 95
imp 6501 6510
imp 6511 95
= 301 731
imp 6512 6513
imp 6499 6514
all 6515
all 6516
spec 639 128 1183
spec 6517 20 6518
spec 6488 0 6519
spec 6456 8 6520
mp 6364 6521 1183
mp 6429 6522 1183
subst 6398 128 6393 6411 6523
+ 1684 8
= 0 6397
= 6397 45
refl 351
law 6528
subst 6527 76 1684 5333 6529
subst 6526 351 6525 6530 6529
+ 8 1684
= 28 45
spec 18 8 1183
spec 6533 1684 6534
= 423 28
refl 6392
law 6537
subst 6536 76 1684 5333 6538
subst 6396 6532 6525 6535 6539
subst 6396 6525 351 6531 6540
subst 6396 351 6393 6524 6541
mp 6394 6395 6542
intro 6543
mp 645 6391 6544
intro 6545
mp 6390 1183 6546
intro 6547
gen 6548
mp 6366 6382 6549
intro 6550
dne 6551
intro 6552
gen 6553
gen 6554
gen 6555
mp 652 6352 6556
intro 6557
imp 653 315
+ 600 0
= 6560 439
imp 6561 95
imp 609 6562
imp 6563 95
imp 6564 95
all 6565
imp 6566 95
imp 659 6567
imp 6568 95
imp 6559 6569
imp 6570 95
imp 6454 547
imp 6571 6572
imp 659 6573
imp 6485 614
imp 6472 6575
imp 1119 6576
all 6577
imp 6513 95
imp 300 6579
imp 6580 95
imp 6512 6581
imp 6499 6582
imp 321 6583
all 6584
all 6585
spec 633 128 1183
spec 6586 20 6587
spec 6578 8 6588
spec 6574 0 6589
mp 321 6590 6036
mp 554 6591 1183
mp 334 6592 1183
mp 302 1183 1183
intro 6594
intro 6595
mp 304 6593 6596
intro 6597
dne 6598
mp 302 1183 6599
intro 6600
+ 542 8
= 6602 0
mp 317 1183 1183
intro 6604
intro 6605
mp 333 1183 6606
intro 6607
dne 6608
mp 315 6609 1183
= 6602 16
= 542 0
= 542 1684
subst 6613 20 1 1183 5236
subst 6612 1024 1 2964 6614
refl 301
law 6616
subst 6611 75 1 6615 6617
subst 6603 5 0 4656 6618
subst 6603 0 128 6610 6619
mp 302 1183 6620
intro 6621
mp 717 6601 6622
intro 6623
dne 6624
intro 6625
intro 6626
gen 6627
gen 6628
gen 6629
gen 6630
mp 640 6558 6631
intro 6632
mp 551 1183 1183
intro 6634
intro 6635
mp 553 1183 6636
intro 6637
dne 6638
mp 321 6639 1183
= 6602 143
imp 6641 95
imp 663 6642
imp 6643 95
= 664 439
imp 6645 95
all 6646
imp 6647 95
imp 6648 95
imp 663 6649
imp 6650 95
imp 599 6646
imp 6652 95
+ 942 0
= 6654 731
imp 6655 95
imp 6461 6656
imp 6657 95
imp 654 95
imp 2795 6659
= 185 439
imp 6661 95
all 6662
imp 6663 95
+ 600 8
= 6665 439
imp 6666 95
imp 6664 6667
imp 6668 95
= 595 731
imp 6670 95
all 6671
imp 6672 95
+ 942 20
= 6674 731
imp 6675 95
imp 6673 6676
imp 6677 95
+ 440 0
= 6679 731
imp 6680 95
imp 6461 6681
imp 6682 95
= 143 8
imp 6684 617
imp 6685 95
imp 6683 6686
imp 6678 6687
= 574 1077
imp 6689 95
all 6690
imp 6691 95
+ 1124 128
= 6693 1077
imp 6694 95
imp 6692 6695
imp 6696 95
= 10 1077
imp 6698 95
all 6699
imp 6700 95
+ 1364 0
= 6702 1077
imp 6703 95
imp 6701 6704
imp 6705 95
= 439 8
imp 2795 95
imp 6707 6708
imp 6709 95
imp 6706 6710
imp 6697 6711
all 6712
= 595 1065
imp 6714 95
all 6715
imp 6716 95
+ 1146 20
= 6718 1065
imp 6719 95
imp 6717 6720
imp 6721 95
= 10 1065
imp 6723 95
all 6724
imp 6725 95
+ 1470 0
= 6727 1065
imp 6728 95
imp 6726 6729
imp 6730 95
= 731 8
imp 6732 617
imp 6733 95
imp 6731 6734
imp 6722 6735
all 6736
all 6737
= 595 1052
imp 6739 95
all 6740
imp 6741 95
* 1065 128
+ 6743 20
= 6744 1052
imp 6745 95
imp 6742 6746
imp 6747 95
= 10 1052
imp 6749 95
all 6750
imp 6751 95
+ 6268 0
= 6753 1052
imp 6754 95
imp 6752 6755
imp 6756 95
imp 6757 619
imp 6748 6758
all 6759
all 6760
all 6761
= 601 1060
imp 6763 95
imp 599 6764
imp 6765 95
= 610 1060
imp 6767 95
imp 609 6768
imp 6769 95
imp 6770 619
imp 6766 6771
all 6772
all 6773
all 6774
all 6775
spec 626 439 1183
spec 6776 143 6777
spec 6762 128 6778
spec 6738 8 6779
spec 6713 0 6780
spec 6688 20 6781
mp 6669 6782 1183
mp 6653 6783 1183
mp 654 1183 1183
intro 6785
intro 6786
mp 6660 6784 6787
intro 6788
dne 6789
subst 6658 8 20 6790 1183
intro 6791
mp 599 1183 1183
mp 6645 6793 1183
intro 6794
mp 6653 6792 6795
mp 605 1183 6796
intro 6797
gen 6798
mp 6647 1183 6799
intro 6800
dne 6801
intro 6802
mp 6648 1183 1183
intro 6804
intro 6805
mp 6650 1183 6806
intro 6807
dne 6808
mp 6648 6803 6809
intro 6810
mp 663 1183 1183
intro 6812
intro 6813
mp 6650 1183 6814
intro 6815
dne 6816
mp 663 6811 6817
intro 6818
imp 653 6084
imp 659 6651
imp 6821 95
imp 6820 6822
mp 6821 1183 1183
intro 6824
intro 6825
mp 6823 1183 6826
intro 6827
dne 6828
mp 659 6829 1183
mp 6651 6819 6830
intro 6831
mp 544 1183 1183
intro 6833
intro 6834
mp 546 1183 6835
intro 6836
dne 6837
mp 544 6832 6838
intro 6839
mp 541 1183 1183
intro 6841
intro 6842
mp 546 1183 6843
intro 6844
dne 6845
mp 541 6840 6846
intro 6847
mp 547 6848 1183
mp 6644 1183 6849
intro 6850
gen 6851
mp 549 6640 6852
intro 6853
dne 6854
intro 6855
intro 6856
intro 6857
gen 6858
gen 6859
gen 6860
gen 6861
mp 634 6633 6862
intro 6863
= 439 209
imp 6865 95
all 6866
spec 271 143 1183
= 266 573
imp 6869 95
all 6870
imp 6871 95
= 574 8
imp 6873 95
all 6874
imp 6875 95
imp 6876 270
imp 6872 6877
spec 3638 184 3639
spec 6878 143 6879
imp 118 276
spec 191 1 1183
spec 6881 20 6882
mp 6029 6883 6031
mp 3633 6880 6884
intro 6793
intro 6886
mp 604 1183 6887
intro 6888
dne 6889
mp 599 6885 6890
mp 1119 6868 6891
= 143 20
imp 615 95
imp 6893 6894
imp 6895 95
= 574 9
imp 6897 95
all 6898
imp 6899 95
* 209 143
+ 6901 128
= 6902 731
imp 6903 95
imp 6900 6904
imp 6905 95
* 209 20
+ 6907 8
= 6908 731
imp 6909 95
imp 189 6910
imp 6911 95
= 129 439
imp 6913 95
all 6914
imp 6915 95
= 4459 8
imp 6917 95
all 6918
imp 6919 95
= 11 731
imp 6921 95
all 6922
imp 6923 95
= 439 0
imp 6924 6925
imp 6920 6926
spec 230 143 1183
spec 6927 20 6928
= 595 184
imp 6930 95
all 6931
imp 6932 95
* 9 128
+ 6934 20
= 6935 1077
+ 64 143
= 6937 1077
imp 6938 5982
imp 6936 6939
imp 6933 6940
= 574 278
imp 6942 95
all 6943
imp 6944 95
* 184 8
+ 6946 128
= 6947 1065
* 184 0
+ 6949 439
= 6950 1065
imp 6951 220
imp 6948 6952
imp 6945 6953
all 6954
+ 575 0
= 6956 573
imp 6957 95
all 6958
imp 6959 95
* 278 8
+ 6961 143
= 6962 1052
+ 283 20
= 6964 1052
imp 6965 220
imp 6963 6966
imp 6960 6967
all 6968
all 6969
= 581 1060
= 584 1060
imp 6972 220
imp 6971 6973
imp 579 6974
all 6975
all 6976
all 6977
= 581 1047
= 584 1047
imp 6980 220
imp 6979 6981
imp 579 6982
all 6983
all 6984
all 6985
all 6986
spec 593 731 1183
spec 6987 0 6988
spec 6978 8 6989
spec 6970 128 6990
spec 6955 20 6991
spec 6941 143 6992
mp 189 6993 1183
mp 6909 6994 1183
mp 6903 6995 1183
mp 5141 6929 6996
= 6956 184
imp 6998 95
all 6999
imp 7000 95
* 9 439
+ 7002 143
= 7003 1077
+ 64 20
= 7005 1077
imp 7006 6924
imp 7004 7007
imp 7001 7008
s 731
+ 7010 0
= 7011 278
imp 7012 95
all 7013
imp 7014 95
+ 6946 439
= 7016 1065
+ 6949 128
= 7018 1065
imp 7019 220
imp 7017 7020
imp 7015 7021
all 7022
s 1077
+ 7024 0
= 7025 573
imp 7026 95
all 7027
imp 7028 95
+ 6961 731
= 7030 1052
imp 7031 6966
imp 7029 7032
all 7033
all 7034
spec 6978 128 6989
spec 7035 8 7036
spec 7023 143 7037
spec 7009 20 7038
mp 6900 7039 1183
mp 6903 7040 1183
mp 6909 7041 1183
mp 6916 6997 7042
mp 6893 1183 7043
+ 6901 8
= 6902 7045
= 4485 45
imp 7047 6893
= 4362 16
imp 7049 6707
all 7050
spec 49 128 1183
spec 7051 8 7052
spec 7048 6901 7053
= 7003 0
= 1077 0
= 6935 7005
refl 143
law 7058
subst 6473 143 20 7043 7059
refl 6908
law 7061
subst 7057 20 143 7060 7062
= 0 6935
subst 7064 6908 731 1183 7062
subst 7056 6908 7045 7063 7065
subst 7055 731 7045 7066 1183
mp 7046 7054 7067
mp 615 7044 7068
intro 7069
intro 7070
mp 6909 1183 1183
intro 7072
intro 7073
mp 6911 1183 7074
intro 7075
dne 7076
mp 6909 7071 7077
intro 7078
mp 189 1183 1183
intro 7080
intro 7081
mp 6911 1183 7082
intro 7083
dne 7084
mp 189 7079 7085
intro 7086
+ 4639 20
= 7088 1077
imp 7089 95
imp 3616 7090
imp 7091 95
subst 7092 439 209 1183 1183
mp 6912 7087 7093
intro 7094
mp 6903 1183 1183
intro 7096
intro 7097
mp 6905 1183 7098
intro 7099
dne 7100
mp 6903 7095 7101
intro 7102
mp 6900 1183 1183
intro 7104
intro 7105
mp 6905 1183 7106
intro 7107
dne 7108
mp 6900 7103 7109
intro 7110
= 6956 8
imp 7112 95
all 7113
imp 7114 95
+ 1313 143
= 7116 1077
imp 7117 95
imp 7115 7118
imp 7119 95
subst 7120 439 209 1183 1183
mp 6906 7111 7121
mp 6896 1183 7122
intro 7123
gen 7124
mp 6867 6892 7125
intro 7126
dne 7127
intro 7128
intro 7129
gen 7130
gen 7131
gen 7132
gen 7133
gen 7134
gen 7135
mp 627 6864 7136
intro 7137
* 575 20
+ 7139 143
s 7140
+ 7141 0
= 7142 7140
imp 7143 95
all 7144
imp 7145 95
spec 197 581 1183
* 575 8
+ 7148 128
+ 7149 0
= 7150 7140
imp 7151 95
all 7152
imp 7153 95
= 7142 7149
imp 7155 95
all 7156
imp 7157 95
* 7010 128
+ 7159 439
s 7160
+ 7161 0
* 7010 20
+ 7163 143
= 7162 7164
imp 7165 95
all 7166
imp 7167 95
+ 7164 0
= 7169 8
imp 7170 95
all 7171
imp 7172 95
= 7162 8
imp 7174 95
all 7175
imp 7176 95
imp 7173 7177
imp 7168 7178
* 7024 143
+ 7180 731
s 7181
+ 7182 0
= 7183 20
imp 7184 95
all 7185
imp 7186 95
= 7183 8
imp 7188 95
all 7189
imp 7190 95
imp 124 7191
imp 7187 7192
all 7193
s 581
spec 141 7195 1183
spec 7194 584 7196
spec 7179 581 7197
+ 7139 575
+ 7199 0
= 7200 7149
imp 7201 95
all 7202
imp 7203 95
= 7142 7199
imp 7205 95
all 7206
imp 7207 95
+ 7159 7010
= 7162 7209
imp 7210 95
all 7211
imp 7212 95
+ 7209 0
= 7214 8
imp 7215 95
all 7216
imp 7217 95
imp 7218 7177
imp 7213 7219
+ 580 573
spec 7194 7221 7196
spec 7220 584 7222
+ 7139 573
+ 7224 0
= 7225 7199
imp 7226 95
all 7227
imp 7228 95
= 7142 7224
imp 7230 95
all 7231
imp 7232 95
+ 7159 575
= 7162 7234
imp 7235 95
all 7236
imp 7237 95
+ 7234 0
= 7239 8
imp 7240 95
all 7241
imp 7242 95
imp 7243 7177
imp 7238 7244
+ 580 278
spec 7194 7246 7196
spec 7245 7221 7247
= 7195 7246
= 7141 0
imp 7250 7177
spec 126 7195 1183
spec 7251 7246 7252
= 0 7224
addS 580 128
law 7255
refl 7246
law 7257
subst 7254 7246 7195 7256 7258
mp 7249 7253 7259
mp 7233 7248 7260
+ 7139 0
= 7262 7139
imp 7263 95
all 7264
imp 7265 95
+ 7159 0
= 7267 7159
imp 7268 95
all 7269
imp 7270 95
+ 7159 8
= 7239 7272
imp 7273 95
all 7274
imp 7275 95
imp 7115 7276
imp 7271 7277
+ 7180 0
= 7279 7180
imp 7280 95
all 7281
imp 7282 95
+ 7180 20
+ 7284 0
+ 7180 8
= 7285 7286
imp 7287 95
all 7288
imp 7289 95
imp 124 7290
imp 7283 7291
all 7292
s 1065
* 7294 439
+ 7295 0
= 7296 128
imp 7297 95
all 7298
imp 7299 95
+ 7295 20
+ 7301 0
= 7302 151
imp 7303 95
all 7304
imp 7305 95
imp 124 7306
imp 7300 7307
all 7308
all 7309
spec 160 580 1183
spec 7310 580 7311
spec 7293 278 7312
spec 7278 573 7313
spec 113 580 1183
mp 7266 7314 7315
mp 579 7316 1183
mp 7229 7261 7317
mp 7208 7223 7318
+ 7148 0
= 7320 7149
imp 7321 95
all 7322
imp 7323 95
= 7200 7148
imp 7325 95
all 7326
imp 7327 95
= 7214 7163
imp 7329 95
all 7330
imp 7331 95
+ 7163 0
= 7333 8
imp 7334 95
all 7335
imp 7336 95
imp 7337 7218
imp 7332 7338
+ 7180 7024
+ 7340 0
= 7341 20
imp 7342 95
all 7343
imp 7344 95
= 7341 8
imp 7346 95
all 7347
imp 7348 95
imp 124 7349
imp 7345 7350
all 7351
spec 141 7221 1183
spec 7352 583 7353
spec 7339 584 7354
* 575 184
+ 7356 0
= 7357 7148
imp 7358 95
all 7359
imp 7360 95
= 7200 7356
imp 7362 95
all 7363
imp 7364 95
* 7010 278
= 7214 7366
imp 7367 95
all 7368
imp 7369 95
+ 7366 0
= 7371 8
imp 7372 95
all 7373
imp 7374 95
imp 7375 7218
imp 7370 7376
* 573 9
spec 7352 7378 7353
spec 7377 583 7379
= 7221 7378
= 7199 0
imp 7382 7218
spec 126 7221 1183
spec 7383 7378 7384
= 0 7356
mulS 573 8
law 7387
refl 7378
law 7389
subst 7386 7378 7221 7388 7390
mp 7381 7385 7391
mp 7365 7380 7392
= 6956 575
imp 7394 95
all 7395
imp 7396 95
= 7011 7010
imp 7398 95
all 7399
imp 7400 95
* 7010 8
= 7371 7402
imp 7403 95
all 7404
imp 7405 95
imp 3616 7406
imp 7401 7407
= 7025 7024
imp 7409 95
all 7410
imp 7411 95
* 7024 20
+ 7413 0
* 7024 8
= 7414 7415
imp 7416 95
all 7417
imp 7418 95
imp 124 7419
imp 7412 7420
all 7421
+ 7294 0
= 7423 128
imp 7424 95
all 7425
imp 7426 95
* 7294 20
+ 7428 0
= 7429 164
imp 7430 95
all 7431
imp 7432 95
imp 124 7433
imp 7427 7434
all 7435
all 7436
spec 173 573 1183
spec 7437 573 7438
spec 7422 9 7439
spec 7408 0 7440
spec 113 573 1183
mp 7397 7441 7442
mp 202 7443 1183
mp 7361 7393 7444
mp 7328 7355 7445
= 584 584
spec 7322 20 1183
refl 584
law 7449
mp 7447 7448 7450
intro 7451
mp 7324 7446 7452
mp 7204 7319 7453
mp 7158 7198 7454
= 584 581
= 7149 0
imp 7457 7173
spec 126 584 1183
spec 7458 581 7459
= 0 7140
refl 581
law 7462
subst 7461 581 439 1183 7463
subst 7457 439 581 7464 1183
mp 7456 7460 7465
mp 7154 7455 7466
mp 7146 7147 7467
intro 7468
mp 202 7469 4710
intro 7470
dne 7471
intro 7472
intro 7473
intro 7474
gen 7475
gen 7476
gen 7477
gen 7478
gen 7479
gen 7480
mp 594 7138 7481
intro 7482
imp 4930 95
spec 226 0 1183
spec 225 8 7485
imp 137 95
imp 7487 2350
spec 222 8 1183
spec 7488 0 7489
mp 216 7490 1183
mp 220 7486 7491
spec 5103 0 5104
subst 4930 0 8 1183 4942
mp 120 7493 7494
mp 124 1183 7495
intro 7496
mp 7484 7492 7497
intro 7498
gen 7499
gen 7500
mp 572 7483 7501
intro 7502
= 301 143
imp 7504 95
imp 300 7505
imp 7506 95
imp 7507 95
all 7508
imp 7509 95
imp 7510 95
all 7511
imp 7512 95
imp 270 7513
spec 313 8 1183
spec 7514 0 7515
mp 270 7516 5036
imp 6366 95
imp 653 207
imp 614 95
all 7520
imp 7521 95
imp 659 7522
imp 7523 95
imp 7519 7524
imp 7525 95
imp 7526 95
all 7527
imp 7528 95
spec 7527 8 1183
imp 547 6571
imp 614 6472
all 7532
imp 6581 6499
all 7534
all 7535
spec 558 128 1183
spec 7536 20 7537
spec 7533 8 7538
spec 7531 0 7539
mp 305 7540 1183
mp 554 7530 7541
intro 7542
mp 7529 1183 7543
intro 7544
gen 7545
mp 307 1183 7546
intro 7547
dne 7548
mp 7518 1183 7549
intro 7550
gen 7551
mp 310 7517 7552
intro 7553
dne 7554
mp 567 1183 7555
intro 7556
imp 207 2935
+ 2320 0
= 7559 20
imp 7560 95
imp 350 7561
imp 7562 95
imp 7563 95
all 7564
imp 7565 95
imp 270 7566
imp 7567 95
imp 7558 7568
imp 7569 95
spec 565 1 1183
intro 2950
mp 7558 1183 7572
spec 4025 0 4026
mp 270 7574 1183
mp 3063 7575 4951
intro 7576
dne 7577
intro 7578
mp 7567 7573 7579
intro 7580
mp 7570 7571 7581
intro 7582
mp 567 1183 7583
intro 7584
mp 208 7557 7585
intro 7586
dne 7587
gen 7588
gen 7589
mp 569 7503 7590
intro 7591
spec 4025 20 4026
spec 3943 20 3944
spec 6881 0 6882
mp 118 7595 5031
mp 276 7594 7596
mp 304 1183 6040
intro 7598
dne 7599
mp 300 7597 7600
mp 321 7593 7601
refl 20
law 7603
subst 316 20 1 1183 7604
mp 6024 7602 7605
intro 7606
dne 7607
intro 7608
mp 537 1183 7609
spec 548 0 1183
mp 305 7611 1183
intro 7612
intro 7613
mp 551 7610 7614
intro 7615
intro 7616
gen 7617
gen 7618
gen 7619
gen 7620
mp 559 7592 7621
intro 7622
+ 128 75
+ 1 76
= 7624 7625
imp 7626 95
all 7627
imp 7628 95
imp 7629 95
all 7630
imp 7631 95
spec 437 0 1183
spec 436 8 7633
+ 143 75
= 7635 7625
imp 7636 95
all 7637
imp 7638 95
imp 7639 95
all 7640
imp 7641 95
+ 143 76
= 7624 7643
imp 7644 95
all 7645
imp 7646 95
imp 7647 95
all 7648
imp 7649 95
+ 143 164
+ 439 322
= 7651 7652
imp 7653 95
all 7654
imp 7655 95
imp 7656 95
all 7657
imp 7658 95
+ 439 164
+ 20 322
= 7660 7661
imp 7662 95
all 7663
imp 7664 95
imp 7665 95
all 7666
imp 7667 95
= 7651 7661
imp 7669 95
all 7670
imp 7671 95
imp 7672 95
all 7673
imp 7674 95
imp 7668 7675
imp 7659 7676
+ 439 473
= 7678 485
imp 7679 95
all 7680
imp 7681 95
imp 7682 95
all 7683
imp 7684 95
= 7678 476
imp 7686 95
all 7687
imp 7688 95
imp 7689 95
all 7690
imp 7691 95
imp 483 7692
imp 7685 7693
all 7694
spec 471 0 1183
spec 470 8 7696
spec 7695 20 7697
spec 7677 1 7698
+ 128 76
= 7635 7700
imp 7701 95
all 7702
imp 7703 95
imp 7704 95
all 7705
imp 7706 95
= 423 7652
imp 7708 95
all 7709
imp 7710 95
imp 7711 95
all 7712
imp 7713 95
imp 7668 7714
spec 495 0 1183
spec 494 20 7716
spec 7715 8 7717
+ 439 1364
+ 20 961
= 7719 7720
imp 7721 95
all 7722
imp 7723 95
imp 7724 95
all 7725
imp 7726 95
imp 7727 7668
imp 5177 7728
= 322 731
imp 7730 95
all 7731
imp 7732 95
+ 128 1470
+ 20 1276
= 7734 7735
imp 7736 95
all 7737
imp 7738 95
imp 7739 95
all 7740
imp 7741 95
imp 7742 483
imp 7733 7743
all 7744
spec 505 0 1183
spec 504 128 7746
spec 7745 20 7747
spec 7729 8 7748
mp 519 1183 1183
intro 7750
intro 7751
mp 521 1183 7752
intro 7753
dne 7754
mp 378 1183 1183
intro 7756
intro 7757
mp 518 7755 7758
intro 7759
dne 7760
mp 378 7749 7761
mp 450 7762 1183
mp 7707 7718 7763
mp 7650 7699 7764
spec 508 0 1183
spec 507 20 7766
mp 374 1183 1183
intro 7768
intro 7769
mp 521 1183 7770
intro 7771
dne 7772
mp 374 7767 7773
mp 7642 7765 7774
mp 7632 7634 7775
mp 255 1183 7776
mp 378 1183 7761
imp 735 374
imp 513 7779
all 7780
imp 7781 95
imp 5177 7782
imp 7783 95
imp 7784 95
imp 876 7785
mp 7784 1183 1183
intro 7787
intro 7788
mp 7786 1183 7789
intro 7790
dne 7791
mp 7781 1183 1183
intro 7793
intro 7794
mp 7783 7792 7795
intro 7796
dne 7797
spec 7780 0 7798
+ 439 75
= 7800 7625
imp 7801 95
all 7802
imp 7803 95
imp 7804 95
all 7805
imp 7806 95
spec 436 128 7633
= 7800 7643
imp 7809 95
all 7810
imp 7811 95
imp 7812 95
all 7813
imp 7814 95
+ 731 164
= 7816 7652
imp 7817 95
all 7818
imp 7819 95
imp 7820 95
all 7821
imp 7822 95
= 7816 7661
imp 7824 95
all 7825
imp 7826 95
imp 7827 95
all 7828
imp 7829 95
imp 7668 7830
imp 7823 7831
+ 1077 473
= 7833 485
imp 7834 95
all 7835
imp 7836 95
imp 7837 95
all 7838
imp 7839 95
= 7833 476
imp 7841 95
all 7842
imp 7843 95
imp 7844 95
all 7845
imp 7846 95
imp 483 7847
imp 7840 7848
all 7849
spec 470 128 7696
spec 7850 20 7851
spec 7832 1 7852
+ 439 76
= 7635 7854
imp 7855 95
all 7856
imp 7857 95
imp 7858 95
all 7859
imp 7860 95
spec 7715 128 7717
= 6248 7735
imp 7863 95
all 7864
imp 7865 95
imp 7866 95
all 7867
imp 7868 95
imp 7869 7668
imp 4869 7870
+ 128 6268
+ 20 1448
= 7872 7873
imp 7874 95
all 7875
imp 7876 95
imp 7877 95
all 7878
imp 7879 95
imp 7880 483
imp 4802 7881
all 7882
spec 504 143 7746
spec 7883 20 7884
spec 7871 128 7885
mp 513 7886 1183
+ 143 961
= 7719 7888
imp 7889 95
all 7890
imp 7891 95
imp 7892 95
all 7893
imp 7894 95
+ 731 1470
= 7896 7735
imp 7897 95
all 7898
imp 7899 95
imp 7900 95
all 7901
imp 7902 95
+ 20 1470
+ 731 1276
= 7904 7905
imp 7906 95
all 7907
imp 7908 95
imp 7909 95
all 7910
imp 7911 95
imp 7903 7912
+ 20 6268
= 7914 6270
imp 7915 95
all 7916
imp 7917 95
imp 7918 95
all 7919
imp 7920 95
imp 7880 7921
all 7922
spec 495 143 1183
spec 7923 128 7924
spec 7913 20 7925
mp 7895 7926 1183
mp 6245 7887 7927
mp 7861 7862 7928
mp 7815 7853 7929
mp 374 7767 1183
mp 7642 7930 7931
mp 7807 7808 7932
mp 378 7799 7933
mp 513 7934 1183
intro 7935
intro 7936
gen 7937
mp 524 7778 7938
intro 7939
mp 527 7777 7940
intro 7941
intro 7942
intro 7943
gen 7944
gen 7945
gen 7946
gen 7947
mp 536 7623 7948
intro 7949
+ 1 475
= 474 7951
imp 7952 95
all 7953
imp 7954 95
imp 7955 95
all 7956
imp 7957 95
+ 20 6399
= 7959 424
imp 7960 95
all 7961
imp 7962 95
spec 7956 1 1183
+ 8 5046
= 7965 7625
spec 7961 0 1183
= 7959 0
+ 1 164
= 0 7969
= 7969 0
+ 1 1684
spec 6 1684 1183
= 7969 5
refl 7625
law 7975
subst 7974 76 1684 5333 7976
subst 7971 7972 1684 7973 7977
subst 7970 7625 1684 7978 7976
subst 5039 1684 7625 7979 5333
subst 616 76 7625 7980 5055
= 7959 28
refl 7965
law 7983
subst 7982 5046 1 5048 7984
subst 7968 2820 8 2822 7985
subst 7968 8 7625 7981 7986
mp 7966 7967 7987
intro 7988
mp 7963 7964 7989
intro 7990
mp 7958 1183 7991
intro 7992
gen 7993
mp 434 1183 7994
intro 7995
dne 7996
intro 7997
gen 7998
gen 7999
mp 509 7950 8000
intro 8001
+ 128 961
= 6237 8003
imp 8004 95
all 8005
imp 8006 95
imp 8007 95
all 8008
imp 8009 95
+ 143 1276
= 6248 8011
imp 8012 95
all 8013
imp 8014 95
imp 8015 95
all 8016
imp 8017 95
+ 731 6268
+ 439 1448
= 8019 8020
imp 8021 95
all 8022
imp 8023 95
imp 8024 95
all 8025
imp 8026 95
* 1077 542
+ 439 8028
= 8029 8011
imp 8030 95
all 8031
imp 8032 95
spec 8025 75 1183
* 731 75
+ 143 8035
* 731 76
+ 128 8037
= 8036 8038
spec 8031 76 1183
= 8029 0
* 1814 8
+ 143 8042
* 4147 20
+ 439 8044
= 8045 0
+ 439 1814
= 8047 0
= 6237 0
+ 128 4012
* 4147 8
+ 143 8051
= 8052 0
+ 1796 128
* 1077 164
+ 143 8055
= 0 8056
= 8056 0
+ 128 1796
= 144 4485
spec 18 128 1183
spec 8060 1796 8061
= 8056 144
= 8055 0
* 731 1684
* 1077 897
= 8066 0
* 0 1814
* 8 4147
= 8069 65
spec 4385 20 4386
refl 8068
law 8072
subst 8070 1814 1762 8071 8073
* 1297 20
* 4343 0
* 8 1276
= 8076 8077
spec 91 731 1677
spec 8078 20 8079
* 961 20
* 1470 128
= 8082 4639
refl 8081
law 8084
subst 8083 961 1297 4387 8085
= 0 8082
* 6268 0
* 1065 65
= 8088 8089
all 8090
spec 92 731 1183
spec 8091 0 8092
spec 1836 20 8093
subst 8087 8081 8065 8094 8085
subst 8067 8081 8075 8086 8095
subst 8067 8075 8068 8080 8096
subst 8067 8068 1796 8074 8097
= 8055 1276
refl 8037
law 8100
subst 8099 76 1684 5333 8101
subst 8064 8065 1796 8098 8102
refl 8038
law 8104
subst 8063 8037 1796 8103 8105
subst 8058 8059 8054 8062 8106
subst 8057 8038 8054 8107 8105
= 8052 144
= 8051 0
* 1762 0
* 128 1077
* 8112 8
= 8113 0
* 20 1297
* 128 4343
= 8116 0
* 1684 731
spec 5799 731 5800
* 76 731
* 164 1077
= 8121 4384
refl 8120
law 8123
subst 8122 76 1684 5333 8124
= 0 8121
spec 1694 731 5808
subst 8126 8120 8115 8127 8124
subst 8117 8120 8118 8125 8128
subst 8117 8118 1796 8119 8129
* 20 961
* 128 1470
= 8132 322
refl 8131
law 8134
subst 8133 961 1297 4387 8135
* 8112 0
* 128 1276
= 8137 8138
spec 1927 731 1928
spec 8139 0 8140
subst 8114 8131 8115 8136 8141
subst 8114 8115 1796 8130 8142
= 8051 70
refl 4012
law 8145
subst 8144 1814 1762 8071 8146
subst 8110 8111 1796 8143 8147
refl 8050
law 8149
subst 8109 4012 1796 8148 8150
subst 8053 8059 8054 8062 8151
subst 8053 8054 8038 8108 8152
+ 143 70
= 6237 8154
= 0 4147
refl 1814
law 8157
subst 8156 1814 439 1183 8158
refl 443
law 8160
subst 8155 439 1814 8159 8161
subst 8049 8050 8038 8153 8162
subst 8048 443 8038 8163 1183
+ 439 1684
= 8045 8165
refl 8043
law 8167
subst 8166 1814 439 1183 8168
subst 8046 441 8038 8164 8169
+ 1763 143
= 0 8045
+ 143 1763
spec 4363 1763 4364
= 8045 4361
= 8044 0
* 1762 8
* 8112 20
= 8178 0
* 20 1571
* 128 4349
= 8181 0
* 890 731
= 4719 5813
spec 1695 20 1696
spec 8184 731 8185
* 75 731
* 542 1077
= 8188 4384
refl 8187
law 8190
subst 8189 75 890 5229 8191
= 0 8188
= 708 5754
spec 1927 8 1928
spec 8194 731 8195
subst 8193 8187 8180 8196 8191
subst 8182 8187 8183 8192 8197
subst 8182 8183 1763 8186 8198
* 20 1364
* 1077 20
* 128 8201
= 8202 322
spec 4385 8 4386
refl 8200
law 8205
subst 8203 1364 1571 8204 8206
spec 8139 8 8140
subst 8179 8200 8180 8207 8208
subst 8179 8180 1763 8199 8209
= 8044 1684
refl 8042
law 8212
subst 8211 1814 1762 8071 8213
subst 8176 8177 1763 8210 8214
subst 8175 8042 1763 8215 8168
subst 8046 8173 8171 8174 8216
subst 8172 8043 8171 8217 8168
= 8029 4361
= 8028 0
* 1077 755
= 8221 0
* 20 4147
= 8223 76
refl 1815
law 8225
subst 8224 1814 1762 8071 8226
* 1571 20
* 4349 0
* 20 1276
= 8229 8230
spec 1695 731 1696
spec 8231 20 8232
* 8201 128
= 8234 4639
refl 1828
law 8236
subst 8235 1364 1571 8204 8237
= 0 8234
* 8201 0
* 1077 76
= 8240 8241
spec 8091 8 8092
spec 8242 20 8243
subst 8239 1828 1809 8244 8237
subst 8222 1828 8228 8238 8245
subst 8222 8228 1815 8233 8246
subst 8222 1815 1763 8227 8247
= 8028 1276
refl 8035
law 8250
subst 8249 75 890 5229 8251
subst 8220 1809 1763 8248 8252
refl 8036
law 8254
subst 8219 8035 1763 8253 8255
subst 8041 8173 8171 8174 8256
subst 8041 8171 8043 8218 8257
subst 8041 8043 8038 8170 8258
mp 8039 8040 8259
intro 8260
mp 8033 8034 8261
intro 8262
mp 8027 1183 8263
intro 8264
gen 8265
mp 446 1183 8266
intro 8267
dne 8268
mp 8018 1183 8269
intro 8270
gen 8271
mp 449 1183 8272
intro 8273
dne 8274
mp 8010 1183 8275
intro 8276
gen 8277
mp 499 1183 8278
intro 8279
dne 8280
intro 8281
intro 8282
gen 8283
gen 8284
gen 8285
gen 8286
mp 506 8002 8287
intro 8288
spec 6243 0 1183
= 476 474
spec 6231 8 1183
+ 143 1311
= 0 8293
refl 474
law 8295
subst 8294 474 476 1183 8296
mp 8291 8292 8297
intro 8298
mp 6233 8290 8299
intro 8300
mp 6245 1183 8301
intro 8302
gen 8303
mp 479 1183 8304
intro 8305
dne 8306
mp 6236 1183 8307
intro 8308
gen 8309
mp 482 1183 8310
intro 8311
dne 8312
intro 8313
gen 8314
gen 8315
gen 8316
mp 496 8289 8317
intro 8318
= 7719 8003
imp 8320 95
all 8321
imp 8322 95
imp 8323 95
all 8324
imp 8325 95
= 7896 8011
imp 8327 95
all 8328
imp 8329 95
imp 8330 95
all 8331
imp 8332 95
+ 1077 6268
= 8334 8020
imp 8335 95
all 8336
imp 8337 95
imp 8338 95
all 8339
imp 8340 95
* 1052 8
+ 1065 8342
* 1052 0
+ 731 8344
= 8343 8345
imp 8346 95
all 8347
imp 8348 95
imp 8349 95
all 8350
imp 8351 95
* 1065 149
+ 1077 8353
= 8354 8020
imp 8355 95
all 8356
imp 8357 95
spec 8350 151 1183
* 1077 151
+ 731 8360
* 1077 28
+ 143 8362
= 8361 8363
spec 8356 28 1183
= 8354 0
+ 731 4147
+ 8367 1470
+ 1077 1222
* 1065 20
+ 8369 8370
= 8371 0
+ 439 8201
+ 8373 1470
+ 731 6743
+ 8375 8370
= 8376 0
+ 6248 8201
+ 731 8370
+ 8379 6743
= 8380 0
+ 8011 8201
+ 439 6268
+ 8383 6743
= 8384 0
+ 4349 143
+ 4384 8386
* 1065 151
+ 439 8388
= 0 8389
= 8389 0
+ 4384 4349
+ 143 8392
* 8 1065
* 128 1065
+ 8394 8395
+ 439 8396
= 8397 0
+ 143 4349
+ 4384 8399
+ 439 8395
+ 8394 8401
+ 8394 0
= 8402 8403
spec 4363 4349 4364
refl 8400
law 8406
subst 8404 8399 8386 8405 8407
+ 439 8403
+ 8394 4361
= 8409 8410
spec 4462 4384 4463
spec 8411 4349 8412
subst 8398 8400 8387 8408 8413
= 8389 4361
= 8388 0
* 1077 45
+ 8 128
* 1065 8418
= 8419 0
+ 1276 8201
+ 6268 6743
= 8422 0
+ 4384 8201
+ 8394 6743
= 8425 8403
* 0 1065
= 1448 8427
spec 72 1077 1183
spec 8428 20 8429
refl 8424
law 8431
subst 8426 8201 4349 8430 8432
+ 0 6743
= 8422 8434
spec 8428 0 8429
refl 8421
law 8437
subst 8435 1276 4384 8436 8438
subst 8423 8424 8392 8433 8439
* 1065 11
+ 6268 1448
= 8441 8442
* 1052 11
+ 8342 8344
= 8444 8445
all 8446
spec 80 1077 1183
spec 8447 0 8448
spec 8443 20 8449
subst 8420 8421 8392 8440 8450
= 8388 1448
= 129 4694
spec 18 20 1183
spec 8453 0 8454
refl 8362
law 8456
subst 8452 28 45 8455 8457
subst 8416 8417 8392 8451 8458
refl 8363
law 8460
subst 8415 8362 8392 8459 8461
subst 8391 8393 8387 8414 8462
subst 8390 8363 8387 8463 8461
+ 4384 143
+ 8465 4349
+ 8394 439
+ 8467 8395
= 8468 0
+ 8467 0
= 8470 8410
+ 4829 8
+ 8472 0
+ 4829 11
= 8473 8474
all 8475
spec 26 4384 1183
spec 8476 143 8477
spec 8471 4349 8478
subst 8469 8400 8387 8408 8479
+ 8465 8201
+ 8467 6743
= 8482 8470
refl 8481
law 8484
subst 8483 8201 4349 8430 8485
= 8384 8434
= 8383 0
+ 143 4384
spec 4363 4384 4364
= 8383 4361
refl 8011
law 8492
subst 8491 1276 4384 8436 8493
subst 8488 8489 8465 8490 8494
refl 8382
law 8496
subst 8487 8011 8465 8495 8497
subst 8385 8481 8466 8486 8498
subst 8385 8466 8387 8480 8499
subst 8385 8387 8363 8464 8500
= 8380 8434
refl 8378
law 8503
subst 8502 6248 8011 1183 8504
subst 8381 8382 8363 8501 8505
+ 4349 439
+ 4343 8507
= 0 8380
+ 4426 4349
+ 4434 731
+ 8511 8395
= 8512 0
+ 439 4349
+ 4343 8514
+ 731 8395
+ 4434 8516
= 8517 4436
+ 0 731
= 4459 8519
spec 18 439 1183
spec 8520 4349 8521
refl 8515
law 8523
subst 8518 8514 8507 8522 8524
+ 8511 0
+ 4434 4459
= 8526 8527
* 128 1052
+ 8529 8
+ 8530 0
+ 8529 11
= 8531 8532
all 8533
spec 26 4343 1183
spec 8534 439 8535
spec 8528 4349 8536
subst 8513 8515 8508 8525 8537
+ 4426 8201
+ 8511 6743
= 8540 8526
refl 8539
law 8542
subst 8541 8201 4349 8430 8543
= 8379 0
+ 439 4343
spec 8520 4343 8521
= 8379 4459
spec 8428 8 8429
refl 6248
law 8550
subst 8548 1470 4343 8549 8551
subst 8545 8546 4426 8547 8552
subst 8502 6248 4426 8553 8504
subst 8381 8539 8510 8544 8554
subst 8381 8510 8508 8538 8555
subst 8509 8378 8508 8556 8504
+ 8507 4343
+ 8395 731
+ 8559 4434
= 8560 0
+ 4349 4426
+ 8395 4436
+ 8395 0
+ 4434 8564
= 8563 8565
* 143 1052
+ 8567 11
+ 8567 0
+ 8 8569
= 8568 8570
all 8571
spec 37 4349 1183
spec 8572 4343 8573
spec 8566 439 8574
+ 4349 8546
+ 731 4434
+ 8395 8577
= 8578 8564
refl 8576
law 8580
subst 8579 8546 4426 8547 8581
+ 8559 0
+ 8395 4459
= 8583 8584
+ 8567 8
+ 8586 0
= 8587 8568
all 8588
spec 26 4349 1183
spec 8589 439 8590
spec 8585 4343 8591
subst 8561 8576 8562 8582 8592
subst 8561 8562 8508 8575 8593
+ 8507 1470
+ 8559 8370
= 8596 8583
refl 8595
law 8598
subst 8597 1470 4343 8549 8599
+ 0 8370
= 8376 8601
= 8375 0
= 8375 4459
refl 8373
law 8605
subst 8604 8201 4349 8430 8606
subst 8603 8514 8507 8522 8607
refl 8374
law 8609
subst 8602 8373 8507 8608 8610
subst 8377 8595 8558 8600 8611
subst 8377 8558 8508 8594 8612
subst 8377 8508 8378 8557 8613
subst 8377 8378 8363 8506 8614
= 8371 8601
refl 8368
law 8617
subst 8616 8367 8373 1183 8618
subst 8372 8374 8363 8615 8619
+ 8112 731
+ 4343 8621
= 0 8371
+ 8621 4343
* 143 1065
+ 8625 1077
+ 8626 4434
= 8627 0
+ 4343 731
+ 8112 8629
+ 8625 4436
+ 8625 0
+ 4434 8632
= 8631 8633
* 439 1052
+ 8635 11
+ 8635 0
+ 8 8637
= 8636 8638
all 8639
spec 37 8112 1183
spec 8640 4343 8641
spec 8634 731 8642
+ 731 4343
+ 8112 8644
+ 1077 4434
+ 8625 8646
= 8647 8632
spec 4412 4343 4413
refl 8645
law 8650
subst 8648 8644 8629 8649 8651
+ 8626 0
+ 8625 4410
= 8653 8654
+ 8635 8
+ 8656 0
= 8657 8636
all 8658
spec 26 8112 1183
spec 8659 731 8660
spec 8655 4343 8661
subst 8628 8645 8630 8652 8662
subst 8628 8630 8622 8643 8663
+ 8621 1470
+ 8626 8370
= 8666 8653
refl 8665
law 8668
subst 8667 1470 4343 8549 8669
= 8369 0
+ 731 8112
spec 4412 8112 4413
= 8369 4410
spec 8428 128 8429
refl 8367
law 8676
subst 8674 4147 8112 8675 8677
subst 8671 8672 8621 8673 8678
subst 8616 8367 8621 8679 8618
subst 8372 8665 8624 8670 8680
subst 8372 8624 8622 8664 8681
subst 8623 8368 8622 8682 8618
+ 4343 8112
+ 731 8684
+ 4434 8625
+ 1077 8686
= 8687 0
+ 4343 8672
+ 1077 8625
+ 4434 8690
= 8691 4436
refl 8689
law 8693
subst 8692 8672 8621 8673 8694
+ 1077 4436
+ 4434 4410
= 8696 8697
+ 1065 11
+ 1065 0
+ 8 8700
= 8699 8701
all 8702
spec 37 731 1183
spec 8703 4343 8704
spec 8698 8112 8705
subst 8688 8689 8622 8695 8706
= 8354 4410
= 8353 0
* 1077 8418
+ 20 143
* 1065 8711
= 8712 0
+ 1470 4147
+ 8370 1222
= 8715 0
+ 4343 4147
+ 4434 1222
= 8718 4436
refl 8717
law 8720
subst 8719 4147 8112 8675 8721
+ 0 1222
= 8715 8723
refl 8714
law 8725
subst 8724 1470 4343 8549 8726
subst 8716 8717 8684 8722 8727
* 1065 28
+ 8370 1448
= 8729 8730
spec 8447 8 8448
spec 8731 128 8732
subst 8713 8714 8684 8728 8733
= 8353 1448
spec 8060 8 8061
refl 8360
law 8737
subst 8735 151 8418 8736 8738
subst 8709 8710 8684 8734 8739
refl 8361
law 8741
subst 8708 8360 8684 8740 8742
subst 8366 8685 8622 8707 8743
subst 8366 8622 8368 8683 8744
subst 8366 8368 8363 8620 8745
mp 8364 8365 8746
intro 8747
mp 8358 8359 8748
intro 8749
mp 8352 1183 8750
intro 8751
gen 8752
mp 8014 1183 8753
intro 8754
dne 8755
mp 8341 1183 8756
intro 8757
gen 8758
mp 8017 1183 8759
intro 8760
dne 8761
mp 8333 1183 8762
intro 8763
gen 8764
mp 446 1183 8765
intro 8766
dne 8767
mp 8326 1183 8768
intro 8769
gen 8770
mp 449 1183 8771
intro 8772
dne 8773
intro 8774
intro 8775
gen 8776
gen 8777
gen 8778
gen 8779
mp 472 8319 8780
intro 8781
+ 128 162
= 475 8783
imp 8784 95
all 8785
imp 8786 95
= 475 162
imp 8788 95
all 8789
imp 8790 95
+ 143 8
= 442 8792
imp 8793 95
all 8794
imp 8795 95
imp 8796 4865
imp 5181 8797
= 961 21
imp 8799 95
all 8800
imp 8801 95
= 961 20
imp 8803 95
all 8804
imp 8805 95
imp 8802 8806
imp 4873 8807
all 8808
spec 421 128 1183
spec 8809 20 8810
spec 8798 164 8811
= 164 164
spec 8789 8 1183
refl 164
law 8815
mp 8813 8814 8816
intro 8817
mp 8791 8812 8818
= 322 423
spec 8785 0 1183
= 473 0
= 0 8783
refl 423
law 8824
subst 8823 423 424 1183 8825
+ 1 473
= 0 8827
= 8827 0
+ 1 4639
spec 6 4639 1183
= 8827 5
refl 424
law 8833
subst 8832 322 4639 5780 8834
subst 8829 8830 4639 8831 8835
subst 8828 424 4639 8836 8834
subst 8822 4639 424 8837 5780
subst 8822 424 423 8826 8838
mp 8820 8821 8839
intro 8840
mp 8787 8819 8841
mp 500 1183 8842
intro 8843
gen 8844
mp 427 1183 8845
intro 8846
dne 8847
mp 404 1183 8848
intro 8849
gen 8850
mp 430 1183 8851
intro 8852
dne 8853
intro 8854
gen 8855
gen 8856
mp 438 8782 8857
intro 8858
= 322 4688
imp 8860 95
all 8861
imp 8862 95
= 475 21
imp 8864 95
all 8865
imp 8866 95
imp 8867 4885
imp 5845 8868
= 442 21
imp 8870 95
all 8871
imp 8872 95
imp 8873 5181
imp 5508 8874
all 8875
spec 416 20 1183
spec 8876 0 8877
spec 8869 8 8878
mp 412 8879 1183
spec 6533 0 6534
subst 4885 11 16 8881 1183
mp 8863 8880 8882
intro 8883
intro 8884
gen 8885
gen 8886
gen 8887
mp 422 8859 8888
intro 8889
= 475 918
imp 8891 95
all 8892
+ 959 0
= 8894 143
imp 8895 95
all 8896
imp 8897 95
spec 108 143 1183
subst 4873 1 20 7605 8899
intro 8900
spec 250 20 1183
+ 4337 0
+ 1 143
= 8903 8904
imp 8905 95
all 8906
imp 8907 95
+ 8792 0
= 8909 2814
imp 8910 95
all 8911
imp 8912 95
= 144 1
imp 8914 95
all 8915
imp 8916 95
imp 8913 8917
+ 439 8
+ 8919 0
= 8920 21
imp 8921 95
all 8922
imp 8923 95
imp 8924 5009
all 8925
spec 182 20 1183
spec 8926 1 8927
spec 8918 128 8928
= 8894 8904
imp 8930 95
all 8931
imp 8932 95
= 8903 959
imp 8934 95
all 8935
imp 8936 95
+ 143 439
+ 8938 0
= 8939 4321
imp 8940 95
all 8941
imp 8942 95
+ 4321 0
= 8944 8
imp 8945 95
all 8946
imp 8947 95
= 8939 8
imp 8949 95
all 8950
imp 8951 95
imp 8948 8952
imp 8943 8953
+ 4372 0
= 8955 20
imp 8956 95
all 8957
imp 8958 95
= 8955 8
imp 8960 95
all 8961
imp 8962 95
imp 124 8963
imp 8959 8964
all 8965
spec 141 4689 1183
spec 8966 918 8967
spec 8954 2549 8968
= 4689 918
= 4337 0
imp 8971 8952
spec 126 4689 1183
spec 8972 918 8973
= 0 959
spec 8060 20 8061
subst 8975 918 4689 8976 4697
mp 8970 8974 8977
mp 8937 8969 8978
= 144 8904
imp 8980 95
all 8981
imp 8982 95
= 8944 439
imp 8984 95
all 8985
imp 8986 95
imp 5013 8948
imp 8987 8988
+ 957 0
= 8990 20
imp 8991 95
all 8992
imp 8993 95
= 8990 8
imp 8995 95
all 8996
imp 8997 95
imp 124 8998
imp 8994 8999
all 9000
spec 141 918 1183
spec 9001 128 9002
spec 8989 2549 9003
mp 8898 9004 1183
= 128 2549
= 143 0
imp 9007 5013
spec 126 128 1183
spec 9008 2549 9009
= 0 8904
spec 6 128 1183
refl 2549
law 9013
subst 9011 2549 128 9012 9014
mp 9006 9010 9015
mp 8983 9005 9016
mp 8933 8979 9017
mp 8908 8929 9018
mp 3883 8902 9019
mp 315 8901 9020
intro 9021
= 6679 143
imp 9023 95
all 9024
imp 9025 95
= 8894 440
imp 9027 95
all 9028
imp 9029 95
= 8944 1814
imp 9031 95
all 9032
imp 9033 95
+ 1814 0
= 9035 8
imp 9036 95
all 9037
imp 9038 95
imp 9039 8948
imp 9034 9040
spec 9001 475 9002
spec 9041 128 9042
= 918 475
imp 4687 8948
spec 126 918 1183
spec 9045 475 9046
= 0 440
refl 475
law 9049
subst 9048 475 918 1183 9050
mp 9044 9047 9051
mp 9030 9043 9052
= 5142 143
imp 9054 95
all 9055
imp 9056 95
= 6679 1311
imp 9058 95
all 9059
imp 9060 95
= 9035 1971
imp 9062 95
all 9063
imp 9064 95
+ 1971 0
= 9066 8
imp 9067 95
all 9068
imp 9069 95
imp 9070 9039
imp 9065 9071
+ 4147 0
= 9073 20
imp 9074 95
all 9075
imp 9076 95
= 9073 8
imp 9078 95
all 9079
imp 9080 95
imp 124 9081
imp 9077 9082
all 9083
spec 141 475 1183
spec 9084 473 9085
spec 9072 128 9086
= 4361 439
imp 9088 95
all 9089
imp 9090 95
= 4459 731
imp 9092 95
all 9093
imp 9094 95
= 9035 1364
imp 9096 95
all 9097
imp 9098 95
imp 124 9099
imp 9095 9100
= 4410 1077
imp 9102 95
all 9103
imp 9104 95
+ 8201 0
= 9106 1470
imp 9107 95
all 9108
imp 9109 95
imp 124 9110
imp 9105 9111
all 9112
= 8700 128
imp 9114 95
all 9115
imp 9116 95
+ 8370 0
= 9118 164
imp 9119 95
all 9120
imp 9121 95
imp 124 9122
imp 9117 9123
all 9124
all 9125
spec 173 143 1183
spec 9126 143 9127
spec 9113 0 9128
spec 9101 8 9129
spec 113 143 1183
mp 9091 9130 9131
mp 220 9132 7491
mp 9061 9087 9133
= 473 128
= 1311 0
imp 9136 9070
spec 126 473 1183
spec 9137 128 9138
mp 9135 9139 1183
mp 9057 9134 9140
mp 9026 9053 9141
mp 8898 9022 9142
mp 5849 1183 9143
intro 9144
= 961 143
imp 9146 95
all 9147
imp 9148 95
spec 9147 0 1183
= 6229 959
+ 0 1364
= 9152 4485
= 1364 143
imp 9153 9154
+ 0 8201
= 9156 16
= 8201 8
imp 9157 9158
all 9159
spec 49 442 1183
spec 9160 128 9161
spec 9155 143 9162
= 7719 0
+ 1311 442
+ 1971 1364
= 9166 0
* 439 28
* 731 151
= 9169 0
= 9169 961
refl 9168
law 9172
subst 9171 28 8 1183 9173
subst 9170 440 959 1183 9174
= 0 9169
* 731 129
+ 1971 961
= 9177 9178
spec 4608 20 4609
spec 9179 0 9180
subst 9176 9168 9165 9181 9173
subst 9167 9168 959 9175 9182
= 7719 9152
= 0 1971
refl 1311
law 9186
subst 9185 1311 143 1183 9187
refl 6229
law 9189
subst 9184 143 1311 9188 9190
subst 9164 9165 959 9183 9191
mp 9151 9163 9192
mp 5846 9150 9193
intro 9194
mp 9149 1183 9195
intro 9196
gen 9197
mp 123 1183 9198
intro 9199
dne 9200
mp 5849 1183 9201
intro 9202
mp 216 9145 9203
intro 9204
dne 9205
mp 5849 1183 9206
intro 9207
gen 9208
mp 8893 1183 9209
intro 9210
dne 9211
mp 5845 1183 9212
intro 9213
gen 9214
mp 403 1183 9215
intro 9216
dne 9217
intro 9218
intro 9219
gen 9220
gen 9221
gen 9222
mp 417 8890 9223
intro 9224
mp 384 1183 1183
intro 9226
intro 9227
mp 386 1183 9228
intro 9229
dne 9230
mp 255 1183 1183
intro 9232
intro 9233
mp 383 9231 9234
intro 9235
dne 9236
mp 255 1183 9237
mp 386 1183 7770
intro 9239
dne 9240
mp 374 1183 9241
mp 883 1183 1183
intro 9243
intro 9244
mp 885 4742 9245
intro 9246
dne 9247
spec 882 0 9248
mp 378 9249 1183
mp 374 9250 1183
intro 9251
intro 9252
gen 9253
mp 390 9242 9254
intro 9255
mp 393 9238 9256
intro 9257
intro 9258
gen 9259
gen 9260
gen 9261
mp 400 9225 9262
intro 9263
= 3710 3692
imp 9265 95
all 9266
imp 9267 95
= 8909 21
imp 9269 95
all 9270
imp 9271 95
imp 9272 5095
all 9273
spec 182 8 1183
spec 9274 0 9275
spec 180 57 9276
= 185 3692
imp 9278 95
all 9279
imp 9280 95
= 3710 184
imp 9282 95
all 9283
imp 9284 95
+ 128 57
+ 9286 0
= 9287 278
imp 9288 95
all 9289
imp 9290 95
= 9287 8
imp 9292 95
all 9293
imp 9294 95
imp 3616 9295
imp 9291 9296
+ 143 57
+ 9298 0
= 9299 20
imp 9300 95
all 9301
imp 9302 95
= 9299 8
imp 9304 95
all 9305
imp 9306 95
imp 124 9307
imp 9303 9308
all 9309
spec 141 3692 1183
spec 9310 9 9311
spec 9297 3734 9312
= 3692 9
= 3705 0
imp 9315 9295
spec 126 3692 1183
spec 9316 9 9317
spec 6533 57 6534
= 0 3705
+ 20 1
s 9321
= 9322 209
refl 4674
law 9324
subst 9323 2820 8 2822 9325
addS 8 1
law 9327
subst 9315 4674 9 9326 9328
refl 3692
law 9330
subst 9320 3692 9 9329 9331
subst 3647 3692 3642 9319 9332
subst 3646 9 3642 9333 3664
subst 9315 3642 9 9334 9319
mp 9314 9318 9335
mp 9285 9313 9336
= 10 3692
imp 9338 95
all 9339
imp 9340 95
imp 202 3616
imp 6933 9342
= 574 20
imp 9344 95
all 9345
imp 9346 95
imp 124 6876
imp 9347 9348
all 9349
spec 141 9 1183
spec 9350 209 9351
spec 9343 3734 9352
mp 189 9353 1183
= 209 3734
imp 3950 202
spec 126 209 1183
spec 9356 3734 9357
subst 3744 3734 266 4672 3794
subst 3950 266 3734 9359 4683
mp 9355 9358 9360
mp 9341 9354 9361
mp 9281 9337 9362
mp 9268 9277 9363
intro 9364
gen 9365
gen 9366
mp 370 9264 9367
intro 9368
imp 334 95
all 9370
imp 9371 95
imp 6454 95
all 9373
imp 9374 95
spec 9373 0 1183
imp 547 6454
imp 614 6485
all 9378
imp 6581 6512
all 9380
all 9381
spec 338 128 1183
spec 9382 20 9383
spec 9379 8 9384
spec 9377 0 9385
mp 305 9386 1183
mp 334 9376 9387
intro 9388
mp 9375 1183 9389
intro 9390
gen 9391
mp 307 1183 9392
intro 9393
dne 9394
mp 9372 1183 9395
intro 9396
gen 9397
mp 310 7517 9398
intro 9399
dne 9400
mp 365 1183 9401
intro 9402
= 8 8
imp 207 9404
+ 65 20
= 9406 20
imp 9407 95
all 9408
imp 9409 95
imp 9410 95
imp 202 9411
imp 9412 95
imp 270 9413
imp 9414 95
imp 9405 9415
imp 9416 95
spec 363 8 1183
intro 2323
mp 9405 1183 9419
mp 9414 9420 7579
intro 9421
mp 9417 9418 9422
intro 9423
mp 365 1183 9424
intro 9425
mp 208 9403 9426
intro 9427
dne 9428
gen 9429
gen 9430
mp 367 9369 9431
intro 9432
mp 317 1183 7609
mp 300 1183 7600
spec 325 8 1183
mp 304 1183 6596
intro 9437
dne 9438
mp 302 9436 9439
intro 9440
mp 327 9435 9441
intro 9442
intro 9443
mp 331 9434 9444
intro 9445
intro 9446
gen 9447
gen 9448
gen 9449
gen 9450
mp 339 9433 9451
intro 9452
spec 271 0 1183
mp 270 9454 1183
imp 6360 95
all 9456
imp 9457 95
imp 6373 95
all 9459
imp 9460 95
subst 341 8 209 1183 2323
= 10 184
imp 9463 95
all 9464
imp 9465 95
+ 6949 8
= 9467 143
imp 9468 95
all 9469
imp 9470 95
imp 9471 95
imp 9466 9472
imp 9473 95
imp 9474 95
all 9475
spec 295 0 1183
spec 294 20 9477
+ 6961 0
= 9479 439
imp 9480 95
imp 5999 9481
imp 9482 95
imp 9483 95
all 9484
imp 9485 95
imp 9486 95
all 9487
imp 9488 95
= 10 575
imp 9490 95
all 9491
imp 9492 95
+ 580 0
= 9494 731
imp 9495 95
imp 9493 9496
imp 9497 95
imp 9498 95
all 9499
imp 9500 95
imp 9501 95
all 9502
imp 9503 95
spec 9502 0 1183
= 185 278
imp 9506 95
all 9507
imp 9508 95
imp 9509 9469
imp 9510 95
spec 9484 8 1183
mp 9509 1183 1183
mp 9468 9513 1183
intro 9514
mp 9511 9512 9515
intro 9516
mp 9486 9505 9517
intro 9518
mp 9504 1183 9519
intro 9520
gen 9521
mp 9470 1183 9522
intro 9523
dne 9524
intro 9525
mp 9471 1183 1183
intro 9527
intro 9528
mp 9473 1183 9529
intro 9530
dne 9531
mp 9471 9526 9532
intro 9533
mp 9466 1183 1183
intro 9535
intro 9536
mp 9473 1183 9537
intro 9538
dne 9539
mp 9466 9534 9540
intro 9541
mp 9474 9542 1183
mp 9489 1183 9543
intro 9544
gen 9545
mp 9476 9478 9546
intro 9547
dne 9548
subst 9461 209 8 9462 9549
mp 9458 1183 9550
intro 9551
gen 9552
mp 212 9455 9553
intro 9554
dne 9555
intro 9556
gen 9557
gen 9558
mp 314 9453 9559
intro 9560
= 284 184
imp 9562 95
all 9563
imp 9564 95
imp 9565 95
imp 282 9566
imp 9567 95
imp 9568 95
all 9569
imp 9570 95
imp 294 9571
all 9572
= 9467 1
imp 9574 95
all 9575
imp 9576 95
imp 9577 95
imp 9466 9578
imp 9579 95
imp 9580 95
all 9581
imp 9582 95
ind 294
+ 64 1
= 9585 1
imp 9586 95
all 9587
imp 9588 95
imp 9589 95
imp 276 9590
imp 9591 95
spec 9581 1 1183
spec 276 0 1183
mp 276 1183 9594
* 209 1
+ 9596 1
= 9597 1
spec 9587 1 1183
* 9 1
+ 9600 1
= 9601 0
mul0 209
law 9603
add0 9596
law 9605
subst 9602 9596 1 9604 9606
mp 9598 9599 9607
intro 9608
mp 9589 9595 9609
intro 9610
mp 9592 9593 9611
intro 9612
mp 9583 9584 9613
+ 583 8
= 9615 278
imp 9616 95
all 9617
imp 9618 95
imp 9619 95
imp 5999 9620
imp 9621 95
imp 9622 95
all 9623
imp 9624 95
mp 288 1183 1183
intro 9626
intro 9627
mp 290 1183 9628
intro 9629
dne 9630
* 575 0
+ 9632 8
= 9633 573
imp 9634 95
all 9635
imp 9636 95
imp 9637 95
imp 9493 9638
imp 9639 95
imp 9640 95
all 9641
imp 9642 95
= 9 278
imp 9644 95
s 184
+ 9646 0
= 9647 573
imp 9648 95
all 9649
imp 9650 95
+ 583 184
= 9652 278
imp 9653 95
all 9654
imp 9655 95
imp 9656 95
imp 9651 9657
imp 9658 95
spec 9641 9 1183
= 185 573
imp 9661 95
all 9662
imp 9663 95
imp 3647 95
s 278
+ 9666 0
= 9667 8
imp 9668 95
all 9669
imp 9670 95
imp 9665 9671
imp 3616 9672
spec 226 9 1183
spec 9673 278 9674
mp 9664 9675 1183
mp 9645 9676 1183
mp 9651 1183 9677
+ 283 9
= 9679 184
spec 9654 0 1183
+ 580 184
= 9682 0
s 284
+ 580 20
s 9685
= 9686 209
refl 9684
law 9688
subst 9687 284 20 1183 9689
addS 283 8
law 9691
subst 9683 9684 184 9690 9692
mp 9680 9681 9693
intro 9694
mp 9656 9678 9695
intro 9696
mp 9659 9660 9697
intro 9698
mp 9643 1183 9699
intro 9700
+ 583 1
= 9702 278
imp 9703 95
all 9704
imp 9705 95
imp 9706 95
imp 6872 9707
imp 9708 95
spec 9641 1 1183
spec 276 128 1183
mp 6872 1183 9711
* 278 209
+ 9713 1
= 9714 184
spec 9704 209 1183
+ 7378 1
= 9717 0
+ 283 278
= 7221 0
+ 70 0
+ 70 184
= 9721 9722
= 0 573
subst 3646 9 278 1183 3664
refl 278
law 9726
subst 9724 278 9 9725 9727
+ 64 9
refl 9729
law 9730
subst 9723 9 278 9728 9731
subst 9720 9679 184 9693 9732
mulS 278 0
law 9734
add0 9713
law 9736
subst 9718 9713 9719 9735 9737
subst 9718 9719 184 9733 9738
mp 9715 9716 9739
intro 9740
mp 9706 9712 9741
intro 9742
mp 9709 9710 9743
intro 9744
mp 9643 1183 9745
intro 9746
mp 9645 9701 9747
intro 9748
dne 9749
mp 9643 1183 9750
intro 9751
gen 9752
mp 287 9631 9753
intro 9754
dne 9755
intro 9756
mp 282 1183 1183
intro 9758
intro 9759
mp 290 1183 9760
intro 9761
dne 9762
mp 282 9757 9763
mp 9625 1183 9764
intro 9765
gen 9766
mp 293 1183 9767
intro 9768
dne 9769
intro 9770
gen 9771
mp 9573 9614 9772
gen 9773
mp 296 9561 9774
intro 9775
gen 7596
mp 277 9776 9777
intro 9778
spec 214 0 1183
mp 208 9780 7577
intro 9781
gen 9782
mp 272 9779 9783
intro 9784
mp 108 1183 5633
spec 98 0 1183
mp 98 1183 9787
intro 1183
intro 9789
gen 9790
mp 258 9788 9791
intro 9792
mp 261 9786 9793
intro 9794
gen 9795
mp 265 9785 9796
intro 9797
mp 249 3926 1183
mp 118 9799 5031
intro 9800
gen 9801
mp 251 9798 9802
intro 9803
imp 133 95
= 237 236
= 129 143
imp 9807 95
all 9808
imp 9809 95
= 236 5660
imp 9811 6060
imp 9810 9812
= 5660 237
imp 9814 615
imp 5095 9815
all 9816
spec 242 8 1183
spec 9817 20 9818
spec 9813 0 9819
imp 5003 95
imp 9821 5982
spec 222 20 1183
spec 9822 8 9823
mp 9805 9824 1183
mp 693 9820 9825
* 128 9
= 0 9827
refl 236
law 9829
subst 9828 236 237 1183 9830
mp 9806 9826 9831
subst 341 8 20 9832 2323
mp 40 1183 9833
intro 9834
= 5660 236
= 128 20
imp 9836 9837
imp 148 9838
* 143 209
= 9840 237
imp 9841 6684
imp 5009 9842
all 9843
spec 242 20 1183
spec 9844 8 9845
spec 9839 0 9846
mp 133 9847 1183
mp 238 9848 1183
mp 40 1183 9849
intro 9850
mp 9805 9835 9851
intro 9852
dne 9853
intro 9854
gen 9855
gen 9856
gen 9857
mp 246 9804 9858
intro 9859
* 0 9
= 9861 1
= 143 144
+ 143 1
= 0 9864
refl 6403
law 9866
subst 9865 6403 128 6405 9867
subst 9863 1 0 4951 9868
subst 9007 129 20 1183 9869
intro 9870
= 9721 1
+ 890 0
= 9873 1
imp 9874 207
spec 234 70 1183
spec 9875 0 9876
+ 890 8
= 9878 0
* 8 184
= 0 9880
mulS 0 8
law 9882
refl 9861
law 9884
subst 9881 9861 9721 9883 9885
subst 9879 9861 1 1183 9886
mp 9872 9877 9887
mp 207 9871 9888
intro 9889
+ 9827 9861
+ 9827 1
= 9891 9892
+ 0 9880
= 9894 2
= 9880 1
imp 9895 9896
* 20 278
+ 0 9898
= 9899 16
= 9898 8
imp 9900 9901
all 9902
spec 49 9861 1183
spec 9903 1 9904
spec 9897 9827 9905
* 143 184
+ 9907 9880
= 9908 0
* 129 9
* 8792 184
= 9911 0
* 20 9
* 128 184
= 9914 0
+ 9907 1
= 0 9916
add0 9827
law 9918
refl 9892
law 9920
subst 9917 9892 9827 9919 9921
= 0 9907
refl 9827
law 9924
subst 9923 9827 9913 1183 9925
subst 9915 9827 9892 9922 9926
* 0 184
= 9911 9928
refl 9910
law 9930
subst 9929 129 20 1183 9931
subst 9912 9913 9892 9927 9932
+ 897 128
+ 70 9934
+ 0 9935
= 0 9911
* 4694 3642
+ 8 143
* 9939 3072
= 9940 0
+ 0 70
+ 9942 9934
+ 8 890
+ 9944 0
+ 8 9873
= 9945 9946
spec 26 0 1183
spec 25 70 9948
spec 9947 9934 9949
* 0 3642
* 128 3642
+ 9951 9952
* 8 3072
* 143 3072
+ 9954 9955
= 9956 0
+ 9942 9952
+ 9944 9955
= 9959 9945
= 9955 0
+ 128 897
spec 8060 897 8061
+ 2384 164
+ 2604 162
= 9965 0
+ 128 164
+ 143 162
= 9968 144
refl 9967
law 9970
subst 9969 164 897 5695 9971
+ 0 162
= 9965 9973
refl 9964
law 9975
subst 9974 2384 128 4041 9976
subst 9966 9967 9962 9972 9977
* 143 266
+ 2604 475
= 9979 9980
* 439 11
+ 440 442
= 9982 9983
all 9984
spec 80 128 1183
spec 9985 57 9986
spec 9981 8 9987
subst 9961 9964 9962 9978 9988
subst 9961 9962 9934 9963 9989
refl 9958
law 9991
subst 9960 9952 9934 9990 9992
+ 0 9955
= 9956 9994
= 9954 0
+ 58 70
+ 2151 890
+ 0 890
= 9998 9999
refl 9997
law 10001
subst 10000 58 0 2332 10002
* 8 266
+ 2151 65
= 10004 10005
spec 80 0 1183
spec 79 57 10007
spec 10006 8 10008
subst 9996 9997 9942 10003 10009
refl 9953
law 10011
subst 9995 9951 9942 10010 10012
subst 9957 9958 9943 9993 10013
* 9939 0
+ 65 475
= 10015 10016
spec 86 0 1183
spec 85 128 10018
spec 10017 3642 10019
subst 9941 9953 9943 10014 10020
subst 9941 9943 9936 9950 10021
* 4694 9
* 9939 184
= 10024 10015
refl 10023
law 10026
subst 10025 9 3642 9333 10027
spec 8060 0 8061
subst 9929 129 4694 10029 9931
subst 9912 10023 9938 10028 10030
subst 9912 9938 9936 10022 10031
subst 9937 9910 9936 10032 9931
+ 9934 9942
+ 750 143
+ 10035 9944
= 10036 0
+ 70 128
+ 0 10038
+ 897 10039
+ 890 143
+ 8 10041
+ 750 10042
= 10043 0
+ 897 10038
+ 0 10045
+ 750 10041
+ 8 10047
= 10048 11
+ 750 9873
+ 750 0
+ 890 10051
= 10050 10052
+ 1290 11
+ 1290 0
+ 8 10055
= 10054 10056
all 10057
spec 37 897 1183
spec 10058 70 10059
spec 10053 128 10060
refl 10046
law 10062
subst 10049 10045 9935 10061 10063
+ 750 11
+ 8 10051
= 10065 10066
spec 10058 0 10059
spec 10067 10038 10068
subst 10044 10046 9936 10064 10069
+ 128 9942
+ 897 10071
+ 143 9944
+ 750 10073
= 10074 10051
= 10073 0
+ 128 70
+ 0 10077
+ 143 890
+ 8 10079
= 10080 11
spec 8060 70 8061
refl 10078
law 10083
subst 10081 10077 10038 10082 10084
+ 143 11
+ 8 144
= 10086 10087
+ 439 11
+ 8 4361
= 10089 10090
all 10091
spec 37 128 1183
spec 10092 0 10093
spec 10088 70 10094
subst 10076 10078 10039 10085 10095
refl 10072
law 10097
subst 10075 10071 10039 10096 10098
+ 10035 0
+ 750 144
= 10100 10101
+ 1290 8
+ 10103 0
= 10104 10054
all 10105
spec 26 897 1183
spec 10106 128 10107
spec 10102 9942 10108
subst 10037 10072 10040 10099 10109
subst 10037 10040 9936 10070 10110
+ 9934 9861
+ 10035 9880
= 10113 10100
= 9880 0
= 9880 65
subst 10116 9 3642 9333 9885
subst 10115 9951 9942 10010 10117
refl 10112
law 10119
subst 10114 9861 9942 10118 10120
= 9908 9894
= 9907 0
= 9907 475
subst 10124 9 3642 9333 9925
subst 10123 9952 9934 9990 10125
refl 9891
law 10127
subst 10122 9827 9934 10126 10128
subst 9909 10112 10034 10121 10129
subst 9909 10034 9936 10111 10130
subst 9909 9936 9910 10033 10131
subst 9909 9910 9892 9933 10132
mp 9893 9906 10133
mp 9862 9890 10134
mp 9837 1183 10135
intro 10136
gen 10137
mp 132 1183 10138
intro 10139
dne 10140
intro 10141
intro 10142
gen 10143
gen 10144
gen 10145
mp 243 9860 10146
intro 10147
+ 8 209
= 10149 1
= 209 1
imp 10150 10151
imp 233 10152
all 10153
= 2 1
imp 10155 2935
ind 233
mp 10156 10157 7572
= 12 1
nz 11
law 10160
s 21
= 10162 0
+ 20 9
= 0 10164
addS 8 0
law 10166
refl 10149
law 10168
subst 10165 10149 12 10167 10169
subst 10163 10149 1 1183 10170
mp 10159 10161 10171
intro 10172
dne 10173
intro 10174
intro 10175
gen 10176
mp 10154 10158 10177
gen 10178
mp 235 10148 10179
intro 10180
= 185 20
imp 10182 95
all 10183
imp 10184 95
spec 197 8 1183
spec 9350 0 9351
spec 6013 8 10187
imp 617 3616
imp 137 10189
spec 226 8 1183
spec 10190 0 10191
mp 124 10192 1183
mp 203 10193 1183
mp 202 10188 10194
mp 220 10195 1183
mp 10185 10186 10196
intro 10197
dne 10198
intro 10199
intro 10200
gen 10201
gen 10202
mp 231 10181 10203
intro 10204
mp 208 9780 1183
= 574 128
imp 10207 95
all 10208
imp 10209 95
spec 10208 0 1183
+ 573 8
= 10212 0
= 0 149
refl 151
law 10215
subst 10214 151 20 1183 10216
subst 316 20 151 10217 7604
= 10212 144
+ 57 4694
+ 128 209
+ 143 9
= 0 10222
= 10222 0
+ 128 266
+ 143 3642
= 10226 0
+ 57 129
+ 57 8792
= 10229 266
refl 10228
law 10231
subst 10230 129 4694 10029 10232
+ 143 266
+ 57 144
= 10234 10235
spec 10092 57 10093
spec 10236 0 10237
subst 10227 10228 10220 10233 10238
= 10222 144
refl 10221
law 10241
subst 10240 209 266 4683 10242
subst 10224 10225 10220 10239 10243
subst 10223 10221 10220 10244 10242
+ 3043 0
+ 57 143
+ 10247 8
= 10248 0
+ 10247 0
= 10250 10235
+ 3642 0
+ 57 11
= 10252 10253
all 10254
spec 26 57 1183
spec 10255 128 10256
spec 10251 0 10257
subst 10249 10228 10220 10233 10258
= 10212 16
= 573 0
spec 8060 57 8061
= 0 9298
= 9298 0
s 6403
s 9864
= 10266 209
refl 10265
law 10268
subst 10267 6403 128 6405 10269
addS 128 1
law 10271
subst 10264 10265 278 10270 10272
refl 9286
law 10274
subst 10263 9286 278 10273 10275
subst 10261 9286 3043 10262 10276
refl 595
law 10278
subst 10260 278 3043 10277 10279
subst 10213 10246 10220 10259 10280
subst 10213 10220 10221 10245 10281
subst 10219 209 8 9462 10282
subst 10213 151 20 10218 10283
mp 6008 10211 10284
intro 10285
mp 10210 1183 10286
intro 10287
gen 10288
mp 212 10206 10289
intro 10290
dne 10291
mp 6011 1183 10292
intro 10293
= 128 129
= 0 6403
add0 20
law 10297
refl 9321
law 10299
subst 10296 9321 20 10298 10300
subst 10295 1 0 4951 10301
subst 2795 28 8 1183 10302
mp 40 1183 10303
intro 10304
dne 10305
mp 6011 1183 10306
intro 10307
mp 208 10294 10308
intro 10309
dne 10310
mp 6011 1183 10311
intro 10312
gen 10313
mp 123 1183 10314
intro 10315
dne 10316
intro 10317
intro 10318
gen 10319
gen 10320
mp 227 10205 10321
intro 10322
= 11 184
imp 10324 95
all 10325
imp 10326 95
imp 914 10327
all 10328
imp 222 10329
all 10330
imp 118 95
imp 10332 249
all 10333
ind 222
mp 118 1183 5031
intro 10336
dne 10337
intro 10338
gen 10339
mp 10334 10335 10340
= 11 573
imp 10342 95
all 10343
imp 10344 95
spec 191 0 1183
spec 190 20 10346
spec 9822 0 1183
imp 5003 6900
spec 191 20 1183
spec 10349 0 10350
mp 137 10351 1183
subst 6876 209 8 9462 10352
mp 6011 1183 10353
intro 10354
mp 7487 10348 10355
mp 2350 10347 10356
subst 10345 209 8 9462 10357
mp 5915 1183 10358
intro 10359
gen 10360
mp 212 10206 10361
intro 10362
dne 10363
mp 10327 1183 10364
intro 10365
= 11 278
imp 10367 95
all 10368
imp 10369 95
spec 118 9 1183
subst 10370 1 0 4951 10371
mp 10327 1183 10372
intro 10373
mp 208 10366 10374
intro 10375
dne 10376
intro 10377
gen 10378
intro 10379
gen 10380
mp 10331 10341 10381
mp 223 10323 10382
intro 10383
imp 10151 95
= 9 209
imp 10386 95
all 10387
imp 10388 95
imp 10385 10389
imp 214 10390
all 10391
imp 2935 95
= 1 209
imp 10394 95
all 10395
imp 10396 95
imp 10393 10397
ind 214
mp 2935 1183 2950
intro 10400
dne 10401
intro 10402
mp 10398 10399 10403
= 209 209
spec 10387 0 1183
mp 10405 10406 3963
intro 10407
intro 10408
intro 10409
gen 10410
mp 10392 10404 10411
mp 215 10384 10412
intro 10413
mp 202 10188 1183
spec 125 8 3896
subst 341 8 0 1183 2323
mp 4930 10416 10417
mp 220 10415 10418
mp 10185 10186 10419
intro 10420
intro 10421
gen 10422
gen 10423
mp 206 10414 10424
intro 10425
nz 0
law 10427
= 10149 2820
+ 0 9
= 10430 2
= 9 1
imp 10431 10432
+ 0 184
= 10434 16
= 184 8
imp 10435 10436
all 10437
spec 49 209 1183
spec 10438 1 10439
spec 10433 8 10440
= 10164 0
+ 184 8
= 10443 0
= 0 9321
refl 2820
law 10446
subst 10445 2820 8 2822 10447
subst 10444 8 2820 10448 1183
+ 57 16
= 0 10443
+ 3072 8
= 10452 0
+ 57 21
= 10454 266
refl 10253
law 10456
subst 10455 11 16 8881 10457
+ 3072 0
+ 57 28
= 10459 10460
spec 10255 8 10256
spec 10461 0 10462
subst 10453 10253 10450 10458 10463
= 10443 16
refl 10
law 10466
subst 10465 9 3642 9333 10467
subst 10444 10252 10450 10464 10468
subst 10451 10 10450 10469 10467
+ 8 266
+ 20 3642
= 10472 0
+ 20 266
= 10474 10460
+ 128 11
+ 8 129
= 10476 10477
all 10478
spec 37 8 1183
spec 10479 57 10480
spec 10475 0 10481
subst 10473 10253 10450 10458 10482
= 10164 28
subst 10484 209 266 4683 10169
subst 10442 10471 10450 10483 10485
subst 10442 10450 10 10470 10486
subst 10442 10 2820 10449 10487
mp 10429 10441 10488
mp 10151 10428 10489
mp 95 1183 10490
intro 10491
gen 10492
mp 195 1183 10493
intro 10494
dne 10495
intro 10496
gen 10497
mp 198 10426 10498
intro 10499
spec 6931 0 1183
+ 278 8
= 10502 209
= 0 151
refl 28
law 10505
subst 10504 28 8 1183 10506
subst 341 8 28 10507 2323
= 10502 0
+ 57 45
s 28
s 151
= 0 10512
= 10512 0
+ 45 57
+ 8418 57
= 10516 0
+ 0 3072
= 10471 10253
spec 37 0 1183
spec 36 57 10520
spec 10519 20 10521
+ 0 3705
+ 8 9286
= 10524 11
spec 8453 57 8454
refl 10523
law 10527
subst 10525 3705 3072 10526 10528
+ 8418 0
= 10530 10477
spec 25 20 9948
spec 10531 57 10532
subst 10517 10523 10518 10529 10533
subst 10517 10518 10510 10522 10534
s 45
= 0 10516
+ 45 1
s 10538
+ 8418 1
s 10540
= 10541 209
add0 45
law 10543
refl 10539
law 10545
subst 10542 10538 45 10544 10546
addS 45 1
law 10548
subst 10517 10539 10536 10547 10549
refl 10515
law 10551
subst 10537 10515 10536 10550 10552
= 10512 209
refl 10511
law 10555
subst 10554 28 45 8455 10556
subst 10514 10536 10515 10553 10557
subst 10514 10515 10510 10535 10558
subst 10513 10511 10510 10559 10556
+ 3043 8
= 10561 0
+ 57 151
= 10563 266
refl 10460
law 10565
subst 10564 28 45 8455 10566
= 10246 10228
spec 10255 20 10256
spec 10568 0 10569
subst 10562 10460 10510 10567 10570
= 10502 16
= 278 0
= 0 9286
= 9286 0
= 10265 209
refl 9322
law 10577
subst 10576 9321 20 10298 10578
addS 20 1
law 10580
subst 10575 9322 184 10579 10581
refl 3705
law 10583
subst 10574 3705 184 10582 10584
subst 10573 3705 3072 10526 10585
refl 185
law 10587
subst 10572 184 3072 10586 10588
subst 10509 10459 10510 10571 10589
subst 10509 10510 10511 10560 10590
subst 10503 28 8 10508 10591
mp 186 10501 10592
intro 10593
mp 6933 1183 10594
intro 10595
gen 10596
mp 123 1183 10597
intro 10598
dne 10599
intro 10600
gen 10601
gen 10602
mp 192 10500 10603
intro 10604
spec 146 0 1183
+ 129 8
= 10607 21
= 8909 129
= 8792 128
imp 10609 10610
+ 439 20
+ 10612 0
= 10613 11
= 10612 8
imp 10614 10615
all 10616
spec 43 129 1183
spec 10617 20 10618
spec 10611 8 10619
+ 8792 20
= 10621 0
+ 0 8418
+ 149 8
= 0 10624
= 10624 0
+ 8711 8
= 10627 0
+ 8 4694
spec 10479 0 10480
spec 35 128 10630
+ 20 8792
= 10632 28
refl 10477
law 10634
subst 10633 129 4694 10029 10635
+ 8711 0
+ 20 144
= 10637 10638
= 175 10476
all 10640
spec 26 8 1183
spec 10641 128 10642
spec 10639 0 10643
subst 10628 10477 10629 10636 10644
subst 10628 10629 10623 10631 10645
= 10624 16
refl 175
law 10648
subst 10647 151 8418 8736 10649
subst 10626 10530 10623 10646 10650
subst 10625 175 10623 10651 10649
+ 4694 8
+ 9939 20
= 10654 0
+ 0 151
+ 8 149
= 10657 11
refl 10656
law 10659
subst 10658 151 8418 8736 10660
+ 9939 0
= 10662 10087
spec 25 128 9948
spec 10663 8 10664
subst 10655 10656 10623 10661 10665
= 10621 45
refl 10607
law 10668
subst 10667 129 4694 10029 10669
subst 10622 10653 10623 10666 10670
subst 10622 10623 175 10652 10671
subst 10622 175 21 1183 10672
mp 10608 10620 10673
mp 130 10606 10674
intro 10675
mp 148 1183 10676
intro 10677
gen 10678
mp 178 1183 10679
intro 10680
dne 10681
intro 10682
gen 10683
gen 10684
gen 10685
mp 183 10605 10686
intro 10687
+ 944 0
= 10689 162
imp 10690 95
all 10691
imp 10692 95
+ 1295 0
= 10694 944
imp 10695 95
all 10696
imp 10697 95
+ 897 475
+ 944 10699
= 10700 162
spec 10696 10699 1183
+ 750 70
+ 1295 10703
= 10704 4639
+ 731 20
= 0 10706
refl 8919
law 10708
subst 10707 8919 143 1183 10709
subst 6473 143 8919 10710 7059
* 10706 8
+ 750 10712
+ 1295 10713
* 10706 0
= 10714 10715
= 0 8792
refl 129
law 10718
subst 10717 129 20 1183 10719
subst 316 20 129 10720 7604
= 10714 0
+ 897 1290
+ 1313 10723
+ 70 10724
* 8919 129
* 10706 8792
= 0 10727
= 10727 0
+ 8 439
* 10730 4694
+ 20 731
* 10732 9939
= 10733 0
+ 70 897
+ 1313 1290
+ 10735 10736
+ 890 750
+ 1571 1293
+ 10738 10739
= 10740 0
+ 897 10736
+ 70 10742
+ 750 10739
+ 890 10744
= 10745 9873
+ 750 4382
+ 1571 10051
= 10747 10748
spec 10058 1313 10059
spec 10749 1290 10750
refl 10743
law 10752
subst 10746 10742 10724 10751 10753
+ 10738 0
= 10755 10052
+ 755 8
+ 10757 0
+ 755 11
= 10758 10759
all 10760
spec 26 70 1183
spec 10761 897 10762
spec 10756 10736 10763
subst 10741 10743 10725 10754 10764
* 8 4694
* 439 4694
+ 10766 10767
* 20 9939
* 731 9939
+ 10769 10770
= 10771 0
+ 10735 10767
+ 10738 10770
= 10774 10755
= 10770 0
+ 442 944
+ 1364 1295
= 10778 0
+ 1313 944
+ 1571 1295
= 10781 4382
refl 10780
law 10783
subst 10782 944 1290 1300 10784
= 10778 4545
refl 10777
law 10787
subst 10786 442 1313 1574 10788
subst 10779 10780 10736 10785 10789
* 731 11
+ 1364 961
= 10791 10792
spec 4608 0 4609
spec 10793 128 10794
subst 10776 10777 10736 10790 10795
refl 10773
law 10797
subst 10775 10767 10736 10796 10798
+ 0 10770
= 10771 10800
= 10769 0
+ 65 897
+ 75 750
+ 0 750
= 10804 10805
refl 10803
law 10807
subst 10806 65 70 1687 10808
* 128 11
+ 164 322
= 10810 10811
all 10812
spec 80 8 1183
spec 10813 0 10814
spec 78 128 10815
subst 10802 10803 10735 10809 10816
refl 10768
law 10818
subst 10801 10766 10735 10817 10819
subst 10772 10773 10737 10799 10820
* 10732 0
+ 76 961
= 10822 10823
* 151 0
+ 322 65
= 10825 10826
all 10827
spec 86 8 1183
spec 10828 439 10829
spec 10824 4694 10830
subst 10734 10768 10737 10821 10831
subst 10734 10737 10725 10765 10832
* 10730 129
* 10732 8792
= 10835 10822
refl 10834
law 10837
subst 10836 129 4694 10029 10838
* 0 8792
= 10727 10840
spec 8520 8 8521
refl 10726
law 10843
subst 10841 8919 10730 10842 10844
subst 10729 10834 10731 10839 10845
subst 10729 10731 10725 10833 10846
subst 10728 10726 10725 10847 10844
+ 1313 897
+ 70 10849
+ 1290 10850
+ 1571 750
+ 890 10852
+ 1293 10853
= 10854 0
+ 1290 10849
+ 70 10856
+ 1293 10852
+ 890 10858
= 10859 9873
= 10858 0
+ 1290 897
+ 1313 10862
+ 1293 750
+ 1571 10864
= 10865 4382
+ 1293 0
+ 0 1293
= 10867 10868
spec 18 1290 1183
spec 10869 897 10870
refl 10863
law 10872
subst 10866 10862 10723 10871 10873
+ 1293 4382
+ 1571 10867
= 10875 10876
+ 5523 11
+ 5523 0
+ 8 10879
= 10878 10880
all 10881
spec 37 1290 1183
spec 10882 1313 10883
spec 10877 897 10884
subst 10861 10863 10724 10874 10885
refl 10857
law 10887
subst 10860 10856 10724 10886 10888
+ 1293 9873
+ 890 10867
= 10890 10891
spec 10882 70 10883
spec 10892 10849 10893
subst 10855 10857 10725 10889 10894
* 8919 0
+ 897 10896
+ 1290 10897
+ 1293 10713
= 10899 10867
= 10713 0
+ 70 1313
+ 897 10902
+ 890 1571
+ 750 10904
= 10905 0
+ 897 1313
+ 70 10907
+ 750 1571
+ 890 10909
= 10910 9873
= 10051 10805
spec 18 897 1183
spec 10912 1313 10913
refl 10908
law 10915
subst 10911 10907 10849 10914 10916
spec 10053 1313 10060
subst 10906 10908 10850 10917 10918
= 10713 10051
= 10712 0
* 10730 0
* 10732 8
= 10923 0
+ 65 442
+ 75 1364
= 10926 0
+ 70 442
+ 890 1364
= 10929 9873
refl 10928
law 10931
subst 10930 442 1313 1574 10932
= 10926 9152
refl 10925
law 10935
subst 10934 65 70 1687 10936
subst 10927 10928 10902 10933 10937
spec 10824 0 10830
subst 10924 10925 10902 10938 10939
= 10712 70
refl 10896
law 10942
subst 10941 8919 10730 10842 10943
subst 10921 10922 10902 10940 10944
refl 10897
law 10946
subst 10920 10896 10902 10945 10947
subst 10901 10903 10850 10919 10948
refl 10898
law 10950
subst 10900 10897 10850 10949 10951
+ 0 10713
= 10714 10953
+ 944 10897
refl 10955
law 10956
subst 10954 944 1290 1300 10957
subst 10722 10898 10851 10952 10958
subst 10722 10851 10725 10895 10959
subst 10722 10725 10726 10848 10960
subst 10716 129 20 10721 10961
subst 10705 8919 143 10711 10962
mp 10701 10702 10963
intro 10964
mp 10698 1183 10965
intro 10966
gen 10967
mp 132 1183 10968
intro 10969
dne 10970
mp 10693 1183 10971
intro 10972
gen 10973
mp 147 1183 10974
intro 10975
dne 10976
intro 10977
intro 10978
gen 10979
gen 10980
gen 10981
gen 10982
mp 174 10688 10983
intro 10984
+ 439 128
+ 10986 0
= 10987 149
imp 10988 95
all 10989
imp 10990 95
+ 731 143
+ 10992 0
= 10993 10986
imp 10994 95
all 10995
imp 10996 95
+ 10986 11
= 10998 149
spec 10995 11 1183
+ 10992 21
= 11001 4694
+ 10706 0
= 11001 11003
= 11001 0
+ 128 439
+ 8 11006
+ 0 11007
+ 8919 129
+ 10706 8792
= 0 11010
= 11010 0
+ 10730 4694
+ 10732 9939
= 11014 0
+ 0 11006
+ 8 11016
spec 35 11006 10630
+ 439 4694
+ 8 11019
+ 731 9939
+ 20 11021
= 11022 28
= 11021 0
+ 0 10986
+ 8 10992
= 11026 11
spec 8520 128 8521
refl 11025
law 11029
subst 11027 10986 11006 11028 11030
+ 1077 11
+ 8 4410
= 11032 11033
all 11034
spec 37 439 1183
spec 11035 0 11036
spec 4461 128 11037
subst 11024 11025 11016 11031 11038
refl 11020
law 11040
subst 11023 11019 11016 11039 11041
+ 10732 0
+ 20 4459
= 11043 11044
spec 10641 439 10642
spec 11045 4694 11046
subst 11015 11020 11017 11042 11047
subst 11015 11017 11008 11018 11048
+ 10730 129
+ 10732 8792
= 11051 11043
refl 11050
law 11053
subst 11052 129 4694 10029 11054
+ 0 8792
= 11010 11056
refl 11009
law 11058
subst 11057 8919 10730 10842 11059
subst 11012 11050 11013 11055 11060
subst 11012 11013 11008 11049 11061
subst 11011 11009 11008 11062 11059
+ 11006 16
+ 143 731
+ 11065 4688
= 11066 0
+ 0 10730
+ 128 11068
+ 8 10732
+ 143 11070
= 11071 0
+ 128 10730
+ 0 11073
+ 143 10732
+ 8 11075
= 11076 11
+ 143 28
= 11078 10638
spec 10092 8 10093
spec 11079 439 11080
refl 11074
law 11082
subst 11077 11073 11007 11081 11083
spec 10088 10730 10094
subst 11072 11074 11008 11084 11085
+ 439 16
+ 128 11087
+ 731 4688
+ 143 11089
= 11090 144
= 11089 0
+ 0 8919
+ 8 10706
= 11094 11
refl 11093
law 11096
subst 11095 8919 10730 10842 11097
spec 4461 8 11037
subst 11092 11093 11068 11098 11099
refl 11088
law 11101
subst 11091 11087 11068 11100 11102
+ 11065 0
+ 143 4459
= 11104 11105
= 8920 10089
all 11107
spec 26 128 1183
spec 11108 439 11109
spec 11106 16 11110
subst 11067 11088 11069 11103 11111
subst 11067 11069 11008 11086 11112
+ 11006 11
+ 11065 21
= 11115 11104
refl 11114
law 11117
subst 11116 11 16 8881 11118
+ 0 21
= 11001 11120
refl 10998
law 11122
subst 11121 10986 11006 11028 11123
subst 11005 11114 11064 11119 11124
subst 11005 11064 11008 11113 11125
subst 11005 11008 11009 11063 11126
subst 11004 129 20 10721 11127
subst 11002 8919 143 10711 11128
mp 10999 11000 11129
intro 11130
mp 10997 1183 11131
intro 11132
gen 11133
mp 132 1183 11134
intro 11135
dne 11136
mp 10991 1183 11137
intro 11138
gen 11139
mp 147 1183 11140
intro 11141
dne 11142
intro 11143
intro 11144
gen 11145
gen 11146
gen 11147
gen 11148
mp 161 10985 11149
intro 11150
= 10086 20
spec 5139 11 1183
+ 439 21
= 11154 0
= 11154 16
= 0 10612
refl 8792
law 11158
subst 11157 8792 128 1183 11159
subst 4029 128 8792 11160 4031
+ 0 9939
+ 10612 8
= 0 11163
= 11163 0
+ 20 439
+ 11166 8
= 11167 0
+ 8 4485
spec 35 143 10630
+ 20 8919
= 11171 28
spec 4363 0 4364
refl 10087
law 11174
subst 11172 144 4485 11173 11175
+ 11166 0
+ 20 4361
= 11177 11178
spec 10641 143 10642
spec 11179 0 11180
subst 11168 10087 11169 11176 11181
subst 11168 11169 11162 11170 11182
= 11163 16
spec 4363 8 4364
refl 8909
law 11186
subst 11184 8792 9939 11185 11187
subst 11165 10662 11162 11183 11188
subst 11164 8909 11162 11189 11187
+ 143 16
+ 439 4688
= 11192 0
+ 8 10612
= 11194 11
refl 11056
law 11196
subst 11195 8792 9939 11185 11197
spec 4462 0 4463
spec 10091 8 11199
subst 11193 11056 11162 11198 11200
= 11154 4361
refl 10086
law 11203
subst 11202 11 16 8881 11204
subst 11155 11191 11162 11201 11205
subst 11155 11162 8909 11190 11206
subst 11156 8792 128 11161 11207
subst 11155 129 20 10721 11208
mp 11152 11153 11209
intro 11210
mp 5141 1183 11211
intro 11212
gen 11213
mp 132 1183 11214
intro 11215
dne 11216
mp 5095 1183 11217
intro 11218
gen 11219
mp 132 1183 11220
intro 11221
dne 11222
intro 11223
intro 11224
gen 11225
gen 11226
gen 11227
mp 142 11151 11228
intro 11229
= 2820 0
spec 122 1 1183
= 9321 0
subst 11233 8 0 1183 2822
mp 11231 11232 11234
intro 11235
intro 11236
gen 11237
gen 11238
mp 127 11230 11239
intro 11240
spec 116 0 1183
mp 6 11242 4656
intro 11243
gen 11244
mp 119 11241 11245
intro 11246
spec 111 1 1183
mp 3 11248 2956
intro 11249
gen 11250
mp 114 11247 11251
intro 11252
spec 106 1 1183
mp 52 11254 2326
intro 11255
gen 11256
mp 109 11253 11257
intro 11258
spec 101 0 1183
mp 62 11260 2974
intro 11261
gen 11262
mp 104 11259 11263
intro 11264
gen 2334
mp 99 11265 11266
intro 11267
* 75 209
* 20 237
= 11269 11270
imp 90 11271
all 11272
* 65 1
* 8 51
= 11274 11275
ind 90
* 75 1
= 11278 0
= 5046 76
= 0 2320
refl 51
law 11282
subst 11281 51 1 2326 11283
refl 2320
law 11285
subst 11280 1 51 11284 11286
= 0 5046
mul0 8
law 11289
subst 11288 2320 1 11290 11286
subst 3063 2320 11275 11287 11291
mul0 65
law 11293
subst 11279 1 11275 11292 11294
mp 11276 11277 11295
* 542 9
= 11297 0
+ 88 75
* 542 8
+ 11300 542
= 11301 0
+ 89 75
* 128 75
+ 11304 542
= 11305 0
+ 65 8
* 20 11307
+ 75 20
* 128 11309
= 11310 322
= 0 9913
mulS 8 0
law 11313
refl 237
law 11315
subst 11312 237 11307 11314 11316
refl 11308
law 11318
subst 11311 11307 237 11317 11319
= 0 11310
* 128 301
+ 11304 322
= 11322 11323
* 143 11
+ 473 475
= 11325 11326
all 11327
spec 80 20 1183
spec 11328 65 11329
spec 11324 8 11330
subst 11321 11308 11303 11331 11319
subst 11306 11308 11270 11320 11332
+ 0 542
= 11301 11334
refl 11299
law 11336
subst 11335 88 89 1183 11337
subst 11302 11303 11270 11333 11338
mulS 75 0
law 11340
subst 11298 11299 11270 11339 11341
intro 11342
gen 11343
mp 11273 11296 11344
gen 11345
gen 11346
mp 93 11268 11347
intro 11348
* 918 8
= 11350 0
* 0 21
* 8 918
= 11353 0
+ 1684 70
+ 897 890
= 11356 0
+ 76 70
+ 164 890
= 11359 4326
spec 72 0 1183
spec 71 8 11361
refl 11358
law 11363
subst 11360 70 65 11362 11364
= 11356 9999
spec 71 20 11361
refl 11355
law 11368
subst 11366 1684 76 11367 11369
subst 11357 11358 83 11365 11370
* 8 129
+ 897 65
= 11372 11373
spec 79 20 10007
spec 11374 8 11375
subst 11354 11355 83 11371 11376
* 918 0
* 0 918
= 11378 11379
spec 72 21 1183
spec 11380 0 11381
subst 11351 11352 83 11377 11382
gen 11383
gen 11384
gen 11385
mp 87 11349 11386
intro 11387
* 20 10149
+ 75 236
= 11389 11390
imp 78 11391
all 11392
* 8 2
+ 65 2320
= 11394 11395
ind 78
* 20 2820
= 11398 0
= 75 0
+ 65 1
+ 75 1
= 11402 301
refl 11401
law 11404
subst 11403 1 2320 11291 11405
= 0 11402
add0 65
law 11408
subst 11407 11401 65 11409 11405
subst 11400 11401 11395 11406 11410
= 11398 76
refl 11394
law 11413
subst 11412 2 0 2956 11414
subst 11399 65 11395 11411 11415
mp 11396 11397 11416
* 128 10164
= 11418 0
* 20 12
* 128 10162
= 11421 0
+ 74 20
* 128 21
+ 11424 128
= 11425 0
+ 77 20
+ 542 164
+ 11428 128
= 11429 0
+ 76 20
+ 75 11431
+ 164 128
+ 542 11433
= 11434 543
mulS 20 0
law 11436
subst 9828 236 11431 11437 9830
refl 11432
law 11439
subst 11435 11431 236 11438 11440
+ 11428 0
+ 542 4326
= 11442 11443
+ 6665 0
+ 600 11
= 11445 11446
all 11447
spec 26 75 1183
spec 11448 76 11449
spec 11444 20 11450
subst 11430 11432 11390 11441 11451
= 11425 4694
refl 11423
law 11454
subst 11453 74 77 1183 11455
subst 11426 11427 11390 11452 11456
mulS 20 11
law 11458
subst 11422 11423 11390 11457 11459
= 11418 322
refl 11389
law 11462
subst 11461 10149 12 10167 11463
subst 11419 11420 11390 11460 11464
intro 11465
gen 11466
mp 11393 11417 11467
gen 11468
gen 11469
mp 81 11388 11470
intro 11471
* 209 8
= 237 11473
imp 71 11474
all 11475
= 51 54
ind 71
subst 4969 54 1 2834 4971
subst 2321 1 54 11479 2326
mp 11477 11478 11480
= 9913 0
= 11309 0
+ 70 8
* 9 20
= 0 11485
spec 68 0 1183
spec 67 8 11487
refl 11473
law 11489
subst 11486 11473 11484 11488 11490
= 11309 45
refl 11307
law 11493
subst 11492 65 70 1183 11494
subst 11483 11484 11473 11491 11495
subst 11482 11307 11473 11496 11314
intro 11497
gen 11498
mp 11476 11481 11499
gen 11500
mp 73 11472 11501
intro 11502
* 9 209
+ 237 209
= 11504 11505
imp 67 11506
all 11507
+ 51 1
= 9596 11509
ind 67
= 9600 0
+ 2320 1
= 0 11513
add0 51
law 11515
refl 11509
law 11517
subst 11514 11509 51 11516 11518
subst 3063 51 11509 11519 11284
subst 11512 1 11509 11520 9604
mp 11510 11511 11521
* 184 9
= 11523 0
+ 6946 184
= 11525 0
+ 66 9
+ 75 8
+ 11528 184
= 11529 0
+ 66 8
s 11531
+ 11528 20
s 11533
= 11534 0
+ 11307 0
s 11536
+ 11309 8
s 11538
= 11539 0
+ 11307 209
+ 11309 9
= 11542 10430
refl 11541
law 11544
subst 11543 11307 237 11317 11545
= 0 11542
addS 11307 0
law 11548
subst 11547 11541 11537 11549 11545
subst 11540 11541 11505 11546 11550
= 11534 209
+ 11528 0
+ 301 8
= 11553 11554
+ 6602 0
+ 543 8
= 11556 11557
all 11558
spec 32 65 1183
spec 11559 0 11560
spec 11555 8 11561
refl 11532
law 11563
subst 11552 11531 11536 11562 11564
subst 11535 11537 11505 11551 11565
addS 66 8
law 11567
subst 11530 11532 11505 11566 11568
= 11525 10434
subst 11570 64 66 1183 9731
subst 11526 11527 11505 11569 11571
mulS 9 0
law 11573
subst 11524 9729 11505 11572 11574
intro 11575
gen 11576
mp 11508 11522 11577
gen 11578
mp 69 11503 11579
intro 11580
* 57 209
= 11582 209
imp 62 11583
all 11584
ind 62
mul0 57
law 11587
mp 2707 11586 11588
* 57 9
= 11590 0
= 2430 0
s 2530
s 2434
= 11594 0
s 61
s 2429
= 11597 209
refl 11596
law 11599
subst 11598 61 0 1183 11600
= 11594 209
add0 61
law 11603
refl 11593
law 11605
subst 11602 2530 61 11604 11606
subst 11595 11596 209 11601 11607
addS 61 1
law 11609
subst 11592 11593 209 11608 11610
mulS 57 0
law 11612
subst 11591 2533 209 11611 11613
intro 11614
gen 11615
mp 11585 11589 11616
mp 63 11581 11617
intro 11618
= 2151 0
+ 51 0
+ 2320 8
= 11622 0
= 11622 16
refl 11621
law 11625
subst 11624 51 1 2326 11626
subst 11623 5 0 4656 11627
mulS 0 1
law 11629
subst 11620 11621 0 11628 11630
gen 11631
mp 60 11619 11632
intro 11633
* 1 209
= 11635 1
imp 55 11636
all 11637
ind 55
mul0 1
law 11640
mp 2902 11639 11641
* 1 9
= 11643 0
= 2618 0
add0 54
law 11646
subst 11645 54 1 1183 11647
mulS 1 0
law 11649
subst 11644 2655 1 11648 11650
intro 11651
gen 11652
mp 11638 11642 11653
mp 56 11634 11654
intro 11655
gen 2326
mp 53 11656 11657
intro 11658
= 129 28
imp 11660 9837
= 144 11
imp 11662 6684
all 11663
spec 43 20 1183
spec 11664 8 11665
spec 11661 0 11666
= 151 0
= 8418 0
spec 17 8 4671
subst 11669 16 11 11670 1183
subst 11668 45 11 11671 8455
mp 39 11667 11672
intro 11673
gen 11674
gen 11675
gen 11676
mp 50 11659 11677
intro 11678
+ 20 209
= 11680 10149
imp 11681 40
imp 41 11682
all 11683
= 2820 2
imp 11685 120
ind 41
subst 11233 2 0 2956 1183
subst 616 2820 0 11688 10448
intro 11689
mp 11686 11687 11690
= 10511 12
inj 28 11
law 11693
+ 128 9
= 11695 0
subst 11696 10149 12 10167 1183
= 0 11695
addS 20 0
law 11699
refl 11680
law 11701
subst 11698 11680 10511 11700 11702
subst 10514 11680 12 11697 11703
mp 11692 11694 11704
mp 39 1183 11705
intro 11706
intro 11707
gen 11708
mp 11684 11691 11709
gen 11710
gen 11711
mp 44 11679 11712
intro 11713
+ 128 21
= 11715 0
+ 918 8
= 11717 0
+ 4688 0
+ 4689 0
+ 20 129
= 11720 11721
spec 10641 20 10642
spec 11722 0 11723
= 11717 16
spec 8453 8 8454
refl 22
law 11727
subst 11725 21 4688 11726 11728
subst 11718 11719 34 11724 11729
= 0 11717
+ 128 28
= 3884 11732
= 8909 10086
all 11734
spec 26 20 1183
spec 11735 8 11736
spec 11733 0 11737
subst 11731 22 23 11738 11728
subst 11716 22 34 11730 11739
gen 11740
gen 11741
gen 11742
mp 38 11714 11743
intro 11744
+ 20 16
+ 151 20
= 0 11747
spec 11735 0 11736
spec 10640 8 11749
refl 29
law 11751
subst 11748 29 11746 11750 11752
= 11715 129
refl 23
law 11755
subst 11754 11 16 8881 11756
subst 11716 11746 29 11753 11757
subst 11718 23 29 11758 11738
gen 11759
gen 11760
gen 11761
mp 33 11745 11762
intro 11763
+ 21 209
+ 20 10149
= 11765 11766
imp 24 11767
all 11768
+ 11 1
+ 8 2
= 11770 11771
ind 24
+ 21 1
= 11774 0
= 21 28
= 0 2820
refl 2
law 11778
subst 11777 2 0 2956 11779
refl 11
law 11781
subst 11776 0 2 11780 11782
add0 11
law 11784
subst 11775 11 11771 11783 11785
mp 11772 11773 11786
+ 918 9
= 11788 0
s 22
s 11717
= 11791 0
s 23
s 11715
= 11794 0
+ 20 12
+ 128 10162
= 11797 129
refl 11796
law 11799
subst 11798 12 10149 10170 11800
= 0 11797
addS 20 11
law 11803
subst 11802 11796 11793 11804 11800
subst 11795 11796 11766 11801 11805
= 11791 209
refl 11790
law 11808
subst 11807 22 23 1183 11809
subst 11792 11793 11766 11806 11810
addS 21 0
law 11812
subst 11789 11790 11766 11811 11813
intro 11814
gen 11815
mp 11769 11787 11816
gen 11817
gen 11818
mp 27 11764 11819
intro 11820
+ 209 8
= 10149 11822
imp 17 11823
all 11824
= 2 5
ind 17
= 0 2814
refl 5
law 11829
subst 11828 5 0 4656 11830
subst 11231 0 5 11831 2956
mp 11826 11827 11832
s 16
+ 9 20
= 0 11835
spec 14 0 1183
spec 13 8 11837
refl 11822
law 11839
subst 11836 11822 11834 11838 11840
= 10162 209
refl 12
law 11843
subst 11842 11 16 1183 11844
subst 10163 11834 11822 11841 11845
subst 10442 12 11822 11846 10167
intro 11847
gen 11848
mp 11825 11833 11849
gen 11850
mp 19 11821 11851
intro 11852
+ 9 209
s 10149
= 11854 11855
imp 13 11856
all 11857
+ 209 1
= 11859 4673
ind 13
+ 9 1
= 11862 0
subst 10386 0 2 11780 3963
add0 209
law 11865
subst 11863 209 4673 11864 11866
mp 11860 11861 11867
+ 184 9
= 11869 0
s 10
s 10443
= 11872 0
s 12
s 10162
= 11875 209
refl 11874
law 11877
subst 11876 12 10149 10170 11878
= 11872 209
refl 11871
law 11881
subst 11880 10 12 1183 11882
subst 11873 11874 11855 11879 11883
addS 9 0
law 11885
subst 11870 11871 11855 11884 11886
intro 11887
gen 11888
mp 11858 11868 11889
gen 11890
mp 15 11853 11891
intro 11892
+ 1 209
= 11894 209
imp 6 11895
all 11896
ind 6
mp 2442 11898 2962
+ 1 9
= 11900 0
= 3685 209
refl 3735
law 11903
subst 11902 5 0 1183 11904
addS 1 0
law 11906
subst 11901 3735 209 11905 11907
intro 11908
gen 11909
mp 11897 11899 11910
mp 7 11893 11911
intro 11912
gen 2956
mp 4 11913 11914"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 13
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 9
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 15
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 18
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 13 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 9 result4
    (link Peanis.Theory.pa target part4.rest 15 result5
    (link Peanis.Theory.pa target part5.rest 18 result6 bodyOk)))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n0) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n2) → False)) → False) → (n10 = (Nat.succ 0))))) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n1) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n3) → False)) → False) → (n10 = (Nat.succ 0))))) → (((((∀ n10 : Nat, (((n4 * n10) = n0) → False)) → False) → (((((∀ n10 : Nat, (((n4 * n10) = n3) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n0) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n3) → False)) → False) → ((∀ n11 : Nat, (((n10 * n11) = n4) → False)) → False)))) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((n5 * n10) = n1) → False)) → False) → (((((∀ n10 : Nat, (((n5 * n10) = n2) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n1) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n2) → False)) → False) → ((∀ n11 : Nat, (((n10 * n11) = n5) → False)) → False)))) → False)) → False) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n4) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n5) → False)) → False) → (((n4 * n6) = n0) → (((n5 * n7) = n1) → (((n5 * n8) = n2) → (((n4 * n9) = n3) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = (n6 * n7)) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = (n8 * n9)) → False)) → False) → (n10 = (Nat.succ 0))))) → (((((∀ n10 : Nat, ((((n4 * n5) * n10) = (n0 * n1)) → False)) → False) → (((((∀ n10 : Nat, ((((n4 * n5) * n10) = (n2 * n3)) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = (n0 * n1)) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = (n2 * n3)) → False)) → False) → ((∀ n11 : Nat, (((n10 * n11) = (n4 * n5)) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False))))))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → (((∀ n2 : Nat, (((((n0 * (Nat.succ 0)) + (0 * n1)) + n2) = ((0 * (Nat.succ 0)) + (0 * n1))) → False)) → False) → (((n0 = 0) → ((n1 = (Nat.succ 0)) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → (((n0 * n1) = 0) → (n1 = 0))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n0)) → ((∃ n11 : Nat, ((n10 * n11) = n2)) → (n10 = (Nat.succ 0))))) → ((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n1)) → ((∃ n11 : Nat, ((n10 * n11) = n3)) → (n10 = (Nat.succ 0))))) → (((∃ n10 : Nat, ((n4 * n10) = n0)) ∧ ((∃ n10 : Nat, ((n4 * n10) = n3)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n0)) → ((∃ n11 : Nat, ((n10 * n11) = n3)) → (∃ n11 : Nat, ((n10 * n11) = n4))))))) → (((∃ n10 : Nat, ((n5 * n10) = n1)) ∧ ((∃ n10 : Nat, ((n5 * n10) = n2)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n1)) → ((∃ n11 : Nat, ((n10 * n11) = n2)) → (∃ n11 : Nat, ((n10 * n11) = n5))))))) → ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n4)) → ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n5)) → (((n4 * n6) = n0) → (((n5 * n7) = n1) → (((n5 * n8) = n2) → (((n4 * n9) = n3) → ((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = (n6 * n7))) → ((∃ n11 : Nat, ((n10 * n11) = (n8 * n9))) → (n10 = (Nat.succ 0))))) ∧ ((∃ n10 : Nat, (((n4 * n5) * n10) = (n0 * n1))) ∧ ((∃ n10 : Nat, (((n4 * n5) * n10) = (n2 * n3))) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = (n0 * n1))) → ((∃ n11 : Nat, ((n10 * n11) = (n2 * n3))) → (∃ n11 : Nat, ((n10 * n11) = (n4 * n5))))))))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) → ((∃ n2 : Nat, ((((n0 * (Nat.succ 0)) + (0 * n1)) + n2) = ((0 * (Nat.succ 0)) + (0 * n1)))) → ((n0 = 0) ∧ (n1 = (Nat.succ 0))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → (((n0 * n1) = 0) → (n1 = 0))))))) :=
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
