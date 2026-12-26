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
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n6
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
v n7
* 5 49
s 50
+ 51 3
s 23
* 53 32
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 39 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 48 68
imp 29 69
all 70
all 71
s 32
+ 73 3
s 39
* 75 5
s 76
= 74 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 32
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 72 91
imp 92 9
imp 93 9
imp 22 94
imp 95 9
imp 96 9
all 97
imp 98 9
imp 99 9
all 100
imp 101 9
imp 102 9
all 103
imp 104 9
all 105
all 106
+ 75 3
= 108 7
imp 109 9
all 110
imp 111 9
+ 14 39
= 13 113
imp 114 9
all 115
imp 116 9
imp 117 9
imp 112 118
imp 119 9
= 74 25
imp 121 9
all 122
imp 123 9
* 73 39
s 125
= 24 126
imp 127 9
all 128
imp 129 9
v n5
* 3 126
+ 132 13
= 131 133
imp 134 9
all 135
imp 136 9
imp 137 9
imp 130 138
imp 139 9
s 73
* 141 39
s 142
= 31 143
imp 144 9
all 145
imp 146 9
* 3 143
+ 148 5
= 131 149
imp 150 9
all 151
imp 152 9
imp 153 9
imp 147 154
imp 155 9
v n16
s 157
= 24 158
imp 159 9
all 160
imp 161 9
v n9
* 5 163
s 164
+ 165 3
= 166 55
imp 167 9
all 168
imp 169 9
+ 60 164
= 39 171
imp 172 9
all 173
imp 174 9
imp 175 9
imp 170 176
imp 177 9
imp 48 178
imp 162 179
all 180
all 181
s 131
+ 183 3
v n14
s 185
s 186
* 187 5
s 188
= 184 189
imp 190 9
all 191
imp 192 9
* 3 189
+ 194 131
= 13 195
imp 196 9
all 197
imp 198 9
imp 199 9
imp 193 200
imp 201 9
imp 202 9
imp 182 203
imp 204 9
imp 205 9
imp 22 206
imp 207 9
imp 208 9
all 209
imp 210 9
imp 211 9
all 212
imp 213 9
= 13 0
= 5 0
imp 215 216
+ 1 3
= 218 32
imp 219 9
all 220
imp 221 9
= 31 39
imp 223 9
all 224
imp 225 9
* 32 13
+ 227 3
v n11
= 228 229
imp 230 9
imp 226 231
imp 232 9
imp 233 9
all 234
imp 235 9
imp 222 236
imp 237 9
imp 217 238
imp 239 9
s 229
s 241
= 242 0
= 3 0
imp 243 244
v n12
s 246
s 247
= 218 248
imp 249 9
all 250
imp 251 9
v n13
s 253
s 254
= 31 255
imp 256 9
all 257
imp 258 9
* 248 5
+ 260 3
* 247 131
+ 13 262
= 261 263
imp 264 9
imp 259 265
imp 266 9
imp 267 9
all 268
imp 269 9
imp 252 270
imp 271 9
imp 245 272
imp 273 9
= 31 131
imp 275 9
all 276
imp 277 9
= 32 3
imp 278 279
+ 131 3
= 281 5
imp 282 9
all 283
imp 284 9
= 32 39
imp 285 286
imp 287 9
imp 280 288
imp 289 9
imp 290 9
imp 274 291
imp 292 9
imp 293 9
imp 240 294
imp 295 9
imp 296 9
imp 214 297
imp 298 9
imp 299 9
all 300
imp 301 9
imp 302 9
all 303
imp 304 9
imp 305 9
all 306
imp 307 9
imp 156 308
imp 140 309
imp 124 310
all 311
all 312
all 313
imp 314 9
imp 120 315
imp 316 9
imp 317 9
all 318
imp 319 9
imp 320 9
all 321
imp 322 9
all 323
all 324
all 325
all 326
* 1 13
s 328
= 108 329
imp 330 9
all 331
imp 332 9
* 3 329
+ 334 39
= 32 335
imp 336 9
all 337
imp 338 9
imp 339 9
imp 333 340
imp 341 9
v n8
= 74 343
imp 344 9
all 345
imp 346 9
* 73 131
s 348
= 24 349
imp 350 9
all 351
imp 352 9
* 3 349
+ 354 13
= 25 355
imp 356 9
all 357
imp 358 9
imp 359 9
imp 353 360
imp 361 9
* 141 131
s 363
= 31 364
imp 365 9
all 366
imp 367 9
* 3 364
+ 369 5
= 25 370
imp 371 9
all 372
imp 373 9
imp 374 9
imp 368 375
imp 376 9
v n17
s 378
= 24 379
imp 380 9
all 381
imp 382 9
imp 383 179
all 384
all 385
v n15
s 387
s 388
* 389 5
s 390
= 184 391
imp 392 9
all 393
imp 394 9
* 3 391
+ 396 131
= 13 397
imp 398 9
all 399
imp 400 9
imp 401 9
imp 395 402
imp 403 9
imp 404 9
imp 386 405
imp 406 9
imp 407 9
imp 22 408
imp 409 9
imp 410 9
all 411
imp 412 9
imp 413 9
all 414
imp 415 9
= 228 246
imp 417 9
imp 226 418
imp 419 9
imp 420 9
all 421
imp 422 9
imp 222 423
imp 424 9
imp 217 425
imp 426 9
= 248 0
imp 428 244
= 218 255
imp 430 9
all 431
imp 432 9
= 31 187
imp 434 9
all 435
imp 436 9
* 255 5
+ 438 3
* 254 131
+ 13 440
= 439 441
imp 442 9
imp 437 443
imp 444 9
imp 445 9
all 446
imp 447 9
imp 433 448
imp 449 9
imp 429 450
imp 451 9
imp 452 291
imp 453 9
imp 454 9
imp 427 455
imp 456 9
imp 457 9
imp 416 458
imp 459 9
imp 460 9
all 461
imp 462 9
imp 463 9
all 464
imp 465 9
imp 466 9
all 467
imp 468 9
imp 377 469
imp 362 470
imp 347 471
all 472
all 473
all 474
* 183 13
s 476
= 31 477
imp 478 9
all 479
imp 480 9
* 3 477
+ 482 5
= 32 483
imp 484 9
all 485
imp 486 9
imp 487 9
imp 481 488
imp 489 9
+ 39 3
= 491 131
imp 492 9
all 493
imp 494 9
= 24 248
imp 496 9
all 497
imp 498 9
* 5 25
s 500
+ 501 3
= 502 55
imp 503 9
all 504
imp 505 9
+ 60 500
= 39 507
imp 508 9
all 509
imp 510 9
imp 511 9
imp 506 512
imp 513 9
imp 48 514
imp 499 515
all 516
all 517
v n10
s 519
s 520
s 521
* 522 5
s 523
= 74 524
imp 525 9
all 526
imp 527 9
* 3 524
+ 529 32
= 13 530
imp 531 9
all 532
imp 533 9
imp 534 9
imp 528 535
imp 536 9
imp 537 9
imp 518 538
imp 539 9
imp 540 9
imp 22 541
imp 542 9
imp 543 9
all 544
imp 545 9
imp 546 9
all 547
imp 548 9
+ 5 3
= 550 49
imp 551 9
all 552
imp 553 9
imp 549 554
all 555
imp 495 556
s 163
* 5 558
s 559
+ 560 3
= 561 55
imp 562 9
all 563
imp 564 9
+ 60 559
= 39 566
imp 567 9
all 568
imp 569 9
imp 570 9
imp 565 571
imp 572 9
imp 48 573
imp 499 574
all 575
all 576
imp 577 538
imp 578 9
imp 579 9
imp 22 580
imp 581 9
imp 582 9
all 583
imp 584 9
imp 585 9
all 586
imp 587 9
s 49
+ 589 3
= 590 5
imp 591 9
all 592
imp 593 9
imp 588 594
all 595
s 25
* 5 597
s 598
+ 599 3
= 600 55
imp 601 9
all 602
imp 603 9
+ 60 598
= 39 605
imp 606 9
all 607
imp 608 9
imp 609 9
imp 604 610
imp 611 9
imp 48 612
imp 499 613
all 614
all 615
imp 616 538
imp 617 9
imp 618 9
imp 22 619
imp 620 9
imp 621 9
all 622
imp 623 9
imp 624 9
all 625
imp 626 9
imp 627 594
all 628
imp 596 629
imp 630 9
imp 557 631
imp 632 9
imp 490 633
imp 475 634
imp 342 635
all 636
all 637
all 638
all 639
all 640
all 641
all 642
s 589
= 24 644
imp 645 9
all 646
imp 647 9
imp 648 613
all 649
all 650
s 183
s 652
* 653 5
s 654
= 74 655
imp 656 9
all 657
imp 658 9
* 3 655
+ 660 32
= 13 661
imp 662 9
all 663
imp 664 9
imp 665 9
imp 659 666
imp 667 9
imp 668 9
imp 651 669
imp 670 9
imp 671 9
imp 22 672
imp 673 9
imp 674 9
all 675
imp 676 9
imp 677 9
all 678
imp 679 9
= 24 5
imp 681 9
all 682
imp 683 9
imp 680 684
all 685
all 686
all 687
= 184 39
imp 689 9
all 690
imp 691 9
= 24 589
imp 693 9
all 694
imp 695 9
imp 696 179
all 697
all 698
* 652 5
s 700
= 108 701
imp 702 9
all 703
imp 704 9
* 3 701
+ 706 39
= 13 707
imp 708 9
all 709
imp 710 9
imp 711 9
imp 705 712
imp 713 9
imp 714 9
imp 699 715
imp 716 9
imp 717 9
imp 22 718
imp 719 9
imp 720 9
all 721
imp 722 9
imp 723 9
all 724
imp 725 9
* 5 343
s 727
+ 728 3
= 729 55
imp 730 9
all 731
imp 732 9
+ 60 727
= 39 734
imp 735 9
all 736
imp 737 9
imp 738 9
imp 733 739
imp 740 9
imp 48 741
imp 696 742
all 743
all 744
= 74 701
imp 746 9
all 747
imp 748 9
+ 706 32
= 13 750
imp 751 9
all 752
imp 753 9
imp 754 9
imp 749 755
imp 756 9
imp 757 9
imp 745 758
imp 759 9
imp 760 9
imp 22 761
imp 762 9
imp 763 9
all 764
imp 765 9
imp 766 9
all 767
imp 768 9
imp 769 684
imp 726 770
imp 692 771
all 772
all 773
all 774
all 775
all 776
= 218 131
imp 778 9
all 779
imp 780 9
= 24 229
imp 782 9
all 783
imp 784 9
imp 785 179
all 786
all 787
+ 597 3
* 558 5
s 790
= 789 791
imp 792 9
all 793
imp 794 9
* 3 791
+ 796 25
= 13 797
imp 798 9
all 799
imp 800 9
imp 801 9
imp 795 802
imp 803 9
imp 804 9
imp 788 805
imp 806 9
imp 807 9
imp 22 808
imp 809 9
imp 810 9
all 811
imp 812 9
imp 813 9
all 814
imp 815 9
= 32 0
imp 817 215
= 218 39
imp 819 9
all 820
imp 821 9
* 39 32
+ 823 3
= 824 25
imp 825 9
imp 278 826
imp 827 9
imp 828 9
all 829
imp 830 9
imp 822 831
imp 832 9
imp 818 833
imp 834 9
= 597 0
imp 836 216
= 218 589
imp 838 9
all 839
imp 840 9
s 343
= 31 842
imp 843 9
all 844
imp 845 9
* 589 13
+ 847 3
* 49 131
+ 32 849
= 848 850
imp 851 9
imp 846 852
imp 853 9
imp 854 9
all 855
imp 856 9
imp 841 857
imp 858 9
imp 837 859
imp 860 9
= 24 241
imp 862 9
all 863
imp 864 9
imp 865 613
all 866
all 867
s 558
* 869 5
s 870
= 74 871
imp 872 9
all 873
imp 874 9
* 3 871
+ 876 32
= 13 877
imp 878 9
all 879
imp 880 9
imp 881 9
imp 875 882
imp 883 9
imp 884 9
imp 868 885
imp 886 9
imp 887 9
imp 22 888
imp 889 9
imp 890 9
all 891
imp 892 9
imp 893 9
all 894
imp 895 9
= 789 5
imp 897 9
all 898
imp 899 9
imp 896 900
imp 861 901
imp 835 902
imp 816 903
imp 781 904
all 905
all 906
all 907
all 908
all 909
all 910
all 911
= 218 25
imp 913 9
all 914
imp 915 9
= 24 247
imp 917 9
all 918
imp 919 9
imp 920 179
all 921
all 922
* 521 5
s 924
= 789 925
imp 926 9
all 927
imp 928 9
* 3 925
+ 930 25
= 13 931
imp 932 9
all 933
imp 934 9
imp 935 9
imp 929 936
imp 937 9
imp 938 9
imp 923 939
imp 940 9
imp 941 9
imp 22 942
imp 943 9
imp 944 9
all 945
imp 946 9
imp 947 9
all 948
imp 949 9
= 24 246
imp 951 9
all 952
imp 953 9
* 5 519
s 955
+ 956 3
= 957 55
imp 958 9
all 959
imp 960 9
+ 60 955
= 39 962
imp 963 9
all 964
imp 965 9
imp 966 9
imp 961 967
imp 968 9
imp 48 969
imp 954 970
all 971
all 972
* 520 5
s 974
= 184 975
imp 976 9
all 977
imp 978 9
* 3 975
+ 980 131
= 13 981
imp 982 9
all 983
imp 984 9
imp 985 9
imp 979 986
imp 987 9
imp 988 9
imp 973 989
imp 990 9
imp 991 9
imp 22 992
imp 993 9
imp 994 9
all 995
imp 996 9
imp 997 9
all 998
imp 999 9
= 491 49
imp 1001 9
all 1002
imp 1003 9
= 228 49
imp 1005 9
imp 226 1006
imp 1007 9
imp 1008 9
all 1009
imp 1010 9
imp 222 1011
imp 1012 9
imp 217 1013
imp 1014 9
= 589 0
imp 1016 244
= 218 842
imp 1018 9
all 1019
imp 1020 9
= 31 558
imp 1022 9
all 1023
imp 1024 9
* 842 5
+ 1026 3
* 343 25
+ 13 1028
= 1027 1029
imp 1030 9
imp 1025 1031
imp 1032 9
imp 1033 9
all 1034
imp 1035 9
imp 1021 1036
imp 1037 9
imp 1017 1038
imp 1039 9
imp 1040 285
imp 1015 1041
imp 1004 1042
imp 1000 1043
imp 950 1044
imp 916 1045
all 1046
all 1047
all 1048
all 1049
all 1050
all 1051
all 1052
all 1053
imp 1054 9
imp 912 1055
imp 1056 9
imp 1057 9
imp 777 1058
imp 1059 9
imp 1060 9
imp 688 1061
imp 1062 9
imp 1063 9
imp 643 1064
imp 1065 9
imp 1066 9
imp 327 1067
imp 1068 9
imp 1069 9
imp 107 1070
imp 1071 9"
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
s 51
+ 216 1
* 51 5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 17 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
= 169 0
imp 233 89
all 234
imp 235 89
* 168 112
s 237
= 7 238
imp 239 89
all 240
imp 241 89
* 1 238
+ 243 5
= 127 244
imp 245 89
all 246
imp 247 89
imp 248 89
imp 242 249
imp 250 89
v n5
* 5 252
s 253
+ 254 1
s 168
* 256 112
s 257
= 255 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 253
= 127 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
imp 251 271
imp 236 272
all 273
all 274
imp 232 89
imp 275 276
imp 277 89
imp 278 89
imp 232 279
imp 280 89
imp 281 89
all 282
imp 283 89
imp 284 89
all 285
imp 286 89
all 287
+ 51 1
= 289 6
imp 290 89
all 291
imp 292 89
all 293
= 289 17
imp 295 89
all 296
imp 297 89
= 289 5
imp 299 89
all 300
imp 301 89
= 289 69
imp 303 89
all 304
imp 305 89
imp 302 306
imp 298 307
all 308
all 309
* 112 1
= 311 17
imp 312 89
all 313
imp 314 89
= 311 69
imp 316 89
all 317
imp 318 89
imp 315 319
all 320
all 321
all 322
imp 173 108
all 324
all 325
= 25 69
imp 327 89
all 328
imp 329 89
imp 302 330
all 331
all 332
= 8 112
imp 334 89
all 335
imp 336 89
= 59 17
imp 338 89
all 339
imp 340 89
imp 337 341
imp 302 342
all 343
imp 121 89
imp 344 345
imp 346 89
imp 347 89
imp 302 348
imp 349 89
imp 350 89
all 351
imp 352 89
all 353
all 354
s 112
= 7 356
imp 357 89
all 358
imp 359 89
* 356 1
+ 361 5
= 362 17
imp 363 89
all 364
imp 365 89
imp 366 89
imp 360 367
imp 368 89
imp 369 89
all 370
imp 371 89
all 372
all 373
* 238 1
+ 375 5
= 376 127
imp 377 89
all 378
imp 379 89
imp 380 89
imp 242 381
imp 382 89
imp 383 251
all 384
all 385
all 386
all 387
imp 251 89
all 389
imp 390 89
all 391
all 392
all 393
imp 302 197
all 395
* 5 5
* 5 397
s 398
= 58 399
imp 400 89
all 401
imp 402 89
imp 302 403
all 404
* 112 17
* 406 59
* 148 70
= 407 408
all 409
all 410
all 411
all 412
= 289 127
imp 414 89
all 415
imp 416 89
= 8 127
imp 418 89
all 419
imp 420 89
= 59 252
imp 422 89
all 423
imp 424 89
imp 421 425
imp 302 426
all 427
= 25 112
imp 429 89
all 430
imp 431 89
= 7 17
imp 433 89
all 434
imp 435 89
* 168 252
s 437
* 438 5
* 356 252
s 440
* 441 1
s 442
= 439 443
imp 444 89
all 445
imp 446 89
imp 447 89
all 448
imp 449 89
imp 436 450
imp 432 451
imp 428 452
imp 417 453
all 454
all 455
all 456
all 457
s 70
* 5 459
+ 460 1
* 17 461
s 462
s 69
* 464 459
= 463 465
all 466
all 467
all 468
= 59 112
imp 470 89
all 471
imp 472 89
imp 204 473
imp 302 474
all 475
= 7 112
imp 477 89
all 478
imp 479 89
* 6 127
s 481
* 482 1
* 356 127
s 484
* 485 17
s 486
= 483 487
imp 488 89
all 489
imp 490 89
imp 480 491
all 492
imp 493 89
all 494
imp 495 89
imp 476 496
imp 298 497
all 498
all 499
s 361
+ 406 5
* 501 502
+ 17 503
* 1 502
+ 505 17
* 506 356
+ 507 5
= 504 508
all 509
all 510
all 511
all 512
= 169 485
imp 514 89
all 515
imp 516 89
* 1 485
+ 518 17
= 252 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 517 524
imp 525 89
* 485 1
= 527 5
imp 528 89
all 529
imp 530 89
+ 252 5
= 532 519
imp 533 89
all 534
imp 535 89
imp 536 89
imp 517 537
imp 538 89
imp 531 539
imp 526 540
all 541
all 542
all 543
all 544
all 545
= 289 112
imp 547 89
all 548
imp 549 89
= 59 127
imp 551 89
all 552
imp 553 89
imp 337 554
imp 302 555
all 556
= 5 519
imp 558 89
all 559
imp 560 89
imp 561 89
imp 517 562
imp 563 89
= 169 252
imp 565 89
all 566
imp 567 89
v n6
* 168 569
s 570
= 7 571
imp 572 89
all 573
imp 574 89
v n7
* 1 571
+ 577 5
= 576 578
imp 579 89
all 580
imp 581 89
imp 582 89
imp 575 583
imp 584 89
= 112 578
imp 586 89
all 587
imp 588 89
imp 589 89
imp 575 590
imp 591 89
imp 585 592
imp 568 593
all 594
all 595
imp 596 89
imp 564 597
imp 598 89
imp 599 89
all 600
imp 601 89
imp 337 602
imp 557 603
imp 550 604
all 605
all 606
all 607
all 608
imp 251 421
all 610
all 611
all 612
all 613
imp 200 436
all 615
all 616
s 127
+ 618 1
s 252
= 619 620
imp 621 89
all 622
imp 623 89
* 618 5
+ 625 112
= 626 252
* 618 1
+ 628 17
= 629 252
imp 630 204
imp 627 631
imp 624 632
all 633
all 634
all 635
all 636
all 637
all 638
= 169 356
imp 640 89
all 641
imp 642 89
+ 361 17
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 643 649
imp 650 89
= 362 127
imp 652 89
all 653
imp 654 89
imp 655 89
imp 360 656
imp 657 89
imp 658 104
imp 651 659
all 660
all 661
all 662
all 663
imp 251 383
all 665
all 666
all 667
all 668
= 7 485
imp 670 89
all 671
imp 672 89
+ 518 5
= 252 674
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
imp 681 104
imp 526 682
all 683
all 684
all 685
all 686
all 687
= 128 5
imp 689 89
all 690
imp 691 89
* 168 127
s 693
= 7 694
imp 695 89
all 696
imp 697 89
* 1 694
+ 699 5
= 112 700
imp 701 89
all 702
imp 703 89
imp 704 89
imp 698 705
imp 706 89
imp 585 707
imp 568 708
all 709
all 710
imp 711 89
all 712
imp 713 89
imp 692 714
imp 344 715
imp 302 716
all 717
all 718
all 719
all 720
+ 356 1
s 625
= 722 723
imp 724 89
all 725
imp 726 89
* 1 723
+ 728 112
= 17 729
imp 730 89
all 731
imp 732 89
imp 733 89
imp 727 734
imp 735 89
= 169 569
imp 737 89
all 738
imp 739 89
* 168 576
s 741
= 7 742
imp 743 89
all 744
imp 745 89
v n8
* 1 742
+ 748 5
= 747 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 746 754
imp 755 89
imp 756 251
imp 740 757
all 758
all 759
imp 760 89
imp 736 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 766 89
all 767
imp 768 89
all 769
all 770
all 771
all 772
* 168 747
s 774
= 7 775
imp 776 89
all 777
imp 778 89
v n9
* 1 775
+ 781 5
= 780 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 779 787
imp 788 89
imp 789 585
imp 568 790
all 791
all 792
= 169 112
imp 794 89
all 795
imp 796 89
= 252 700
imp 798 89
all 799
imp 800 89
imp 801 89
imp 698 802
imp 803 89
imp 804 585
imp 797 805
imp 793 806
all 807
all 808
all 809
all 810
all 811
all 812
all 813
* 5 576
s 815
+ 816 1
= 817 258
imp 818 89
all 819
imp 820 89
+ 263 815
= 127 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 821 827
imp 828 89
imp 251 829
imp 740 830
all 831
all 832
imp 736 89
imp 833 834
imp 835 89
imp 836 89
imp 232 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
s 569
= 169 846
imp 847 89
all 848
imp 849 89
imp 850 830
all 851
all 852
* 112 252
s 854
+ 855 1
s 618
* 857 5
s 858
= 856 859
imp 860 89
all 861
imp 862 89
* 1 859
+ 864 854
= 17 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 863 870
imp 871 89
imp 872 89
imp 853 873
imp 874 89
imp 875 89
imp 232 876
imp 877 89
imp 878 89
all 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 845 884
all 885
all 886
all 887
imp 845 89
all 889
imp 890 89
all 891
all 892
+ 69 1
= 894 112
imp 895 89
imp 480 896
imp 897 89
imp 898 89
all 899
imp 900 89
imp 901 89
all 902
imp 903 89
imp 302 904
all 905
all 906
= 17 0
= 5 0
imp 908 909
= 7 127
imp 911 89
all 912
imp 913 89
+ 406 1
= 915 127
imp 916 89
imp 914 917
imp 918 89
imp 919 89
all 920
imp 921 89
imp 550 922
imp 923 89
imp 910 924
imp 925 89
imp 898 926
all 927
all 928
all 929
all 930
imp 909 191
imp 298 901
imp 933 89
imp 932 934
imp 935 89
imp 936 89
all 937
imp 938 89
all 939
all 940
v n11
s 942
= 169 943
imp 944 89
all 945
imp 946 89
* 5 780
s 948
+ 949 1
= 950 258
imp 951 89
all 952
imp 953 89
+ 263 948
= 127 955
imp 956 89
all 957
imp 958 89
imp 959 89
imp 954 960
imp 961 89
imp 251 962
imp 947 963
all 964
all 965
+ 620 1
s 780
s 968
* 969 5
s 970
= 967 971
imp 972 89
all 973
imp 974 89
* 1 971
+ 976 252
= 17 977
imp 978 89
all 979
imp 980 89
imp 981 89
imp 975 982
imp 983 89
imp 984 89
imp 966 985
imp 986 89
imp 987 89
imp 232 988
imp 989 89
imp 990 89
all 991
imp 992 89
imp 993 89
all 994
imp 995 89
= 915 569
imp 997 89
imp 914 998
imp 999 89
imp 1000 89
all 1001
imp 1002 89
imp 550 1003
imp 1004 89
imp 910 1005
imp 1006 89
s 846
= 1008 0
imp 1009 191
s 576
s 1011
= 289 1012
imp 1013 89
all 1014
imp 1015 89
s 747
s 1017
= 7 1018
imp 1019 89
all 1020
imp 1021 89
* 1012 5
+ 1023 1
* 1011 252
+ 17 1025
= 1024 1026
imp 1027 89
imp 1022 1028
imp 1029 89
imp 1030 89
all 1031
imp 1032 89
imp 1016 1033
imp 1034 89
imp 1010 1035
imp 1036 89
= 7 252
imp 1038 89
all 1039
imp 1040 89
= 112 1
imp 1041 1042
+ 252 1
= 1044 5
imp 1045 89
all 1046
imp 1047 89
= 112 127
imp 1048 1049
imp 1050 89
imp 1043 1051
imp 1052 89
imp 1053 89
imp 1037 1054
imp 1055 89
imp 1056 89
imp 1007 1057
imp 1058 89
imp 1059 89
imp 996 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
all 1066
imp 1067 89
imp 1068 89
all 1069
imp 1070 89
imp 1071 89
all 1072
imp 1073 89
all 1074
all 1075
all 1076
= 619 219
imp 1078 89
all 1079
imp 1080 89
+ 224 127
= 17 1082
imp 1083 89
all 1084
imp 1085 89
imp 1086 89
imp 1081 1087
imp 1088 89
= 722 569
imp 1090 89
all 1091
imp 1092 89
s 356
* 1094 127
s 1095
= 7 1096
imp 1097 89
all 1098
imp 1099 89
* 1 1096
+ 1101 5
= 252 1102
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
imp 1100 1107
imp 1108 89
v n16
s 1110
= 169 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 963
all 1116
all 1117
v n14
s 1119
s 1120
* 1121 5
s 1122
= 967 1123
imp 1124 89
all 1125
imp 1126 89
* 1 1123
+ 1128 252
= 17 1129
imp 1130 89
all 1131
imp 1132 89
imp 1133 89
imp 1127 1134
imp 1135 89
imp 1136 89
imp 1118 1137
imp 1138 89
imp 1139 89
imp 232 1140
imp 1141 89
imp 1142 89
all 1143
imp 1144 89
imp 1145 89
all 1146
imp 1147 89
= 915 942
imp 1149 89
imp 914 1150
imp 1151 89
imp 1152 89
all 1153
imp 1154 89
imp 550 1155
imp 1156 89
imp 910 1157
imp 1158 89
s 943
= 1160 0
imp 1161 191
v n12
s 1163
s 1164
= 289 1165
imp 1166 89
all 1167
imp 1168 89
v n13
s 1170
s 1171
= 7 1172
imp 1173 89
all 1174
imp 1175 89
* 1165 5
+ 1177 1
* 1164 252
+ 17 1179
= 1178 1180
imp 1181 89
imp 1176 1182
imp 1183 89
imp 1184 89
all 1185
imp 1186 89
imp 1169 1187
imp 1188 89
imp 1162 1189
imp 1190 89
imp 1191 1054
imp 1192 89
imp 1193 89
imp 1159 1194
imp 1195 89
imp 1196 89
imp 1148 1197
imp 1198 89
imp 1199 89
all 1200
imp 1201 89
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
all 1206
imp 1207 89
imp 1109 1208
imp 526 1209
imp 1093 1210
all 1211
all 1212
all 1213
imp 1214 89
imp 1089 1215
imp 1216 89
imp 1217 89
all 1218
imp 1219 89
imp 1220 89
all 1221
imp 1222 89
all 1223
all 1224
all 1225
all 1226
imp 186 89
imp 1228 204
all 1229
all 1230
= 722 859
imp 1232 89
all 1233
imp 1234 89
+ 864 112
= 17 1236
imp 1237 89
all 1238
imp 1239 89
imp 1240 89
imp 1235 1241
imp 1242 89
imp 1243 89
imp 853 1244
imp 1245 89
imp 1246 89
imp 232 1247
imp 1248 89
imp 1249 89
all 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
= 169 576
imp 1256 89
all 1257
imp 1258 89
* 5 747
s 1260
+ 1261 1
= 1262 258
imp 1263 89
all 1264
imp 1265 89
+ 263 1260
= 127 1267
imp 1268 89
all 1269
imp 1270 89
imp 1271 89
imp 1266 1272
imp 1273 89
imp 251 1274
imp 1259 1275
all 1276
all 1277
* 620 5
s 1279
= 722 1280
imp 1281 89
all 1282
imp 1283 89
* 1 1280
+ 1285 112
= 17 1286
imp 1287 89
all 1288
imp 1289 89
imp 1290 89
imp 1284 1291
imp 1292 89
imp 1293 89
imp 1278 1294
imp 1295 89
imp 1296 89
imp 232 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
* 1 112
= 5 1306
imp 1307 89
imp 1305 1308
imp 1309 89
imp 1310 89
all 1311
imp 1312 89
imp 1255 1313
all 1314
all 1315
all 1316
* 5 569
s 1318
+ 1319 1
= 1320 258
imp 1321 89
all 1322
imp 1323 89
+ 263 1318
= 127 1325
imp 1326 89
all 1327
imp 1328 89
imp 1329 89
imp 1324 1330
imp 1331 89
imp 251 1332
imp 236 1333
all 1334
all 1335
= 722 219
imp 1337 89
all 1338
imp 1339 89
+ 224 112
= 17 1341
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
imp 1340 1346
imp 1347 89
imp 1348 89
imp 1336 1349
imp 1350 89
imp 1351 89
imp 232 1352
imp 1353 89
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
= 1 51
imp 1360 1361
all 1362
all 1363
= 619 1280
imp 1365 89
all 1366
imp 1367 89
+ 1285 127
= 17 1369
imp 1370 89
all 1371
imp 1372 89
imp 1373 89
imp 1368 1374
imp 1375 89
imp 1376 89
imp 1278 1377
imp 1378 89
imp 1379 89
imp 232 1380
imp 1381 89
imp 1382 89
all 1383
imp 1384 89
imp 1385 89
all 1386
imp 1387 89
imp 1305 104
imp 1388 1389
all 1390
all 1391
all 1392
all 1393
= 1 112
imp 908 1395
+ 311 5
= 1397 127
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
imp 480 1402
imp 1403 89
imp 550 1404
imp 1405 89
imp 1396 1406
imp 1407 89
imp 898 1408
all 1409
all 1410
all 1411
all 1412
= 1 17
imp 909 1414
+ 70 5
= 1416 112
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
imp 436 1421
imp 1422 89
imp 298 1423
imp 1424 89
imp 1415 1425
imp 1426 89
imp 1427 89
all 1428
imp 1429 89
all 1430
all 1431
= 722 252
imp 1433 89
all 1434
imp 1435 89
* 127 112
+ 1437 17
= 1438 252
imp 1439 89
imp 1436 1440
imp 1441 89
* 127 5
+ 1443 1
= 1444 252
imp 1445 89
imp 1041 1446
imp 1447 89
= 112 5
= 17 1
imp 1450 89
imp 1449 1451
imp 1452 89
imp 1448 1453
imp 1442 1454
all 1455
all 1456
all 1457
all 1458
all 1459
all 1460
imp 1408 898
imp 926 1462
imp 550 1463
all 1464
all 1465
all 1466
all 1467
imp 1408 895
imp 926 1469
all 1470
all 1471
all 1472
all 1473
all 896
imp 1475 89
imp 936 1476
all 1477
all 1478
all 1479
= 619 112
imp 1481 89
all 1482
imp 1483 89
s 133
+ 1485 1
= 1486 135
imp 1487 89
all 1488
imp 1489 89
imp 108 1490
imp 1484 1491
all 1492
all 1493
all 1494
all 1495
* 17 6
= 722 1497
imp 1498 89
all 1499
imp 1500 89
imp 936 1501
imp 298 1502
all 1503
all 1504
all 1505
+ 148 1
= 1507 127
imp 1508 89
all 1509
imp 1510 89
imp 204 1511
imp 1511 204
imp 1513 89
imp 1512 1514
imp 1515 89
imp 926 1516
imp 550 1517
all 1518
all 1519
all 1520
all 1521
v n10
s 1523
= 169 1524
imp 1525 89
all 1526
imp 1527 89
imp 1528 1275
all 1529
all 1530
* 1018 5
s 1532
= 967 1533
imp 1534 89
all 1535
imp 1536 89
* 1 1533
+ 1538 252
= 17 1539
imp 1540 89
all 1541
imp 1542 89
imp 1543 89
imp 1537 1544
imp 1545 89
imp 1546 89
imp 1531 1547
imp 1548 89
imp 1549 89
imp 232 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
all 1556
imp 1557 89
= 915 252
imp 1559 89
imp 914 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
imp 550 1565
imp 1566 89
imp 910 1567
imp 1568 89
s 620
= 1570 0
imp 1571 191
= 289 1008
imp 1573 89
all 1574
imp 1575 89
= 7 1012
imp 1577 89
all 1578
imp 1579 89
* 1008 5
+ 1581 1
* 846 127
+ 17 1583
= 1582 1584
imp 1585 89
imp 1580 1586
imp 1587 89
imp 1588 89
all 1589
imp 1590 89
imp 1576 1591
imp 1592 89
imp 1572 1593
imp 1594 89
= 169 1160
imp 1596 89
all 1597
imp 1598 89
imp 1599 963
all 1600
all 1601
s 969
* 1603 5
s 1604
= 722 1605
imp 1606 89
all 1607
imp 1608 89
* 1 1605
+ 1610 112
= 17 1611
imp 1612 89
all 1613
imp 1614 89
imp 1615 89
imp 1609 1616
imp 1617 89
imp 1618 89
imp 1602 1619
imp 1620 89
imp 1621 89
imp 232 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
= 8 569
imp 1631 89
all 1632
imp 1633 89
imp 1630 1634
all 1635
imp 692 1636
imp 1595 1637
imp 1569 1638
imp 1558 1639
all 1640
all 1641
all 1642
all 1643
all 1644
all 1645
* 5 0
s 1647
+ 1648 1
= 1649 258
imp 1650 89
all 1651
imp 1652 89
+ 263 1647
= 127 1654
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
imp 1653 1659
imp 1660 89
imp 251 1661
imp 850 1662
all 1663
all 1664
imp 1665 1244
imp 1666 89
imp 1667 89
imp 232 1668
imp 1669 89
imp 1670 89
all 1671
imp 1672 89
imp 1673 89
all 1674
imp 1675 89
imp 1676 191
all 1677
all 1678
* 5 51
s 1680
+ 1681 1
= 1682 258
imp 1683 89
all 1684
imp 1685 89
+ 263 1680
= 127 1687
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
imp 1686 1692
imp 1693 89
imp 251 1694
imp 568 1695
all 1696
all 1697
* 356 5
s 1699
= 217 1700
imp 1701 89
all 1702
imp 1703 89
* 1 1700
+ 1705 51
= 17 1706
imp 1707 89
all 1708
imp 1709 89
imp 1710 89
imp 1704 1711
imp 1712 89
imp 1713 89
imp 1698 1714
imp 1715 89
imp 1716 89
imp 232 1717
imp 1718 89
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
all 1723
imp 1724 89
all 1725
imp 1259 963
all 1727
all 1728
imp 1729 1377
imp 1730 89
imp 1731 89
imp 232 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
imp 1305 108
imp 1740 1741
all 1742
all 1743
all 1744
imp 108 1745
all 1746
all 1747
s 146
+ 1749 1
= 1750 148
imp 1751 89
all 1752
imp 1753 89
imp 108 1754
imp 298 1755
imp 1484 1756
all 1757
all 1758
all 1759
all 1760
imp 845 302
all 1762
all 1763
imp 302 1764
all 1765
= 967 127
imp 1767 89
all 1768
imp 1769 89
= 169 1011
imp 1771 89
all 1772
imp 1773 89
imp 1774 963
all 1775
all 1776
* 1570 5
s 1778
= 619 1779
imp 1780 89
all 1781
imp 1782 89
* 1 1779
+ 1784 127
= 17 1785
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
imp 1783 1790
imp 1791 89
imp 1792 89
imp 1777 1793
imp 1794 89
imp 1795 89
imp 232 1796
imp 1797 89
imp 1798 89
all 1799
imp 1800 89
imp 1801 89
all 1802
imp 1803 89
imp 1774 1275
all 1805
all 1806
= 722 1779
imp 1808 89
all 1809
imp 1810 89
+ 1784 112
= 17 1812
imp 1813 89
all 1814
imp 1815 89
imp 1816 89
imp 1811 1817
imp 1818 89
imp 1819 89
imp 1807 1820
imp 1821 89
imp 1822 89
imp 232 1823
imp 1824 89
imp 1825 89
all 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
imp 1831 186
imp 1804 1832
imp 1770 1833
all 1834
all 1835
all 1836
all 1837
all 1838
= 169 968
imp 1840 89
all 1841
imp 1842 89
imp 1843 830
all 1844
all 1845
s 1023
= 619 1847
imp 1848 89
all 1849
imp 1850 89
* 1 1847
+ 1852 127
= 17 1853
imp 1854 89
all 1855
imp 1856 89
imp 1857 89
imp 1851 1858
imp 1859 89
imp 1860 89
imp 1846 1861
imp 1862 89
imp 1863 89
imp 232 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
* 5 1011
s 1873
+ 1874 1
= 1875 258
imp 1876 89
all 1877
imp 1878 89
+ 263 1873
= 127 1880
imp 1881 89
all 1882
imp 1883 89
imp 1884 89
imp 1879 1885
imp 1886 89
imp 251 1887
imp 1843 1888
all 1889
all 1890
= 722 1847
imp 1892 89
all 1893
imp 1894 89
+ 1852 112
= 17 1896
imp 1897 89
all 1898
imp 1899 89
imp 1900 89
imp 1895 1901
imp 1902 89
imp 1903 89
imp 1891 1904
imp 1905 89
imp 1906 89
imp 232 1907
imp 1908 89
imp 1909 89
all 1910
imp 1911 89
imp 1912 89
all 1913
imp 1914 89
= 25 127
imp 1916 89
all 1917
imp 1918 89
= 619 5
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
imp 1919 1924
imp 1925 89
imp 1926 89
imp 1915 1927
imp 1928 89
imp 1929 89
imp 1872 1930
imp 1931 89
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
all 1941
all 1942
= 169 51
imp 1944 89
all 1945
imp 1946 89
imp 1947 272
all 1948
all 1949
* 216 5
s 1951
= 722 1952
imp 1953 89
all 1954
imp 1955 89
* 1 1952
+ 1957 112
= 17 1958
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
imp 1956 1963
imp 1964 89
imp 1965 89
imp 1950 1966
imp 1967 89
imp 1968 89
imp 232 1969
imp 1970 89
imp 1971 89
all 1972
imp 1973 89
imp 1974 89
all 1975
imp 1976 89
all 1977
* 216 17
* 1979 5
+ 1980 1
* 17 17
+ 1982 397
= 1981 1983
imp 1984 89
all 1985
imp 1986 89
all 1987
all 1988
* 440 5
+ 1990 1
* 112 127
* 1992 5
+ 17 1993
= 1991 1994
imp 1995 89
all 1996
imp 1997 89
imp 1305 1998
imp 1804 1999
all 2000
all 2001
all 2002
all 2003
all 2004
= 289 252
imp 2006 89
all 2007
imp 2008 89
= 169 942
imp 2010 89
all 2011
imp 2012 89
imp 2013 963
all 2014
all 2015
+ 846 1
* 968 5
s 2018
= 2017 2019
imp 2020 89
all 2021
imp 2022 89
* 1 2019
+ 2024 569
= 17 2025
imp 2026 89
all 2027
imp 2028 89
imp 2029 89
imp 2023 2030
imp 2031 89
imp 2032 89
imp 2016 2033
imp 2034 89
imp 2035 89
imp 232 2036
imp 2037 89
imp 2038 89
all 2039
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
= 112 0
imp 2045 908
+ 1437 1
= 2047 569
imp 2048 89
imp 1041 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 417 2054
imp 2055 89
imp 2046 2056
imp 2057 89
= 846 0
imp 2059 909
= 289 1011
imp 2061 89
all 2062
imp 2063 89
= 7 1017
imp 2065 89
all 2066
imp 2067 89
* 1011 17
+ 2069 1
* 576 252
+ 112 2071
= 2070 2072
imp 2073 89
imp 2068 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
imp 2064 2079
imp 2080 89
imp 2060 2081
imp 2082 89
* 5 846
s 2084
+ 2085 1
= 2086 258
imp 2087 89
all 2088
imp 2089 89
+ 263 2084
= 127 2091
imp 2092 89
all 2093
imp 2094 89
imp 2095 89
imp 2090 2096
imp 2097 89
imp 251 2098
imp 947 2099
all 2100
all 2101
= 722 971
imp 2103 89
all 2104
imp 2105 89
+ 976 112
= 17 2107
imp 2108 89
all 2109
imp 2110 89
imp 2111 89
imp 2106 2112
imp 2113 89
imp 2114 89
imp 2102 2115
imp 2116 89
imp 2117 89
imp 232 2118
imp 2119 89
imp 2120 89
all 2121
imp 2122 89
imp 2123 89
all 2124
imp 2125 89
= 2017 5
imp 2127 89
all 2128
imp 2129 89
imp 2126 2130
imp 2083 2131
imp 2058 2132
imp 2044 2133
imp 2009 2134
all 2135
all 2136
all 2137
all 2138
all 2139
all 2140
all 2141
= 169 1165
imp 2143 89
all 2144
imp 2145 89
* 5 968
s 2147
+ 2148 1
= 2149 258
imp 2150 89
all 2151
imp 2152 89
+ 263 2147
= 127 2154
imp 2155 89
all 2156
imp 2157 89
imp 2158 89
imp 2153 2159
imp 2160 89
imp 251 2161
imp 2146 2162
all 2163
all 2164
s 1524
s 2166
* 2167 5
s 2168
= 722 2169
imp 2170 89
all 2171
imp 2172 89
* 1 2169
+ 2174 112
= 17 2175
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
imp 2173 2180
imp 2181 89
imp 2182 89
imp 2165 2183
imp 2184 89
imp 2185 89
imp 232 2186
imp 2187 89
imp 2188 89
all 2189
imp 2190 89
imp 2191 89
all 2192
imp 2193 89
+ 1011 1
= 2195 5
imp 2196 89
all 2197
imp 2198 89
imp 2194 2199
all 2200
imp 2146 1888
all 2202
all 2203
imp 2204 2183
imp 2205 89
imp 2206 89
imp 232 2207
imp 2208 89
imp 2209 89
all 2210
imp 2211 89
imp 2212 89
all 2213
imp 2214 89
imp 2215 2199
all 2216
imp 2201 2217
= 128 252
imp 2219 89
all 2220
imp 2221 89
imp 2146 830
all 2223
all 2224
imp 2225 2183
imp 2226 89
imp 2227 89
imp 232 2228
imp 2229 89
imp 2230 89
all 2231
imp 2232 89
imp 2233 89
all 2234
imp 2235 89
= 8 576
imp 2237 89
all 2238
imp 2239 89
imp 2236 2240
all 2241
imp 2242 89
+ 17 112
+ 2244 1
= 2245 252
imp 2246 89
all 2247
imp 2248 89
imp 2243 2249
imp 2222 2250
= 169 1120
imp 2252 89
all 2253
imp 2254 89
imp 2255 963
all 2256
all 2257
s 1177
= 967 2259
imp 2260 89
all 2261
imp 2262 89
* 1 2259
+ 2264 252
= 17 2265
imp 2266 89
all 2267
imp 2268 89
imp 2269 89
imp 2263 2270
imp 2271 89
imp 2272 89
imp 2258 2273
imp 2274 89
imp 2275 89
imp 232 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
imp 2281 89
all 2282
imp 2283 89
= 915 780
imp 2285 89
imp 914 2286
imp 2287 89
imp 2288 89
all 2289
imp 2290 89
imp 550 2291
imp 2292 89
imp 910 2293
imp 2294 89
= 969 0
imp 2296 191
= 289 2166
imp 2298 89
all 2299
imp 2300 89
= 7 1160
imp 2302 89
all 2303
imp 2304 89
* 2166 5
+ 2306 1
* 1524 252
+ 17 2308
= 2307 2309
imp 2310 89
imp 2305 2311
imp 2312 89
imp 2313 89
all 2314
imp 2315 89
imp 2301 2316
imp 2317 89
imp 2297 2318
imp 2319 89
imp 2320 1054
imp 2321 89
imp 2322 89
imp 2295 2323
imp 2324 89
imp 2325 89
imp 2284 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
all 2332
imp 2333 89
imp 2334 89
all 2335
imp 2336 89
imp 2146 2099
all 2338
all 2339
imp 2340 2183
imp 2341 89
imp 2342 89
imp 232 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
imp 2348 89
all 2349
imp 2350 89
imp 2351 2199
all 2352
imp 2201 2353
imp 2146 1333
all 2355
all 2356
imp 2357 2183
imp 2358 89
imp 2359 89
imp 232 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
imp 2368 2240
all 2369
imp 2370 89
+ 5 356
+ 2372 1
= 2373 252
imp 2374 89
all 2375
imp 2376 89
imp 2371 2377
imp 2222 2378
imp 2379 89
imp 2354 2380
imp 2381 89
imp 2337 2382
imp 2251 2383
imp 2218 2384
all 2385
all 2386
all 2387
all 2388
all 2389
all 2390
all 2391
= 722 576
imp 2393 89
all 2394
imp 2395 89
imp 2396 1210
all 2397
all 2398
all 2399
= 25 569
imp 2401 89
all 2402
imp 2403 89
= 169 1172
imp 2405 89
all 2406
imp 2407 89
* 5 1524
s 2409
+ 2410 1
= 2411 258
imp 2412 89
all 2413
imp 2414 89
+ 263 2409
= 127 2416
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
imp 2415 2421
imp 2422 89
imp 251 2423
imp 2408 2424
all 2425
all 2426
s 1160
* 2428 5
s 2429
= 722 2430
imp 2431 89
all 2432
imp 2433 89
* 1 2430
+ 2435 112
= 17 2436
imp 2437 89
all 2438
imp 2439 89
imp 2440 89
imp 2434 2441
imp 2442 89
imp 2443 89
imp 2427 2444
imp 2445 89
imp 2446 89
imp 232 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
+ 1017 1
= 2456 5
imp 2457 89
all 2458
imp 2459 89
imp 2455 2460
all 2461
imp 2408 2099
all 2463
all 2464
imp 2465 2444
imp 2466 89
imp 2467 89
imp 232 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
imp 2476 2460
all 2477
imp 2462 2478
= 1044 569
imp 2480 89
all 2481
imp 2482 89
imp 2408 1333
all 2484
all 2485
imp 2486 2444
imp 2487 89
imp 2488 89
imp 232 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
= 8 747
imp 2498 89
all 2499
imp 2500 89
imp 2497 2501
all 2502
imp 2503 89
+ 5 17
+ 2505 1
= 2506 569
imp 2507 89
all 2508
imp 2509 89
imp 2504 2510
imp 2483 2511
imp 2512 89
imp 2479 2513
imp 2514 89
imp 251 2515
imp 2404 2516
all 2517
all 2518
imp 2400 2519
imp 1348 2520
all 2521
all 2522
all 2523
all 2524
all 2525
all 2526
= 8 0
imp 2528 89
all 2529
imp 2530 89
imp 2531 191
all 2532
* 51 17
s 2534
= 619 2535
imp 2536 89
all 2537
imp 2538 89
* 1 2535
+ 2540 127
= 112 2541
imp 2542 89
all 2543
imp 2544 89
imp 2545 89
imp 2539 2546
imp 2547 89
= 722 747
imp 2549 89
all 2550
imp 2551 89
= 169 441
imp 2553 89
all 2554
imp 2555 89
* 1 441
+ 2557 17
= 569 2558
imp 2559 89
all 2560
imp 2561 89
imp 2562 89
imp 2556 2563
imp 2564 89
* 1094 252
s 2566
= 7 2567
imp 2568 89
all 2569
imp 2570 89
* 1 2567
+ 2572 5
= 569 2573
imp 2574 89
all 2575
imp 2576 89
imp 2577 89
imp 2571 2578
imp 2579 89
v n17
s 2581
= 169 2582
imp 2583 89
all 2584
imp 2585 89
imp 2586 963
all 2587
all 2588
v n15
s 2590
s 2591
* 2592 5
s 2593
= 967 2594
imp 2595 89
all 2596
imp 2597 89
* 1 2594
+ 2599 252
= 17 2600
imp 2601 89
all 2602
imp 2603 89
imp 2604 89
imp 2598 2605
imp 2606 89
imp 2607 89
imp 2589 2608
imp 2609 89
imp 2610 89
imp 232 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
imp 2616 89
all 2617
imp 2618 89
= 915 1163
imp 2620 89
imp 914 2621
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
imp 550 2626
imp 2627 89
imp 910 2628
imp 2629 89
= 1165 0
imp 2631 191
= 289 1172
imp 2633 89
all 2634
imp 2635 89
= 7 1121
imp 2637 89
all 2638
imp 2639 89
* 1172 5
+ 2641 1
* 1171 252
+ 17 2643
= 2642 2644
imp 2645 89
imp 2640 2646
imp 2647 89
imp 2648 89
all 2649
imp 2650 89
imp 2636 2651
imp 2652 89
imp 2632 2653
imp 2654 89
imp 2655 1054
imp 2656 89
imp 2657 89
imp 2630 2658
imp 2659 89
imp 2660 89
imp 2619 2661
imp 2662 89
imp 2663 89
all 2664
imp 2665 89
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
all 2670
imp 2671 89
imp 2580 2672
imp 2565 2673
imp 2552 2674
all 2675
all 2676
all 2677
* 620 17
s 2679
= 7 2680
imp 2681 89
all 2682
imp 2683 89
* 1 2680
+ 2685 5
= 112 2686
imp 2687 89
all 2688
imp 2689 89
imp 2690 89
imp 2684 2691
imp 2692 89
imp 2222 2370
imp 2354 89
imp 2694 2695
imp 2696 89
imp 2693 2697
imp 2678 2698
imp 2548 2699
all 2700
all 2701
all 2702
all 2703
all 2704
all 2705
all 2706
= 70 5
imp 2708 89
all 2709
imp 2710 89
imp 192 108
imp 2711 2712
all 2713
all 2714
imp 740 963
all 2716
all 2717
imp 2718 834
imp 2719 89
imp 2720 89
imp 232 2721
imp 2722 89
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
+ 747 569
= 169 2730
imp 2731 89
all 2732
imp 2733 89
imp 2734 963
all 2735
all 2736
* 252 112
s 2738
+ 2739 1
+ 569 127
s 2741
* 2742 5
s 2743
= 2740 2744
imp 2745 89
all 2746
imp 2747 89
* 1 2744
+ 2749 2738
= 17 2750
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
imp 2748 2755
imp 2756 89
imp 2757 89
imp 2737 2758
imp 2759 89
imp 2760 89
imp 232 2761
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
imp 2729 2769
all 2770
all 2771
imp 845 2772
all 2773
all 2774
all 2775
= 169 747
imp 2777 89
all 2778
imp 2779 89
imp 2780 963
all 2781
all 2782
* 846 5
s 2784
= 619 2785
imp 2786 89
all 2787
imp 2788 89
* 1 2785
+ 2790 127
= 17 2791
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
imp 2789 2796
imp 2797 89
imp 2798 89
imp 2783 2799
imp 2800 89
imp 2801 89
imp 232 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
imp 2807 89
all 2808
imp 2809 89
imp 1729 1294
imp 2811 89
imp 2812 89
imp 232 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
imp 2821 2711
imp 2810 2822
imp 132 2823
all 2824
all 2825
all 2826
all 2827
all 2828
imp 2821 108
imp 2810 2830
imp 132 2831
imp 2009 2832
all 2833
all 2834
all 2835
all 2836
all 2837
= 169 1012
imp 2839 89
all 2840
imp 2841 89
imp 2842 2099
all 2843
all 2844
s 1570
* 2846 5
s 2847
= 722 2848
imp 2849 89
all 2850
imp 2851 89
* 1 2848
+ 2853 112
= 17 2854
imp 2855 89
all 2856
imp 2857 89
imp 2858 89
imp 2852 2859
imp 2860 89
imp 2861 89
imp 2845 2862
imp 2863 89
imp 2864 89
imp 232 2865
imp 2866 89
imp 2867 89
all 2868
imp 2869 89
imp 2870 89
all 2871
imp 2872 89
imp 2873 186
all 2874
all 2875
all 2876
= 289 569
imp 2878 89
all 2879
imp 2880 89
= 169 1164
imp 2882 89
all 2883
imp 2884 89
imp 2885 963
all 2886
all 2887
s 2306
= 2017 2889
imp 2890 89
all 2891
imp 2892 89
* 1 2889
+ 2894 569
= 17 2895
imp 2896 89
all 2897
imp 2898 89
imp 2899 89
imp 2893 2900
imp 2901 89
imp 2902 89
imp 2888 2903
imp 2904 89
imp 2905 89
imp 232 2906
imp 2907 89
imp 2908 89
all 2909
imp 2910 89
imp 2911 89
all 2912
imp 2913 89
= 169 1163
imp 2915 89
all 2916
imp 2917 89
* 5 1523
s 2919
+ 2920 1
= 2921 258
imp 2922 89
all 2923
imp 2924 89
+ 263 2919
= 127 2926
imp 2927 89
all 2928
imp 2929 89
imp 2930 89
imp 2925 2931
imp 2932 89
imp 251 2933
imp 2918 2934
all 2935
all 2936
* 1524 5
s 2938
= 967 2939
imp 2940 89
all 2941
imp 2942 89
* 1 2939
+ 2944 252
= 17 2945
imp 2946 89
all 2947
imp 2948 89
imp 2949 89
imp 2943 2950
imp 2951 89
imp 2952 89
imp 2937 2953
imp 2954 89
imp 2955 89
imp 232 2956
imp 2957 89
imp 2958 89
all 2959
imp 2960 89
imp 2961 89
all 2962
imp 2963 89
= 128 576
imp 2965 89
all 2966
imp 2967 89
= 915 576
imp 2969 89
imp 914 2970
imp 2971 89
imp 2972 89
all 2973
imp 2974 89
imp 550 2975
imp 2976 89
imp 910 2977
imp 2978 89
= 1011 0
imp 2980 191
= 289 1017
imp 2982 89
all 2983
imp 2984 89
= 7 968
imp 2986 89
all 2987
imp 2988 89
* 1017 5
+ 2990 1
* 747 569
+ 17 2992
= 2991 2993
imp 2994 89
imp 2989 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
imp 2985 3000
imp 3001 89
imp 2981 3002
imp 3003 89
imp 3004 1048
imp 2979 3005
imp 2968 3006
imp 2964 3007
imp 2914 3008
imp 2881 3009
all 3010
all 3011
all 3012
all 3013
all 3014
all 3015
all 3016
all 3017
imp 3018 89
imp 2142 3019
imp 3020 89
imp 3021 89
imp 1839 3022
imp 3023 89
imp 3024 89
imp 2877 3025
imp 3026 89
imp 3027 89
imp 2707 3028
imp 3029 89
imp 3030 89
imp 1227 3031
imp 3032 89
hyp
mp 893 3034 3034
mp 1227 3034 3034
mp 2707 3034 3034
mp 2877 3034 3034
mp 1839 3034 3034
mp 2142 3034 3034
mp 3018 3040 3034
intro 3041
mp 3021 3039 3042
intro 3043
mp 3024 3038 3044
intro 3045
mp 3027 3037 3046
intro 3047
mp 3030 3036 3048
intro 3049
mp 3033 3035 3050
intro 3051
intro 3052
* 1017 252
+ 3054 1
= 3055 2993
imp 3056 89
all 3057
imp 3058 89
imp 1048 3059
imp 3059 1048
imp 3061 89
imp 3060 3062
= 289 968
imp 3064 89
all 3065
imp 3066 89
= 1017 0
imp 3068 909
= 7 1524
imp 3070 89
all 3071
imp 3072 89
* 968 17
+ 3074 1
* 780 576
+ 112 3076
= 3075 3077
imp 3078 89
imp 3073 3079
imp 3080 89
imp 3081 89
all 3082
imp 3083 89
imp 3067 3084
imp 3085 89
imp 3069 3086
imp 3087 89
+ 2018 1
= 3089 3077
imp 3090 89
all 3091
imp 3092 89
imp 204 3093
imp 3093 204
imp 3095 89
imp 3094 3096
imp 3097 89
imp 3088 3098
imp 3067 3099
= 289 1524
imp 3101 89
all 3102
imp 3103 89
= 968 0
imp 3105 909
= 7 943
imp 3107 89
all 3108
imp 3109 89
* 1524 17
+ 3111 1
* 1523 747
+ 127 3113
= 3112 3114
imp 3115 89
imp 3110 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
imp 3104 3121
imp 3122 89
imp 3106 3123
imp 3124 89
+ 2938 1
= 3126 3114
imp 3127 89
all 3128
imp 3129 89
imp 204 3130
imp 3130 204
imp 3132 89
imp 3131 3133
imp 3134 89
imp 3125 3135
imp 3104 3136
all 3137
* 942 780
+ 252 3139
= 915 3140
imp 3141 89
imp 914 3142
imp 3143 89
imp 3144 89
all 3145
imp 3146 89
imp 550 3147
imp 3148 89
imp 910 3149
imp 3150 89
= 1507 3140
imp 3152 89
all 3153
imp 3154 89
imp 204 3155
imp 3155 204
imp 3157 89
imp 3156 3158
imp 3159 89
imp 3151 3160
imp 550 3161
all 3162
all 3163
+ 5 2071
spec 1521 3165 3034
spec 3164 1011 3166
spec 3138 1 3167
spec 3100 127 3168
spec 293 576 3034
mp 2985 3169 3170
mp 3004 3171 3034
mp 3061 3034 3034
intro 3173
intro 3174
mp 3063 3172 3175
intro 3176
dne 3177
s 2993
+ 3179 1
= 3180 3054
imp 3181 89
all 3182
imp 3183 89
* 2992 112
+ 576 3185
s 3186
+ 3187 1
= 3188 3186
imp 3189 89
all 3190
imp 3191 89
* 2071 17
+ 569 3193
spec 181 3194 3034
* 3054 112
+ 3196 1
= 3197 3186
imp 3198 89
all 3199
imp 3200 89
= 3188 3196
imp 3202 89
all 3203
imp 3204 89
* 3076 127
+ 747 3206
s 3207
+ 3208 1
* 968 569
* 3210 127
= 3209 3211
imp 3212 89
all 3213
imp 3214 89
+ 3211 1
= 3216 5
imp 3217 89
all 3218
imp 3219 89
= 3209 5
imp 3221 89
all 3222
imp 3223 89
imp 3220 3224
imp 3215 3225
* 3113 252
+ 780 3227
s 3228
+ 3229 1
= 3230 17
imp 3231 89
all 3232
imp 3233 89
= 3230 5
imp 3235 89
all 3236
imp 3237 89
imp 108 3238
imp 3234 3239
all 3240
* 1011 127
* 3242 17
s 3194
spec 125 3244 3034
spec 3241 3243 3245
spec 3226 3194 3246
* 112 3179
+ 3248 1
= 3249 3196
imp 3250 89
all 3251
imp 3252 89
= 3188 3248
imp 3254 89
all 3255
imp 3256 89
s 3077
* 127 3258
= 3209 3259
imp 3260 89
all 3261
imp 3262 89
+ 3259 1
= 3264 5
imp 3265 89
all 3266
imp 3267 89
imp 3268 3224
imp 3263 3269
s 3165
* 17 3271
spec 3241 3272 3245
spec 3270 3243 3273
= 3188 3187
imp 3275 89
all 3276
imp 3277 89
= 3209 3208
imp 3279 89
all 3280
imp 3281 89
imp 3224 3224
imp 3282 3283
spec 3241 3244 3245
spec 3284 3272 3285
= 3244 3244
= 3187 1
imp 3288 3224
spec 110 3244 3034
spec 3289 3244 3290
refl 3244
law 3292
mp 3287 3291 3293
mp 3278 3286 3294
* 112 168
+ 3296 3185
+ 3297 1
= 3298 3248
imp 3299 89
all 3300
imp 3301 89
= 3188 3297
imp 3303 89
all 3304
imp 3305 89
* 127 356
+ 3307 3206
= 3209 3308
imp 3309 89
all 3310
imp 3311 89
+ 3308 1
= 3313 5
imp 3314 89
all 3315
imp 3316 89
imp 3317 3224
imp 3312 3318
+ 1497 3193
spec 3241 3320 3245
spec 3319 3272 3321
+ 3185 1
= 3323 3185
imp 3324 89
all 3325
imp 3326 89
= 2195 3296
imp 3328 89
all 3329
imp 3330 89
= 2456 3307
imp 3332 89
all 3333
imp 3334 89
+ 3206 1
= 3336 5
imp 3337 89
all 3338
imp 3339 89
+ 3307 5
= 3209 3341
imp 3342 89
all 3343
imp 3344 89
imp 3340 3345
imp 3335 3346
+ 968 1
* 252 618
= 3348 3349
imp 3350 89
all 3351
imp 3352 89
+ 780 17
s 3354
+ 3355 1
+ 3349 5
= 3356 3357
imp 3358 89
all 3359
imp 3360 89
imp 108 3361
imp 3353 3362
all 3363
+ 1524 1
= 3365 112
imp 3366 89
all 3367
imp 3368 89
+ 1523 17
s 3370
+ 3371 1
= 3372 135
imp 3373 89
all 3374
imp 3375 89
imp 108 3376
imp 3369 3377
all 3378
all 3379
spec 1495 569 3034
spec 3380 1497 3381
spec 3364 3193 3382
spec 3347 3193 3383
imp 2045 191
= 1444 747
imp 3386 89
imp 1041 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
imp 417 3392
imp 3393 89
imp 3385 3394
imp 3395 89
* 127 6
= 2456 3397
imp 3398 89
all 3399
imp 3400 89
imp 3396 3401
imp 417 3402
= 894 780
imp 3404 89
imp 480 3405
imp 3406 89
imp 3407 89
all 3408
imp 3409 89
imp 298 3410
imp 3411 89
imp 932 3412
imp 3413 89
= 3348 1497
imp 3415 89
all 3416
imp 3417 89
imp 3414 3418
imp 298 3419
all 3420
spec 1505 569 3034
spec 3421 17 3422
spec 3403 5 3423
= 169 1170
imp 3425 89
all 3426
imp 3427 89
* 5 942
s 3429
+ 3430 1
= 3431 258
imp 3432 89
all 3433
imp 3434 89
+ 263 3429
= 127 3436
imp 3437 89
all 3438
imp 3439 89
imp 3440 89
imp 3435 3441
imp 3442 89
imp 251 3443
imp 3428 3444
all 3445
all 3446
* 943 5
s 3448
= 722 3449
imp 3450 89
all 3451
imp 3452 89
* 1 3449
+ 3454 112
= 17 3455
imp 3456 89
all 3457
imp 3458 89
imp 3459 89
imp 3453 3460
imp 3461 89
imp 3462 89
imp 3447 3463
imp 3464 89
imp 3465 89
imp 232 3466
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
imp 3474 302
* 5 1163
s 3476
+ 3477 1
= 3478 258
imp 3479 89
all 3480
imp 3481 89
+ 263 3476
= 127 3483
imp 3484 89
all 3485
imp 3486 89
imp 3487 89
imp 3482 3488
imp 3489 89
imp 251 3490
imp 740 3491
all 3492
all 3493
imp 3494 834
imp 3495 89
imp 3496 89
imp 232 3497
imp 3498 89
imp 3499 89
all 3500
imp 3501 89
imp 3502 89
all 3503
imp 3504 89
imp 3505 302
all 3506
spec 1765 252 3034
mp 2881 3508 3034
spec 3507 576 3509
spec 3475 17 3510
mp 2964 3511 3034
mp 550 3424 3512
mp 2979 3513 3034
mp 3331 3384 3514
spec 92 3193 3034
mp 3327 3515 3516
mp 3306 3322 3517
= 3320 3272
= 3297 1
imp 3520 3317
spec 110 3320 3034
spec 3521 3272 3522
* 5 17
* 252 576
* 17 3525
+ 17 3526
+ 3524 3527
= 1 3248
= 3248 1
+ 5 3525
+ 51 3531
* 17 3532
* 569 747
+ 17 3534
+ 51 3535
* 112 3536
= 3537 1
+ 3524 3526
+ 17 3539
* 17 112
+ 3541 1
+ 112 3542
+ 3541 113
= 3543 3544
+ 127 8
+ 5 128
= 3546 3547
all 3548
spec 34 17 3034
spec 3549 3524 3550
spec 3545 3526 3551
* 17 51
* 17 3531
+ 3553 3554
* 112 51
* 112 3535
+ 3556 3557
= 3558 1
+ 17 3554
+ 112 3557
= 3561 113
= 3557 1
+ 69 3526
* 112 3534
+ 406 3565
+ 1 3565
= 3566 3567
= 311 1306
spec 66 17 3034
spec 3569 5 3570
refl 3564
law 3572
subst 3568 69 3524 3571 3573
* 112 25
+ 406 311
= 3575 3576
* 127 8
* 127 1
+ 1443 3579
= 3578 3580
all 3581
spec 74 17 3034
spec 3582 5 3583
spec 3577 3525 3584
subst 3563 3564 3539 3574 3585
refl 3560
law 3587
subst 3562 3554 3539 3586 3588
+ 1 3557
= 3558 3590
spec 53 17 3034
refl 3555
law 3593
subst 3591 3553 17 3592 3594
subst 3559 3560 3540 3589 3595
* 112 289
+ 3556 311
= 3597 3598
spec 3582 51 3583
spec 3599 3531 3600
subst 3538 3555 3540 3596 3601
subst 3538 3540 3528 3552 3602
= 3248 311
= 3179 1
+ 3531 51
+ 3535 51
= 3607 1
+ 51 3525
+ 5 3609
+ 17 289
+ 51 25
= 3611 3612
+ 112 8
+ 5 113
= 3614 3615
all 3616
spec 34 5 3034
spec 3617 51 3618
spec 3613 3525 3619
+ 3525 51
+ 5 3621
+ 3534 51
+ 17 3623
= 3624 25
+ 3534 1
+ 1 3534
= 3626 3627
spec 15 3525 3034
spec 3628 51 3629
refl 3622
law 3631
subst 3625 3621 3609 3630 3632
+ 3535 1
+ 17 3626
= 3634 3635
= 159 3614
all 3637
spec 23 5 3034
spec 3638 3525 3639
spec 3636 51 3640
subst 3608 3622 3610 3633 3641
subst 3608 3610 3532 3620 3642
s 3531
= 1 3607
+ 3531 0
s 3646
+ 3535 0
s 3648
= 3649 193
add0 3531
law 3651
refl 3647
law 3653
subst 3650 3646 3531 3652 3654
addS 3531 0
law 3656
subst 3608 3647 3644 3655 3657
refl 3606
law 3659
subst 3645 3606 3644 3658 3660
= 3179 193
= 2993 25
* 747 1
* 1 747
= 3664 3665
spec 66 576 3034
spec 3666 252 3667
refl 3165
law 3669
subst 3663 2071 3525 3668 3670
refl 3271
law 3672
subst 3662 3165 3531 3671 3673
subst 3605 3644 3606 3661 3674
subst 3605 3606 3532 3643 3675
refl 3272
law 3677
subst 3604 3271 3532 3676 3678
subst 3530 3533 3528 3603 3679
subst 3529 3272 3528 3680 3678
+ 3524 17
+ 3682 3526
+ 3541 112
+ 3684 1
= 3685 3544
+ 1992 5
+ 3687 1
+ 1992 8
= 3688 3689
all 3690
spec 23 3524 3034
spec 3691 17 3692
spec 3686 3526 3693
+ 3682 3193
+ 3684 3185
= 3696 3685
= 3185 1
* 3525 17
* 3534 112
= 3700 1
* 17 576
* 252 3702
* 112 747
* 569 3704
= 3705 1
* 17 252
* 3707 576
* 112 569
* 3709 1
* 569 1
* 112 3711
= 3710 3712
* 1443 1
* 127 59
= 3714 3715
all 3716
spec 86 17 3034
spec 3717 252 3718
spec 3713 576 3719
* 252 17
* 3721 576
* 569 112
* 3723 747
= 3724 3665
* 1 569
= 3711 3726
spec 66 252 3034
spec 3727 17 3728
refl 3722
law 3730
subst 3725 3721 3707 3729 3731
= 1 3724
* 3723 1
* 569 311
= 3734 3735
* 576 5
* 3737 1
* 576 59
= 3738 3739
all 3740
spec 86 252 3034
spec 3741 17 3742
spec 3736 576 3743
subst 3733 3722 3703 3744 3731
subst 3706 3722 3708 3732 3745
subst 3706 3708 3526 3720 3746
* 576 17
* 252 3748
* 747 112
* 569 3750
= 3751 3711
spec 3666 17 3667
refl 3749
law 3754
subst 3752 3748 3702 3753 3755
* 3534 1
* 569 3664
= 3757 3758
spec 3741 576 3742
spec 3759 17 3760
subst 3701 3749 3703 3756 3761
subst 3701 3703 3526 3747 3762
= 3185 1306
refl 3193
law 3765
subst 3764 2071 3525 3668 3766
subst 3698 3699 3526 3763 3767
refl 3695
law 3769
subst 3697 3193 3526 3768 3770
+ 1 3185
= 3297 3772
= 3296 1
+ 51 5
* 17 3775
+ 51 17
* 112 3777
= 3778 1
+ 17 3524
+ 1 112
= 113 3781
spec 15 17 3034
spec 3782 3524 3783
+ 3553 69
+ 3556 406
= 3786 1
+ 17 69
+ 112 406
= 3789 113
refl 3788
law 3791
subst 3790 69 3524 3571 3792
+ 1 406
= 3786 3794
refl 3785
law 3796
subst 3795 3553 17 3592 3797
subst 3787 3788 3780 3793 3798
spec 3599 5 3600
subst 3779 3785 3780 3799 3800
subst 3779 3780 3682 3784 3801
= 3296 311
= 168 1
+ 5 51
= 25 42
spec 15 5 3034
spec 3806 51 3807
+ 17 51
= 1 3809
= 3809 1
+ 5 0
s 3812
+ 17 0
s 3814
= 3815 193
add0 5
law 3817
refl 3813
law 3819
subst 3816 3812 5 3818 3820
addS 5 0
law 3822
subst 3811 3813 6 3821 3823
refl 3805
law 3825
subst 3810 3805 6 3824 3826
subst 3804 3805 3775 3808 3827
refl 1497
law 3829
subst 3803 6 3775 3828 3830
subst 3774 3776 3682 3802 3831
refl 3320
law 3833
subst 3773 1497 3682 3832 3834
subst 3520 3695 3683 3771 3835
subst 3520 3683 3528 3694 3836
subst 3520 3528 3272 3681 3837
mp 3519 3523 3838
mp 3302 3518 3839
mp 3257 3295 3840
mp 3257 3274 3841
= 3249 3248
imp 3843 89
all 3844
imp 3845 89
= 3264 3259
imp 3847 89
all 3848
imp 3849 89
imp 3268 3268
imp 3850 3851
s 3114
* 252 3853
+ 3854 1
= 3855 17
imp 3856 89
all 3857
imp 3858 89
= 3855 5
imp 3860 89
all 3861
imp 3862 89
imp 108 3863
imp 3859 3864
all 3865
spec 125 3272 3034
spec 3866 3272 3867
spec 3852 3243 3868
= 3272 3272
imp 3530 3268
spec 110 3272 3034
spec 3871 3272 3872
mp 3870 3873 3678
mp 3846 3869 3874
* 112 3054
+ 3876 1
= 3877 3196
imp 3878 89
all 3879
imp 3880 89
= 3249 3876
imp 3882 89
all 3883
imp 3884 89
* 127 3210
= 3264 3886
imp 3887 89
all 3888
imp 3889 89
+ 3886 1
= 3891 5
imp 3892 89
all 3893
imp 3894 89
imp 3895 3268
imp 3890 3896
* 17 3242
spec 3866 3898 3867
spec 3897 3243 3899
= 113 112
imp 3901 89
all 3902
imp 3903 89
= 128 127
imp 3905 89
all 3906
imp 3907 89
+ 3258 1
= 3909 5
imp 3910 89
all 3911
imp 3912 89
= 3264 1443
imp 3914 89
all 3915
imp 3916 89
imp 3913 3917
imp 3908 3918
= 1044 252
imp 3920 89
all 3921
imp 3922 89
+ 3721 1
* 252 5
= 3924 3925
imp 3926 89
all 3927
imp 3928 89
imp 108 3929
imp 3923 3930
all 3931
+ 569 1
= 3933 112
imp 3934 89
all 3935
imp 3936 89
* 569 17
+ 3938 1
= 3939 148
imp 3940 89
all 3941
imp 3942 89
imp 108 3943
imp 3937 3944
all 3945
all 3946
spec 157 17 3034
spec 3947 17 3948
spec 3932 3271 3949
spec 3919 3242 3950
spec 92 17 3034
mp 3904 3951 3952
mp 3184 3953 3034
mp 3885 3900 3954
= 3898 3243
= 3876 1
imp 3957 3895
spec 110 3898 3034
spec 3958 3243 3959
* 17 127
* 127 576
* 17 3962
+ 3961 3963
= 1 3196
= 3196 1
+ 127 3962
* 3967 17
* 252 747
+ 252 3969
* 3970 112
= 3971 1
* 3962 17
+ 146 3973
* 3969 112
+ 2738 3975
= 3976 1
+ 3961 3973
+ 854 3975
+ 854 1
= 3979 3980
= 3975 1
* 127 3702
* 252 3704
= 3984 1
* 3961 576
* 854 1
* 252 1
* 112 3988
= 3987 3989
spec 3717 127 3718
spec 3990 576 3991
* 146 576
* 2738 747
= 3994 3665
* 1 252
= 3988 3996
spec 66 127 3034
spec 3997 17 3998
refl 3993
law 4000
subst 3995 146 3961 3999 4001
= 1 3994
* 2738 1
* 252 311
= 4004 4005
* 569 5
* 4007 1
* 569 59
= 4008 4009
all 4010
spec 86 127 3034
spec 4011 17 4012
spec 4006 576 4013
subst 4003 3993 3983 4014 4001
subst 3985 3993 3986 4002 4015
subst 3985 3986 3963 3992 4016
* 127 3748
* 252 3750
= 4019 3988
refl 4018
law 4021
subst 4020 3748 3702 3753 4022
* 3969 1
* 252 3664
= 4024 4025
spec 4011 576 4012
spec 4026 17 4027
subst 3982 4018 3983 4023 4028
subst 3982 3983 3963 4017 4029
refl 3978
law 4031
subst 3981 3973 3963 4030 4032
+ 1 3975
= 3976 4034
refl 3974
law 4036
subst 4035 146 3961 3999 4037
subst 3977 3978 3964 4033 4038
* 3970 1
+ 3988 4024
= 4040 4041
+ 569 5
* 4043 1
+ 3711 59
= 4044 4045
all 4046
spec 80 127 3034
spec 4047 3962 4048
spec 4042 17 4049
subst 3972 3974 3964 4039 4050
= 3196 1306
= 3054 1
+ 51 576
* 4054 127
+ 51 747
* 4056 252
= 4057 1
* 51 127
* 576 127
+ 4059 4060
* 51 252
* 747 252
+ 4062 4063
= 4064 1
+ 127 4060
+ 252 4063
= 4067 1044
spec 3666 127 3667
refl 4066
law 4070
subst 4068 4060 3962 4069 4071
+ 1 4063
= 4064 4073
spec 56 127 3034
refl 4061
law 4076
subst 4074 4059 127 4075 4077
subst 4065 4066 3967 4072 4078
* 4056 1
+ 55 3664
= 4080 4081
* 3775 1
+ 55 59
= 4083 4084
all 4085
spec 80 51 3034
spec 4086 576 4087
spec 4082 127 4088
subst 4058 4061 3967 4079 4089
= 3054 3996
= 1017 1
+ 576 51
+ 747 1
+ 1 747
= 4094 4095
spec 15 576 3034
spec 4096 51 4097
+ 747 51
= 1 4099
= 4099 1
+ 576 0
s 4102
+ 747 0
s 4104
= 4105 193
add0 576
law 4107
refl 4103
law 4109
subst 4106 4102 576 4108 4110
addS 576 0
law 4112
subst 4101 4103 1011 4111 4113
refl 4093
law 4115
subst 4100 4093 1011 4114 4116
subst 4092 4093 4054 4098 4117
refl 3242
law 4119
subst 4091 1011 4054 4118 4120
subst 4053 4055 3967 4090 4121
refl 3243
law 4123
subst 4052 3242 3967 4122 4124
subst 3966 3968 3964 4051 4125
subst 3965 3243 3964 4126 4124
* 17 3967
* 112 1044
+ 854 311
= 4129 4130
spec 3582 127 3583
spec 4131 3962 4132
= 3876 311
refl 3898
law 4135
subst 4134 3242 3967 4122 4136
subst 3957 4128 3964 4133 4137
subst 3957 3964 3243 4127 4138
mp 3956 3960 4139
mp 3881 3955 4140
mp 3253 3875 4141
mp 3253 3842 4142
mp 3205 3247 4143
+ 127 3185
+ 4145 1
= 4146 3186
imp 4147 89
all 4148
imp 4149 89
= 3197 4145
imp 4151 89
all 4152
imp 4153 89
+ 252 3206
= 3216 4155
imp 4156 89
all 4157
imp 4158 89
+ 4155 1
= 4160 5
imp 4161 89
all 4162
imp 4163 89
imp 4164 3220
imp 4159 4165
* 1524 576
* 4167 252
+ 4168 1
= 4169 17
imp 4170 89
all 4171
imp 4172 89
= 4169 5
imp 4174 89
all 4175
imp 4176 89
imp 108 4177
imp 4173 4178
all 4179
+ 112 3193
spec 125 3243 3034
spec 4180 4181 4182
spec 4166 3194 4183
= 169 1171
imp 4185 89
all 4186
imp 4187 89
imp 4188 2934
all 4189
all 4190
* 1160 5
s 4192
= 2195 4193
imp 4194 89
all 4195
imp 4196 89
* 1 4193
+ 4198 576
= 17 4199
imp 4200 89
all 4201
imp 4202 89
imp 4203 89
imp 4197 4204
imp 4205 89
imp 4206 89
imp 4191 4207
imp 4208 89
imp 4209 89
imp 232 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
* 3210 5
+ 4219 1
* 3076 5
+ 252 4221
= 4220 4222
imp 4223 89
all 4224
imp 4225 89
imp 3474 4226
imp 4218 4227
imp 2255 3444
all 4229
all 4230
= 619 2259
imp 4232 89
all 4233
imp 4234 89
+ 2264 127
= 17 4236
imp 4237 89
all 4238
imp 4239 89
imp 4240 89
imp 4235 4241
imp 4242 89
imp 4243 89
imp 4231 4244
imp 4245 89
imp 4246 89
imp 232 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
= 169 1119
imp 4256 89
all 4257
imp 4258 89
imp 4259 3491
all 4260
all 4261
* 1164 5
s 4263
= 722 4264
imp 4265 89
all 4266
imp 4267 89
* 1 4264
+ 4269 112
= 17 4270
imp 4271 89
all 4272
imp 4273 89
imp 4274 89
imp 4268 4275
imp 4276 89
imp 4277 89
imp 4262 4278
imp 4279 89
imp 4280 89
imp 232 4281
imp 4282 89
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
all 4287
imp 4288 89
* 4167 5
+ 4290 1
* 3113 5
+ 17 4292
= 4291 4293
imp 4294 89
all 4295
imp 4296 89
imp 4289 4297
imp 4255 4298
all 4299
imp 1774 3491
all 4301
all 4302
imp 4303 1793
imp 4304 89
imp 4305 89
imp 232 4306
imp 4307 89
imp 4308 89
all 4309
imp 4310 89
imp 4311 89
all 4312
imp 4313 89
* 5 1170
s 4315
+ 4316 1
= 4317 258
imp 4318 89
all 4319
imp 4320 89
+ 263 4315
= 127 4322
imp 4323 89
all 4324
imp 4325 89
imp 4326 89
imp 4321 4327
imp 4328 89
imp 251 4329
imp 1259 4330
all 4331
all 4332
imp 4333 1294
imp 4334 89
imp 4335 89
imp 232 4336
imp 4337 89
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
* 356 747
* 4345 5
+ 4346 1
* 112 780
* 4348 5
+ 17 4349
= 4347 4350
imp 4351 89
all 4352
imp 4353 89
imp 4344 4354
imp 4314 4355
all 4356
all 4357
imp 1774 4330
all 4359
all 4360
imp 4361 1793
imp 4362 89
imp 4363 89
imp 232 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
* 356 780
* 4373 5
+ 4374 1
= 4375 1994
imp 4376 89
all 4377
imp 4378 89
imp 1305 4379
imp 4372 4380
all 4381
all 4382
all 4383
spec 2004 127 3034
spec 4384 252 4385
spec 4358 576 4386
spec 4300 112 4387
spec 4228 17 4388
mp 2914 4389 3034
mp 2964 4390 3034
mp 4154 4184 4391
= 1044 747
imp 4393 89
all 4394
imp 4395 89
+ 747 5
= 4160 4397
imp 4398 89
all 4399
imp 4400 89
imp 3340 4401
imp 4396 4402
= 3933 780
imp 4404 89
all 4405
imp 4406 89
+ 569 17
+ 4408 1
+ 780 5
= 4409 4410
imp 4411 89
all 4412
imp 4413 89
imp 108 4414
imp 4407 4415
all 4416
+ 576 1
= 4418 112
imp 4419 89
all 4420
imp 4421 89
+ 576 17
+ 4423 1
= 4424 135
imp 4425 89
all 4426
imp 4427 89
imp 108 4428
imp 4422 4429
all 4430
all 4431
spec 144 112 3034
spec 4432 569 4433
spec 4417 3193 4434
spec 4403 3193 4435
mp 2968 4436 3034
mp 3327 4437 3516
mp 4150 4392 4438
mp 3201 4144 4439
mp 3192 3195 4440
intro 4441
dne 4442
intro 4443
imp 3059 89
+ 3210 1
= 4446 5
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
= 7 3210
imp 4452 89
all 4453
imp 4454 89
imp 4451 4455
spec 616 3242 3034
spec 4456 3165 4457
mp 4445 4458 3034
mp 3184 4444 4459
intro 4460
dne 4461
mp 3059 3178 4462
intro 4463
intro 4464
intro 4465
intro 4466
intro 4467
intro 4468
gen 4469
gen 4470
gen 4471
gen 4472
gen 4473
gen 4474
gen 4475
gen 4476
mp 3018 3053 4477
intro 4478
= 169 168
imp 4480 89
all 4481
imp 4482 89
= 722 356
imp 4484 89
all 4485
imp 4486 89
= 722 5
imp 4488 89
all 4489
imp 4490 89
imp 4491 4491
imp 4487 4492
= 619 17
imp 4494 89
all 4495
imp 4496 89
imp 108 1923
imp 4497 4498
all 4499
spec 125 6 3034
spec 4500 6 4501
spec 4493 1 4502
spec 92 6 3034
mp 4483 4503 4504
imp 1947 2099
all 4506
all 4507
+ 857 1
= 4509 1952
imp 4510 89
all 4511
imp 4512 89
+ 1957 618
= 17 4514
imp 4515 89
all 4516
imp 4517 89
imp 4518 89
imp 4513 4519
imp 4520 89
imp 4521 89
imp 4508 4522
imp 4523 89
imp 4524 89
imp 232 4525
imp 4526 89
imp 4527 89
all 4528
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
= 289 1094
imp 4534 89
all 4535
imp 4536 89
= 289 168
imp 4538 89
all 4539
imp 4540 89
= 289 356
imp 4542 89
all 4543
imp 4544 89
= 289 857
imp 4546 89
all 4547
imp 4548 89
imp 1947 1888
all 4550
all 4551
+ 1570 1
= 4553 1952
imp 4554 89
all 4555
imp 4556 89
+ 1957 620
= 17 4558
imp 4559 89
all 4560
imp 4561 89
imp 4562 89
imp 4557 4563
imp 4564 89
imp 4565 89
imp 4552 4566
imp 4567 89
imp 4568 89
imp 232 4569
imp 4570 89
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
= 169 1018
imp 4578 89
all 4579
imp 4580 89
imp 4581 1888
all 4582
all 4583
s 1008
* 4585 5
s 4586
= 722 4587
imp 4588 89
all 4589
imp 4590 89
* 1 4587
+ 4592 112
= 17 4593
imp 4594 89
all 4595
imp 4596 89
imp 4597 89
imp 4591 4598
imp 4599 89
imp 4600 89
imp 4584 4601
imp 4602 89
imp 4603 89
imp 232 4604
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
imp 4609 89
all 4610
imp 4611 89
imp 4612 4491
imp 4577 4613
imp 4549 4614
imp 4545 4615
= 289 618
imp 4617 89
all 4618
imp 4619 89
= 289 1570
imp 4621 89
all 4622
imp 4623 89
* 5 1017
s 4625
+ 4626 1
= 4627 258
imp 4628 89
all 4629
imp 4630 89
+ 263 4625
= 127 4632
imp 4633 89
all 4634
imp 4635 89
imp 4636 89
imp 4631 4637
imp 4638 89
imp 251 4639
imp 1947 4640
all 4641
all 4642
= 619 1952
imp 4644 89
all 4645
imp 4646 89
+ 1957 127
= 17 4648
imp 4649 89
all 4650
imp 4651 89
imp 4652 89
imp 4647 4653
imp 4654 89
imp 4655 89
imp 4643 4656
imp 4657 89
imp 4658 89
imp 232 4659
imp 4660 89
imp 4661 89
all 4662
imp 4663 89
imp 4664 89
all 4665
imp 4666 89
= 169 969
imp 4668 89
all 4669
imp 4670 89
imp 4671 4640
all 4672
all 4673
s 1012
* 4675 5
s 4676
= 722 4677
imp 4678 89
all 4679
imp 4680 89
* 1 4677
+ 4682 112
= 17 4683
imp 4684 89
all 4685
imp 4686 89
imp 4687 89
imp 4681 4688
imp 4689 89
imp 4690 89
imp 4674 4691
imp 4692 89
imp 4693 89
imp 232 4694
imp 4695 89
imp 4696 89
all 4697
imp 4698 89
imp 4699 89
all 4700
imp 4701 89
imp 4702 108
imp 4667 4703
imp 4624 4704
imp 4620 4705
all 4706
= 289 620
imp 4708 89
all 4709
imp 4710 89
imp 1947 2162
all 4712
all 4713
imp 4714 4656
imp 4715 89
imp 4716 89
imp 232 4717
imp 4718 89
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
imp 1259 2162
all 4726
all 4727
imp 4728 1294
imp 4729 89
imp 4730 89
imp 232 4731
imp 4732 89
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
all 4737
imp 4738 89
imp 4739 108
imp 4725 4740
imp 550 4741
imp 4711 4742
all 4743
all 4744
= 289 846
imp 4746 89
all 4747
imp 4748 89
imp 2780 2424
all 4750
all 4751
imp 4752 2799
imp 4753 89
imp 4754 89
imp 232 4755
imp 4756 89
imp 4757 89
all 4758
imp 4759 89
imp 4760 89
all 4761
imp 4762 89
imp 1259 2424
all 4764
all 4765
imp 4766 1294
imp 4767 89
imp 4768 89
imp 232 4769
imp 4770 89
imp 4771 89
all 4772
imp 4773 89
imp 4774 89
all 4775
imp 4776 89
imp 4777 108
imp 4763 4778
imp 132 4779
imp 4749 4780
all 4781
all 4782
all 4783
spec 2837 6 3034
spec 4784 51 4785
spec 4745 256 4786
spec 4707 6 4787
spec 4616 1 4788
spec 293 5 3034
mp 4541 4789 4790
= 2 356
imp 4792 89
all 4793
imp 4794 89
imp 97 293
spec 175 0 3034
spec 4796 168 4797
spec 97 168 3034
mp 4795 4798 4799
mp 4537 4791 4800
spec 1977 6 3034
mp 4533 4801 4802
mp 2873 4803 3034
mp 186 4505 4804
intro 4805
gen 4806
gen 4807
gen 4808
mp 2877 4479 4809
intro 4810
= 311 5
imp 4812 89
all 4813
imp 4814 89
imp 192 121
imp 4815 4816
spec 2714 5 3034
spec 4817 1 4818
= 1044 127
imp 4820 89
all 4821
imp 4822 89
= 169 780
imp 4824 89
all 4825
imp 4826 89
imp 4827 2934
all 4828
all 4829
* 1011 5
s 4831
= 967 4832
imp 4833 89
all 4834
imp 4835 89
* 1 4832
+ 4837 252
= 17 4838
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
imp 4836 4843
imp 4844 89
imp 4845 89
imp 4830 4846
imp 4847 89
imp 4848 89
imp 232 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
imp 2780 2934
all 4858
all 4859
= 722 2785
imp 4861 89
all 4862
imp 4863 89
+ 2790 112
= 17 4865
imp 4866 89
all 4867
imp 4868 89
imp 4869 89
imp 4864 4870
imp 4871 89
imp 4872 89
imp 4860 4873
imp 4874 89
imp 4875 89
imp 232 4876
imp 4877 89
imp 4878 89
all 4879
imp 4880 89
imp 4881 89
all 4882
imp 4883 89
imp 4884 4815
imp 4857 4885
imp 4823 4886
= 3933 252
imp 4888 89
all 4889
imp 4890 89
= 169 1523
imp 4892 89
all 4893
imp 4894 89
imp 4895 3444
all 4896
all 4897
s 2990
= 619 4899
imp 4900 89
all 4901
imp 4902 89
* 1 4899
+ 4904 127
= 17 4905
imp 4906 89
all 4907
imp 4908 89
imp 4909 89
imp 4903 4910
imp 4911 89
imp 4912 89
imp 4898 4913
imp 4914 89
imp 4915 89
imp 232 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
imp 4827 3444
all 4925
all 4926
= 722 4832
imp 4928 89
all 4929
imp 4930 89
+ 4837 112
= 17 4932
imp 4933 89
all 4934
imp 4935 89
imp 4936 89
imp 4931 4937
imp 4938 89
imp 4939 89
imp 4927 4940
imp 4941 89
imp 4942 89
imp 232 4943
imp 4944 89
imp 4945 89
all 4946
imp 4947 89
imp 4948 89
all 4949
imp 4950 89
imp 4951 2711
imp 4924 4952
imp 4891 4953
all 4954
imp 2013 3491
all 4956
all 4957
= 619 2019
imp 4959 89
all 4960
imp 4961 89
+ 2024 127
= 17 4963
imp 4964 89
all 4965
imp 4966 89
imp 4967 89
imp 4962 4968
imp 4969 89
imp 4970 89
imp 4958 4971
imp 4972 89
imp 4973 89
imp 232 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
imp 1259 3491
all 4983
all 4984
imp 4985 1294
imp 4986 89
imp 4987 89
imp 232 4988
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
imp 4993 89
all 4994
imp 4995 89
imp 4996 2711
imp 4982 4997
imp 4422 4998
all 4999
all 5000
imp 2780 4330
all 5002
all 5003
imp 5004 2799
imp 5005 89
imp 5006 89
imp 232 5007
imp 5008 89
imp 5009 89
all 5010
imp 5011 89
imp 5012 89
all 5013
imp 5014 89
imp 4344 2711
imp 5015 5016
imp 132 5017
all 5018
all 5019
all 5020
spec 2828 127 3034
spec 5021 112 5022
spec 5001 17 5023
spec 4955 5 5024
spec 4887 1 5025
mp 132 5026 3034
mp 2810 5027 3034
mp 2821 5028 3034
mp 2711 4819 5029
= 0 1
imp 5031 89
imp 302 5032
spec 189 0 3034
spec 5033 1 5034
imp 4884 302
imp 740 3444
all 5037
all 5038
imp 5039 834
imp 5040 89
imp 5041 89
imp 232 5042
imp 5043 89
imp 5044 89
all 5045
imp 5046 89
imp 5047 89
all 5048
imp 5049 89
imp 5050 302
all 5051
spec 1765 127 3034
mp 2009 5053 3034
spec 5052 17 5054
spec 5036 1 5055
mp 2821 5056 3034
mp 302 5035 5057
= 1 5
refl 1
law 5060
subst 5059 1 0 3034 5061
mp 5031 5058 5062
intro 5063
mp 192 5030 5064
intro 5065
intro 5066
intro 5067
intro 5068
gen 5069
gen 5070
gen 5071
gen 5072
gen 5073
mp 2838 4811 5074
intro 5075
imp 5050 89
all 5077
imp 3505 89
all 5079
imp 5080 89
spec 892 252 3034
spec 5081 1 5082
= 3579 112
imp 5084 89
all 5085
imp 5086 89
= 3988 5
imp 5088 89
all 5089
imp 5090 89
imp 4927 4846
imp 5092 89
imp 5093 89
imp 232 5094
imp 5095 89
imp 5096 89
all 5097
imp 5098 89
imp 5099 89
all 5100
imp 5101 89
s 3723
+ 5103 1
= 5104 4832
imp 5105 89
all 5106
imp 5107 89
+ 4837 3723
= 17 5109
imp 5110 89
all 5111
imp 5112 89
imp 5113 89
imp 5108 5114
imp 5115 89
imp 5116 89
imp 4927 5117
imp 5118 89
imp 5119 89
imp 232 5120
imp 5121 89
imp 5122 89
all 5123
imp 5124 89
imp 5125 89
all 5126
imp 5127 89
imp 4895 3491
all 5129
all 5130
s 4060
+ 5132 1
= 5133 4899
imp 5134 89
all 5135
imp 5136 89
+ 4904 4060
= 17 5138
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
imp 5137 5143
imp 5144 89
imp 5145 89
imp 5131 5146
imp 5147 89
imp 5148 89
imp 232 5149
imp 5150 89
imp 5151 89
all 5152
imp 5153 89
imp 5154 89
all 5155
imp 5156 89
= 722 4899
imp 5158 89
all 5159
imp 5160 89
+ 4904 112
= 17 5162
imp 5163 89
all 5164
imp 5165 89
imp 5166 89
imp 5161 5167
imp 5168 89
imp 5169 89
imp 5131 5170
imp 5171 89
imp 5172 89
imp 232 5173
imp 5174 89
imp 5175 89
all 5176
imp 5177 89
imp 5178 89
all 5179
imp 5180 89
= 1443 1
imp 5181 5182
imp 5157 5183
imp 2013 4330
all 5185
all 5186
imp 5187 4971
imp 5188 89
imp 5189 89
imp 232 5190
imp 5191 89
imp 5192 89
all 5193
imp 5194 89
imp 5195 89
all 5196
imp 5197 89
= 722 2019
imp 5199 89
all 5200
imp 5201 89
+ 2024 112
= 17 5203
imp 5204 89
all 5205
imp 5206 89
imp 5207 89
imp 5202 5208
imp 5209 89
imp 5210 89
imp 5187 5211
imp 5212 89
imp 5213 89
imp 232 5214
imp 5215 89
imp 5216 89
all 5217
imp 5218 89
imp 5219 89
all 5220
imp 5221 89
imp 5222 104
imp 5198 5223
all 5224
* 5 1119
s 5226
+ 5227 1
= 5228 258
imp 5229 89
all 5230
imp 5231 89
+ 263 5226
= 127 5233
imp 5234 89
all 5235
imp 5236 89
imp 5237 89
imp 5232 5238
imp 5239 89
imp 251 5240
imp 1259 5241
all 5242
all 5243
imp 5244 1377
imp 5245 89
imp 5246 89
imp 232 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
imp 5252 89
all 5253
imp 5254 89
imp 5244 1294
imp 5256 89
imp 5257 89
imp 232 5258
imp 5259 89
imp 5260 89
all 5261
imp 5262 89
imp 5263 89
all 5264
imp 5265 89
imp 5266 104
imp 5255 5267
all 5268
all 5269
spec 1393 569 3034
spec 5270 127 5271
spec 5225 311 5272
spec 5184 17 5273
imp 568 3491
all 5275
all 5276
= 5133 1700
imp 5278 89
all 5279
imp 5280 89
+ 1705 4060
= 17 5282
imp 5283 89
all 5284
imp 5285 89
imp 5286 89
imp 5281 5287
imp 5288 89
imp 5289 89
imp 5277 5290
imp 5291 89
imp 5292 89
imp 232 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
all 5299
imp 5300 89
+ 942 576
= 169 5302
imp 5303 89
all 5304
imp 5305 89
imp 5306 3491
all 5307
all 5308
* 576 112
s 5310
+ 5311 1
+ 780 252
s 5313
* 5314 5
s 5315
= 5312 5316
imp 5317 89
all 5318
imp 5319 89
* 1 5316
+ 5321 5310
= 17 5322
imp 5323 89
all 5324
imp 5325 89
imp 5326 89
imp 5320 5327
imp 5328 89
imp 5329 89
imp 5309 5330
imp 5331 89
imp 5332 89
imp 232 5333
imp 5334 89
imp 5335 89
all 5336
imp 5337 89
imp 5338 89
all 5339
imp 5340 89
imp 4996 5341
imp 740 4330
all 5343
all 5344
imp 5345 834
imp 5346 89
imp 5347 89
imp 232 5348
imp 5349 89
imp 5350 89
all 5351
imp 5352 89
imp 5353 89
all 5354
imp 5355 89
+ 1163 569
= 169 5357
imp 5358 89
all 5359
imp 5360 89
imp 5361 4330
all 5362
all 5363
s 3750
+ 5365 1
+ 1523 127
s 5367
* 5368 5
s 5369
= 5366 5370
imp 5371 89
all 5372
imp 5373 89
* 1 5370
+ 5375 3750
= 17 5376
imp 5377 89
all 5378
imp 5379 89
imp 5380 89
imp 5374 5381
imp 5382 89
imp 5383 89
imp 5364 5384
imp 5385 89
imp 5386 89
imp 232 5387
imp 5388 89
imp 5389 89
all 5390
imp 5391 89
imp 5392 89
all 5393
imp 5394 89
imp 5356 5395
all 5396
= 2017 4899
imp 5398 89
all 5399
imp 5400 89
+ 4904 569
= 17 5402
imp 5403 89
all 5404
imp 5405 89
imp 5406 89
imp 5401 5407
imp 5408 89
imp 5409 89
imp 4898 5410
imp 5411 89
imp 5412 89
imp 232 5413
imp 5414 89
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
all 5419
imp 5420 89
imp 4958 5211
imp 5422 89
imp 5423 89
imp 232 5424
imp 5425 89
imp 5426 89
all 5427
imp 5428 89
imp 5429 89
all 5430
imp 5431 89
imp 740 5241
all 5433
all 5434
imp 5435 834
imp 5436 89
imp 5437 89
imp 232 5438
imp 5439 89
imp 5440 89
all 5441
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
+ 1170 569
= 169 5447
imp 5448 89
all 5449
imp 5450 89
imp 5451 5241
all 5452
all 5453
+ 942 127
s 5455
* 5456 5
s 5457
= 2740 5458
imp 5459 89
all 5460
imp 5461 89
* 1 5458
+ 5463 2738
= 17 5464
imp 5465 89
all 5466
imp 5467 89
imp 5468 89
imp 5462 5469
imp 5470 89
imp 5471 89
imp 5454 5472
imp 5473 89
imp 5474 89
imp 232 5475
imp 5476 89
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
all 5481
imp 5482 89
imp 5446 5483
all 5484
all 5485
imp 5432 5486
* 5 2590
s 5488
+ 5489 1
= 5490 258
imp 5491 89
all 5492
imp 5493 89
+ 263 5488
= 127 5495
imp 5496 89
all 5497
imp 5498 89
imp 5499 89
imp 5494 5500
imp 5501 89
imp 251 5502
imp 740 5503
all 5504
all 5505
imp 5506 834
imp 5507 89
imp 5508 89
imp 232 5509
imp 5510 89
imp 5511 89
all 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
imp 2734 5503
all 5518
all 5519
imp 5520 2758
imp 5521 89
imp 5522 89
imp 232 5523
imp 5524 89
imp 5525 89
all 5526
imp 5527 89
imp 5528 89
all 5529
imp 5530 89
imp 5517 5531
all 5532
all 5533
imp 5356 5534
all 5535
spec 2775 569 3034
spec 5536 252 5537
spec 5487 112 5538
mp 5421 5539 3034
spec 5397 5 5540
spec 5342 1 5541
mp 5050 5542 3034
subst 5301 532 127 3034 5543
mp 5128 5274 5544
mp 5102 5545 3034
= 311 311
= 3579 1443
imp 5548 89
spec 5549 1 3034
refl 311
law 5551
mp 5547 5550 5552
intro 5553
subst 5091 311 17 5546 5554
mp 5087 3034 5555
intro 5556
gen 5557
mp 5078 5083 5558
intro 5559
dne 5560
mp 315 3034 5561
intro 5562
gen 5563
mp 131 3034 5564
intro 5565
dne 5566
intro 5567
intro 5568
intro 5569
gen 5570
gen 5571
gen 5572
gen 5573
gen 5574
mp 2829 5076 5575
intro 5576
imp 850 963
all 5578
all 5579
imp 5580 1244
imp 5581 89
imp 5582 89
imp 232 5583
imp 5584 89
imp 5585 89
all 5586
imp 5587 89
imp 5588 89
all 5589
imp 5590 89
+ 747 846
= 169 5592
imp 5593 89
all 5594
imp 5595 89
imp 5596 963
all 5597
all 5598
+ 569 618
s 5600
* 5601 5
s 5602
= 2740 5603
imp 5604 89
all 5605
imp 5606 89
* 1 5603
+ 5608 2738
= 17 5609
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
imp 5607 5614
imp 5615 89
imp 5616 89
imp 5599 5617
imp 5618 89
imp 5619 89
imp 232 5620
imp 5621 89
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
imp 5591 5628
all 5629
imp 2771 5630
all 5631
imp 236 1275
all 5633
all 5634
imp 5635 1349
imp 5636 89
imp 5637 89
imp 232 5638
imp 5639 89
imp 5640 89
all 5641
imp 5642 89
imp 5643 89
all 5644
imp 5645 89
= 169 4102
imp 5647 89
all 5648
imp 5649 89
imp 5650 1275
all 5651
all 5652
s 1437
+ 5654 1
+ 252 0
s 5656
* 5657 5
s 5658
= 5655 5659
imp 5660 89
all 5661
imp 5662 89
* 1 5659
+ 5664 1437
= 17 5665
imp 5666 89
all 5667
imp 5668 89
imp 5669 89
imp 5663 5670
imp 5671 89
imp 5672 89
imp 5653 5673
imp 5674 89
imp 5675 89
imp 232 5676
imp 5677 89
imp 5678 89
all 5679
imp 5680 89
imp 5681 89
all 5682
imp 5683 89
imp 5646 5684
all 5685
ind 2771
= 169 4104
imp 5688 89
all 5689
imp 5690 89
imp 5691 963
all 5692
all 5693
+ 569 0
s 5695
* 5696 5
s 5697
= 722 5698
imp 5699 89
all 5700
imp 5701 89
* 1 5698
+ 5703 112
= 17 5704
imp 5705 89
all 5706
imp 5707 89
imp 5708 89
imp 5702 5709
imp 5710 89
imp 5711 89
imp 5694 5712
imp 5713 89
imp 5714 89
imp 232 5715
imp 5716 89
imp 5717 89
all 5718
imp 5719 89
imp 5720 89
all 5721
imp 5722 89
= 1 69
= 70 17
imp 236 963
all 5726
all 5727
imp 5728 1349
imp 5729 89
imp 5730 89
imp 232 5731
imp 5732 89
imp 5733 89
all 5734
imp 5735 89
imp 5736 89
all 5737
imp 5738 89
imp 5739 1361
spec 1363 112 3034
spec 5740 1 5741
mp 5646 5742 3034
subst 5059 1 51 5743 5061
spec 53 5 3034
subst 5725 51 1 5744 5745
refl 59
law 5747
subst 5724 59 5 5746 5748
imp 568 963
all 5750
all 5751
= 967 1700
imp 5753 89
all 5754
imp 5755 89
+ 1705 252
= 17 5757
imp 5758 89
all 5759
imp 5760 89
imp 5761 89
imp 5756 5762
imp 5763 89
imp 5764 89
imp 5752 5765
imp 5766 89
imp 5767 89
imp 232 5768
imp 5769 89
imp 5770 89
all 5771
imp 5772 89
imp 5773 89
all 5774
imp 5775 89
+ 112 0
= 1 5777
add0 17
law 5779
refl 3814
law 5781
subst 5778 3814 17 5780 5782
subst 5776 17 3814 5783 3034
subst 5723 5 59 5749 5784
intro 5785
gen 5786
mp 5686 5687 5787
imp 1259 2934
all 5789
all 5790
imp 5791 1294
imp 5792 89
imp 5793 89
imp 232 5794
imp 5795 89
imp 5796 89
all 5797
imp 5798 89
imp 5799 89
all 5800
imp 5801 89
= 5 3996
imp 5803 89
imp 5802 5804
imp 5805 89
imp 5806 89
all 5807
imp 1774 2934
all 5809
all 5810
imp 5811 1820
imp 5812 89
imp 5813 89
imp 232 5814
imp 5815 89
imp 5816 89
all 5817
imp 5818 89
imp 5819 89
all 5820
imp 5821 89
imp 2780 3444
all 5823
all 5824
imp 5825 4873
imp 5826 89
imp 5827 89
imp 232 5828
imp 5829 89
imp 5830 89
all 5831
imp 5832 89
imp 5833 89
all 5834
imp 5835 89
= 5 3726
imp 5837 89
imp 5836 5838
imp 5839 89
imp 5840 89
all 5841
imp 5842 89
imp 5822 5843
imp 850 3444
all 5845
all 5846
imp 5847 1244
imp 5848 89
imp 5849 89
imp 232 5850
imp 5851 89
imp 5852 89
all 5853
imp 5854 89
imp 5855 89
all 5856
imp 5857 89
* 1 576
= 5 5859
imp 5860 89
imp 4996 5861
imp 5862 89
imp 5863 89
all 5864
imp 5865 89
imp 5858 5866
all 5867
spec 1316 127 3034
spec 5868 5 5869
spec 5844 1 5870
mp 5591 5871 3034
+ 780 1011
= 169 5873
imp 5874 89
all 5875
imp 5876 89
imp 5877 2934
all 5878
all 5879
* 569 127
s 5881
+ 5882 1
+ 576 620
s 5884
* 5885 5
s 5886
= 5883 5887
imp 5888 89
all 5889
imp 5890 89
* 1 5887
+ 5892 5881
= 17 5893
imp 5894 89
all 5895
imp 5896 89
imp 5897 89
imp 5891 5898
imp 5899 89
imp 5900 89
imp 5880 5901
imp 5902 89
imp 5903 89
imp 232 5904
imp 5905 89
imp 5906 89
all 5907
imp 5908 89
imp 5909 89
all 5910
imp 5911 89
+ 1523 1017
= 169 5913
imp 5914 89
all 5915
imp 5916 89
imp 5917 3444
all 5918
all 5919
s 5592
* 5921 5
s 5922
= 722 5923
imp 5924 89
all 5925
imp 5926 89
* 1 5923
+ 5928 112
= 17 5929
imp 5930 89
all 5931
imp 5932 89
imp 5933 89
imp 5927 5934
imp 5935 89
imp 5936 89
imp 5920 5937
imp 5938 89
imp 5939 89
imp 232 5940
imp 5941 89
imp 5942 89
all 5943
imp 5944 89
imp 5945 89
all 5946
imp 5947 89
* 311 252
* 1443 569
= 5950 1
* 112 3996
* 127 1318
= 5953 3579
refl 5
law 5955
subst 1414 5 3996 3034 5956
refl 5952
law 5958
subst 5954 3996 5 5957 5959
* 1 854
= 1 5953
= 5953 1
* 1306 252
* 5 127
* 5965 1
* 5 3579
= 5966 5967
spec 86 1 3034
spec 85 112 5969
spec 5968 252 5970
= 5950 3726
* 1 127
= 3579 5973
spec 66 112 3034
spec 5974 1 5975
refl 5949
law 5977
subst 5972 311 1306 5976 5978
= 1 5950
* 3925 1
* 252 59
= 5981 5982
all 5983
spec 86 112 3034
spec 5984 1 5985
spec 3716 252 5986
subst 5980 5949 5952 5987 5978
subst 5963 5949 5964 5979 5988
subst 5963 5964 5961 5971 5989
subst 5962 5952 5961 5990 5959
subst 5951 5964 5961 5971 5979
subst 5951 5961 5952 5991 5992
subst 5951 5952 148 5960 5993
imp 568 3444
all 5995
all 5996
* 4060 780
s 5998
+ 5999 1
= 6000 1700
imp 6001 89
all 6002
imp 6003 89
+ 1705 5998
= 17 6005
imp 6006 89
all 6007
imp 6008 89
imp 6009 89
imp 6004 6010
imp 6011 89
imp 6012 89
imp 5997 6013
imp 6014 89
imp 6015 89
imp 232 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
+ 127 168
+ 252 112
s 6026
= 6027 1
+ 17 127
+ 51 6029
+ 252 356
= 1 6031
= 6031 1
+ 127 3777
+ 51 112
+ 252 6035
= 6036 1
+ 51 133
+ 51 6026
= 6039 289
+ 1 252
= 1044 6041
spec 15 127 3034
spec 6042 17 6043
refl 6038
law 6045
subst 6040 133 6029 6044 6046
+ 252 289
+ 51 1044
= 6048 6049
+ 569 8
+ 5 3933
= 6051 6052
all 6053
spec 34 127 3034
spec 6054 51 6055
spec 6050 17 6056
subst 6037 6038 6030 6047 6057
= 6031 1044
= 356 1
spec 3782 51 3783
+ 112 51
= 1 6062
= 6062 1
s 5777
= 6065 193
refl 3815
law 6067
subst 6066 3814 17 5780 6068
addS 17 0
law 6070
subst 6064 3815 168 6069 6071
refl 3809
law 6073
subst 6063 3809 168 6072 6074
subst 6060 3809 3777 6061 6075
refl 6025
law 6077
subst 6059 168 3777 6076 6078
subst 6033 6034 6030 6058 6079
subst 6032 6025 6030 6080 6078
+ 6029 51
+ 112 252
+ 6083 51
= 6084 1
+ 51 127
+ 17 6086
+ 112 289
+ 51 113
= 6088 6089
spec 3549 51 3550
spec 6090 127 6091
+ 127 51
+ 17 6093
+ 252 51
+ 112 6095
= 6096 113
spec 6042 51 6043
refl 6094
law 6099
subst 6097 6093 6086 6098 6100
+ 6083 1
+ 112 1044
= 6102 6103
+ 127 5
+ 6105 1
= 6106 3546
all 6107
spec 23 17 3034
spec 6108 127 6109
spec 6104 51 6110
subst 6085 6094 6087 6101 6111
subst 6085 6087 6030 6092 6112
s 6029
= 1 6084
+ 6029 0
s 6116
+ 6083 0
s 6118
= 6119 193
add0 6029
law 6121
refl 6117
law 6123
subst 6120 6116 6029 6122 6124
addS 6029 0
law 6126
subst 6085 6117 6114 6125 6127
refl 6082
law 6129
subst 6115 6082 6114 6128 6130
= 6027 193
refl 1485
law 6133
subst 6132 133 6029 6044 6134
subst 6028 6114 6082 6131 6135
subst 6028 6082 6030 6113 6136
subst 6028 6030 6025 6081 6137
+ 780 576
= 169 6139
imp 6140 89
all 6141
imp 6142 89
imp 6143 2934
all 6144
all 6145
+ 576 252
s 6147
* 6148 5
s 6149
= 5104 6150
imp 6151 89
all 6152
imp 6153 89
* 1 6150
+ 6155 3723
= 17 6156
imp 6157 89
all 6158
imp 6159 89
imp 6160 89
imp 6154 6161
imp 6162 89
imp 6163 89
imp 6146 6164
imp 6165 89
imp 6166 89
imp 232 6167
imp 6168 89
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
all 6173
imp 6174 89
+ 1523 747
= 169 6176
imp 6177 89
all 6178
imp 6179 89
imp 6180 3444
all 6181
all 6182
s 2730
* 6184 5
s 6185
= 722 6186
imp 6187 89
all 6188
imp 6189 89
* 1 6186
+ 6191 112
= 17 6192
imp 6193 89
all 6194
imp 6195 89
imp 6196 89
imp 6190 6197
imp 6198 89
imp 6199 89
imp 6183 6200
imp 6201 89
imp 6202 89
imp 232 6203
imp 6204 89
imp 6205 89
all 6206
imp 6207 89
imp 6208 89
all 6209
imp 6210 89
s 6176
= 169 6212
imp 6213 89
all 6214
imp 6215 89
imp 6216 3444
all 6217
all 6218
s 4348
+ 6220 1
s 6184
* 6222 5
s 6223
= 6221 6224
imp 6225 89
all 6226
imp 6227 89
* 1 6224
+ 6229 4348
= 17 6230
imp 6231 89
all 6232
imp 6233 89
imp 6234 89
imp 6228 6235
imp 6236 89
imp 6237 89
imp 6219 6238
imp 6239 89
imp 6240 89
imp 232 6241
imp 6242 89
imp 6243 89
all 6244
imp 6245 89
imp 6246 89
all 6247
imp 6248 89
imp 6211 6249
imp 850 3491
all 6251
all 6252
* 112 1523
s 6254
+ 6255 1
= 6256 859
imp 6257 89
all 6258
imp 6259 89
+ 864 6254
= 17 6261
imp 6262 89
all 6263
imp 6264 89
imp 6265 89
imp 6260 6266
imp 6267 89
imp 6268 89
imp 6253 6269
imp 6270 89
imp 6271 89
imp 232 6272
imp 6273 89
imp 6274 89
all 6275
imp 6276 89
imp 6277 89
all 6278
imp 6279 89
imp 3505 6280
all 6281
spec 887 252 3034
spec 6282 133 6283
spec 6250 311 6284
= 5312 6186
imp 6286 89
all 6287
imp 6288 89
+ 6191 5310
= 17 6290
imp 6291 89
all 6292
imp 6293 89
imp 6294 89
imp 6289 6295
imp 6296 89
imp 6297 89
imp 6183 6298
imp 6299 89
imp 6300 89
imp 232 6301
imp 6302 89
imp 6303 89
all 6304
imp 6305 89
imp 6306 89
all 6307
imp 6308 89
imp 5836 6309
spec 6310 1 3034
mp 5802 6311 3034
mp 6175 6285 6312
subst 6024 1485 6025 6138 6313
subst 5948 5949 148 5994 6314
intro 6315
mp 5803 3034 3034
intro 6317
intro 6318
mp 5805 3034 6319
intro 6320
dne 6321
mp 5803 6316 6322
intro 6323
mp 5802 3034 3034
intro 6325
intro 6326
mp 5805 3034 6327
intro 6328
dne 6329
mp 5802 6324 6330
intro 6331
mp 5806 6332 3034
mp 5912 3034 6333
intro 6334
gen 6335
mp 5808 5872 6336
intro 6337
dne 6338
intro 6339
gen 6340
intro 6341
gen 6342
mp 5632 5788 6343
intro 6344
gen 6345
gen 6346
gen 6347
mp 2776 5577 6348
intro 6349
= 1507 17
imp 6351 89
all 6352
imp 6353 89
= 113 148
imp 6355 89
all 6356
imp 6357 89
= 128 146
imp 6359 89
all 6360
imp 6361 89
= 147 5
imp 6363 89
all 6364
imp 6365 89
imp 6366 692
imp 6362 6367
= 1044 17
imp 6369 89
all 6370
imp 6371 89
imp 108 1048
imp 6372 6373
all 6374
spec 125 17 3034
spec 6375 70 6376
spec 6368 5 6377
= 128 1443
imp 6379 89
all 6380
imp 6381 89
imp 302 6382
spec 332 17 3034
spec 6383 1 6384
imp 5032 302
imp 97 6386
spec 210 0 3034
spec 6387 1 6388
spec 97 1 3034
mp 97 6389 6390
refl 0
law 6392
subst 191 0 1 3034 6393
mp 191 3034 6394
intro 6395
mp 5032 6391 6396
mp 302 6385 6397
mp 6358 6378 6398
= 148 1
imp 6400 6366
spec 110 70 3034
spec 6401 5 6402
mp 2708 6403 3034
mp 6354 6399 6404
intro 6405
* 17 0
mul0 17
law 6408
= 148 311
refl 70
law 6411
subst 6410 1 0 3034 6412
subst 6400 6407 0 6409 6413
= 1 148
subst 6415 70 5 3034 6412
subst 1450 70 0 6414 6416
mp 909 3034 6417
intro 6418
mp 192 6406 6419
mp 117 3034 6420
intro 6421
gen 6422
mp 2710 3034 6423
intro 6424
dne 6425
intro 6426
intro 6427
gen 6428
gen 6429
mp 2715 6350 6430
intro 6431
+ 5 252
+ 6433 1
= 6434 252
imp 6435 89
all 6436
imp 6437 89
imp 2371 6438
imp 2222 6439
imp 6440 89
imp 2354 6441
imp 6442 89
imp 2146 1662
all 6444
all 6445
imp 6446 2183
imp 6447 89
imp 6448 89
imp 232 6449
imp 6450 89
imp 6451 89
all 6452
imp 6453 89
imp 6454 89
all 6455
imp 6456 89
imp 2408 1662
all 6458
all 6459
imp 6460 2444
imp 6461 89
imp 6462 89
imp 232 6463
imp 6464 89
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
all 6469
imp 6470 89
imp 6471 191
spec 1678 1011 3034
spec 6472 1 6473
mp 6457 6474 3034
subst 5059 1 0 6475 5061
spec 97 569 3034
subst 2501 0 1 6476 6477
intro 6478
gen 6479
subst 2503 0 1 5062 6480
mp 2370 3034 6481
intro 6482
spec 2532 1 3034
+ 0 252
= 6434 6485
imp 6486 89
all 6487
imp 6488 89
+ 0 5
= 19 6490
imp 6491 89
all 6492
imp 6493 89
= 25 0
imp 6495 89
all 6496
imp 6497 89
imp 6494 6498
spec 166 1 3034
spec 165 0 6500
spec 6499 127 6501
= 6434 6433
imp 6503 89
all 6504
imp 6505 89
+ 17 569
+ 6507 1
= 6508 6507
imp 6509 89
all 6510
imp 6511 89
= 6508 5
imp 6513 89
all 6514
imp 6515 89
imp 6516 6516
imp 6512 6517
+ 0 127
+ 112 576
+ 6520 1
= 6521 17
imp 6522 89
all 6523
imp 6524 89
= 6521 5
imp 6526 89
all 6527
imp 6528 89
imp 108 6529
imp 6525 6530
all 6531
+ 1 127
spec 125 6533 3034
spec 6532 6533 6534
spec 6518 6519 6535
= 6533 6533
= 6433 1
imp 6538 6516
spec 110 6533 3034
spec 6539 6533 6540
refl 6533
law 6542
mp 6537 6541 6543
mp 6506 6536 6544
= 1044 6485
imp 6546 89
all 6547
imp 6548 89
= 6508 569
imp 6550 89
all 6551
imp 6552 89
= 3933 5
imp 6554 89
all 6555
imp 6556 89
imp 6557 6516
imp 6553 6558
spec 6532 127 6534
spec 6559 6519 6560
mp 6438 6561 3034
= 127 6519
= 252 1
imp 6564 6557
spec 110 127 3034
spec 6565 6519 6566
= 1 6485
spec 3 127 3034
refl 6519
law 6570
subst 6568 6519 127 6569 6571
mp 6563 6567 6572
mp 6549 6562 6573
mp 6489 6545 6574
mp 6489 6502 6575
mp 2531 6484 6576
mp 191 6483 6577
intro 6578
mp 2222 3034 3034
mp 2371 6580 3034
mp 6438 6579 6581
intro 6582
dne 6583
intro 6584
mp 2694 3034 6585
mp 2354 6586 3034
intro 6587
intro 6588
mp 6440 3034 3034
intro 6590
intro 6591
mp 6442 3034 6592
intro 6593
dne 6594
mp 6440 6589 6595
intro 6596
mp 2354 3034 3034
intro 6598
intro 6599
mp 6442 3034 6600
intro 6601
dne 6602
mp 2354 6597 6603
intro 6604
= 3933 569
imp 6606 89
all 6607
imp 6608 89
* 846 112
s 6610
= 7 6611
imp 6612 89
all 6613
imp 6614 89
* 1 6611
+ 6616 5
= 127 6617
imp 6618 89
all 6619
imp 6620 89
imp 6621 89
imp 6615 6622
imp 6623 89
+ 5 569
+ 6625 1
= 6626 569
imp 6627 89
all 6628
imp 6629 89
imp 2504 6630
imp 2483 6631
imp 6632 89
imp 2479 6633
imp 6634 89
imp 6624 6635
imp 6609 6636
= 25 576
imp 6638 89
all 6639
imp 6640 89
= 169 1121
imp 6642 89
all 6643
imp 6644 89
* 5 943
s 6646
+ 6647 1
= 6648 258
imp 6649 89
all 6650
imp 6651 89
+ 263 6646
= 127 6653
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
imp 6652 6658
imp 6659 89
imp 251 6660
imp 6645 6661
all 6662
all 6663
s 1165
* 6665 5
s 6666
= 722 6667
imp 6668 89
all 6669
imp 6670 89
* 1 6667
+ 6672 112
= 17 6673
imp 6674 89
all 6675
imp 6676 89
imp 6677 89
imp 6671 6678
imp 6679 89
imp 6680 89
imp 6664 6681
imp 6682 89
imp 6683 89
imp 232 6684
imp 6685 89
imp 6686 89
all 6687
imp 6688 89
imp 6689 89
all 6690
imp 6691 89
= 3348 5
imp 6693 89
all 6694
imp 6695 89
imp 6692 6696
all 6697
imp 6645 2099
all 6699
all 6700
imp 6701 6681
imp 6702 89
imp 6703 89
imp 232 6704
imp 6705 89
imp 6706 89
all 6707
imp 6708 89
imp 6709 89
all 6710
imp 6711 89
imp 6712 6696
all 6713
imp 6698 6714
= 3933 576
imp 6716 89
all 6717
imp 6718 89
imp 6645 1333
all 6720
all 6721
imp 6722 6681
imp 6723 89
imp 6724 89
imp 232 6725
imp 6726 89
imp 6727 89
all 6728
imp 6729 89
imp 6730 89
all 6731
imp 6732 89
= 8 780
imp 6734 89
all 6735
imp 6736 89
imp 6733 6737
all 6738
imp 6739 89
= 2506 576
imp 6741 89
all 6742
imp 6743 89
imp 6740 6744
imp 6719 6745
imp 6746 89
imp 6715 6747
imp 6748 89
imp 804 6749
imp 6641 6750
all 6751
= 967 219
imp 6753 89
all 6754
imp 6755 89
+ 224 252
= 127 6757
imp 6758 89
all 6759
imp 6760 89
imp 6761 89
imp 6756 6762
imp 6763 89
= 722 780
imp 6765 89
all 6766
imp 6767 89
= 576 519
imp 6769 89
all 6770
imp 6771 89
imp 6772 89
imp 517 6773
imp 6774 89
= 576 1102
imp 6776 89
all 6777
imp 6778 89
imp 6779 89
imp 1100 6780
imp 6781 89
v n18
s 6783
= 169 6784
imp 6785 89
all 6786
imp 6787 89
imp 6788 963
all 6789
all 6790
s 1111
* 6792 5
s 6793
= 967 6794
imp 6795 89
all 6796
imp 6797 89
* 1 6794
+ 6799 252
= 17 6800
imp 6801 89
all 6802
imp 6803 89
imp 6804 89
imp 6798 6805
imp 6806 89
imp 6807 89
imp 6791 6808
imp 6809 89
imp 6810 89
imp 232 6811
imp 6812 89
imp 6813 89
all 6814
imp 6815 89
imp 6816 89
all 6817
imp 6818 89
= 915 1170
imp 6820 89
imp 914 6821
imp 6822 89
imp 6823 89
all 6824
imp 6825 89
imp 550 6826
imp 6827 89
imp 910 6828
imp 6829 89
= 1172 0
imp 6831 191
= 289 1121
imp 6833 89
all 6834
imp 6835 89
= 7 2592
imp 6837 89
all 6838
imp 6839 89
+ 1122 1
* 1120 252
+ 17 6842
= 6841 6843
imp 6844 89
imp 6840 6845
imp 6846 89
imp 6847 89
all 6848
imp 6849 89
imp 6836 6850
imp 6851 89
imp 6832 6852
imp 6853 89
imp 6854 1054
imp 6855 89
imp 6856 89
imp 6830 6857
imp 6858 89
imp 6859 89
imp 6819 6860
imp 6861 89
imp 6862 89
all 6863
imp 6864 89
imp 6865 89
all 6866
imp 6867 89
imp 6868 89
all 6869
imp 6870 89
imp 6782 6871
imp 6775 6872
imp 6768 6873
all 6874
all 6875
all 6876
= 25 747
imp 6878 89
all 6879
imp 6880 89
= 569 244
imp 6882 89
all 6883
imp 6884 89
imp 6885 89
imp 242 6886
imp 6887 89
= 169 2592
imp 6889 89
all 6890
imp 6891 89
* 5 1164
s 6893
+ 6894 1
= 6895 258
imp 6896 89
all 6897
imp 6898 89
+ 263 6893
= 127 6900
imp 6901 89
all 6902
imp 6903 89
imp 6904 89
imp 6899 6905
imp 6906 89
imp 251 6907
imp 6892 6908
all 6909
all 6910
s 1172
* 6912 5
s 6913
= 722 6914
imp 6915 89
all 6916
imp 6917 89
* 1 6914
+ 6919 112
= 17 6920
imp 6921 89
all 6922
imp 6923 89
imp 6924 89
imp 6918 6925
imp 6926 89
imp 6927 89
imp 6911 6928
imp 6929 89
imp 6930 89
imp 232 6931
imp 6932 89
imp 6933 89
all 6934
imp 6935 89
imp 6936 89
all 6937
imp 6938 89
= 3365 5
imp 6940 89
all 6941
imp 6942 89
imp 6939 6943
all 6944
imp 6892 2099
all 6946
all 6947
imp 6948 6928
imp 6949 89
imp 6950 89
imp 232 6951
imp 6952 89
imp 6953 89
all 6954
imp 6955 89
imp 6956 89
all 6957
imp 6958 89
imp 6959 6943
all 6960
imp 6945 6961
= 4418 747
imp 6963 89
all 6964
imp 6965 89
imp 6892 1333
all 6967
all 6968
imp 6969 6928
imp 6970 89
imp 6971 89
imp 232 6972
imp 6973 89
imp 6974 89
all 6975
imp 6976 89
imp 6977 89
all 6978
imp 6979 89
= 8 1523
imp 6981 89
all 6982
imp 6983 89
imp 6980 6984
all 6985
imp 6986 89
= 2506 747
imp 6988 89
all 6989
imp 6990 89
imp 6987 6991
imp 6966 6992
imp 6993 89
imp 6962 6994
imp 6995 89
imp 6888 6996
imp 6881 6997
all 6998
all 6999
imp 6877 7000
imp 6764 7001
= 2017 219
imp 7003 89
all 7004
imp 7005 89
+ 224 569
= 17 7007
imp 7008 89
all 7009
imp 7010 89
imp 7011 89
imp 7006 7012
imp 7013 89
= 722 1523
imp 7015 89
all 7016
imp 7017 89
v n19
s 7019
= 169 7020
imp 7021 89
all 7022
imp 7023 89
imp 7024 963
all 7025
all 7026
s 2582
* 7028 5
s 7029
= 967 7030
imp 7031 89
all 7032
imp 7033 89
* 1 7030
+ 7035 252
= 17 7036
imp 7037 89
all 7038
imp 7039 89
imp 7040 89
imp 7034 7041
imp 7042 89
imp 7043 89
imp 7027 7044
imp 7045 89
imp 7046 89
imp 232 7047
imp 7048 89
imp 7049 89
all 7050
imp 7051 89
imp 7052 89
all 7053
imp 7054 89
= 915 1119
imp 7056 89
imp 914 7057
imp 7058 89
imp 7059 89
all 7060
imp 7061 89
imp 550 7062
imp 7063 89
imp 910 7064
imp 7065 89
= 1121 0
imp 7067 191
= 289 2592
imp 7069 89
all 7070
imp 7071 89
= 7 6792
imp 7073 89
all 7074
imp 7075 89
+ 2593 1
* 2591 252
+ 17 7078
= 7077 7079
imp 7080 89
imp 7076 7081
imp 7082 89
imp 7083 89
all 7084
imp 7085 89
imp 7072 7086
imp 7087 89
imp 7068 7088
imp 7089 89
imp 7090 1054
imp 7091 89
imp 7092 89
imp 7066 7093
imp 7094 89
imp 7095 89
imp 7055 7096
imp 7097 89
imp 7098 89
all 7099
imp 7100 89
imp 7101 89
all 7102
imp 7103 89
imp 7104 89
all 7105
imp 7106 89
imp 1109 7107
imp 526 7108
imp 7018 7109
all 7110
all 7111
all 7112
= 25 780
imp 7114 89
all 7115
imp 7116 89
= 169 6792
imp 7118 89
all 7119
imp 7120 89
* 5 1171
s 7122
+ 7123 1
= 7124 258
imp 7125 89
all 7126
imp 7127 89
+ 263 7122
= 127 7129
imp 7130 89
all 7131
imp 7132 89
imp 7133 89
imp 7128 7134
imp 7135 89
imp 251 7136
imp 7121 7137
all 7138
all 7139
s 1121
* 7141 5
s 7142
= 722 7143
imp 7144 89
all 7145
imp 7146 89
* 1 7143
+ 7148 112
= 17 7149
imp 7150 89
all 7151
imp 7152 89
imp 7153 89
imp 7147 7154
imp 7155 89
imp 7156 89
imp 7140 7157
imp 7158 89
imp 7159 89
imp 232 7160
imp 7161 89
imp 7162 89
all 7163
imp 7164 89
imp 7165 89
all 7166
imp 7167 89
+ 943 1
= 7169 5
imp 7170 89
all 7171
imp 7172 89
imp 7168 7173
all 7174
imp 7121 2099
all 7176
all 7177
imp 7178 7157
imp 7179 89
imp 7180 89
imp 232 7181
imp 7182 89
imp 7183 89
all 7184
imp 7185 89
imp 7186 89
all 7187
imp 7188 89
imp 7189 7173
all 7190
imp 7175 7191
= 4094 780
imp 7193 89
all 7194
imp 7195 89
imp 7121 1333
all 7197
all 7198
imp 7199 7157
imp 7200 89
imp 7201 89
imp 232 7202
imp 7203 89
imp 7204 89
all 7205
imp 7206 89
imp 7207 89
all 7208
imp 7209 89
= 8 942
imp 7211 89
all 7212
imp 7213 89
imp 7210 7214
all 7215
imp 7216 89
= 2506 780
imp 7218 89
all 7219
imp 7220 89
imp 7217 7221
imp 7196 7222
imp 7223 89
imp 7192 7224
imp 7225 89
imp 251 7226
imp 7117 7227
all 7228
all 7229
imp 7113 7230
imp 7014 7231
all 7232
= 722 942
imp 7234 89
all 7235
imp 7236 89
v n20
s 7238
= 169 7239
imp 7240 89
all 7241
imp 7242 89
imp 7243 963
all 7244
all 7245
s 6784
* 7247 5
s 7248
= 967 7249
imp 7250 89
all 7251
imp 7252 89
* 1 7249
+ 7254 252
= 17 7255
imp 7256 89
all 7257
imp 7258 89
imp 7259 89
imp 7253 7260
imp 7261 89
imp 7262 89
imp 7246 7263
imp 7264 89
imp 7265 89
imp 232 7266
imp 7267 89
imp 7268 89
all 7269
imp 7270 89
imp 7271 89
all 7272
imp 7273 89
= 915 2590
imp 7275 89
imp 914 7276
imp 7277 89
imp 7278 89
all 7279
imp 7280 89
imp 550 7281
imp 7282 89
imp 910 7283
imp 7284 89
= 2592 0
imp 7286 191
= 289 6792
imp 7288 89
all 7289
imp 7290 89
= 7 7028
imp 7292 89
all 7293
imp 7294 89
+ 6793 1
* 1111 252
+ 17 7297
= 7296 7298
imp 7299 89
imp 7295 7300
imp 7301 89
imp 7302 89
all 7303
imp 7304 89
imp 7291 7305
imp 7306 89
imp 7287 7307
imp 7308 89
imp 7309 1054
imp 7310 89
imp 7311 89
imp 7285 7312
imp 7313 89
imp 7314 89
imp 7274 7315
imp 7316 89
imp 7317 89
all 7318
imp 7319 89
imp 7320 89
all 7321
imp 7322 89
imp 7323 89
all 7324
imp 7325 89
imp 1109 7326
imp 526 7327
imp 7237 7328
all 7329
all 7330
all 7331
= 25 1523
imp 7333 89
all 7334
imp 7335 89
= 169 7028
imp 7337 89
all 7338
imp 7339 89
imp 7340 2424
all 7341
all 7342
s 2592
* 7344 5
s 7345
= 722 7346
imp 7347 89
all 7348
imp 7349 89
* 1 7346
+ 7351 112
= 17 7352
imp 7353 89
all 7354
imp 7355 89
imp 7356 89
imp 7350 7357
imp 7358 89
imp 7359 89
imp 7343 7360
imp 7361 89
imp 7362 89
imp 232 7363
imp 7364 89
imp 7365 89
all 7366
imp 7367 89
imp 7368 89
all 7369
imp 7370 89
+ 1164 1
= 7372 5
imp 7373 89
all 7374
imp 7375 89
imp 7371 7376
all 7377
imp 7340 2099
all 7379
all 7380
imp 7381 7360
imp 7382 89
imp 7383 89
imp 232 7384
imp 7385 89
imp 7386 89
all 7387
imp 7388 89
imp 7389 89
all 7390
imp 7391 89
imp 7392 7376
all 7393
imp 7378 7394
= 1044 1523
imp 7396 89
all 7397
imp 7398 89
imp 7340 1333
all 7400
all 7401
imp 7402 7360
imp 7403 89
imp 7404 89
imp 232 7405
imp 7406 89
imp 7407 89
all 7408
imp 7409 89
imp 7410 89
all 7411
imp 7412 89
= 8 1163
imp 7414 89
all 7415
imp 7416 89
imp 7413 7417
all 7418
imp 7419 89
= 2506 1523
imp 7421 89
all 7422
imp 7423 89
imp 7420 7424
imp 7399 7425
imp 7426 89
imp 7395 7427
imp 7428 89
imp 251 7429
imp 7336 7430
all 7431
all 7432
imp 7332 7433
imp 1348 7434
all 7435
all 7436
v n21
s 7438
= 169 7439
imp 7440 89
all 7441
imp 7442 89
imp 7443 963
all 7444
all 7445
s 7020
* 7447 5
s 7448
= 967 7449
imp 7450 89
all 7451
imp 7452 89
* 1 7449
+ 7454 252
= 17 7455
imp 7456 89
all 7457
imp 7458 89
imp 7459 89
imp 7453 7460
imp 7461 89
imp 7462 89
imp 7446 7463
imp 7464 89
imp 7465 89
imp 232 7466
imp 7467 89
imp 7468 89
all 7469
imp 7470 89
imp 7471 89
all 7472
imp 7473 89
= 915 1110
imp 7475 89
imp 914 7476
imp 7477 89
imp 7478 89
all 7479
imp 7480 89
imp 550 7481
imp 7482 89
imp 910 7483
imp 7484 89
= 6792 0
imp 7486 191
= 289 7028
imp 7488 89
all 7489
imp 7490 89
= 7 7247
imp 7492 89
all 7493
imp 7494 89
+ 7029 1
* 2582 252
+ 17 7497
= 7496 7498
imp 7499 89
imp 7495 7500
imp 7501 89
imp 7502 89
all 7503
imp 7504 89
imp 7491 7505
imp 7506 89
imp 7487 7507
imp 7508 89
imp 7509 1054
imp 7510 89
imp 7511 89
imp 7485 7512
imp 7513 89
imp 7514 89
imp 7474 7515
imp 7516 89
imp 7517 89
all 7518
imp 7519 89
imp 7520 89
all 7521
imp 7522 89
imp 7523 89
all 7524
imp 7525 89
imp 1109 7526
imp 526 7527
imp 2396 7528
all 7529
all 7530
all 7531
= 169 7247
imp 7533 89
all 7534
imp 7535 89
imp 7536 2424
all 7537
all 7538
s 6792
* 7540 5
s 7541
= 722 7542
imp 7543 89
all 7544
imp 7545 89
* 1 7542
+ 7547 112
= 17 7548
imp 7549 89
all 7550
imp 7551 89
imp 7552 89
imp 7546 7553
imp 7554 89
imp 7555 89
imp 7539 7556
imp 7557 89
imp 7558 89
imp 232 7559
imp 7560 89
imp 7561 89
all 7562
imp 7563 89
imp 7564 89
all 7565
imp 7566 89
+ 1171 1
= 7568 5
imp 7569 89
all 7570
imp 7571 89
imp 7567 7572
all 7573
imp 7536 2099
all 7575
all 7576
imp 7577 7556
imp 7578 89
imp 7579 89
imp 232 7580
imp 7581 89
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
all 7586
imp 7587 89
imp 7588 7572
all 7589
imp 7574 7590
imp 7536 1333
all 7592
all 7593
imp 7594 7556
imp 7595 89
imp 7596 89
imp 232 7597
imp 7598 89
imp 7599 89
all 7600
imp 7601 89
imp 7602 89
all 7603
imp 7604 89
= 8 1170
imp 7606 89
all 7607
imp 7608 89
imp 7605 7609
all 7610
imp 7611 89
imp 7612 2510
imp 2483 7613
imp 7614 89
imp 7591 7615
imp 7616 89
imp 251 7617
imp 2404 7618
all 7619
all 7620
imp 7532 7621
imp 1348 7622
all 7623
all 7624
all 7625
v n22
s 7627
= 169 7628
imp 7629 89
all 7630
imp 7631 89
imp 7632 963
all 7633
all 7634
s 7239
* 7636 5
s 7637
= 967 7638
imp 7639 89
all 7640
imp 7641 89
* 1 7638
+ 7643 252
= 17 7644
imp 7645 89
all 7646
imp 7647 89
imp 7648 89
imp 7642 7649
imp 7650 89
imp 7651 89
imp 7635 7652
imp 7653 89
imp 7654 89
imp 232 7655
imp 7656 89
imp 7657 89
all 7658
imp 7659 89
imp 7660 89
all 7661
imp 7662 89
= 7028 0
imp 7664 191
= 289 7247
imp 7666 89
all 7667
imp 7668 89
= 7 7447
imp 7670 89
all 7671
imp 7672 89
+ 7248 1
* 6784 252
+ 17 7675
= 7674 7676
imp 7677 89
imp 7673 7678
imp 7679 89
imp 7680 89
all 7681
imp 7682 89
imp 7669 7683
imp 7684 89
imp 7665 7685
imp 7686 89
imp 7687 1054
imp 7688 89
imp 7689 89
imp 1159 7690
imp 7691 89
imp 7692 89
imp 7663 7693
imp 7694 89
imp 7695 89
all 7696
imp 7697 89
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
all 7702
imp 7703 89
imp 1109 7704
imp 526 7705
imp 2396 7706
all 7707
all 7708
all 7709
= 169 7447
imp 7711 89
all 7712
imp 7713 89
imp 7714 2424
all 7715
all 7716
s 7028
* 7718 5
s 7719
= 722 7720
imp 7721 89
all 7722
imp 7723 89
* 1 7720
+ 7725 112
= 17 7726
imp 7727 89
all 7728
imp 7729 89
imp 7730 89
imp 7724 7731
imp 7732 89
imp 7733 89
imp 7717 7734
imp 7735 89
imp 7736 89
imp 232 7737
imp 7738 89
imp 7739 89
all 7740
imp 7741 89
imp 7742 89
all 7743
imp 7744 89
imp 7745 2460
all 7746
imp 7714 2099
all 7748
all 7749
imp 7750 7734
imp 7751 89
imp 7752 89
imp 232 7753
imp 7754 89
imp 7755 89
all 7756
imp 7757 89
imp 7758 89
all 7759
imp 7760 89
imp 7761 2460
all 7762
imp 7747 7763
imp 7714 1333
all 7765
all 7766
imp 7767 7734
imp 7768 89
imp 7769 89
imp 232 7770
imp 7771 89
imp 7772 89
all 7773
imp 7774 89
imp 7775 89
all 7776
imp 7777 89
imp 7778 2501
all 7779
imp 7780 89
imp 7781 2510
imp 2483 7782
imp 7783 89
imp 7764 7784
imp 7785 89
imp 251 7786
imp 2404 7787
all 7788
all 7789
imp 7710 7790
imp 1348 7791
all 7792
all 7793
all 7794
all 7795
spec 2526 569 3034
spec 7796 252 7797
spec 7626 127 7798
spec 7437 112 7799
spec 7233 17 7800
spec 7002 5 7801
mp 2548 7802 3034
mp 2678 7803 3034
spec 6752 127 7804
spec 6637 1 7805
spec 92 127 3034
mp 3923 7806 7807
mp 2693 7808 3034
mp 6443 6605 7809
intro 7810
intro 7811
intro 7812
gen 7813
gen 7814
gen 7815
gen 7816
gen 7817
gen 7818
gen 7819
mp 2707 6432 7820
intro 7821
spec 214 1 3034
spec 213 0 7823
mp 2531 7824 3034
mp 97 7825 6390
intro 7826
gen 7827
mp 2533 7822 7828
intro 7829
= 7 258
imp 7831 89
all 7832
imp 7833 89
+ 263 5
= 127 7835
imp 7836 89
all 7837
imp 7838 89
imp 7839 89
imp 7834 7840
imp 7841 89
+ 5 168
+ 7843 1
= 7844 569
imp 7845 89
all 7846
imp 7847 89
imp 2504 7848
imp 2483 7849
imp 7850 89
imp 2479 7851
imp 7852 89
imp 7842 7853
imp 740 7854
all 7855
imp 2518 7856
all 7857
= 2 252
imp 7859 89
all 7860
imp 7861 89
= 7 2535
imp 7863 89
all 7864
imp 7865 89
+ 2540 5
= 112 7867
imp 7868 89
all 7869
imp 7870 89
imp 7871 89
imp 7866 7872
imp 7873 89
+ 3812 1
= 7875 252
imp 7876 89
all 7877
imp 7878 89
imp 2371 7879
imp 2222 7880
imp 7881 89
imp 2354 7882
imp 7883 89
imp 7874 7884
imp 7862 7885
all 7886
ind 2518
= 7875 569
imp 7889 89
all 7890
imp 7891 89
imp 2504 7892
imp 2483 7893
imp 7894 89
imp 2479 7895
imp 7896 89
* 51 112
s 7898
= 169 7899
imp 7900 89
all 7901
imp 7902 89
* 1 7899
+ 7904 17
= 127 7905
imp 7906 89
all 7907
imp 7908 89
imp 7909 89
imp 7903 7910
imp 7911 89
= 7 7899
imp 7913 89
all 7914
imp 7915 89
+ 7904 5
= 127 7917
imp 7918 89
all 7919
imp 7920 89
imp 7921 89
imp 7916 7922
imp 7923 89
imp 7924 104
imp 7912 7925
s 4059
= 169 7927
imp 7928 89
all 7929
imp 7930 89
* 1 7927
+ 7932 17
= 252 7933
imp 7934 89
all 7935
imp 7936 89
imp 7937 89
imp 7931 7938
imp 7939 89
= 7 7927
imp 7941 89
all 7942
imp 7943 89
+ 7932 5
= 252 7945
imp 7946 89
all 7947
imp 7948 89
imp 7949 89
imp 7944 7950
imp 7951 89
imp 7952 104
imp 7940 7953
all 7954
= 7 441
imp 7956 89
all 7957
imp 7958 89
+ 2557 5
= 569 7960
imp 7961 89
all 7962
imp 7963 89
imp 7964 89
imp 7959 7965
imp 7966 89
imp 7967 104
imp 2565 7968
all 7969
all 7970
= 576 674
imp 7972 89
all 7973
imp 7974 89
imp 7975 89
imp 673 7976
imp 7977 89
imp 7978 104
imp 6775 7979
all 7980
all 7981
all 7982
spec 687 17 3034
spec 7983 5 7984
spec 7971 0 7985
spec 7955 1 7986
spec 7926 112 7987
mp 7874 7988 3034
mp 2548 7989 3034
subst 5059 1 112 7990 5061
imp 2146 963
all 7992
all 7993
imp 7994 2183
imp 7995 89
imp 7996 89
imp 232 7997
imp 7998 89
imp 7999 89
all 8000
imp 8001 89
imp 8002 89
all 8003
imp 8004 89
imp 8005 2240
all 8006
imp 8007 89
+ 127 0
+ 8009 1
= 8010 252
imp 8011 89
all 8012
imp 8013 89
imp 8008 8014
imp 2222 8015
imp 2201 2201
intro 3034
mp 8017 3034 8018
= 8010 127
imp 8020 89
all 8021
imp 8022 89
+ 5656 1
= 8024 252
imp 8025 89
all 8026
imp 8027 89
= 8024 5
imp 8029 89
all 8030
imp 8031 89
imp 1048 8032
imp 8028 8033
+ 5695 1
= 8035 17
imp 8036 89
all 8037
imp 8038 89
= 8035 5
imp 8040 89
all 8041
imp 8042 89
imp 108 8043
imp 8039 8044
all 8045
spec 125 5777 3034
spec 8046 112 8047
spec 8034 127 8048
= 5777 112
= 8009 1
imp 8051 8032
spec 110 5777 3034
spec 8052 112 8053
add0 112
law 8055
mp 8050 8054 8056
mp 8023 8049 8057
imp 6557 1048
imp 2483 8059
= 3933 17
imp 8061 89
all 8062
imp 8063 89
imp 108 6557
imp 8064 8065
all 8066
spec 125 112 3034
spec 8067 127 8068
spec 8060 127 8069
mp 2222 8070 3034
= 127 127
spec 6565 127 6566
refl 127
law 8074
mp 8072 8073 8075
mp 3923 8071 8076
mp 2222 8058 8077
intro 8078
intro 8079
mp 8016 8019 8080
intro 8081
subst 7897 112 1 7991 8082
intro 8083
intro 8084
gen 8085
mp 7887 7888 8086
imp 681 89
all 8088
= 7 438
imp 8090 89
all 8091
imp 8092 89
* 1 438
+ 8094 5
= 569 8095
imp 8096 89
all 8097
imp 8098 89
imp 8099 89
imp 8093 8100
imp 8101 89
imp 8102 89
all 8103
imp 8104 89
= 576 244
imp 8106 89
all 8107
imp 8108 89
imp 8109 89
imp 242 8110
imp 8111 89
imp 8112 89
all 8113
imp 8114 89
all 8115
spec 393 112 3034
spec 8116 17 8117
spec 8105 5 8118
imp 6645 1888
all 8120
all 8121
imp 8122 6681
imp 8123 89
imp 8124 89
imp 232 8125
imp 8126 89
imp 8127 89
all 8128
imp 8129 89
imp 8130 89
all 8131
imp 8132 89
imp 8133 6696
all 8134
imp 6698 8135
imp 6645 830
all 8137
all 8138
imp 8139 6681
imp 8140 89
imp 8141 89
imp 232 8142
imp 8143 89
imp 8144 89
all 8145
imp 8146 89
imp 8147 89
all 8148
imp 8149 89
imp 8150 6737
all 8151
imp 8152 89
+ 17 356
+ 8154 1
= 8155 576
imp 8156 89
all 8157
imp 8158 89
imp 8153 8159
imp 6719 8160
imp 8161 89
imp 8136 8162
imp 8163 89
+ 5 112
+ 8165 1
= 8166 576
imp 8167 89
all 8168
imp 8169 89
imp 6740 8170
imp 6719 8171
imp 8172 89
imp 6715 8173
imp 8174 89
imp 1115 1275
all 8176
all 8177
imp 8178 1137
imp 8179 89
imp 8180 89
imp 232 8181
imp 8182 89
imp 8183 89
all 8184
imp 8185 89
imp 8186 89
all 8187
imp 8188 89
* 1164 127
+ 17 8190
= 1178 8191
imp 8192 89
imp 1176 8193
imp 8194 89
imp 8195 89
all 8196
imp 8197 89
imp 1169 8198
imp 8199 89
imp 1162 8200
imp 8201 89
= 127 1
imp 914 8203
= 127 112
imp 692 8205
imp 8206 89
imp 8204 8207
imp 8208 89
imp 8209 89
imp 8202 8210
imp 8211 89
imp 8212 89
imp 1159 8213
imp 8214 89
imp 8215 89
imp 8189 8216
imp 8217 89
imp 8218 89
all 8219
imp 8220 89
imp 8221 89
all 8222
imp 8223 89
imp 8224 89
all 8225
imp 8226 89
imp 6892 1888
all 8228
all 8229
imp 8230 6928
imp 8231 89
imp 8232 89
imp 232 8233
imp 8234 89
imp 8235 89
all 8236
imp 8237 89
imp 8238 89
all 8239
imp 8240 89
imp 8241 6943
all 8242
imp 6945 8243
imp 6892 830
all 8245
all 8246
imp 8247 6928
imp 8248 89
imp 8249 89
imp 232 8250
imp 8251 89
imp 8252 89
all 8253
imp 8254 89
imp 8255 89
all 8256
imp 8257 89
imp 8258 6984
all 8259
imp 8260 89
+ 6029 1
= 8262 747
imp 8263 89
all 8264
imp 8265 89
imp 8261 8266
imp 6966 8267
+ 5 618
+ 8269 1
= 8270 747
imp 8271 89
all 8272
imp 8273 89
imp 6987 8274
imp 6966 8275
imp 8276 89
imp 6962 8277
imp 8278 89
imp 2672 8279
imp 8268 8280
imp 8244 8281
imp 7121 1888
all 8283
all 8284
imp 8285 7157
imp 8286 89
imp 8287 89
imp 232 8288
imp 8289 89
imp 8290 89
all 8291
imp 8292 89
imp 8293 89
all 8294
imp 8295 89
imp 8296 7173
all 8297
imp 7175 8298
imp 7121 830
all 8300
all 8301
imp 8302 7157
imp 8303 89
imp 8304 89
imp 232 8305
imp 8306 89
imp 8307 89
all 8308
imp 8309 89
imp 8310 89
all 8311
imp 8312 89
imp 8313 7214
all 8314
imp 8315 89
+ 17 252
+ 8317 1
= 8318 780
imp 8319 89
all 8320
imp 8321 89
imp 8316 8322
imp 7196 8323
+ 5 620
+ 8325 1
= 8326 780
imp 8327 89
all 8328
imp 8329 89
imp 7217 8330
imp 7196 8331
imp 8332 89
imp 7192 8333
imp 8334 89
imp 6871 8335
imp 8324 8336
imp 8299 8337
all 8338
* 5 1120
s 8340
+ 8341 1
= 8342 258
imp 8343 89
all 8344
imp 8345 89
+ 263 8340
= 127 8347
imp 8348 89
all 8349
imp 8350 89
imp 8351 89
imp 8346 8352
imp 8353 89
imp 251 8354
imp 7340 8355
all 8356
all 8357
imp 8358 7360
imp 8359 89
imp 8360 89
imp 232 8361
imp 8362 89
imp 8363 89
all 8364
imp 8365 89
imp 8366 89
all 8367
imp 8368 89
imp 8369 7376
all 8370
imp 7340 1888
all 8372
all 8373
imp 8374 7360
imp 8375 89
imp 8376 89
imp 232 8377
imp 8378 89
imp 8379 89
all 8380
imp 8381 89
imp 8382 89
all 8383
imp 8384 89
imp 8385 7376
all 8386
imp 8371 8387
+ 780 1
= 8389 1523
imp 8390 89
all 8391
imp 8392 89
imp 7340 830
all 8394
all 8395
imp 8396 7360
imp 8397 89
imp 8398 89
imp 232 8399
imp 8400 89
imp 8401 89
all 8402
imp 8403 89
imp 8404 89
all 8405
imp 8406 89
imp 8407 7417
all 8408
imp 8409 89
= 2245 1523
imp 8411 89
all 8412
imp 8413 89
imp 8410 8414
imp 8393 8415
imp 8371 7394
= 2373 1523
imp 8418 89
all 8419
imp 8420 89
imp 7420 8421
imp 8393 8422
imp 8423 89
imp 8417 8424
imp 8425 89
imp 7107 8426
imp 8416 8427
imp 8388 8428
all 8429
all 8430
imp 7536 2162
all 8432
all 8433
imp 8434 7556
imp 8435 89
imp 8436 89
imp 232 8437
imp 8438 89
imp 8439 89
all 8440
imp 8441 89
imp 8442 89
all 8443
imp 8444 89
imp 8445 7572
all 8446
imp 7536 1888
all 8448
all 8449
imp 8450 7556
imp 8451 89
imp 8452 89
imp 232 8453
imp 8454 89
imp 8455 89
all 8456
imp 8457 89
imp 8458 89
all 8459
imp 8460 89
imp 8461 7572
all 8462
imp 8447 8463
= 128 942
imp 8465 89
all 8466
imp 8467 89
imp 7536 830
all 8469
all 8470
imp 8471 7556
imp 8472 89
imp 8473 89
imp 232 8474
imp 8475 89
imp 8476 89
all 8477
imp 8478 89
imp 8479 89
all 8480
imp 8481 89
imp 8482 7609
all 8483
imp 8484 89
= 2245 942
imp 8486 89
all 8487
imp 8488 89
imp 8485 8489
imp 8468 8490
imp 8447 7590
= 2373 942
imp 8493 89
all 8494
imp 8495 89
imp 7612 8496
imp 8468 8497
imp 8498 89
imp 8492 8499
imp 8500 89
imp 7326 8501
imp 8491 8502
imp 8464 8503
all 8504
all 8505
all 8506
imp 7714 2162
all 8508
all 8509
imp 8510 7734
imp 8511 89
imp 8512 89
imp 232 8513
imp 8514 89
imp 8515 89
all 8516
imp 8517 89
imp 8518 89
all 8519
imp 8520 89
+ 1120 1
= 8522 5
imp 8523 89
all 8524
imp 8525 89
imp 8521 8526
all 8527
imp 7714 1888
all 8529
all 8530
imp 8531 7734
imp 8532 89
imp 8533 89
imp 232 8534
imp 8535 89
imp 8536 89
all 8537
imp 8538 89
imp 8539 89
all 8540
imp 8541 89
imp 8542 8526
all 8543
imp 8528 8544
imp 7714 830
all 8546
all 8547
imp 8548 7734
imp 8549 89
imp 8550 89
imp 232 8551
imp 8552 89
imp 8553 89
all 8554
imp 8555 89
imp 8556 89
all 8557
imp 8558 89
= 8 1119
imp 8560 89
all 8561
imp 8562 89
imp 8559 8563
all 8564
imp 8565 89
imp 8566 2249
imp 2222 8567
imp 7761 8526
all 8569
imp 8528 8570
imp 7778 8563
all 8572
imp 8573 89
imp 8574 2377
imp 2222 8575
imp 8576 89
imp 8571 8577
imp 8578 89
imp 7526 8579
imp 8568 8580
imp 8545 8581
all 8582
all 8583
all 8584
all 8585
= 169 7636
imp 8587 89
all 8588
imp 8589 89
imp 8590 2162
all 8591
all 8592
s 7247
* 8594 5
s 8595
= 722 8596
imp 8597 89
all 8598
imp 8599 89
* 1 8596
+ 8601 112
= 17 8602
imp 8603 89
all 8604
imp 8605 89
imp 8606 89
imp 8600 8607
imp 8608 89
imp 8609 89
imp 8593 8610
imp 8611 89
imp 8612 89
imp 232 8613
imp 8614 89
imp 8615 89
all 8616
imp 8617 89
imp 8618 89
all 8619
imp 8620 89
imp 8621 2199
all 8622
imp 8590 1888
all 8624
all 8625
imp 8626 8610
imp 8627 89
imp 8628 89
imp 232 8629
imp 8630 89
imp 8631 89
all 8632
imp 8633 89
imp 8634 89
all 8635
imp 8636 89
imp 8637 2199
all 8638
imp 8623 8639
imp 8590 830
all 8641
all 8642
imp 8643 8610
imp 8644 89
imp 8645 89
imp 232 8646
imp 8647 89
imp 8648 89
all 8649
imp 8650 89
imp 8651 89
all 8652
imp 8653 89
imp 8654 2240
all 8655
imp 8656 89
imp 8657 2249
imp 2222 8658
imp 2295 7690
imp 8660 89
imp 8661 89
imp 7663 8662
imp 8663 89
imp 8664 89
all 8665
imp 8666 89
imp 8667 89
all 8668
imp 8669 89
imp 8670 89
all 8671
imp 8672 89
imp 8590 2099
all 8674
all 8675
imp 8676 8610
imp 8677 89
imp 8678 89
imp 232 8679
imp 8680 89
imp 8681 89
all 8682
imp 8683 89
imp 8684 89
all 8685
imp 8686 89
imp 8687 2199
all 8688
imp 8623 8689
imp 8590 1333
all 8691
all 8692
imp 8693 8610
imp 8694 89
imp 8695 89
imp 232 8696
imp 8697 89
imp 8698 89
all 8699
imp 8700 89
imp 8701 89
all 8702
imp 8703 89
imp 8704 2240
all 8705
imp 8706 89
imp 8707 2377
imp 2222 8708
imp 8709 89
imp 8690 8710
imp 8711 89
imp 8673 8712
imp 8659 8713
imp 8640 8714
all 8715
all 8716
all 8717
all 8718
all 8719
spec 2391 747 3034
spec 8720 576 8721
spec 8586 569 8722
spec 8507 252 8723
spec 8431 17 8724
spec 8339 1 8725
spec 8282 5 8726
mp 6715 8727 3034
mp 8172 8728 3034
= 169 1096
imp 8730 89
all 8731
imp 8732 89
+ 1101 17
= 252 8734
imp 8735 89
all 8736
imp 8737 89
imp 8738 89
imp 8733 8739
imp 8740 89
= 619 747
imp 8742 89
all 8743
imp 8744 89
* 618 252
s 8746
= 169 8747
imp 8748 89
all 8749
imp 8750 89
* 1 8747
+ 8752 17
= 569 8753
imp 8754 89
all 8755
imp 8756 89
imp 8757 89
imp 8751 8758
imp 8759 89
* 857 252
s 8761
= 7 8762
imp 8763 89
all 8764
imp 8765 89
* 1 8762
+ 8767 5
= 569 8768
imp 8769 89
all 8770
imp 8771 89
imp 8772 89
imp 8766 8773
imp 8774 89
imp 8775 2672
imp 8760 8776
imp 8745 8777
= 967 780
imp 8779 89
all 8780
imp 8781 89
* 620 569
s 8783
= 169 8784
imp 8785 89
all 8786
imp 8787 89
* 1 8784
+ 8789 17
= 576 8790
imp 8791 89
all 8792
imp 8793 89
imp 8794 89
imp 8788 8795
imp 8796 89
* 1570 569
s 8798
= 7 8799
imp 8800 89
all 8801
imp 8802 89
* 1 8799
+ 8804 5
= 576 8805
imp 8806 89
all 8807
imp 8808 89
imp 8809 89
imp 8803 8810
imp 8811 89
imp 8812 6871
imp 8797 8813
imp 8782 8814
all 8815
* 356 576
s 8817
= 169 8818
imp 8819 89
all 8820
imp 8821 89
* 1 8818
+ 8823 17
= 747 8824
imp 8825 89
all 8826
imp 8827 89
imp 8828 89
imp 8822 8829
imp 8830 89
* 1094 576
s 8832
= 7 8833
imp 8834 89
all 8835
imp 8836 89
* 1 8833
+ 8838 5
= 747 8839
imp 8840 89
all 8841
imp 8842 89
imp 8843 89
imp 8837 8844
imp 8845 89
imp 8846 7107
imp 8831 8847
imp 7018 8848
all 8849
all 8850
spec 8851 17 3034
spec 8816 1 8852
spec 8778 5 8853
mp 2396 8854 3034
mp 681 8855 3034
mp 8741 8856 3034
mp 8227 8729 8857
intro 8858
mp 8172 3034 3034
intro 8860
intro 8861
mp 8174 3034 8862
intro 8863
dne 8864
mp 8172 8859 8865
intro 8866
mp 6715 3034 3034
intro 8868
intro 8869
mp 8174 3034 8870
intro 8871
dne 8872
mp 6715 8867 8873
intro 8874
= 113 576
imp 8876 89
all 8877
imp 8878 89
= 128 747
imp 8880 89
all 8881
imp 8882 89
= 7 8747
imp 8884 89
all 8885
imp 8886 89
+ 8752 5
= 569 8888
imp 8889 89
all 8890
imp 8891 89
imp 8892 89
imp 8887 8893
imp 8894 89
+ 5 127
+ 8896 1
= 8897 747
imp 8898 89
all 8899
imp 8900 89
imp 6987 8901
imp 6966 8902
imp 8903 89
imp 6962 8904
imp 8905 89
imp 8895 8906
imp 8883 8907
spec 8908 1 3034
= 113 356
imp 8910 89
all 8911
imp 8912 89
= 128 618
imp 8914 89
all 8915
imp 8916 89
imp 1923 692
imp 8917 8918
spec 6375 168 6376
spec 8919 569 8920
spec 102 17 3034
mp 8913 8921 8922
mp 2396 8923 3034
mp 8879 8909 8924
mp 681 8925 3034
mp 8175 8875 8926
mp 8164 3034 8927
intro 8928
gen 8929
mp 8089 8119 8930
intro 8931
dne 8932
intro 8933
mp 740 8934 3034
intro 8935
intro 8936
gen 8937
intro 8938
gen 8939
mp 7858 8087 8940
intro 8941
intro 8942
gen 8943
gen 8944
gen 8945
gen 8946
gen 8947
gen 8948
mp 2527 7830 8949
intro 8950
imp 2408 1888
all 8952
all 8953
imp 8954 2444
imp 8955 89
imp 8956 89
imp 232 8957
imp 8958 89
imp 8959 89
all 8960
imp 8961 89
imp 8962 89
all 8963
imp 8964 89
imp 8965 2460
all 8966
imp 2462 8967
imp 2408 830
all 8969
all 8970
imp 8971 2444
imp 8972 89
imp 8973 89
imp 232 8974
imp 8975 89
imp 8976 89
all 8977
imp 8978 89
imp 8979 89
all 8980
imp 8981 89
imp 8982 2501
all 8983
imp 8984 89
+ 17 618
+ 8986 1
= 8987 569
imp 8988 89
all 8989
imp 8990 89
imp 8985 8991
imp 2483 8992
imp 8993 89
imp 8968 8994
imp 8995 89
imp 6645 4640
all 8997
all 8998
imp 8999 6681
imp 9000 89
imp 9001 89
imp 232 9002
imp 9003 89
imp 9004 89
all 9005
imp 9006 89
imp 9007 89
all 9008
imp 9009 89
imp 9010 6696
all 9011
imp 6698 9012
imp 6645 1275
all 9014
all 9015
imp 9016 6681
imp 9017 89
imp 9018 89
imp 232 9019
imp 9020 89
imp 9021 89
all 9022
imp 9023 89
imp 9024 89
all 9025
imp 9026 89
imp 9027 6737
all 9028
imp 9029 89
+ 112 620
+ 9031 1
= 9032 576
imp 9033 89
all 9034
imp 9035 89
imp 9030 9036
imp 6719 9037
imp 9038 89
imp 9013 9039
imp 9040 89
imp 6892 2162
all 9042
all 9043
imp 9044 6928
imp 9045 89
imp 9046 89
imp 232 9047
imp 9048 89
imp 9049 89
all 9050
imp 9051 89
imp 9052 89
all 9053
imp 9054 89
imp 9055 6943
all 9056
imp 6945 9057
imp 6892 963
all 9059
all 9060
imp 9061 6928
imp 9062 89
imp 9063 89
imp 232 9064
imp 9065 89
imp 9066 89
all 9067
imp 9068 89
imp 9069 89
all 9070
imp 9071 89
imp 9072 6984
all 9073
imp 9074 89
+ 127 846
+ 9076 1
= 9077 747
imp 9078 89
all 9079
imp 9080 89
imp 9075 9081
imp 6966 9082
imp 9083 89
imp 9058 9084
imp 9085 89
imp 1041 89
+ 5 1011
+ 9088 1
= 9089 780
imp 9090 89
all 9091
imp 9092 89
imp 7217 9093
imp 7196 9094
imp 9095 89
imp 7192 9096
imp 9097 89
= 1 127
mp 1050 3034 3034
intro 9100
intro 9101
mp 1052 3034 9102
intro 9103
dne 9104
mp 1048 9105 3034
refl 112
law 9107
subst 9099 112 127 9106 9108
imp 6892 2934
all 9110
all 9111
imp 9112 6928
imp 9113 89
imp 9114 89
imp 232 9115
imp 9116 89
imp 9117 89
all 9118
imp 9119 89
imp 9120 89
all 9121
imp 9122 89
imp 9123 6984
all 9124
imp 9125 89
+ 252 846
+ 9127 1
= 9128 747
imp 9129 89
all 9130
imp 9131 89
imp 9126 9132
imp 6966 9133
imp 6892 2424
all 9135
all 9136
imp 9137 6928
imp 9138 89
imp 9139 89
imp 232 9140
imp 9141 89
imp 9142 89
all 9143
imp 9144 89
imp 9145 89
all 9146
imp 9147 89
imp 9148 6943
all 9149
imp 6945 9150
mp 6945 3034 3034
intro 9152
mp 9151 3034 9153
= 169 2591
imp 9155 89
all 9156
imp 9157 89
imp 9158 2934
all 9159
all 9160
s 2641
= 2017 9162
imp 9163 89
all 9164
imp 9165 89
* 1 9162
+ 9167 569
= 17 9168
imp 9169 89
all 9170
imp 9171 89
imp 9172 89
imp 9166 9173
imp 9174 89
imp 9175 89
imp 9161 9176
imp 9177 89
imp 9178 89
imp 232 9179
imp 9180 89
imp 9181 89
all 9182
imp 9183 89
imp 9184 89
all 9185
imp 9186 89
= 2047 1523
imp 9188 89
imp 1041 9189
imp 9190 89
imp 9191 89
all 9192
imp 9193 89
imp 417 9194
imp 9195 89
imp 2046 9196
imp 9197 89
= 2166 0
imp 9199 191
= 289 1160
imp 9201 89
all 9202
imp 9203 89
= 7 1165
imp 9205 89
all 9206
imp 9207 89
+ 4192 1
* 943 569
+ 112 9210
= 9209 9211
imp 9212 89
imp 9208 9213
imp 9214 89
imp 9215 89
all 9216
imp 9217 89
imp 9204 9218
imp 9219 89
imp 9200 9220
imp 9221 89
imp 7121 3444
all 9223
all 9224
imp 9225 7157
imp 9226 89
imp 9227 89
imp 232 9228
imp 9229 89
imp 9230 89
all 9231
imp 9232 89
imp 9233 89
all 9234
imp 9235 89
imp 9236 7214
all 9237
imp 6557 9238
imp 9222 9239
imp 9198 9240
imp 9187 9241
imp 1115 3444
all 9243
all 9244
= 2195 1123
imp 9246 89
all 9247
imp 9248 89
+ 1128 576
= 17 9250
imp 9251 89
all 9252
imp 9253 89
imp 9254 89
imp 9249 9255
imp 9256 89
imp 9257 89
imp 9245 9258
imp 9259 89
imp 9260 89
imp 232 9261
imp 9262 89
imp 9263 89
all 9264
imp 9265 89
imp 9266 89
all 9267
imp 9268 89
= 127 0
imp 9270 909
= 7 569
imp 9272 89
all 9273
imp 9274 89
= 3924 942
imp 9276 89
imp 9275 9277
imp 9278 89
imp 9279 89
all 9280
imp 9281 89
imp 2009 9282
imp 9283 89
imp 9271 9284
imp 9285 89
* 1164 576
+ 17 9287
= 1178 9288
imp 9289 89
imp 1176 9290
imp 9291 89
imp 9292 89
all 9293
imp 9294 89
imp 1169 9295
imp 9296 89
imp 1162 9297
imp 9298 89
= 4418 5
imp 9300 89
all 9301
imp 9302 89
imp 7340 3491
all 9304
all 9305
imp 9306 7360
imp 9307 89
imp 9308 89
imp 232 9309
imp 9310 89
imp 9311 89
all 9312
imp 9313 89
imp 9314 89
all 9315
imp 9316 89
imp 9317 7417
all 9318
imp 9303 9319
imp 9299 9320
imp 9286 9321
imp 9269 9322
all 9323
imp 2586 3491
all 9325
all 9326
imp 9327 2608
imp 9328 89
imp 9329 89
imp 232 9330
imp 9331 89
imp 9332 89
all 9333
imp 9334 89
imp 9335 89
all 9336
imp 9337 89
* 1171 747
+ 17 9339
= 2642 9340
imp 9341 89
imp 2640 9342
imp 9343 89
imp 9344 89
all 9345
imp 9346 89
imp 2636 9347
imp 9348 89
imp 2632 9349
imp 9350 89
= 4094 5
imp 9352 89
all 9353
imp 9354 89
imp 7536 4330
all 9356
all 9357
imp 9358 7556
imp 9359 89
imp 9360 89
imp 232 9361
imp 9362 89
imp 9363 89
all 9364
imp 9365 89
imp 9366 89
all 9367
imp 9368 89
imp 9369 7609
all 9370
imp 9355 9371
imp 9351 9372
imp 2630 9373
imp 9338 9374
all 9375
all 9376
imp 6788 1275
all 9378
all 9379
imp 9380 6808
imp 9381 89
imp 9382 89
imp 232 9383
imp 9384 89
imp 9385 89
all 9386
imp 9387 89
imp 9388 89
all 9389
imp 9390 89
* 1120 127
+ 17 9392
= 6841 9393
imp 9394 89
imp 6840 9395
imp 9396 89
imp 9397 89
all 9398
imp 9399 89
imp 6836 9400
imp 9401 89
imp 6832 9402
imp 9403 89
imp 7714 963
all 9405
all 9406
imp 9407 7734
imp 9408 89
imp 9409 89
imp 232 9410
imp 9411 89
imp 9412 89
all 9413
imp 9414 89
imp 9415 89
all 9416
imp 9417 89
imp 9418 8563
all 9419
imp 692 9420
imp 9404 9421
imp 6830 9422
imp 9391 9423
all 9424
all 9425
all 9426
imp 7024 1275
all 9428
all 9429
imp 9430 7044
imp 9431 89
imp 9432 89
imp 232 9433
imp 9434 89
imp 9435 89
all 9436
imp 9437 89
imp 9438 89
all 9439
imp 9440 89
* 2591 127
+ 17 9442
= 7077 9443
imp 9444 89
imp 7076 9445
imp 9446 89
imp 9447 89
all 9448
imp 9449 89
imp 7072 9450
imp 9451 89
imp 7068 9452
imp 9453 89
imp 8590 963
all 9455
all 9456
imp 9457 8610
imp 9458 89
imp 9459 89
imp 232 9460
imp 9461 89
imp 9462 89
all 9463
imp 9464 89
imp 9465 89
all 9466
imp 9467 89
imp 9468 1634
all 9469
imp 692 9470
imp 9454 9471
imp 1569 9472
imp 9441 9473
all 9474
all 9475
all 9476
all 9477
spec 1645 780 3034
spec 9478 747 9479
spec 9427 127 9480
spec 9377 17 9481
spec 9324 5 9482
spec 9242 1 9483
mp 2284 9484 3034
mp 2295 9485 3034
mp 2320 9486 3034
mp 1048 9487 3034
mp 9125 3034 9488
intro 9489
dne 9490
intro 9491
intro 9492
mp 9134 9154 9493
intro 9494
subst 9098 127 112 9109 9495
intro 9496
spec 1230 1 3034
spec 1229 127 9498
mp 9087 9499 3034
mp 1048 9497 9500
mp 9086 3034 9501
intro 9502
= 8 252
imp 9504 89
all 9505
imp 9506 89
mp 1043 3034 3034
intro 9508
intro 9509
mp 1052 3034 9510
intro 9511
dne 9512
mp 1041 9513 3034
subst 9099 112 1 9514 9108
+ 5 846
+ 9516 1
= 9517 747
imp 9518 89
all 9519
imp 9520 89
imp 6987 9521
imp 6966 9522
imp 9199 909
* 1160 17
+ 9525 1
= 9526 9211
imp 9527 89
imp 9208 9528
imp 9529 89
imp 9530 89
all 9531
imp 9532 89
imp 9204 9533
imp 9534 89
imp 9524 9535
imp 9536 89
= 289 576
imp 9538 89
all 9539
imp 9540 89
imp 9270 2045
* 252 127
+ 9543 1
= 9544 942
imp 9545 89
imp 9275 9546
imp 9547 89
imp 9548 89
all 9549
imp 9550 89
imp 2009 9551
imp 9552 89
imp 9542 9553
imp 9554 89
imp 1161 908
* 1165 112
+ 9557 1
+ 127 9287
= 9558 9559
imp 9560 89
imp 1176 9561
imp 9562 89
imp 9563 89
all 9564
imp 9565 89
imp 1169 9566
imp 9567 89
imp 9556 9568
imp 9569 89
imp 9570 8297
imp 9555 9571
imp 9269 9572
imp 9541 9573
= 289 747
imp 9575 89
all 9576
imp 9577 89
= 2456 2594
imp 9579 89
all 9580
imp 9581 89
+ 2599 747
= 17 9583
imp 9584 89
all 9585
imp 9586 89
imp 9587 89
imp 9582 9588
imp 9589 89
imp 9590 89
imp 9327 9591
imp 9592 89
imp 9593 89
imp 232 9594
imp 9595 89
imp 9596 89
all 9597
imp 9598 89
imp 9599 89
all 9600
imp 9601 89
= 252 0
imp 9603 9270
= 7 576
imp 9605 89
all 9606
imp 9607 89
* 569 252
+ 9609 1
= 9610 1163
imp 9611 89
imp 9608 9612
imp 9613 89
imp 9614 89
all 9615
imp 9616 89
imp 2881 9617
imp 9618 89
imp 9604 9619
imp 9620 89
imp 2631 909
* 1172 17
+ 9623 1
+ 252 9339
= 9624 9625
imp 9626 89
imp 2640 9627
imp 9628 89
imp 9629 89
all 9630
imp 9631 89
imp 2636 9632
imp 9633 89
imp 9622 9634
imp 9635 89
imp 9636 7393
imp 9621 9637
imp 9602 9638
imp 9578 9639
all 9640
= 289 780
imp 9642 89
all 9643
imp 9644 89
imp 6788 4330
all 9646
all 9647
= 3348 6794
imp 9649 89
all 9650
imp 9651 89
+ 6799 780
= 17 9653
imp 9654 89
all 9655
imp 9656 89
imp 9657 89
imp 9652 9658
imp 9659 89
imp 9660 89
imp 9648 9661
imp 9662 89
imp 9663 89
imp 232 9664
imp 9665 89
imp 9666 89
all 9667
imp 9668 89
imp 9669 89
all 9670
imp 9671 89
= 569 0
imp 9673 908
= 7 747
imp 9675 89
all 9676
imp 9677 89
+ 5310 1
= 9679 1170
imp 9680 89
imp 9678 9681
imp 9682 89
imp 9683 89
all 9684
imp 9685 89
imp 9541 9686
imp 9687 89
imp 9674 9688
imp 9689 89
imp 6831 909
* 1121 17
+ 9692 1
* 1120 780
+ 112 9694
= 9693 9695
imp 9696 89
imp 6840 9697
imp 9698 89
imp 9699 89
all 9700
imp 9701 89
imp 6836 9702
imp 9703 89
imp 9691 9704
imp 9705 89
imp 9706 7589
imp 9690 9707
imp 9672 9708
imp 9645 9709
all 9710
all 9711
= 289 1523
imp 9713 89
all 9714
imp 9715 89
imp 7024 5241
all 9717
all 9718
= 2017 7030
imp 9720 89
all 9721
imp 9722 89
+ 7035 569
= 17 9724
imp 9725 89
all 9726
imp 9727 89
imp 9728 89
imp 9723 9729
imp 9730 89
imp 9731 89
imp 9719 9732
imp 9733 89
imp 9734 89
imp 232 9735
imp 9736 89
imp 9737 89
all 9738
imp 9739 89
imp 9740 89
all 9741
imp 9742 89
= 2047 1119
imp 9744 89
imp 1041 9745
imp 9746 89
imp 9747 89
all 9748
imp 9749 89
imp 417 9750
imp 9751 89
imp 2046 9752
imp 9753 89
imp 7067 909
* 2592 17
+ 9756 1
* 2591 1523
+ 112 9758
= 9757 9759
imp 9760 89
imp 7076 9761
imp 9762 89
imp 9763 89
all 9764
imp 9765 89
imp 7072 9766
imp 9767 89
imp 9755 9768
imp 9769 89
imp 9770 8569
imp 9754 9771
imp 9743 9772
imp 9716 9773
all 9774
all 9775
all 9776
= 2017 7249
imp 9778 89
all 9779
imp 9780 89
+ 7254 569
= 17 9782
imp 9783 89
all 9784
imp 9785 89
imp 9786 89
imp 9781 9787
imp 9788 89
imp 9789 89
imp 7246 9790
imp 9791 89
imp 9792 89
imp 232 9793
imp 9794 89
imp 9795 89
all 9796
imp 9797 89
imp 9798 89
all 9799
imp 9800 89
= 2047 2590
imp 9802 89
imp 1041 9803
imp 9804 89
imp 9805 89
all 9806
imp 9807 89
imp 417 9808
imp 9809 89
imp 2046 9810
imp 9811 89
imp 7286 909
* 6792 17
+ 9814 1
+ 112 7297
= 9815 9816
imp 9817 89
imp 7295 9818
imp 9819 89
imp 9820 89
all 9821
imp 9822 89
imp 7291 9823
imp 9824 89
imp 9813 9825
imp 9826 89
+ 2591 1
= 9828 5
imp 9829 89
all 9830
imp 9831 89
imp 8687 9832
imp 9827 9833
imp 9812 9834
imp 9801 9835
imp 2009 9836
all 9837
all 9838
all 9839
all 9840
= 2017 7449
imp 9842 89
all 9843
imp 9844 89
+ 7454 569
= 17 9846
imp 9847 89
all 9848
imp 9849 89
imp 9850 89
imp 9845 9851
imp 9852 89
imp 9853 89
imp 7446 9854
imp 9855 89
imp 9856 89
imp 232 9857
imp 9858 89
imp 9859 89
all 9860
imp 9861 89
imp 9862 89
all 9863
imp 9864 89
imp 7486 909
* 7028 17
+ 9867 1
+ 112 7497
= 9868 9869
imp 9870 89
imp 7495 9871
imp 9872 89
imp 9873 89
all 9874
imp 9875 89
imp 7491 9876
imp 9877 89
imp 9866 9878
imp 9879 89
s 7439
= 169 9881
imp 9882 89
all 9883
imp 9884 89
imp 9885 2099
all 9886
all 9887
s 7447
* 9889 5
s 9890
= 722 9891
imp 9892 89
all 9893
imp 9894 89
* 1 9891
+ 9896 112
= 17 9897
imp 9898 89
all 9899
imp 9900 89
imp 9901 89
imp 9895 9902
imp 9903 89
imp 9904 89
imp 9888 9905
imp 9906 89
imp 9907 89
imp 232 9908
imp 9909 89
imp 9910 89
all 9911
imp 9912 89
imp 9913 89
all 9914
imp 9915 89
imp 9916 2130
imp 9880 9917
imp 2058 9918
imp 9865 9919
imp 2009 9920
all 9921
all 9922
all 9923
all 9924
all 9925
spec 2141 1524 3034
spec 9926 780 9927
spec 9841 252 9928
spec 9777 112 9929
spec 9712 17 9930
spec 9641 5 9931
spec 9574 1 9932
mp 2881 9933 3034
mp 9187 9934 3034
mp 9198 9935 3034
mp 9537 9936 3034
mp 6959 9937 3034
intro 9938
gen 9939
intro 9940
mp 6962 3034 9941
+ 252 569
+ 9943 1
= 9944 747
imp 9945 89
all 9946
imp 9947 89
= 9517 9943
imp 9949 89
all 9950
imp 9951 89
+ 17 1011
+ 9953 1
+ 569 576
= 9954 9955
imp 9956 89
all 9957
imp 9958 89
+ 9955 1
= 9960 5
imp 9961 89
all 9962
imp 9963 89
= 9954 5
imp 9965 89
all 9966
imp 9967 89
imp 9964 9968
imp 9959 9969
+ 112 1017
+ 9971 1
= 9972 17
imp 9973 89
all 9974
imp 9975 89
= 9972 5
imp 9977 89
all 9978
imp 9979 89
imp 108 9980
imp 9976 9981
all 9982
+ 127 252
+ 1 620
spec 125 9985 3034
spec 9983 9984 9986
spec 9970 576 9987
+ 6 569
+ 9989 1
= 9990 9943
imp 9991 89
all 9992
imp 9993 89
= 9517 9989
imp 9995 89
all 9996
imp 9997 89
+ 168 576
= 9954 9999
imp 10000 89
all 10001
imp 10002 89
+ 9999 1
= 10004 5
imp 10005 89
all 10006
imp 10007 89
imp 10008 9968
imp 10003 10009
+ 193 252
spec 9983 10011 9986
spec 10010 9984 10012
= 9985 10011
= 9516 1
imp 10015 9968
spec 110 9985 3034
spec 10016 10011 10017
+ 51 6041
= 1 9989
= 9989 1
+ 289 252
+ 3775 1
+ 51 8
= 10023 10024
all 10025
spec 23 51 3034
spec 10026 1 10027
spec 10025 252 10028
+ 1 569
= 9989 10030
= 6 1
+ 1 51
spec 15 1 3034
spec 14 51 10034
= 1 3805
= 3805 1
+ 1 0
s 10038
= 3813 193
add0 1
law 10041
refl 10039
law 10043
subst 10040 10038 1 10042 10044
addS 1 0
law 10046
subst 10037 10039 193 10045 10047
refl 10033
law 10049
subst 10036 10033 193 10048 10050
subst 10032 10033 289 10035 10051
refl 10011
law 10053
subst 10031 193 289 10052 10054
subst 10021 10022 10019 10029 10055
subst 10020 10011 10019 10056 10054
+ 51 252
+ 1 10058
+ 5 289
= 10060 10024
spec 34 1 3034
spec 33 51 10062
spec 10061 252 10063
= 9516 8
= 846 1
= 3933 10030
spec 15 252 3034
spec 10067 51 10068
+ 569 51
= 1 10070
= 10070 1
= 5696 193
add0 252
law 10074
refl 5657
law 10076
subst 10073 5656 252 10075 10077
addS 252 0
law 10079
subst 10072 5657 620 10078 10080
refl 6095
law 10082
subst 10071 6095 620 10081 10083
subst 10066 6095 10058 10069 10084
refl 9985
law 10086
subst 10065 620 10058 10085 10087
subst 10015 10059 10019 10064 10088
subst 10015 10019 10011 10057 10089
mp 10014 10018 10090
mp 9998 10013 10091
= 9944 9943
imp 10093 89
all 10094
imp 10095 89
= 10004 9955
imp 10097 89
all 10098
imp 10099 89
imp 9964 10008
imp 10100 10101
+ 356 747
+ 10103 1
= 10104 17
imp 10105 89
all 10106
imp 10107 89
= 10104 5
imp 10109 89
all 10110
imp 10111 89
imp 108 10112
imp 10108 10113
all 10114
spec 125 10011 3034
spec 10115 9984 10116
spec 10102 9984 10117
= 10004 4043
imp 10119 89
all 10120
imp 10121 89
imp 9303 10122
imp 740 10123
+ 356 17
+ 10125 1
+ 576 5
= 10126 10127
imp 10128 89
all 10129
imp 10130 89
imp 108 10131
imp 2396 10132
all 10133
+ 618 17
+ 10135 1
= 10136 135
imp 10137 89
all 10138
imp 10139 89
imp 108 10140
imp 1484 10141
all 10142
all 10143
spec 144 193 3034
spec 10144 127 10145
spec 10134 252 10146
spec 10124 252 10147
mp 1041 10148 3034
spec 92 252 3034
mp 6609 10149 10150
mp 9994 10118 10151
= 9984 9984
= 9943 1
imp 10154 9964
spec 110 9984 3034
spec 10155 9984 10156
refl 9984
law 10158
mp 10153 10157 10159
mp 10096 10152 10160
mp 9994 10092 10161
mp 9952 9988 10162
mp 9948 10163 3034
intro 10164
mp 6966 3034 3034
mp 9126 10166 3034
mp 9948 10165 10167
intro 10168
imp 9236 89
all 10170
spec 5081 2166 5082
= 25 942
imp 10173 89
all 10174
imp 10175 89
= 128 17
imp 10177 89
all 10178
imp 10179 89
imp 108 692
imp 10180 10181
all 10182
spec 125 5 3034
spec 10183 1 10184
spec 123 1523 10185
= 619 7143
imp 10187 89
all 10188
imp 10189 89
+ 7148 127
= 17 10191
imp 10192 89
all 10193
imp 10194 89
imp 10195 89
imp 10190 10196
imp 10197 89
imp 10198 89
imp 8302 10199
imp 10200 89
imp 10201 89
imp 232 10202
imp 10203 89
imp 10204 89
all 10205
imp 10206 89
imp 10207 89
all 10208
imp 10209 89
imp 7340 1275
all 10211
all 10212
= 967 7346
imp 10214 89
all 10215
imp 10216 89
+ 7351 252
= 17 10218
imp 10219 89
all 10220
imp 10221 89
imp 10222 89
imp 10217 10223
imp 10224 89
imp 10225 89
imp 10213 10226
imp 10227 89
imp 10228 89
imp 232 10229
imp 10230 89
imp 10231 89
all 10232
imp 10233 89
imp 10234 89
all 10235
imp 10236 89
imp 9317 121
imp 10237 10238
imp 7536 963
all 10240
all 10241
= 619 7542
imp 10243 89
all 10244
imp 10245 89
+ 7547 127
= 17 10247
imp 10248 89
all 10249
imp 10250 89
imp 10251 89
imp 10246 10252
imp 10253 89
imp 10254 89
imp 10242 10255
imp 10256 89
imp 10257 89
imp 232 10258
imp 10259 89
imp 10260 89
all 10261
imp 10262 89
imp 10263 89
all 10264
imp 10265 89
imp 9369 108
imp 10266 10267
all 10268
imp 5791 1377
imp 10270 89
imp 10271 89
imp 232 10272
imp 10273 89
imp 10274 89
all 10275
imp 10276 89
imp 10277 89
all 10278
imp 10279 89
imp 5266 108
imp 10280 10281
all 10282
all 10283
imp 1259 3444
all 10285
all 10286
imp 10287 1377
imp 10288 89
imp 10289 89
imp 232 10290
imp 10291 89
imp 10292 89
all 10293
imp 10294 89
imp 10295 89
all 10296
imp 10297 89
imp 10298 1741
all 10299
all 10300
all 10301
imp 692 10302
spec 1747 17 3034
spec 10303 569 10304
mp 8879 10305 3034
spec 10284 1160 10306
spec 10269 5 10307
spec 10239 1 10308
mp 10210 10309 3034
mp 9236 10310 3034
mp 108 10186 10311
spec 9318 1 3034
mp 9236 10313 3034
mp 7214 10312 10314
mp 10176 3034 10315
intro 10316
gen 10317
mp 10171 10172 10318
intro 10319
dne 10320
intro 10321
gen 10322
mp 6986 3034 10323
intro 10324
mp 9126 10169 10325
intro 10326
intro 10327
mp 9523 9942 10328
intro 10329
subst 9098 1 112 9515 10330
intro 10331
= 25 168
imp 10333 89
all 10334
imp 10335 89
imp 186 108
imp 10336 10337
spec 125 1 3034
spec 124 193 10339
spec 10338 127 10340
spec 102 1 3034
mp 102 10341 10342
mp 1041 10343 3034
mp 9507 10332 10344
intro 10345
imp 186 302
imp 4541 10347
imp 108 302
imp 298 10349
all 10350
spec 125 51 3034
spec 10351 193 10352
spec 10348 127 10353
spec 4796 1 4797
mp 97 10355 6390
mp 293 10354 10356
mp 1041 10357 3034
mp 2009 10346 10358
mp 9086 3034 10359
intro 10360
mp 9087 9503 10361
intro 10362
dne 10363
intro 10364
mp 1053 3034 3034
intro 10366
intro 10367
mp 2321 3034 10368
intro 10369
dne 10370
mp 1053 10365 10371
intro 10372
mp 2320 3034 3034
intro 10374
intro 10375
mp 2321 3034 10376
intro 10377
dne 10378
mp 2320 10373 10379
intro 10380
mp 2322 3034 3034
intro 10382
intro 10383
mp 2324 3034 10384
intro 10385
dne 10386
mp 2322 10381 10387
intro 10388
mp 2295 3034 3034
intro 10390
intro 10391
mp 2324 3034 10392
intro 10393
dne 10394
mp 2295 10389 10395
intro 10396
mp 2325 3034 3034
intro 10398
intro 10399
mp 2327 3034 10400
intro 10401
dne 10402
mp 2325 10397 10403
intro 10404
mp 2284 3034 3034
intro 10406
intro 10407
mp 2327 3034 10408
intro 10409
dne 10410
mp 2284 10405 10411
intro 10412
mp 2328 10413 3034
mp 9086 3034 10414
intro 10415
gen 10416
mp 2330 3034 10417
intro 10418
dne 10419
mp 9041 3034 10420
intro 10421
gen 10422
mp 2333 3034 10423
intro 10424
dne 10425
mp 8996 3034 10426
intro 10427
gen 10428
mp 2336 3034 10429
intro 10430
dne 10431
intro 10432
intro 10433
intro 10434
gen 10435
gen 10436
gen 10437
gen 10438
gen 10439
gen 10440
gen 10441
mp 2392 8951 10442
intro 10443
imp 2255 830
all 10445
all 10446
imp 10447 4244
imp 10448 89
imp 10449 89
imp 232 10450
imp 10451 89
imp 10452 89
all 10453
imp 10454 89
imp 10455 89
all 10456
imp 10457 89
imp 2255 1888
all 10459
all 10460
= 722 2259
imp 10462 89
all 10463
imp 10464 89
+ 2264 112
= 17 10466
imp 10467 89
all 10468
imp 10469 89
imp 10470 89
imp 10465 10471
imp 10472 89
imp 10473 89
imp 10461 10474
imp 10475 89
imp 10476 89
imp 232 10477
imp 10478 89
imp 10479 89
all 10480
imp 10481 89
imp 10482 89
all 10483
imp 10484 89
imp 6696 89
imp 7117 10486
imp 10487 89
imp 10488 89
imp 10485 10489
imp 10490 89
imp 10491 89
imp 10458 10492
imp 10493 89
imp 10494 89
all 10495
imp 10496 89
imp 10497 89
all 10498
imp 10499 89
imp 10500 89
all 10501
imp 9158 830
all 10503
all 10504
= 619 9162
imp 10506 89
all 10507
imp 10508 89
+ 9167 127
= 17 10510
imp 10511 89
all 10512
imp 10513 89
imp 10514 89
imp 10509 10515
imp 10516 89
imp 10517 89
imp 10505 10518
imp 10519 89
imp 10520 89
imp 232 10521
imp 10522 89
imp 10523 89
all 10524
imp 10525 89
imp 10526 89
all 10527
imp 10528 89
imp 9158 1888
all 10530
all 10531
= 722 9162
imp 10533 89
all 10534
imp 10535 89
+ 9167 112
= 17 10537
imp 10538 89
all 10539
imp 10540 89
imp 10541 89
imp 10536 10542
imp 10543 89
imp 10544 89
imp 10532 10545
imp 10546 89
imp 10547 89
imp 232 10548
imp 10549 89
imp 10550 89
all 10551
imp 10552 89
imp 10553 89
all 10554
imp 10555 89
imp 10556 1927
imp 10557 89
imp 10558 89
imp 10529 10559
imp 10560 89
imp 10561 89
all 10562
imp 10563 89
imp 10564 89
all 10565
imp 10566 89
imp 10567 89
all 10568
imp 10569 89
spec 1942 569 3034
spec 10570 252 10571
= 2195 17
imp 10573 89
all 10574
imp 10575 89
= 2456 112
imp 10577 89
all 10578
imp 10579 89
= 3348 127
imp 10581 89
all 10582
imp 10583 89
= 3365 17
imp 10585 89
all 10586
imp 10587 89
imp 108 6943
imp 10588 10589
= 7169 17
imp 10591 89
all 10592
imp 10593 89
imp 108 7173
imp 10594 10595
all 10596
spec 125 1017 3034
spec 10597 1 10598
spec 10590 112 10599
mp 6696 10600 3034
imp 2255 2162
all 10602
all 10603
= 2017 2259
imp 10605 89
all 10606
imp 10607 89
+ 2264 569
= 17 10609
imp 10610 89
all 10611
imp 10612 89
imp 10613 89
imp 10608 10614
imp 10615 89
imp 10616 89
imp 10604 10617
imp 10618 89
imp 10619 89
imp 232 10620
imp 10621 89
imp 10622 89
all 10623
imp 10624 89
imp 10625 89
all 10626
imp 10627 89
imp 9158 4640
all 10629
all 10630
imp 10631 10518
imp 10632 89
imp 10633 89
imp 232 10634
imp 10635 89
imp 10636 89
all 10637
imp 10638 89
imp 10639 89
all 10640
imp 10641 89
imp 9158 2424
all 10643
all 10644
imp 10645 10545
imp 10646 89
imp 10647 89
imp 232 10648
imp 10649 89
imp 10650 89
all 10651
imp 10652 89
imp 10653 89
all 10654
imp 10655 89
imp 10656 108
imp 10642 10657
imp 1115 2162
all 10659
all 10660
= 619 1123
imp 10662 89
all 10663
imp 10664 89
+ 1128 127
= 17 10666
imp 10667 89
all 10668
imp 10669 89
imp 10670 89
imp 10665 10671
imp 10672 89
imp 10673 89
imp 10661 10674
imp 10675 89
imp 10676 89
imp 232 10677
imp 10678 89
imp 10679 89
all 10680
imp 10681 89
imp 10682 89
all 10683
imp 10684 89
imp 1115 6661
all 10686
all 10687
= 722 1123
imp 10689 89
all 10690
imp 10691 89
+ 1128 112
= 17 10693
imp 10694 89
all 10695
imp 10696 89
imp 10697 89
imp 10692 10698
imp 10699 89
imp 10700 89
imp 10688 10701
imp 10702 89
imp 10703 89
imp 232 10704
imp 10705 89
imp 10706 89
all 10707
imp 10708 89
imp 10709 89
all 10710
imp 10711 89
imp 10712 108
imp 10685 10713
all 10714
imp 4766 1377
imp 10716 89
imp 10717 89
imp 232 10718
imp 10719 89
imp 10720 89
all 10721
imp 10722 89
imp 10723 89
all 10724
imp 10725 89
imp 1259 6908
all 10727
all 10728
imp 10729 1294
imp 10730 89
imp 10731 89
imp 232 10732
imp 10733 89
imp 10734 89
all 10735
imp 10736 89
imp 10737 89
all 10738
imp 10739 89
imp 10740 108
imp 10726 10741
all 10742
all 10743
= 722 620
imp 10745 89
all 10746
imp 10747 89
imp 1259 6661
all 10749
all 10750
imp 10751 1377
imp 10752 89
imp 10753 89
imp 232 10754
imp 10755 89
imp 10756 89
all 10757
imp 10758 89
imp 10759 89
all 10760
imp 10761 89
imp 10762 1741
all 10763
all 10764
all 10765
imp 1923 10766
spec 1747 168 3034
spec 10767 618 10768
= 113 252
imp 10770 89
all 10771
imp 10772 89
= 619 6
imp 10774 89
all 10775
imp 10776 89
imp 692 10777
spec 175 17 3034
spec 10778 127 10779
* 1524 112
+ 10781 1
+ 569 3113
= 10782 10783
imp 10784 89
all 10785
imp 10786 89
imp 10773 10787
imp 10787 10773
imp 10789 89
imp 10788 10790
imp 3105 9270
+ 2308 1
= 10793 10783
imp 10794 89
imp 3110 10795
imp 10796 89
imp 10797 89
all 10798
imp 10799 89
imp 3104 10800
imp 10801 89
imp 10792 10802
imp 10803 89
= 289 943
imp 10805 89
all 10806
imp 10807 89
= 1524 0
imp 10809 9603
= 7 1164
imp 10811 89
all 10812
imp 10813 89
+ 9210 1
+ 576 3139
= 10815 10816
imp 10817 89
imp 10814 10818
imp 10819 89
imp 10820 89
all 10821
imp 10822 89
imp 10808 10823
imp 10824 89
imp 10810 10825
imp 10826 89
+ 3448 1
= 10828 10816
imp 10829 89
all 10830
imp 10831 89
imp 1634 10832
imp 10832 1634
imp 10834 89
imp 10833 10835
imp 10836 89
imp 10827 10837
imp 10808 10838
= 289 1164
imp 10840 89
all 10841
imp 10842 89
= 943 0
imp 10844 909
= 7 1171
imp 10846 89
all 10847
imp 10848 89
* 1164 17
+ 10850 1
* 1163 1523
+ 747 10852
= 10851 10853
imp 10854 89
imp 10849 10855
imp 10856 89
imp 10857 89
all 10858
imp 10859 89
imp 10843 10860
imp 10861 89
imp 10845 10862
imp 10863 89
+ 4263 1
= 10865 10853
imp 10866 89
all 10867
imp 10868 89
imp 204 10869
imp 10869 204
imp 10871 89
imp 10870 10872
imp 10873 89
imp 10864 10874
imp 10843 10875
all 10876
* 1170 942
+ 780 10878
= 915 10879
imp 10880 89
imp 914 10881
imp 10882 89
imp 10883 89
all 10884
imp 10885 89
imp 550 10886
imp 10887 89
imp 910 10888
imp 10889 89
= 1507 10879
imp 10891 89
all 10892
imp 10893 89
imp 204 10894
imp 10894 204
imp 10896 89
imp 10895 10897
imp 10898 89
imp 10890 10899
imp 550 10900
all 10901
all 10902
+ 252 3076
spec 1521 10904 3034
spec 10903 968 10905
spec 10877 127 10906
spec 10839 17 10907
spec 293 780 3034
mp 3104 10908 10909
mp 10804 10910 3034
mp 10789 3034 3034
intro 10912
intro 10913
mp 10791 10911 10914
intro 10915
dne 10916
s 10783
+ 10918 1
= 10919 10781
imp 10920 89
all 10921
imp 10922 89
* 3113 576
+ 780 10924
s 10925
+ 10926 1
= 10927 10925
imp 10928 89
all 10929
imp 10930 89
* 3076 569
+ 747 10932
spec 181 10933 3034
* 10781 576
+ 10935 1
= 10936 10925
imp 10937 89
all 10938
imp 10939 89
= 10927 10935
imp 10941 89
all 10942
imp 10943 89
* 3139 747
+ 1523 10945
s 10946
+ 10947 1
* 943 127
* 10949 747
= 10948 10950
imp 10951 89
all 10952
imp 10953 89
+ 10950 1
= 10955 5
imp 10956 89
all 10957
imp 10958 89
= 10948 5
imp 10960 89
all 10961
imp 10962 89
imp 10959 10963
imp 10954 10964
* 10852 780
+ 942 10966
s 10967
+ 10968 1
= 10969 17
imp 10970 89
all 10971
imp 10972 89
= 10969 5
imp 10974 89
all 10975
imp 10976 89
imp 108 10977
imp 10973 10978
all 10979
* 3074 569
s 10933
spec 125 10982 3034
spec 10980 10981 10983
spec 10965 10933 10984
* 576 10918
+ 10986 1
= 10987 10935
imp 10988 89
all 10989
imp 10990 89
= 10927 10986
imp 10992 89
all 10993
imp 10994 89
s 10816
* 747 10996
= 10948 10997
imp 10998 89
all 10999
imp 11000 89
+ 10997 1
= 11002 5
imp 11003 89
all 11004
imp 11005 89
imp 11006 10963
imp 11001 11007
s 10904
* 569 11009
spec 10980 11010 10983
spec 11008 10981 11011
= 10927 10926
imp 11013 89
all 11014
imp 11015 89
= 10948 10947
imp 11017 89
all 11018
imp 11019 89
imp 10963 10963
imp 11020 11021
spec 10980 10982 10983
spec 11022 11010 11023
= 10982 10982
= 10926 1
imp 11026 10963
spec 110 10982 3034
spec 11027 10982 11028
refl 10982
law 11030
mp 11025 11029 11031
mp 11016 11024 11032
* 576 846
+ 11034 10924
+ 11035 1
= 11036 10986
imp 11037 89
all 11038
imp 11039 89
= 10927 11035
imp 11041 89
all 11042
imp 11043 89
* 747 1011
+ 11045 10945
= 10948 11046
imp 11047 89
all 11048
imp 11049 89
+ 11046 1
= 11051 5
imp 11052 89
all 11053
imp 11054 89
imp 11055 10963
imp 11050 11056
* 569 620
+ 11058 10932
spec 10980 11059 10983
spec 11057 11010 11060
+ 10924 1
= 11062 10924
imp 11063 89
all 11064
imp 11065 89
= 3348 11034
imp 11067 89
all 11068
imp 11069 89
= 3365 11045
imp 11071 89
all 11072
imp 11073 89
+ 10945 1
= 11075 5
imp 11076 89
all 11077
imp 11078 89
+ 11045 5
= 10948 11080
imp 11081 89
all 11082
imp 11083 89
imp 11079 11084
imp 11074 11085
* 780 1017
= 7169 11087
imp 11088 89
all 11089
imp 11090 89
+ 942 17
s 11092
+ 11093 1
+ 11087 5
= 11094 11095
imp 11096 89
all 11097
imp 11098 89
imp 108 11099
imp 11091 11100
all 11101
= 7372 112
imp 11103 89
all 11104
imp 11105 89
+ 1163 17
s 11107
+ 11108 1
= 11109 135
imp 11110 89
all 11111
imp 11112 89
imp 108 11113
imp 11106 11114
all 11115
all 11116
spec 1495 747 3034
spec 11117 11058 11118
spec 11102 10932 11119
spec 11086 10932 11120
imp 9673 9603
* 576 569
+ 11123 1
= 11124 780
imp 11125 89
imp 9678 11126
imp 11127 89
imp 11128 89
all 11129
imp 11130 89
imp 9541 11131
imp 11132 89
imp 11122 11133
imp 11134 89
= 576 0
imp 11136 191
= 7 780
imp 11138 89
all 11139
imp 11140 89
* 747 5
+ 11142 1
= 11143 1523
imp 11144 89
imp 11141 11145
imp 11146 89
imp 11147 89
all 11148
imp 11149 89
imp 9578 11150
imp 11151 89
imp 11137 11152
imp 11153 89
* 747 6
= 3365 11155
imp 11156 89
all 11157
imp 11158 89
imp 11154 11159
imp 9578 11160
= 894 942
imp 11162 89
imp 480 11163
imp 11164 89
imp 11165 89
all 11166
imp 11167 89
imp 298 11168
imp 11169 89
imp 932 11170
imp 11171 89
= 7169 1497
imp 11173 89
all 11174
imp 11175 89
imp 11172 11176
imp 298 11177
all 11178
spec 1505 747 3034
spec 11179 569 11180
spec 11161 252 11181
= 3348 4264
imp 11183 89
all 11184
imp 11185 89
+ 4269 780
= 17 11187
imp 11188 89
all 11189
imp 11190 89
imp 11191 89
imp 11186 11192
imp 11193 89
imp 11194 89
imp 4262 11195
imp 11196 89
imp 11197 89
imp 232 11198
imp 11199 89
imp 11200 89
all 11201
imp 11202 89
imp 11203 89
all 11204
imp 11205 89
= 169 2590
imp 11207 89
all 11208
imp 11209 89
imp 11210 4330
all 11211
all 11212
* 1171 5
s 11214
= 722 11215
imp 11216 89
all 11217
imp 11218 89
* 1 11215
+ 11220 112
= 17 11221
imp 11222 89
all 11223
imp 11224 89
imp 11225 89
imp 11219 11226
imp 11227 89
imp 11228 89
imp 11213 11229
imp 11230 89
imp 11231 89
imp 232 11232
imp 11233 89
imp 11234 89
all 11235
imp 11236 89
imp 11237 89
all 11238
imp 11239 89
imp 11240 302
imp 5446 302
all 11242
spec 1765 576 3034
mp 9578 11244 3034
spec 11243 780 11245
spec 11241 569 11246
mp 11206 11247 3034
mp 9541 11182 11248
mp 11135 11249 3034
mp 11070 11121 11250
spec 92 10932 3034
mp 11066 11251 11252
mp 11044 11061 11253
= 11059 11010
= 11035 1
imp 11256 11055
spec 110 11059 3034
spec 11257 11010 11258
* 252 569
* 576 780
* 569 11261
+ 569 11262
+ 11260 11263
= 1 10986
= 10986 1
+ 252 11261
+ 51 11267
* 569 11268
* 747 1523
+ 569 11270
+ 51 11271
* 576 11272
= 11273 1
+ 11260 11262
+ 569 11275
* 569 576
+ 11277 1
+ 576 11278
+ 11277 4418
= 11279 11280
+ 747 8
+ 5 4094
= 11282 11283
all 11284
spec 34 569 3034
spec 11285 11260 11286
spec 11281 11262 11287
* 569 51
* 569 11267
+ 11289 11290
* 576 51
* 576 11271
+ 11292 11293
= 11294 1
+ 569 11290
+ 576 11293
= 11297 4418
= 11293 1
+ 9609 11262
* 576 11270
+ 11123 11301
+ 1 11301
= 11302 11303
* 576 1
= 11305 5859
spec 66 569 3034
spec 11306 252 11307
refl 11300
law 11309
subst 11304 9609 11260 11308 11310
* 576 3933
+ 11123 11305
= 11312 11313
* 747 8
+ 11142 3664
= 11315 11316
all 11317
spec 74 569 3034
spec 11318 252 11319
spec 11314 11261 11320
subst 11299 11300 11275 11311 11321
refl 11296
law 11323
subst 11298 11290 11275 11322 11324
+ 1 11293
= 11294 11326
spec 53 569 3034
refl 11291
law 11329
subst 11327 11289 569 11328 11330
subst 11295 11296 11276 11325 11331
* 576 289
+ 11292 11305
= 11333 11334
spec 11318 51 11319
spec 11335 11267 11336
subst 11274 11291 11276 11332 11337
subst 11274 11276 11264 11288 11338
= 10986 11305
= 10918 1
+ 11267 51
+ 11271 51
= 11343 1
+ 51 11261
+ 252 11345
+ 569 289
+ 51 3933
= 11347 11348
+ 576 8
+ 5 4418
= 11350 11351
all 11352
spec 34 252 3034
spec 11353 51 11354
spec 11349 11261 11355
+ 11261 51
+ 252 11357
+ 11270 51
+ 569 11359
= 11360 3933
+ 11270 1
+ 1 11270
= 11362 11363
spec 15 11261 3034
spec 11364 51 11365
refl 11358
law 11367
subst 11361 11357 11345 11366 11368
+ 11271 1
+ 569 11362
= 11370 11371
+ 10127 1
= 11373 11350
all 11374
spec 23 252 3034
spec 11375 11261 11376
spec 11372 51 11377
subst 11344 11358 11346 11369 11378
subst 11344 11346 11268 11356 11379
s 11267
= 1 11343
+ 11267 0
s 11383
+ 11271 0
s 11385
= 11386 193
add0 11267
law 11388
refl 11384
law 11390
subst 11387 11383 11267 11389 11391
addS 11267 0
law 11393
subst 11344 11384 11381 11392 11394
refl 11342
law 11396
subst 11382 11342 11381 11395 11397
= 10918 193
= 10783 3933
* 1523 1
* 1 1523
= 11401 11402
spec 66 780 3034
spec 11403 576 11404
refl 10904
law 11406
subst 11400 3076 11261 11405 11407
refl 11009
law 11409
subst 11399 10904 11267 11408 11410
subst 11341 11381 11342 11398 11411
subst 11341 11342 11268 11380 11412
refl 11010
law 11414
subst 11340 11009 11268 11413 11415
subst 11266 11269 11264 11339 11416
subst 11265 11010 11264 11417 11415
+ 11260 569
+ 11419 11262
+ 11277 576
+ 11421 1
= 11422 11280
* 576 747
+ 11424 5
+ 11425 1
+ 11424 8
= 11426 11427
all 11428
spec 23 11260 3034
spec 11429 569 11430
spec 11423 11262 11431
+ 11419 10932
+ 11421 10924
= 11434 11422
= 10924 1
* 11261 569
* 11270 576
= 11438 1
* 569 780
* 576 11440
* 576 1523
* 747 11442
= 11443 1
* 11277 780
* 11424 1
* 576 3664
= 11446 11447
* 11142 1
* 747 59
= 11449 11450
all 11451
spec 86 569 3034
spec 11452 576 11453
spec 11448 780 11454
* 11123 780
* 747 576
* 11457 1523
= 11458 11402
spec 3666 569 3667
refl 11456
law 11461
subst 11459 11123 11277 11460 11462
= 1 11458
* 11457 1
* 747 11305
= 11465 11466
* 780 5
* 11468 1
* 780 59
= 11469 11470
all 11471
spec 86 576 3034
spec 11472 569 11473
spec 11467 780 11474
subst 11464 11456 11441 11475 11462
subst 11444 11456 11445 11463 11476
subst 11444 11445 11262 11455 11477
* 780 569
* 576 11479
* 1523 576
* 747 11481
= 11482 3664
spec 11403 569 11404
refl 11480
law 11485
subst 11483 11479 11440 11484 11486
* 11270 1
* 747 11401
= 11488 11489
spec 11472 780 11473
spec 11490 569 11491
subst 11439 11480 11441 11487 11492
subst 11439 11441 11262 11478 11493
= 10924 5859
refl 10932
law 11496
subst 11495 3076 11261 11405 11497
subst 11436 11437 11262 11494 11498
refl 11433
law 11500
subst 11435 10932 11262 11499 11501
+ 1 10924
= 11035 11503
= 11034 1
* 569 10058
+ 51 569
* 576 11507
= 11508 1
+ 569 11260
+ 1 576
= 4418 11511
spec 15 569 3034
spec 11512 11260 11513
+ 11289 9609
+ 11292 11123
= 11516 1
+ 569 9609
+ 576 11123
= 11519 4418
refl 11518
law 11521
subst 11520 9609 11260 11308 11522
+ 1 11123
= 11516 11524
refl 11515
law 11526
subst 11525 11289 569 11328 11527
subst 11517 11518 11510 11523 11528
spec 11335 252 11336
subst 11509 11515 11510 11529 11530
subst 11509 11510 11419 11514 11531
= 11034 11305
refl 11058
law 11534
subst 11533 620 10058 10085 11535
subst 11505 11506 11419 11532 11536
refl 11059
law 11538
subst 11504 11058 11419 11537 11539
subst 11256 11433 11420 11502 11540
subst 11256 11420 11264 11432 11541
subst 11256 11264 11010 11418 11542
mp 11255 11259 11543
mp 11040 11254 11544
mp 10995 11033 11545
mp 10995 11012 11546
= 10987 10986
imp 11548 89
all 11549
imp 11550 89
= 11002 10997
imp 11552 89
all 11553
imp 11554 89
imp 11006 11006
imp 11555 11556
s 10853
* 780 11558
+ 11559 1
= 11560 17
imp 11561 89
all 11562
imp 11563 89
= 11560 5
imp 11565 89
all 11566
imp 11567 89
imp 108 11568
imp 11564 11569
all 11570
spec 125 11010 3034
spec 11571 11010 11572
spec 11557 10981 11573
= 11010 11010
imp 11266 11006
spec 110 11010 3034
spec 11576 11010 11577
mp 11575 11578 11415
mp 11551 11574 11579
* 576 10781
+ 11581 1
= 11582 10935
imp 11583 89
all 11584
imp 11585 89
= 10987 11581
imp 11587 89
all 11588
imp 11589 89
* 747 10949
= 11002 11591
imp 11592 89
all 11593
imp 11594 89
+ 11591 1
= 11596 5
imp 11597 89
all 11598
imp 11599 89
imp 11600 11006
imp 11595 11601
* 569 3074
spec 11571 11603 11572
spec 11602 10981 11604
= 4418 576
imp 11606 89
all 11607
imp 11608 89
= 4094 747
imp 11610 89
all 11611
imp 11612 89
+ 10996 1
= 11614 5
imp 11615 89
all 11616
imp 11617 89
= 11002 11142
imp 11619 89
all 11620
imp 11621 89
imp 11618 11622
imp 11613 11623
= 8389 780
imp 11625 89
all 11626
imp 11627 89
* 780 17
+ 11629 1
= 11630 11468
imp 11631 89
all 11632
imp 11633 89
imp 108 11634
imp 11628 11635
all 11636
+ 1523 1
= 11638 112
imp 11639 89
all 11640
imp 11641 89
* 1523 17
+ 11643 1
= 11644 148
imp 11645 89
all 11646
imp 11647 89
imp 108 11648
imp 11642 11649
all 11650
all 11651
spec 157 569 3034
spec 11652 569 11653
spec 11637 11009 11654
spec 11624 3074 11655
spec 92 569 3034
mp 11609 11656 11657
mp 10923 11658 3034
mp 11590 11605 11659
= 11603 10981
= 11581 1
imp 11662 11600
spec 110 11603 3034
spec 11663 10981 11664
* 17 569
* 17 11440
+ 11666 11667
= 1 10935
= 10935 1
* 17 780
+ 17 11671
* 11672 569
+ 112 6254
* 11674 576
= 11675 1
* 11671 569
+ 11666 11677
* 112 576
* 6254 576
+ 11679 11680
+ 11679 1
= 11681 11682
= 11680 1
* 17 11479
* 112 11481
= 11686 311
refl 11685
law 11688
subst 11687 11479 11440 11484 11689
* 6254 1
* 112 11401
= 11691 11692
spec 3717 780 3718
spec 11693 569 11694
subst 11684 11685 11667 11690 11695
refl 11678
law 11697
subst 11683 11677 11667 11696 11698
* 11674 1
+ 311 11691
= 11700 11701
* 6105 1
+ 3579 59
= 11703 11704
all 11705
spec 80 17 3034
spec 11706 11671 11707
spec 11702 569 11708
subst 11676 11678 11668 11699 11709
= 10935 5859
= 10781 1
+ 51 780
* 11713 17
+ 51 1523
* 11715 112
= 11716 1
+ 2534 11629
* 1523 112
+ 7898 11719
= 11720 1
+ 17 11629
+ 112 11719
= 11723 113
spec 11403 17 11404
refl 11722
law 11726
subst 11724 11629 11671 11725 11727
+ 1 11719
= 11720 11729
spec 56 17 3034
refl 11718
law 11732
subst 11730 2534 17 11731 11733
subst 11721 11722 11672 11728 11734
* 11715 1
+ 55 11401
= 11736 11737
spec 4086 780 4087
spec 11738 17 11739
subst 11717 11718 11672 11735 11740
= 10781 1306
= 1524 1
+ 780 51
+ 1 1523
= 11638 11745
spec 15 780 3034
spec 11746 51 11747
+ 1523 51
= 1 11749
= 11749 1
+ 780 0
s 11752
+ 1523 0
s 11754
= 11755 193
add0 780
law 11757
refl 11753
law 11759
subst 11756 11752 780 11758 11760
addS 780 0
law 11762
subst 11751 11753 968 11761 11763
refl 11744
law 11765
subst 11750 11744 968 11764 11766
subst 11743 11744 11713 11748 11767
refl 3074
law 11769
subst 11742 968 11713 11768 11770
subst 11712 11714 11672 11741 11771
refl 10981
law 11773
subst 11711 3074 11672 11772 11774
subst 11670 11673 11668 11710 11775
subst 11669 10981 11668 11776 11774
* 569 11672
* 576 11674
= 11779 1
* 569 11671
+ 3938 11781
* 576 6254
+ 5310 11783
= 11784 1
+ 11666 11781
+ 11679 11783
= 11787 11682
= 11783 1
* 11666 780
* 11679 1
* 112 11305
= 11791 11792
spec 3717 569 3718
spec 11793 780 11794
* 3938 780
* 5310 1523
= 11797 11402
spec 11306 17 11307
refl 11796
law 11800
subst 11798 3938 11666 11799 11801
= 1 11797
* 5310 1
* 576 311
= 11804 11805
spec 11452 17 11453
spec 11806 780 11807
subst 11803 11796 11781 11808 11801
subst 11789 11796 11790 11802 11809
subst 11789 11790 11667 11795 11810
refl 11786
law 11812
subst 11788 11781 11667 11811 11813
+ 1 11783
= 11784 11815
refl 11782
law 11817
subst 11816 3938 11666 11799 11818
subst 11785 11786 11668 11814 11819
* 576 113
+ 5310 11305
= 11821 11822
spec 11318 17 11319
spec 11823 11671 11824
subst 11780 11782 11668 11820 11825
= 11581 11305
refl 11603
law 11828
subst 11827 3074 11672 11772 11829
subst 11662 11778 11668 11826 11830
subst 11662 11668 10981 11777 11831
mp 11661 11665 11832
mp 11586 11660 11833
mp 10991 11580 11834
mp 10991 11547 11835
mp 10944 10985 11836
+ 17 10924
+ 11838 1
= 11839 10925
imp 11840 89
all 11841
imp 11842 89
= 10936 11838
imp 11844 89
all 11845
imp 11846 89
+ 112 10945
= 10955 11848
imp 11849 89
all 11850
imp 11851 89
+ 11848 1
= 11853 5
imp 11854 89
all 11855
imp 11856 89
imp 11857 10959
imp 11852 11858
* 1179 780
+ 11860 1
= 11861 17
imp 11862 89
all 11863
imp 11864 89
= 11861 5
imp 11866 89
all 11867
imp 11868 89
imp 108 11869
imp 11865 11870
all 11871
+ 5 10932
spec 125 10981 3034
spec 11872 11873 11874
spec 11859 10933 11875
imp 9158 1275
all 11877
all 11878
= 967 9162
imp 11880 89
all 11881
imp 11882 89
+ 9167 252
= 17 11884
imp 11885 89
all 11886
imp 11887 89
imp 11888 89
imp 11883 11889
imp 11890 89
imp 11891 89
imp 11879 11892
imp 11893 89
imp 11894 89
imp 232 11895
imp 11896 89
imp 11897 89
all 11898
imp 11899 89
imp 11900 89
all 11901
imp 11902 89
* 10949 5
+ 11904 1
* 3139 5
+ 112 11906
= 11905 11907
imp 11908 89
all 11909
imp 11910 89
imp 11240 11911
imp 11903 11912
imp 1118 10674
imp 11914 89
imp 11915 89
imp 232 11916
imp 11917 89
imp 11918 89
all 11919
imp 11920 89
imp 11921 89
all 11922
imp 11923 89
= 169 1110
imp 11925 89
all 11926
imp 11927 89
imp 11928 5241
all 11929
all 11930
* 1120 5
s 11932
= 722 11933
imp 11934 89
all 11935
imp 11936 89
* 1 11933
+ 11938 112
= 17 11939
imp 11940 89
all 11941
imp 11942 89
imp 11943 89
imp 11937 11944
imp 11945 89
imp 11946 89
imp 11931 11947
imp 11948 89
imp 11949 89
imp 232 11950
imp 11951 89
imp 11952 89
all 11953
imp 11954 89
imp 11955 89
all 11956
imp 11957 89
* 1179 5
+ 11959 1
* 10852 5
+ 17 11961
= 11960 11962
imp 11963 89
all 11964
imp 11965 89
imp 11958 11966
imp 11924 11967
all 11968
imp 5811 1793
imp 11970 89
imp 11971 89
imp 232 11972
imp 11973 89
imp 11974 89
all 11975
imp 11976 89
imp 11977 89
all 11978
imp 11979 89
imp 1259 5503
all 11981
all 11982
imp 11983 1294
imp 11984 89
imp 11985 89
imp 232 11986
imp 11987 89
imp 11988 89
all 11989
imp 11990 89
imp 11991 89
all 11992
imp 11993 89
* 356 569
* 11995 5
+ 11996 1
* 112 942
* 11998 5
+ 17 11999
= 11997 12000
imp 12001 89
all 12002
imp 12003 89
imp 11994 12004
imp 11980 12005
all 12006
all 12007
imp 1774 3444
all 12009
all 12010
imp 12011 1793
imp 12012 89
imp 12013 89
imp 232 12014
imp 12015 89
imp 12016 89
all 12017
imp 12018 89
imp 12019 89
all 12020
imp 12021 89
* 8817 5
+ 12023 1
= 12024 1994
imp 12025 89
all 12026
imp 12027 89
imp 1305 12028
imp 12022 12029
all 12030
all 12031
all 12032
spec 2004 17 3034
spec 12033 576 12034
spec 12008 780 12035
spec 11969 5 12036
spec 11913 569 12037
mp 10458 12038 3034
mp 11206 12039 3034
mp 11847 11876 12040
= 113 1523
imp 12042 89
all 12043
imp 12044 89
+ 1523 5
= 11853 12046
imp 12047 89
all 12048
imp 12049 89
imp 11079 12050
imp 12045 12051
+ 942 5
= 134 12053
imp 12054 89
all 12055
imp 12056 89
imp 108 12057
imp 8468 12058
all 12059
= 1044 112
imp 12061 89
all 12062
imp 12063 89
+ 252 17
+ 12065 1
= 12066 135
imp 12067 89
all 12068
imp 12069 89
imp 108 12070
imp 12064 12071
all 12072
all 12073
spec 144 5 3034
spec 12074 747 12075
spec 12060 10932 12076
spec 12052 10932 12077
mp 7117 12078 3034
mp 11066 12079 11252
mp 11843 12041 12080
mp 10940 11837 12081
mp 10931 10934 12082
intro 12083
dne 12084
intro 12085
imp 10787 89
+ 10949 1
= 12088 5
imp 12089 89
all 12090
imp 12091 89
imp 12092 89
= 7 10949
imp 12094 89
all 12095
imp 12096 89
imp 12093 12097
spec 616 3074 3034
spec 12098 10904 12099
mp 12087 12100 3034
mp 10923 12086 12101
intro 12102
dne 12103
mp 10787 10917 12104
mp 10773 10780 12105
mp 10748 10769 12106
spec 10744 968 12107
spec 10715 1 12108
spec 10658 112 12109
mp 10485 12110 3034
mp 10628 12111 3034
mp 421 10601 12112
intro 12113
mp 6696 3034 3034
intro 12115
intro 12116
mp 10487 3034 12117
intro 12118
dne 12119
mp 6696 12114 12120
intro 12121
mp 7117 3034 3034
intro 12123
intro 12124
mp 10487 3034 12125
intro 12126
dne 12127
mp 7117 12122 12128
intro 12129
mp 10488 3034 3034
intro 12131
intro 12132
mp 10490 3034 12133
intro 12134
dne 12135
mp 10488 12130 12136
intro 12137
mp 10485 3034 3034
intro 12139
intro 12140
mp 10490 3034 12141
intro 12142
dne 12143
mp 10485 12138 12144
intro 12145
mp 10491 3034 3034
intro 12147
intro 12148
mp 10493 3034 12149
intro 12150
dne 12151
mp 10491 12146 12152
intro 12153
mp 10458 3034 3034
intro 12155
intro 12156
mp 10493 3034 12157
intro 12158
dne 12159
mp 10458 12154 12160
intro 12161
mp 10494 12162 3034
mp 10584 3034 12163
intro 12164
gen 12165
mp 10496 3034 12166
intro 12167
dne 12168
mp 10580 3034 12169
intro 12170
gen 12171
mp 10499 3034 12172
intro 12173
dne 12174
mp 10576 3034 12175
intro 12176
gen 12177
mp 10502 10572 12178
intro 12179
dne 12180
intro 12181
intro 12182
intro 12183
intro 12184
intro 12185
gen 12186
gen 12187
gen 12188
gen 12189
gen 12190
gen 12191
gen 12192
mp 2142 10444 12193
intro 12194
imp 2842 963
all 12196
all 12197
= 619 2848
imp 12199 89
all 12200
imp 12201 89
+ 2853 127
= 17 12203
imp 12204 89
all 12205
imp 12206 89
imp 12207 89
imp 12202 12208
imp 12209 89
imp 12210 89
imp 12198 12211
imp 12212 89
imp 12213 89
imp 232 12214
imp 12215 89
imp 12216 89
all 12217
imp 12218 89
imp 12219 89
all 12220
imp 12221 89
* 2566 5
+ 12223 1
* 484 5
+ 17 12225
= 12224 12226
imp 12227 89
all 12228
imp 12229 89
imp 1831 12230
imp 12222 12231
all 12232
all 12233
imp 2002 12234
all 12235
imp 1947 1275
all 12237
all 12238
imp 12239 4656
imp 12240 89
imp 12241 89
imp 232 12242
imp 12243 89
imp 12244 89
all 12245
imp 12246 89
imp 12247 89
all 12248
imp 12249 89
imp 236 830
all 12251
all 12252
imp 12253 1349
imp 12254 89
imp 12255 89
imp 232 12256
imp 12257 89
imp 12258 89
all 12259
imp 12260 89
imp 12261 89
all 12262
imp 12263 89
* 4059 5
+ 12265 1
* 0 112
* 12267 5
+ 17 12268
= 12266 12269
imp 12270 89
all 12271
imp 12272 89
imp 12264 12273
imp 12250 12274
all 12275
all 12276
ind 2002
* 4062 17
+ 12279 1
* 0 127
* 12281 17
+ 5 12282
= 12280 12283
imp 12284 89
all 12285
imp 12286 89
= 2017 1952
imp 12288 89
all 12289
imp 12290 89
+ 1957 569
= 17 12292
imp 12293 89
all 12294
imp 12295 89
imp 12296 89
imp 12291 12297
imp 12298 89
imp 12299 89
imp 12239 12300
imp 12301 89
imp 12302 89
imp 232 12303
imp 12304 89
imp 12305 89
all 12306
imp 12307 89
imp 12308 89
all 12309
imp 12310 89
imp 1947 963
all 12312
all 12313
= 967 1952
imp 12315 89
all 12316
imp 12317 89
+ 1957 252
= 17 12319
imp 12320 89
all 12321
imp 12322 89
imp 12323 89
imp 12318 12324
imp 12325 89
imp 12326 89
imp 12314 12327
imp 12328 89
imp 12329 89
imp 232 12330
imp 12331 89
imp 12332 89
all 12333
imp 12334 89
imp 12335 89
all 12336
imp 12337 89
imp 12314 1966
imp 12339 89
imp 12340 89
imp 232 12341
imp 12342 89
imp 12343 89
all 12344
imp 12345 89
imp 12346 89
all 12347
imp 12348 89
imp 12349 1450
imp 12338 12350
imp 1947 2934
all 12352
all 12353
imp 12354 4656
imp 12355 89
imp 12356 89
imp 232 12357
imp 12358 89
imp 12359 89
all 12360
imp 12361 89
imp 12362 89
all 12363
imp 12364 89
imp 12354 1966
imp 12366 89
imp 12367 89
imp 232 12368
imp 12369 89
imp 12370 89
all 12371
imp 12372 89
imp 12373 89
all 12374
imp 12375 89
imp 12376 104
imp 12365 12377
all 12378
imp 10287 1294
imp 12380 89
imp 12381 89
imp 232 12382
imp 12383 89
imp 12384 89
all 12385
imp 12386 89
imp 12387 89
all 12388
imp 12389 89
imp 12390 104
imp 10298 12391
all 12392
all 12393
spec 1393 112 3034
spec 12394 51 12395
spec 12379 5 12396
spec 12351 112 12397
mp 12250 12398 3034
spec 1977 112 3034
mp 12311 12399 12400
subst 1414 5 112 12401 5956
* 4062 5
+ 12403 1
* 12281 5
+ 252 12405
= 12404 12406
imp 12407 89
all 12408
imp 12409 89
imp 5646 1361
spec 1363 17 3034
spec 12411 1 12412
mp 12264 12413 3034
subst 5059 1 51 12414 5061
* 7898 51
* 0 17
* 12417 51
+ 112 12418
= 12416 12419
* 4059 51
= 12421 1
* 4062 51
+ 12423 1
= 12424 5
imp 12425 89
all 12426
imp 12427 89
imp 12422 12428
spec 110 12416 3034
spec 12429 12419 12430
* 12267 51
+ 127 12432
= 1 12433
= 12433 1
= 12433 128
= 12432 1
* 0 51
spec 49 51 3034
= 12432 52
spec 49 17 3034
refl 12418
law 12442
subst 12440 12417 0 12441 12443
subst 12437 12438 0 12439 12444
refl 12419
law 12446
subst 12436 12418 0 12445 12447
subst 12435 5777 112 8056 12448
subst 12434 12419 112 12449 12447
spec 53 112 3034
= 12421 52
spec 56 112 3034
refl 12416
law 12454
subst 12452 7898 112 12453 12455
subst 12422 3556 112 12451 12456
subst 12422 112 12419 12450 12457
mp 12420 12431 12458
subst 12410 51 1 12415 12459
subst 12287 112 5 12402 12460
intro 12461
intro 12462
gen 12463
gen 12464
mp 12277 12278 12465
= 169 1017
imp 12467 89
all 12468
imp 12469 89
imp 12470 2934
all 12471
all 12472
s 1581
= 722 12474
imp 12475 89
all 12476
imp 12477 89
* 1 12474
+ 12479 112
= 17 12480
imp 12481 89
all 12482
imp 12483 89
imp 12484 89
imp 12478 12485
imp 12486 89
imp 12487 89
imp 12473 12488
imp 12489 89
imp 12490 89
imp 232 12491
imp 12492 89
imp 12493 89
all 12494
imp 12495 89
imp 12496 89
all 12497
imp 12498 89
= 17 3996
imp 12500 89
imp 12499 12501
imp 12502 89
imp 12503 89
all 12504
imp 4581 2934
all 12506
all 12507
imp 12508 4601
imp 12509 89
imp 12510 89
imp 232 12511
imp 12512 89
imp 12513 89
all 12514
imp 12515 89
imp 12516 89
all 12517
imp 12518 89
imp 1843 3444
all 12520
all 12521
imp 12522 1904
imp 12523 89
imp 12524 89
imp 232 12525
imp 12526 89
imp 12527 89
all 12528
imp 12529 89
imp 12530 89
all 12531
imp 12532 89
imp 12533 5838
imp 12534 89
imp 12535 89
all 12536
imp 12537 89
imp 12519 12538
spec 5868 168 5869
spec 12539 5 12540
mp 12222 12541 3034
* 857 569
* 12543 17
+ 12544 1
* 8746 17
+ 112 12546
= 12545 12547
imp 12548 89
all 12549
imp 12550 89
imp 4830 4940
imp 12552 89
imp 12553 89
imp 232 12554
imp 12555 89
imp 12556 89
all 12557
imp 12558 89
imp 12559 89
all 12560
imp 12561 89
imp 12562 12501
imp 12563 89
imp 12564 89
all 12565
imp 12470 963
all 12567
all 12568
= 619 12474
imp 12570 89
all 12571
imp 12572 89
+ 12479 127
= 17 12574
imp 12575 89
all 12576
imp 12577 89
imp 12578 89
imp 12573 12579
imp 12580 89
imp 12581 89
imp 12569 12582
imp 12583 89
imp 12584 89
imp 232 12585
imp 12586 89
imp 12587 89
all 12588
imp 12589 89
imp 12590 89
all 12591
imp 12592 89
imp 1843 2934
all 12594
all 12595
imp 12596 1904
imp 12597 89
imp 12598 89
imp 232 12599
imp 12600 89
imp 12601 89
all 12602
imp 12603 89
imp 12604 89
all 12605
imp 12606 89
imp 4898 5170
imp 12608 89
imp 12609 89
imp 232 12610
imp 12611 89
imp 12612 89
all 12613
imp 12614 89
imp 12615 89
all 12616
imp 12617 89
imp 12618 5838
imp 12619 89
imp 12620 89
all 12621
imp 12622 89
imp 12607 12623
spec 5868 112 5869
spec 12624 5 12625
mp 12593 12626 3034
* 1570 576
* 12628 112
+ 12629 1
* 8783 112
+ 127 12631
= 12630 12632
imp 12633 89
all 12634
imp 12635 89
* 1008 747
* 12637 127
+ 12638 1
* 846 576
* 12640 127
+ 5 12641
= 12639 12642
imp 12643 89
all 12644
imp 12645 89
subst 9099 112 1318 3034 9108
* 12637 5
+ 12648 1
* 12640 5
+ 3704 12650
= 12649 12651
imp 12652 89
all 12653
imp 12654 89
refl 17
law 12656
subst 1395 17 3996 3034 12657
* 12628 1318
* 620 576
* 12660 576
* 12661 5
* 11260 576
* 12663 5
+ 12662 12664
+ 12659 12665
+ 12666 1
* 8783 1318
+ 3702 12668
+ 12669 12665
= 12667 12670
imp 12671 89
all 12672
imp 12673 89
* 12637 3702
+ 12675 5
+ 12676 1
* 12640 3702
+ 3704 12678
+ 12679 5
= 12677 12680
imp 12681 89
all 12682
imp 12683 89
+ 12675 1
= 12685 12679
imp 12686 89
all 12687
imp 12688 89
imp 12684 12689
* 618 569
* 12691 569
* 12692 1
* 127 252
* 12694 569
* 12695 1
+ 12693 12696
* 1012 780
* 12698 3704
+ 12699 5
+ 12700 1
= 12701 18
imp 12702 89
all 12703
imp 12704 89
+ 12699 1
= 12706 17
imp 12707 89
all 12708
imp 12709 89
imp 12705 12710
all 12711
* 8746 3996
+ 1318 12713
* 12543 3996
spec 166 12715 3034
spec 12712 12714 12716
spec 12690 12697 12717
* 12660 5
* 12719 576
* 216 576
* 12721 569
* 12722 1279
+ 12720 12723
+ 12724 1
= 12725 12670
imp 12726 89
all 12727
imp 12728 89
= 12667 12724
imp 12730 89
all 12731
imp 12732 89
* 846 747
* 12734 747
* 12735 17
* 11277 747
* 12737 17
+ 12736 12738
+ 12675 12739
+ 12740 1
* 12734 17
* 12742 747
* 216 747
* 12744 576
* 846 17
* 12745 12746
+ 12743 12747
= 12741 12748
imp 12749 89
all 12750
imp 12751 89
+ 12748 1
= 12753 5
imp 12754 89
all 12755
imp 12756 89
= 12741 5
imp 12758 89
all 12759
imp 12760 89
imp 12757 12761
imp 12752 12762
+ 12714 12697
* 1011 780
* 12765 780
* 12766 112
* 11424 780
* 12768 112
+ 12767 12769
+ 12699 12770
+ 12771 1
= 12772 17
imp 12773 89
all 12774
imp 12775 89
= 12772 5
imp 12777 89
all 12778
imp 12779 89
imp 108 12780
imp 12776 12781
all 12782
* 12691 1
* 12784 569
* 216 569
* 12786 252
* 12787 628
+ 12785 12788
+ 12715 12697
spec 125 12790 3034
spec 12783 12789 12791
spec 12763 12764 12792
= 12790 12789
= 12666 1
imp 12795 12761
spec 110 12790 3034
spec 12796 12789 12797
* 127 11260
* 1 12799
* 569 569
* 127 12801
* 1 12802
* 1 11260
* 1 12801
+ 12804 12805
+ 12804 12806
+ 12803 12807
+ 12800 12808
+ 12800 12809
= 1 12724
= 12724 1
+ 12803 12805
+ 12804 12804
+ 12800 12814
+ 12800 12815
+ 12813 12816
* 576 576
* 252 12818
* 5 12819
* 5 12818
+ 12820 12821
* 252 11277
* 5 12823
* 5 11277
+ 12825 12825
+ 12824 12826
+ 12824 12827
+ 12822 12828
= 12829 1
+ 12800 12807
+ 12800 12831
+ 12803 12832
+ 12825 12821
+ 12825 12834
+ 12824 12835
+ 12824 12836
+ 12820 12837
= 12838 1
+ 12803 12831
+ 12800 12840
+ 12820 12836
+ 12824 12842
+ 12824 1
= 12843 12844
+ 12820 12844
+ 12820 1
+ 12824 12847
= 12846 12848
* 747 747
* 569 12850
* 17 12851
+ 12852 8
+ 12852 1
+ 5 12854
= 12853 12855
all 12856
spec 34 12803 3034
spec 12857 12800 12858
spec 12849 12807 12859
refl 12841
law 12861
subst 12845 12840 12809 12860 12862
spec 12849 12831 12859
subst 12839 12841 12810 12863 12864
+ 12805 12816
+ 12803 12866
+ 12821 12828
+ 12820 12868
= 12869 12847
= 12868 1
+ 12805 12815
+ 12800 12872
+ 12821 12827
+ 12824 12874
= 12875 12844
= 12874 1
+ 12805 12814
+ 12800 12878
+ 12821 12826
+ 12824 12880
= 12881 12844
= 12880 1
+ 12805 12804
+ 12804 12884
+ 12821 12825
+ 12825 12886
+ 12825 1
= 12887 12888
+ 12821 1
+ 1 12821
= 12890 12891
spec 15 12805 3034
spec 12892 12804 12893
refl 12885
law 12895
subst 12889 12884 12806 12894 12896
+ 12821 12888
+ 12825 12890
= 12898 12899
* 17 12850
+ 12901 8
+ 12901 1
+ 5 12903
= 12902 12904
all 12905
spec 34 12805 3034
spec 12906 12804 12907
spec 12900 12804 12908
subst 12883 12885 12807 12897 12909
refl 12879
law 12911
subst 12882 12878 12807 12910 12912
+ 12821 12844
+ 12824 12890
= 12914 12915
spec 12906 12800 12907
spec 12916 12814 12917
subst 12877 12879 12831 12913 12918
refl 12873
law 12920
subst 12876 12872 12831 12919 12921
spec 12916 12815 12917
subst 12871 12873 12832 12922 12923
refl 12867
law 12925
subst 12870 12866 12832 12924 12926
+ 12822 1
+ 12820 12890
= 12928 12929
+ 12852 5
+ 12931 1
= 12932 12853
all 12933
spec 23 12803 3034
spec 12934 12805 12935
spec 12930 12816 12936
subst 12830 12867 12833 12927 12937
subst 12830 12833 12810 12865 12938
+ 12813 12788
+ 12822 12723
= 12941 12928
= 12723 1
+ 11260 11260
+ 1 5973
* 12944 12945
+ 11277 11277
+ 5 253
* 12947 12948
= 12949 1
+ 12800 12804
+ 12951 12951
+ 12824 12825
+ 12953 12953
= 12954 1
+ 12804 12951
+ 12800 12956
+ 12825 12953
+ 12824 12958
= 12959 12844
+ 12825 12844
+ 12824 12888
= 12961 12962
* 17 11424
+ 12964 8
+ 12964 1
+ 5 12966
= 12965 12967
all 12968
spec 34 12804 3034
spec 12969 12800 12970
spec 12963 12804 12971
refl 12957
law 12973
subst 12960 12956 12815 12972 12974
+ 12953 1
= 12976 12962
* 569 11424
* 17 12978
+ 12979 5
+ 12980 1
+ 12979 8
= 12981 12982
all 12983
spec 23 12800 3034
spec 12984 12804 12985
spec 12977 12951 12986
subst 12955 12957 12816 12975 12987
* 11260 12945
+ 12989 12989
* 11277 12948
+ 12991 12991
= 12992 1
+ 12951 12989
+ 12953 12991
= 12995 12976
= 12991 1
+ 12804 12800
+ 1 12825
= 12888 12999
spec 15 12804 3034
spec 13000 12800 13001
* 11260 1
* 11260 5973
+ 13003 13004
* 11277 5
* 11277 253
+ 13006 13007
= 13008 1
+ 12804 13004
+ 12825 13007
= 13011 12888
= 13007 1
* 127 569
* 1 13014
* 252 13015
* 5 3525
* 569 13017
= 13018 1
* 252 13014
* 1 13020
* 569 3525
* 5 13022
= 13023 59
= 13022 1
* 252 3711
= 13003 13026
spec 4011 252 4012
spec 13027 569 13028
* 9543 569
* 9609 576
= 13031 5859
spec 3727 127 3728
refl 13030
law 13034
subst 13032 9543 12694 13033 13035
= 1 13031
* 9609 1
* 569 3988
= 13038 13039
spec 3741 127 3742
spec 13040 569 13041
subst 13037 13030 13020 13042 13035
subst 13025 13030 12695 13036 13043
subst 13025 12695 12799 13029 13044
refl 13021
law 13046
subst 13024 13020 12799 13045 13047
* 3996 13014
* 1318 1
* 5 3711
= 13050 13051
spec 85 252 5969
spec 13052 13014 13053
* 3988 13014
* 4007 3525
* 1 3525
= 13056 13057
spec 3727 1 3728
refl 13055
law 13060
subst 13058 3988 3996 13059 13061
= 1 13056
spec 3741 1 3742
spec 4010 13014 13064
subst 13063 13055 13016 13065 13061
subst 13019 13055 13049 13062 13066
subst 13019 13049 13021 13054 13067
subst 13019 13021 12800 13048 13068
* 569 5973
* 252 13070
* 576 253
* 569 13072
= 13073 3711
= 13072 1
* 1 5881
* 5 2071
= 13077 59
spec 11306 127 11307
refl 13076
law 13080
subst 13078 5881 13014 13079 13081
* 3726 127
* 815 1
* 5 11305
= 13084 13085
spec 85 569 5969
spec 13086 127 13087
* 3711 127
* 3737 252
= 13090 3996
spec 11306 1 11307
refl 13089
law 13093
subst 13091 3711 3726 13092 13094
= 1 13090
spec 11452 1 11453
spec 3740 127 13097
subst 13096 13089 13070 13098 13094
subst 13075 13089 13083 13095 13099
subst 13075 13083 13076 13088 13100
subst 13075 13076 13015 13082 13101
refl 13071
law 13103
subst 13074 13070 13015 13102 13104
* 11277 1
* 569 11305
= 13106 13107
spec 3741 569 3742
spec 13108 5973 13109
subst 13013 13071 13016 13105 13110
subst 13013 13016 12800 13069 13111
refl 13010
law 13113
subst 13012 13004 12800 13112 13114
+ 1 13007
= 13008 13116
= 13006 1
* 252 3726
* 569 815
= 13120 1
* 3996 569
spec 13052 569 13053
* 3988 569
* 4007 576
= 13125 5859
refl 13124
law 13127
subst 13126 3988 3996 13059 13128
= 1 13125
spec 4010 569 13064
subst 13130 13124 13119 13131 13128
subst 13121 13124 13122 13129 13132
subst 13121 13122 12804 13123 13133
* 569 3737
= 13135 3711
refl 13026
law 13137
subst 13136 3711 3726 13092 13138
spec 13108 1 13109
subst 13118 13026 13119 13139 13140
subst 13118 13119 12804 13134 13141
refl 13005
law 13143
subst 13117 13003 12804 13142 13144
subst 13009 13010 12998 13115 13145
* 11277 8
+ 13006 13106
= 13147 13148
* 11424 8
* 11424 5
+ 13151 11446
= 13150 13152
all 13153
spec 74 11260 3034
spec 13154 1 13155
spec 13149 5973 13156
subst 12997 13005 12998 13146 13157
subst 12997 12998 12951 13002 13158
refl 12994
law 13160
subst 12996 12989 12951 13159 13161
+ 1 12991
= 12992 13163
refl 12990
law 13165
subst 13164 12989 12951 13159 13166
subst 12993 12994 12952 13162 13167
* 12947 1
+ 13106 13106
= 13169 13170
* 11425 1
+ 11446 59
= 13172 13173
all 13174
spec 80 11260 3034
spec 13175 11260 13176
spec 13171 12945 13177
subst 12950 12990 12952 13168 13178
subst 12950 12952 12816 12988 13179
* 12944 628
* 12947 1279
= 13182 13169
= 1279 1
* 6086 1
* 10058 5
= 13186 1
+ 55 3579
+ 218 3925
= 13189 1
+ 1 3579
+ 5 3925
= 13192 8
spec 3997 1 3998
refl 13191
law 13195
subst 13193 3579 5973 13194 13196
+ 1 3925
= 13189 13198
spec 56 1 3034
refl 13188
law 13201
subst 13199 55 1 13200 13202
subst 13190 13191 12945 13197 13203
* 10058 1
+ 55 3988
= 13205 13206
spec 4086 127 4087
spec 13207 1 13208
subst 13187 13188 12945 13204 13209
= 1279 64
= 620 1
= 1 6095
= 6095 1
s 8009
= 5657 193
add0 127
law 13217
refl 13215
law 13219
subst 13216 8009 127 13218 13220
addS 127 0
law 13222
subst 13214 13215 618 13221 13223
refl 6093
law 13225
subst 13213 6093 618 13224 13226
subst 13212 6093 6086 6098 13227
refl 628
law 13229
subst 13211 618 6086 13228 13230
subst 13184 13185 12945 13210 13231
refl 13181
law 13233
subst 13183 628 12945 13232 13234
* 1 1279
= 12723 13236
= 12722 1
+ 569 569
* 13239 252
+ 576 576
* 13241 569
= 13242 1
+ 9609 9609
+ 11123 11123
= 13245 1
+ 11260 9609
+ 11277 11123
= 13248 11278
refl 13247
law 13250
subst 13249 9609 11260 11308 13251
= 13245 11524
refl 13244
law 13254
subst 13253 9609 11260 11308 13255
subst 13246 13247 12944 13252 13256
* 13241 1
+ 11305 11305
= 13258 13259
* 4397 1
+ 3664 59
= 13261 13262
all 13263
spec 80 569 3034
spec 13264 569 13265
spec 13260 252 13266
subst 13243 13244 12944 13257 13267
= 12722 3726
= 12721 1
+ 51 51
* 13271 569
* 13271 576
= 13273 1
* 51 569
+ 13275 13275
* 51 576
+ 13277 13277
= 13278 1
+ 569 13275
+ 576 13277
= 13281 4418
spec 56 569 3034
refl 13280
law 13284
subst 13282 13275 569 13283 13285
+ 1 13277
= 13278 13287
refl 13276
law 13289
subst 13288 13275 569 13283 13290
subst 13279 13280 13239 13286 13291
* 13271 1
+ 55 55
= 13293 13294
spec 4086 51 4087
spec 13295 569 13296
subst 13274 13276 13239 13292 13297
= 12721 5859
= 1 13271
= 13271 1
+ 51 0
s 13302
= 13303 193
add0 51
law 13305
refl 13303
law 13307
subst 13304 13302 51 13306 13308
addS 51 0
law 13310
subst 13301 13303 216 13309 13311
refl 13271
law 13313
subst 13300 13271 216 13312 13314
refl 12786
law 13316
subst 13299 216 13271 13315 13317
subst 13270 13272 13239 13298 13318
refl 12787
law 13320
subst 13269 12786 13239 13319 13321
subst 13238 13240 12944 13268 13322
refl 12788
law 13324
subst 13237 12787 12944 13323 13325
subst 12943 13181 12946 13235 13326
subst 12943 12946 12816 13180 13327
refl 12940
law 13329
subst 12942 12788 12816 13328 13330
+ 1 12723
= 12724 13332
= 12720 1
+ 13015 3726
* 13335 569
+ 13017 815
* 13337 576
= 13338 1
* 13015 569
* 3726 569
+ 13340 13341
* 13017 576
* 815 576
+ 13343 13344
= 13345 1
+ 12803 13341
+ 12820 13344
= 13348 12847
spec 13086 569 13087
refl 13347
law 13351
subst 13349 13341 12805 13350 13352
+ 1 13344
= 13345 13354
= 13343 1
* 13014 569
* 1 13357
* 3525 576
* 5 13359
= 13360 59
* 3525 1
* 252 11305
= 13362 13363
spec 4011 569 4012
spec 13364 569 13365
refl 13358
law 13367
subst 13361 13357 12802 13366 13368
* 13017 1
* 5 13362
= 13370 13371
spec 85 13014 5969
spec 13372 569 13373
subst 13356 13358 12803 13369 13374
refl 13342
law 13376
subst 13355 13340 12803 13375 13377
subst 13346 13347 12813 13353 13378
* 13337 1
+ 13370 13084
= 13380 13381
* 17 3534
+ 13383 5
* 13384 1
* 13383 1
+ 13386 59
= 13385 13387
all 13388
spec 80 13015 3034
spec 13389 3726 13390
spec 13382 569 13391
subst 13339 13342 12813 13379 13392
= 12720 5859
= 12719 1
+ 13014 569
* 13396 1
+ 3525 576
* 13398 5
= 13399 1
* 13014 1
+ 13401 3711
* 3525 5
+ 13403 3737
= 13404 1
+ 13015 3711
+ 13017 3737
+ 13017 1
= 13407 13408
refl 13406
law 13410
subst 13409 3711 3726 13092 13411
+ 1 3737
= 13404 13413
= 13403 1
* 127 3726
* 252 815
= 13417 1
* 5973 569
* 253 1
* 5 3988
= 13420 13421
spec 85 127 5969
spec 13422 569 13423
* 3579 569
* 3925 576
= 13426 5859
refl 13425
law 13428
subst 13427 3579 5973 13194 13429
= 1 13426
spec 4011 1 4012
spec 5983 569 13432
subst 13431 13425 13416 13433 13429
subst 13418 13425 13419 13430 13434
subst 13418 13419 13015 13424 13435
* 127 3711
* 252 3737
= 13438 3988
refl 13437
law 13440
subst 13439 3711 3726 13092 13441
spec 13364 1 13365
subst 13415 13437 13416 13442 13443
subst 13415 13416 13015 13436 13444
refl 13402
law 13446
subst 13414 13401 13015 13445 13447
subst 13405 13406 13335 13412 13448
* 13398 1
+ 13362 11305
= 13450 13451
+ 3534 5
* 13453 1
+ 3757 59
= 13454 13455
all 13456
spec 80 13014 3034
spec 13457 569 13458
spec 13452 1 13459
subst 13400 13402 13335 13449 13460
= 12719 64
= 12660 1
* 6086 569
* 10058 576
= 13465 1
+ 569 13014
spec 11512 13014 11513
+ 13275 13014
+ 13277 3525
+ 1 3525
= 13470 13471
refl 13469
law 13473
subst 13472 13275 569 13283 13474
spec 13207 569 13208
subst 13466 13469 13467 13475 13476
subst 13466 13467 13396 13468 13477
= 12660 5859
refl 12691
law 13480
subst 13479 618 6086 13228 13481
subst 13463 13464 13396 13478 13482
refl 12784
law 13484
subst 13462 12691 13396 13483 13485
subst 13395 13397 13335 13461 13486
refl 12785
law 13488
subst 13394 12784 13335 13487 13489
subst 13334 13336 12813 13393 13490
refl 12789
law 13492
subst 13333 12785 12813 13491 13493
subst 12812 12940 12817 13331 13494
subst 12812 12817 12810 12939 13495
subst 12811 12789 12810 13496 13493
+ 12800 12813
+ 12815 13498
+ 12824 12822
+ 12827 13500
= 13501 1
+ 12814 13498
+ 12800 13503
+ 12826 13500
+ 12824 13505
= 13506 12844
= 13505 1
+ 12803 12806
+ 12800 13509
+ 12804 13510
+ 12820 12834
+ 12824 13512
+ 12825 13513
= 13514 1
+ 12804 13509
+ 12800 13516
+ 12825 13512
+ 12824 13518
= 13519 12844
+ 12825 12847
+ 12820 12888
= 13521 13522
spec 12969 12803 12970
spec 13523 12806 13524
refl 13517
law 13526
subst 13520 13516 12808 13525 13527
spec 12963 13509 12971
subst 13515 13517 12809 13528 13529
+ 12804 13498
+ 12804 13531
+ 12825 13500
+ 12825 13533
= 13534 12888
= 13533 1
+ 12804 12813
+ 12800 13537
+ 12825 12822
+ 12824 13539
= 13540 12844
spec 13523 12805 13524
refl 13538
law 13543
subst 13541 13537 13509 13542 13544
spec 12963 12813 12971
subst 13536 13538 13510 13545 13546
refl 13532
law 13548
subst 13535 13531 13510 13547 13549
+ 12826 1
+ 12825 12888
= 13551 13552
+ 12964 5
+ 13554 1
= 13555 12965
all 13556
spec 23 12804 3034
spec 13557 12804 13558
spec 13553 13498 13559
subst 13508 13532 13511 13550 13560
subst 13508 13511 12809 13530 13561
refl 13504
law 13563
subst 13507 13503 12809 13562 13564
+ 12827 1
+ 12824 13551
= 13566 13567
spec 12984 12814 12985
spec 13568 13498 13569
subst 13502 13504 12810 13565 13570
+ 12815 12697
+ 12827 12665
= 13573 13566
= 12665 1
+ 12813 12800
+ 12822 12824
= 13577 1
+ 12800 12805
+ 12803 13579
spec 12849 12805 12859
+ 12805 12800
+ 12803 13582
+ 12821 12824
+ 12820 13584
= 13585 12847
spec 12892 12800 12893
refl 13583
law 13588
subst 13586 13582 13579 13587 13589
spec 12930 12800 12936
subst 13578 13583 13580 13590 13591
subst 13578 13580 13498 13581 13592
+ 12813 12696
+ 12822 12664
= 13595 12928
= 12664 1
* 12799 1
* 12823 5
= 13599 1
* 127 12804
* 252 12825
= 13602 1
* 5973 11260
spec 13422 11260 13423
* 3579 11260
* 3925 11277
* 1 11277
= 13607 13608
refl 13606
law 13610
subst 13609 3579 5973 13194 13611
= 1 13607
spec 5983 11260 13432
subst 13613 13606 13601 13614 13611
subst 13603 13606 13604 13612 13615
subst 13603 13604 12800 13605 13616
* 127 13003
* 252 13006
= 13619 3988
refl 13618
law 13621
subst 13620 13003 12804 13142 13622
* 12823 1
* 252 13106
= 13624 13625
spec 4011 11260 4012
spec 13626 1 13627
subst 13600 13618 13601 13623 13628
subst 13600 13601 12800 13617 13629
= 12664 64
refl 12696
law 13632
subst 13631 12695 12799 13029 13633
subst 13597 13598 12800 13630 13634
refl 13594
law 13636
subst 13596 12696 12800 13635 13637
+ 1 12664
= 12665 13639
= 12662 1
+ 12802 12801
* 13642 1
+ 12819 12818
* 13644 5
= 13645 1
* 12802 1
* 12801 1
+ 13647 13648
* 12819 5
* 12818 5
+ 13650 13651
= 13652 1
+ 12803 13648
+ 12820 13651
= 13655 12847
= 13651 1
* 569 3726
* 576 815
= 13659 1
* 3711 569
* 3737 576
= 13662 5859
refl 13661
law 13664
subst 13663 3711 3726 13092 13665
= 1 13662
spec 3740 569 13097
subst 13667 13661 13658 13668 13665
subst 13660 13661 13341 13666 13669
subst 13660 13341 12805 13350 13670
* 569 3711
* 576 3737
= 13673 11305
refl 13672
law 13675
subst 13674 3711 3726 13092 13676
* 12818 1
* 576 11305
= 13678 13679
spec 11452 569 11453
spec 13680 1 13681
subst 13657 13672 13658 13677 13682
subst 13657 13658 12805 13671 13683
refl 13654
law 13685
subst 13656 13648 12805 13684 13686
+ 1 13651
= 13652 13688
= 13650 1
* 127 12805
* 252 12821
= 13692 1
* 5973 12801
spec 13422 12801 13423
* 3579 12801
* 3925 12818
* 1 12818
= 13697 13698
refl 13696
law 13700
subst 13699 3579 5973 13194 13701
= 1 13697
spec 5983 12801 13432
subst 13703 13696 13691 13704 13701
subst 13693 13696 13694 13702 13705
subst 13693 13694 12803 13695 13706
* 127 13648
* 252 13651
= 13709 3988
refl 13708
law 13711
subst 13710 13648 12805 13684 13712
* 12819 1
* 252 13678
= 13714 13715
spec 4011 12801 4012
spec 13716 1 13717
subst 13690 13708 13691 13713 13718
subst 13690 13691 12803 13707 13719
refl 13649
law 13721
subst 13689 13647 12803 13720 13722
subst 13653 13654 12813 13687 13723
* 13644 1
+ 13714 13678
= 13725 13726
+ 12851 5
* 13728 1
* 12851 1
+ 13730 59
= 13729 13731
all 13732
spec 80 12802 3034
spec 13733 12801 13734
spec 13727 1 13735
subst 13646 13649 12813 13724 13736
= 12662 64
= 12661 1
* 13396 569
* 13398 576
= 13741 1
+ 13357 12801
+ 13359 12818
+ 1 12818
= 13744 13745
refl 13743
law 13747
subst 13746 13357 12802 13366 13748
spec 13452 569 13459
subst 13742 13743 13642 13749 13750
= 12661 5859
refl 12692
law 13753
subst 13752 12691 13396 13483 13754
subst 13739 13740 13642 13751 13755
refl 12693
law 13757
subst 13738 12692 13642 13756 13758
subst 13641 13643 12813 13737 13759
refl 12697
law 13761
subst 13640 12693 12813 13760 13762
subst 13575 13594 13576 13638 13763
subst 13575 13576 13498 13593 13764
refl 13572
law 13766
subst 13574 12697 13498 13765 13767
+ 1 12665
= 12666 13769
= 12659 1
+ 13014 13239
* 13772 3996
+ 3525 13241
* 13774 1318
= 13775 1
* 13014 3996
* 13239 3996
+ 13777 13778
* 3525 1318
* 13241 1318
+ 13780 13781
= 13782 1
+ 12800 13778
+ 12824 13781
= 13785 12844
= 13781 1
* 569 3996
+ 13788 13788
* 576 1318
+ 13790 13790
= 13791 1
+ 12804 13788
+ 12825 13790
= 13794 12888
= 13790 1
* 1 9609
* 5 11123
= 13798 59
refl 13797
law 13800
subst 13799 9609 11260 11308 13801
* 3726 252
spec 13086 252 13087
* 3711 252
* 3737 569
= 13806 3726
refl 13805
law 13808
subst 13807 3711 3726 13092 13809
= 1 13806
spec 3740 252 13097
subst 13811 13805 13788 13812 13809
subst 13796 13805 13803 13810 13813
subst 13796 13803 13797 13804 13814
subst 13796 13797 12804 13802 13815
refl 13793
law 13817
subst 13795 13788 12804 13816 13818
+ 1 13790
= 13791 13820
refl 13789
law 13822
subst 13821 13788 12804 13816 13823
subst 13792 13793 12814 13819 13824
spec 13260 3996 13266
subst 13787 13789 12814 13825 13826
refl 13784
law 13828
subst 13786 13778 12814 13827 13829
+ 1 13781
= 13782 13831
= 13780 1
* 127 13788
* 252 13790
= 13835 3988
refl 13834
law 13837
subst 13836 13788 12804 13816 13838
spec 13364 3996 13365
subst 13833 13834 13601 13839 13840
subst 13833 13601 12800 13617 13841
refl 13779
law 13843
subst 13832 13777 12800 13842 13844
subst 13783 13784 12815 13830 13845
* 13774 1
+ 13362 13258
= 13847 13848
spec 13457 13239 13458
spec 13849 3996 13850
subst 13776 13779 12815 13846 13851
* 1 1318
= 12659 13853
= 12628 1
+ 51 6086
* 13856 569
+ 51 10058
* 13858 576
= 13859 1
+ 569 13396
+ 3525 1
+ 576 13862
+ 3525 4418
= 13863 13864
spec 11285 13014 11286
spec 13865 569 13866
+ 13275 13464
+ 13277 13465
= 13869 1
+ 569 13464
+ 576 13465
= 13872 4418
refl 13871
law 13874
subst 13873 13464 13396 13478 13875
+ 1 13465
= 13869 13877
refl 13868
law 13879
subst 13878 13275 569 13283 13880
subst 13870 13871 13861 13876 13881
* 13858 1
+ 55 13205
= 13883 13884
spec 4086 6086 4087
spec 13885 569 13886
subst 13860 13868 13861 13882 13887
subst 13860 13861 13772 13867 13888
= 12628 5859
= 1570 1
+ 6086 51
+ 10058 51
= 13893 1
+ 51 6093
+ 51 6095
= 13896 289
refl 13895
law 13898
subst 13897 6093 6086 6098 13899
+ 10058 1
= 13901 6049
spec 10026 127 10027
spec 13902 51 13903
subst 13894 13895 13856 13900 13904
s 6086
= 1 13893
+ 6086 0
s 13908
+ 10058 0
s 13910
= 13911 193
add0 6086
law 13913
refl 13909
law 13915
subst 13912 13908 6086 13914 13916
addS 6086 0
law 13918
subst 13894 13909 13906 13917 13919
refl 13892
law 13921
subst 13907 13892 13906 13920 13922
= 1570 193
refl 857
law 13925
subst 13924 618 6086 13228 13926
subst 13891 13906 13892 13923 13927
subst 13891 13892 13856 13905 13928
refl 12543
law 13930
subst 13890 857 13856 13929 13931
subst 13855 13857 13772 13889 13932
refl 12715
law 13934
subst 13854 12543 13772 13933 13935
subst 13771 13773 12815 13852 13936
refl 12790
law 13938
subst 13770 12715 12815 13937 13939
subst 12795 13572 13499 13768 13940
subst 12795 13499 12810 13571 13941
subst 12795 12810 12789 13497 13942
mp 12794 12798 13943
mp 12733 12793 13944
* 11260 5
+ 17 13946
* 13947 576
+ 12818 12801
* 13949 1279
+ 13948 13950
+ 13951 1
= 13952 12670
imp 13953 89
all 13954
imp 13955 89
= 12725 13951
imp 13957 89
all 13958
imp 13959 89
* 11277 17
+ 112 13961
* 13962 747
+ 12850 12818
* 13964 12746
+ 13963 13965
= 12753 13966
imp 13967 89
all 13968
imp 13969 89
+ 13966 1
= 13971 5
imp 13972 89
all 13973
imp 13974 89
imp 13975 12757
imp 13970 13976
* 12765 112
* 13978 780
* 216 780
* 13980 747
* 1011 112
* 13981 13982
+ 13979 13983
+ 13984 1
= 13985 17
imp 13986 89
all 13987
imp 13988 89
= 13985 5
imp 13990 89
all 13991
imp 13992 89
imp 108 13993
imp 13989 13994
all 13995
* 12694 1
+ 5 13997
* 13998 569
* 252 252
+ 12801 14000
* 14001 628
+ 13999 14002
spec 125 12789 3034
spec 13996 14003 14004
spec 13977 12764 14005
+ 12723 1
= 14007 13950
imp 14008 89
all 14009
imp 14010 89
+ 12720 1
= 14012 13948
imp 14013 89
all 14014
imp 14015 89
+ 12743 1
= 14017 13963
imp 14018 89
all 14019
imp 14020 89
+ 12747 1
= 14022 5
imp 14023 89
all 14024
imp 14025 89
+ 13963 5
= 12753 14027
imp 14028 89
all 14029
imp 14030 89
imp 14026 14031
imp 14021 14032
+ 13979 1
* 11424 112
+ 127 14035
* 14036 780
= 14034 14037
imp 14038 89
all 14039
imp 14040 89
+ 13979 17
+ 14042 1
+ 14037 5
= 14043 14044
imp 14045 89
all 14046
imp 14047 89
imp 108 14048
imp 14041 14049
all 14050
* 1017 1523
* 14052 127
* 14053 1523
+ 14054 1
= 14055 112
imp 14056 89
all 14057
imp 14058 89
+ 14054 17
+ 14060 1
= 14061 135
imp 14062 89
all 14063
imp 14064 89
imp 108 14065
imp 14059 14066
all 14067
all 14068
spec 144 12785 3034
spec 14069 13999 14070
spec 14051 12788 14071
spec 14033 14002 14072
+ 12719 1
= 14074 13947
imp 14075 89
all 14076
imp 14077 89
+ 12742 1
= 14079 13962
imp 14080 89
all 14081
imp 14082 89
* 13962 5
= 14017 14084
imp 14085 89
all 14086
imp 14087 89
imp 9355 14088
imp 14083 14089
+ 13978 1
= 14091 14036
imp 14092 89
all 14093
imp 14094 89
* 13978 17
+ 14096 1
* 14036 5
= 14097 14098
imp 14099 89
all 14100
imp 14101 89
imp 108 14102
imp 14095 14103
all 14104
+ 14053 1
= 14106 112
imp 14107 89
all 14108
imp 14109 89
* 14053 17
+ 14111 1
= 14112 148
imp 14113 89
all 14114
imp 14115 89
imp 108 14116
imp 14110 14117
all 14118
all 14119
spec 157 12784 3034
spec 14120 13998 14121
spec 14105 569 14122
spec 14090 569 14123
imp 12522 1861
imp 14125 89
imp 14126 89
imp 232 14127
imp 14128 89
imp 14129 89
all 14130
imp 14131 89
imp 14132 89
all 14133
imp 14134 89
imp 1528 3491
all 14136
all 14137
imp 14138 1547
imp 14139 89
imp 14140 89
imp 232 14141
imp 14142 89
imp 14143 89
all 14144
imp 14145 89
imp 14146 89
all 14147
imp 14148 89
* 12734 5
+ 14150 1
+ 112 13006
= 14151 14152
imp 14153 89
all 14154
imp 14155 89
imp 12618 14156
imp 14149 14157
imp 947 4330
all 14159
all 14160
= 619 971
imp 14162 89
all 14163
imp 14164 89
+ 976 127
= 17 14166
imp 14167 89
all 14168
imp 14169 89
imp 14170 89
imp 14165 14171
imp 14172 89
imp 14173 89
imp 14161 14174
imp 14175 89
imp 14176 89
imp 232 14177
imp 14178 89
imp 14179 89
all 14180
imp 14181 89
imp 14182 89
all 14183
imp 14184 89
* 12765 5
+ 14186 1
+ 17 13151
= 14187 14188
imp 14189 89
all 14190
imp 14191 89
imp 5432 14192
imp 14185 14193
all 14194
spec 14195 5 3034
spec 14158 1 14196
mp 14135 14197 3034
mp 12562 14198 3034
mp 14078 14124 14199
mp 11609 14200 11657
mp 14016 14073 14201
+ 1279 1
= 14203 1279
imp 14204 89
all 14205
imp 14206 89
+ 12722 1
= 14208 13949
imp 14209 89
all 14210
imp 14211 89
+ 12745 1
= 14213 13964
imp 14214 89
all 14215
imp 14216 89
+ 12746 1
= 14218 5
imp 14219 89
all 14220
imp 14221 89
* 13964 5
= 14022 14223
imp 14224 89
all 14225
imp 14226 89
imp 14222 14227
imp 14217 14228
+ 13981 1
* 780 780
+ 14231 12850
= 14230 14232
imp 14233 89
all 14234
imp 14235 89
* 13981 17
+ 14237 1
* 14232 5
= 14238 14239
imp 14240 89
all 14241
imp 14242 89
imp 108 14243
imp 14236 14244
all 14245
* 216 1523
* 14247 780
+ 14248 1
= 14249 112
imp 14250 89
all 14251
imp 14252 89
* 14248 17
+ 14254 1
= 14255 148
imp 14256 89
all 14257
imp 14258 89
imp 108 14259
imp 14253 14260
all 14261
all 14262
spec 157 12787 3034
spec 14263 14001 14264
spec 14246 628 14265
spec 14229 628 14266
* 12744 5
+ 14268 1
+ 12850 397
= 14269 14270
imp 14271 89
all 14272
imp 14273 89
spec 1988 569 3034
spec 14274 252 14275
mp 14212 14267 14276
spec 92 628 3034
mp 14207 14277 14278
mp 14011 14202 14279
mp 13960 14006 14280
= 14003 12764
= 13951 1
imp 14283 13975
spec 110 14003 3034
spec 14284 12764 14285
* 127 14000
* 1 14287
* 1 14000
+ 12805 1318
+ 14289 14290
+ 12803 14291
+ 12800 14292
+ 14288 14293
= 1 12670
= 12670 1
+ 14289 1318
+ 14288 14297
+ 14298 13498
* 252 12801
* 5 14300
* 5 12801
+ 14302 3702
+ 14301 14303
+ 14304 13500
= 14305 1
+ 14297 13498
+ 14288 14307
+ 14303 13500
+ 14301 14309
+ 14301 1
= 14310 14311
= 14309 1
+ 12803 14290
+ 12800 14314
+ 14289 14315
+ 12821 3702
+ 12820 14317
+ 12824 14318
+ 14302 14319
= 14320 1
+ 14289 14314
+ 12800 14322
+ 14302 14318
+ 12824 14324
= 14325 12844
+ 14302 12847
+ 14302 1
+ 12820 14328
= 14327 14329
* 17 12818
+ 14331 8
+ 14331 1
+ 5 14333
= 14332 14334
all 14335
spec 34 14289 3034
spec 14336 12803 14337
spec 14330 14290 14338
refl 14323
law 14340
subst 14326 14322 14292 14339 14341
+ 14302 12844
+ 12824 14328
= 14343 14344
spec 14336 12800 14337
spec 14345 14314 14346
subst 14321 14323 14293 14342 14347
+ 1318 13498
+ 14289 14349
+ 3702 13500
+ 14302 14351
= 14352 14328
= 14351 1
+ 1318 12813
+ 12800 14355
+ 3702 12822
+ 12824 14357
= 14358 12844
= 14357 1
+ 1318 12805
+ 12803 14361
+ 3702 12821
+ 12820 14363
= 14364 12847
+ 3702 1
+ 1 3702
= 14366 14367
spec 15 1318 3034
spec 14368 12805 14369
refl 14362
law 14371
subst 14365 14361 14290 14370 14372
+ 3702 12847
+ 12820 14366
= 14374 14375
+ 3704 8
+ 3704 1
+ 5 14378
= 14377 14379
all 14380
spec 34 1318 3034
spec 14381 12803 14382
spec 14376 12805 14383
subst 14360 14362 14314 14373 14384
refl 14356
law 14386
subst 14359 14355 14314 14385 14387
+ 3702 12844
+ 12824 14366
= 14389 14390
spec 14381 12800 14382
spec 14391 12813 14392
subst 14354 14356 14315 14388 14393
refl 14350
law 14395
subst 14353 14349 14315 14394 14396
+ 14303 1
+ 14302 14366
= 14398 14399
+ 14331 5
+ 14401 1
= 14402 14332
all 14403
spec 23 14289 3034
spec 14404 1318 14405
spec 14400 13498 14406
subst 14313 14350 14316 14397 14407
subst 14313 14316 14293 14348 14408
refl 14308
law 14410
subst 14312 14307 14293 14409 14411
+ 14304 1
+ 14301 14398
= 14413 14414
* 569 12818
* 17 14416
+ 14417 5
+ 14418 1
+ 14417 8
= 14419 14420
all 14421
spec 23 14288 3034
spec 14422 14297 14423
spec 14415 13498 14424
subst 14306 14308 14294 14412 14425
+ 14298 12697
+ 14304 12665
= 14428 14413
refl 14427
law 14430
subst 14429 12697 13498 13765 14431
= 12670 13769
= 12669 1
+ 14288 14289
+ 1318 14435
+ 14301 14302
+ 3702 14437
= 14438 1
+ 1318 14289
+ 14288 14440
+ 3702 14302
+ 14301 14442
= 14443 14311
spec 14368 14289 14369
refl 14441
law 14446
subst 14444 14440 14297 14445 14447
+ 3702 14311
+ 14301 14366
= 14449 14450
spec 14381 14288 14382
spec 14451 14289 14452
subst 14439 14441 14298 14448 14453
= 12669 14366
= 12668 1
+ 12694 252
* 14457 3996
* 11419 1318
= 14459 1
* 12694 3996
* 252 3996
+ 14461 14462
* 11260 1318
* 569 1318
+ 14464 14465
= 14466 1
+ 14288 14462
+ 14301 14465
= 14469 14311
= 14465 1
* 3996 252
spec 13052 252 13053
* 3988 252
* 4007 569
= 14475 3726
refl 14474
law 14477
subst 14476 3988 3996 13059 14478
= 1 14475
spec 4010 252 13064
subst 14480 14474 14462 14481 14478
subst 14471 14474 14472 14479 14482
subst 14471 14472 14289 14473 14483
refl 14468
law 14485
subst 14470 14462 14289 14484 14486
+ 1 14465
= 14466 14488
= 14464 1
* 127 14289
* 252 14302
= 14492 1
* 5973 14000
spec 13422 14000 13423
* 3579 14000
* 3925 12801
= 14497 12805
refl 14496
law 14499
subst 14498 3579 5973 13194 14500
= 1 14497
spec 5983 14000 13432
subst 14502 14496 14491 14503 14500
subst 14493 14496 14494 14501 14504
subst 14493 14494 14288 14495 14505
* 127 14462
* 252 14465
= 14508 3988
refl 14507
law 14510
subst 14509 14462 14289 14484 14511
spec 13027 3996 13028
subst 14490 14507 14491 14512 14513
subst 14490 14491 14288 14506 14514
refl 14463
law 14516
subst 14489 14461 14288 14515 14517
subst 14467 14468 14435 14487 14518
* 11419 1
+ 13003 3711
= 14520 14521
+ 11277 5
* 14523 1
+ 13106 59
= 14524 14525
all 14526
spec 80 12694 3034
spec 14527 252 14528
spec 14522 3996 14529
subst 14460 14463 14435 14519 14530
= 12668 13853
= 8783 1
* 6086 252
* 10058 569
= 14535 1
+ 252 12694
spec 10067 12694 10068
+ 4062 12694
+ 13275 11260
+ 1 11260
= 14540 14541
spec 56 252 3034
refl 14539
law 14544
subst 14542 4062 252 14543 14545
spec 13207 252 13208
subst 14536 14539 14537 14546 14547
subst 14536 14537 14457 14538 14548
= 8783 3726
refl 8746
law 14551
subst 14550 618 6086 13228 14552
subst 14533 14534 14457 14549 14553
refl 12713
law 14555
subst 14532 8746 14457 14554 14556
subst 14456 14458 14435 14531 14557
refl 12714
law 14559
subst 14455 12713 14435 14558 14560
subst 14434 14436 14298 14454 14561
refl 12764
law 14563
subst 14433 12714 14298 14562 14564
subst 14296 14427 14299 14432 14565
subst 14296 14299 14294 14426 14566
subst 14295 12764 14294 14567 14564
+ 12800 1318
+ 14289 12805
+ 12803 14570
+ 14288 14571
+ 14569 14572
+ 12824 3702
+ 14302 12821
+ 12820 14575
+ 14301 14576
+ 14574 14577
= 14578 1
+ 14288 14292
+ 12800 14580
+ 12824 14311
+ 14301 12844
= 14582 14583
+ 12979 1
+ 5 14585
= 12982 14586
all 14587
spec 34 12800 3034
spec 14588 14288 14589
spec 14584 14292 14590
+ 1318 14572
+ 12800 14592
+ 3702 14577
+ 12824 14594
= 14595 12844
= 14594 1
+ 1318 14571
+ 14288 14598
+ 3702 14576
+ 14301 14600
= 14601 14311
= 14600 1
+ 1318 14570
+ 12803 14604
+ 3702 14575
+ 12820 14606
= 14607 12847
= 14606 1
+ 14289 14361
+ 14302 14363
= 14611 14328
refl 14610
law 14613
subst 14612 14361 14290 14370 14614
+ 3702 14328
= 14616 14399
spec 14381 14289 14382
spec 14617 12805 14618
subst 14609 14610 14291 14615 14619
refl 14605
law 14621
subst 14608 14604 14291 14620 14622
spec 14376 14570 14383
subst 14603 14605 14292 14623 14624
refl 14599
law 14626
subst 14602 14598 14292 14625 14627
spec 14451 14571 14452
subst 14597 14599 14580 14628 14629
refl 14593
law 14631
subst 14596 14592 14580 14630 14632
+ 14574 1
= 14634 14390
spec 12984 1318 12985
spec 14635 14572 14636
subst 14579 14593 14581 14633 14637
subst 14579 14581 14294 14591 14638
+ 14569 14002
+ 14574 13950
= 14641 14634
= 13950 1
+ 14000 12801
* 14644 12945
+ 12801 12818
* 14646 12948
= 14647 1
+ 14435 12813
+ 14437 12822
= 14650 1
+ 14289 12813
+ 14288 14652
+ 14302 12822
+ 14301 14654
= 14655 14311
spec 14330 12805 14338
refl 14653
law 14658
subst 14656 14652 14571 14657 14659
+ 14437 1
+ 14301 14328
= 14661 14662
spec 14422 14289 14423
spec 14663 12813 14664
subst 14651 14653 14572 14660 14665
* 14000 12945
* 12801 12945
+ 14667 14668
* 12801 12948
* 12818 12948
+ 14670 14671
= 14672 1
+ 14435 14668
+ 14437 14671
= 14675 14661
= 14671 1
+ 12805 12803
spec 12892 12803 12893
* 12801 5973
+ 13648 14680
* 12818 253
+ 13651 14682
= 14683 1
+ 12805 14680
+ 12821 14682
= 14686 12890
= 14682 1
* 569 13015
* 576 13017
= 14690 1
* 569 13014
* 1 14692
* 576 3525
* 5 14694
= 14695 59
= 14694 1
* 5881 569
* 2071 576
= 14699 5859
refl 14698
law 14701
subst 14700 5881 13014 13079 14702
= 1 14699
* 2071 1
* 576 3988
= 14705 14706
spec 11452 127 11453
spec 14707 569 14708
subst 14704 14698 14692 14709 14702
subst 14697 14698 13357 14703 14710
subst 14697 13357 12802 13366 14711
refl 14693
law 14713
subst 14696 14692 12802 14712 14714
* 3726 13014
spec 13086 13014 13087
* 3711 13014
* 3737 3525
= 14719 13057
refl 14718
law 14721
subst 14720 3711 3726 13092 14722
= 1 14719
spec 3740 13014 13097
subst 14724 14718 14689 14725 14722
subst 14691 14718 14716 14723 14726
subst 14691 14716 14693 14717 14727
subst 14691 14693 12803 14715 14728
* 569 13070
* 576 13072
= 14731 11305
refl 14730
law 14733
subst 14732 13070 13015 13102 14734
spec 13680 5973 13681
subst 14688 14730 14689 14735 14736
subst 14688 14689 12803 14729 14737
refl 14685
law 14739
subst 14687 14680 12803 14738 14740
+ 1 14682
= 14683 14742
refl 14681
law 14744
subst 14743 13648 12805 13684 14745
subst 14684 14685 14678 14741 14746
* 12818 8
+ 13651 13678
= 14748 14749
* 12850 8
* 12850 5
* 12850 1
+ 14752 14753
= 14751 14754
all 14755
spec 74 12801 3034
spec 14756 1 14757
spec 14750 5973 14758
subst 14677 14681 14678 14747 14759
subst 14677 14678 12813 14679 14760
refl 14674
law 14762
subst 14676 14668 12813 14761 14763
+ 1 14671
= 14672 14765
= 14670 1
+ 14289 14288
+ 1 14302
= 14328 14769
spec 15 14289 3034
spec 14770 14288 14771
* 14000 1
* 14000 5973
+ 14773 14774
* 12801 5
* 12801 253
+ 14776 14777
= 14778 1
+ 14289 14774
+ 14302 14777
= 14781 14328
= 14777 1
* 1 12694
* 252 14784
* 5 11260
* 569 14786
= 14787 1
* 252 12694
* 1 14789
* 569 11260
* 5 14791
= 14792 59
= 14791 1
* 12694 252
spec 13027 252 13028
* 9543 252
* 9609 569
= 14798 3726
refl 14797
law 14800
subst 14799 9543 12694 13033 14801
= 1 14798
spec 13040 252 13041
subst 14803 14797 14789 14804 14801
subst 14794 14797 14795 14802 14805
subst 14794 14795 14287 14796 14806
refl 14790
law 14808
subst 14793 14789 14287 14807 14809
* 3996 12694
spec 13052 12694 13053
* 3988 12694
* 4007 11260
= 14814 12804
refl 14813
law 14816
subst 14815 3988 3996 13059 14817
= 1 14814
spec 4010 12694 13064
subst 14819 14813 14785 14820 14817
subst 14788 14813 14811 14818 14821
subst 14788 14811 14790 14812 14822
subst 14788 14790 14288 14810 14823
* 252 5973
* 252 14825
* 569 253
* 569 14827
= 14828 3711
= 14827 1
* 1 9543
* 5 9609
= 14832 59
refl 14831
law 14834
subst 14833 9543 12694 13033 14835
* 3996 127
spec 13052 127 13053
* 3988 127
* 4007 252
= 14840 3996
refl 14839
law 14842
subst 14841 3988 3996 13059 14843
= 1 14840
spec 4010 127 13064
subst 14845 14839 14825 14846 14843
subst 14830 14839 14837 14844 14847
subst 14830 14837 14831 14838 14848
subst 14830 14831 14784 14836 14849
refl 14826
law 14851
subst 14829 14825 14784 14850 14852
= 13648 13672
spec 3741 252 3742
spec 14854 5973 14855
subst 14783 14826 14785 14853 14856
subst 14783 14785 14288 14824 14857
refl 14780
law 14859
subst 14782 14774 14288 14858 14860
+ 1 14777
= 14778 14862
= 14776 1
* 252 3988
* 569 4007
= 14866 3711
refl 14865
law 14868
subst 14867 3988 3996 13059 14869
spec 14854 1 14855
subst 14864 14865 14462 14870 14871
subst 14864 14462 14289 14484 14872
refl 14775
law 14874
subst 14863 14773 14289 14873 14875
subst 14779 14780 14768 14861 14876
* 12801 8
+ 14776 13648
= 14878 14879
all 14750
spec 74 14000 3034
spec 14881 1 14882
spec 14880 5973 14883
subst 14767 14775 14768 14877 14884
subst 14767 14768 14435 14772 14885
refl 14669
law 14887
subst 14766 14667 14435 14886 14888
subst 14673 14674 14649 14764 14889
* 14646 1
+ 13648 13678
= 14891 14892
+ 12818 5
* 14894 1
+ 13678 59
= 14895 14896
all 14897
spec 80 14000 3034
spec 14898 12801 14899
spec 14893 12945 14900
subst 14648 14669 14649 14890 14901
subst 14648 14649 14572 14666 14902
* 14644 628
* 14646 1279
= 14905 14891
refl 14904
law 14907
subst 14906 628 12945 13232 14908
= 13950 13236
+ 12818 1
= 14911 13745
spec 15 12801 3034
spec 14912 14000 14913
refl 14002
law 14915
subst 14910 14001 14644 14914 14916
subst 14643 14904 14645 14909 14917
subst 14643 14645 14572 14903 14918
refl 14640
law 14920
subst 14642 14002 14572 14919 14921
+ 1 13950
= 13951 14923
= 13948 1
+ 14784 5
* 14926 569
+ 14786 17
* 14928 576
= 14929 1
* 14784 569
+ 14931 1318
* 14786 576
+ 14933 3702
= 14934 14367
= 14933 1
* 1 12695
* 5 12663
= 14938 59
refl 14937
law 14940
subst 14939 12695 12799 13029 14941
* 14786 1
* 5 13003
= 14943 14944
spec 85 12694 5969
spec 14945 569 14946
subst 14936 14937 12800 14942 14947
refl 14932
law 14949
subst 14935 14931 12800 14948 14950
* 14928 1
+ 14943 70
= 14952 14953
* 17 11277
+ 14955 5
* 14956 1
* 14955 1
+ 14958 59
= 14957 14959
all 14960
spec 80 14784 3034
spec 14961 5 14962
spec 14954 569 14963
subst 14930 14932 14569 14951 14964
= 13948 5859
= 13947 1
+ 5 14784
spec 3806 14784 3807
= 13947 25
= 13946 1
* 127 3996
* 252 1318
= 14973 1
* 5973 252
spec 13422 252 13423
* 3579 252
* 3925 569
= 14978 3726
refl 14977
law 14980
subst 14979 3579 5973 13194 14981
= 1 14978
spec 5983 252 13432
subst 14983 14977 14972 14984 14981
subst 14974 14977 14975 14982 14985
subst 14974 14975 14784 14976 14986
* 127 3988
* 252 4007
= 14989 3988
refl 14988
law 14991
subst 14990 3988 3996 13059 14992
spec 13027 1 13028
subst 14971 14988 14972 14993 14994
subst 14971 14972 14784 14987 14995
refl 13998
law 14997
subst 14970 13997 14784 14996 14998
subst 14967 14968 14926 14969 14999
refl 13999
law 15001
subst 14966 13998 14926 15000 15002
subst 14925 14927 14569 14965 15003
refl 14003
law 15005
subst 14924 13999 14569 15004 15006
subst 14283 14640 14573 14922 15007
subst 14283 14573 14294 14639 15008
subst 14283 14294 12764 14568 15009
mp 14282 14286 15010
mp 13956 14281 15011
mp 12729 13945 15012
mp 12674 12718 15013
subst 12655 3996 17 12658 15014
subst 12646 1318 112 12647 15015
intro 15016
mp 12500 3034 3034
intro 15018
intro 15019
mp 12563 3034 15020
intro 15021
dne 15022
mp 12500 15017 15023
intro 15024
mp 12562 3034 3034
intro 15026
intro 15027
mp 12563 3034 15028
intro 15029
dne 15030
mp 12562 15025 15031
intro 15032
mp 12564 15033 3034
mp 12636 3034 15034
intro 15035
gen 15036
mp 12566 12627 15037
intro 15038
dne 15039
intro 15040
mp 12502 3034 15020
intro 15042
dne 15043
mp 12500 15041 15044
intro 15045
mp 12499 3034 3034
intro 15047
intro 15048
mp 12502 3034 15049
intro 15050
dne 15051
mp 12499 15046 15052
intro 15053
mp 12503 15054 3034
mp 12551 3034 15055
intro 15056
gen 15057
mp 12505 12542 15058
intro 15059
dne 15060
intro 15061
intro 15062
gen 15063
gen 15064
intro 15065
gen 15066
mp 12236 12466 15067
gen 15068
gen 15069
mp 2005 12195 15070
intro 15071
* 1951 17
+ 15073 1
= 15074 1983
imp 15075 89
all 15076
imp 15077 89
= 1981 15073
imp 15079 89
all 15080
imp 15081 89
* 216 112
* 15083 17
+ 15084 1
* 1979 112
= 15085 15086
imp 15087 89
all 15088
imp 15089 89
+ 15086 1
= 15091 5
imp 15092 89
all 15093
imp 15094 89
= 15085 5
imp 15096 89
all 15097
imp 15098 89
imp 15095 15099
imp 15090 15100
* 1 1
+ 397 15102
* 216 127
* 15104 112
+ 15105 1
= 15106 17
imp 15107 89
all 15108
imp 15109 89
= 15106 5
imp 15111 89
all 15112
imp 15113 89
imp 108 15114
imp 15110 15115
all 15116
* 216 1
* 15118 5
* 1951 1
spec 125 15120 3034
spec 15117 15119 15121
spec 15101 15103 15122
= 15120 15119
= 1980 1
imp 15125 15099
spec 110 15120 3034
spec 15126 15119 15127
+ 64 64
= 1 15073
= 15073 1
+ 1 1
* 15132 5
+ 5 5
* 15134 1
+ 59 59
= 15135 15136
spec 80 1 3034
spec 79 1 15138
spec 15137 5 15139
* 1 17
= 15073 15141
= 1951 1
* 13271 5
= 15144 1
+ 218 218
= 15146 1
+ 1 55
+ 5 218
= 15149 8
refl 15148
law 15151
subst 15150 55 1 13200 15152
+ 1 218
= 15146 15154
refl 13294
law 15156
subst 15155 55 1 13200 15157
subst 15147 15148 15132 15153 15158
spec 13295 1 13296
subst 15145 13294 15132 15159 15160
= 1951 64
refl 15118
law 15163
subst 15162 216 13271 13315 15164
subst 15143 13293 15132 15161 15165
refl 15119
law 15167
subst 15142 15118 15132 15166 15168
subst 15131 15133 15129 15140 15169
subst 15130 15119 15129 15170 15168
+ 17 17
* 15172 5
= 15173 1
+ 69 69
= 15175 1
+ 64 59
+ 3524 69
+ 3524 1
= 15178 15179
= 70 15141
spec 66 5 3034
spec 15181 1 15182
refl 15177
law 15184
subst 15180 59 64 15183 15185
+ 1 69
= 15175 15187
refl 15136
law 15189
subst 15188 59 64 15183 15190
subst 15176 15177 15129 15186 15191
* 15172 1
+ 70 70
= 15193 15194
* 135 1
+ 311 59
= 15196 15197
all 15198
spec 80 5 3034
spec 15199 5 15200
spec 15195 1 15201
subst 15174 15136 15129 15192 15202
= 1980 64
= 1979 1
* 13271 17
= 15206 1
+ 2534 2534
= 15208 1
+ 17 2534
= 15210 25
spec 56 5 3034
refl 15149
law 15213
subst 15211 218 5 15212 15214
+ 1 2534
= 15208 15216
refl 15146
law 15218
subst 15217 218 5 15212 15219
subst 15209 15149 15134 15215 15220
spec 13295 5 13296
subst 15207 15146 15134 15221 15222
= 1979 15141
refl 1951
law 15225
subst 15224 216 13271 13315 15226
subst 15205 15144 15134 15223 15227
refl 15120
law 15229
subst 15204 1951 15134 15228 15230
subst 15125 15135 15129 15203 15231
subst 15125 15129 15119 15171 15232
mp 15124 15128 15233
mp 15082 15123 15234
+ 397 1982
+ 15236 1
= 15237 1983
imp 15238 89
all 15239
imp 15240 89
= 15074 15236
imp 15242 89
all 15243
imp 15244 89
* 112 112
+ 1982 15246
= 15091 15247
imp 15248 89
all 15249
imp 15250 89
+ 15247 1
= 15252 5
imp 15253 89
all 15254
imp 15255 89
imp 15256 15095
imp 15251 15257
* 15083 127
+ 15259 1
= 15260 17
imp 15261 89
all 15262
imp 15263 89
= 15260 5
imp 15265 89
all 15266
imp 15267 89
imp 108 15268
imp 15264 15269
all 15270
+ 15102 397
spec 125 15119 3034
spec 15271 15272 15273
spec 15258 15103 15274
* 15083 5
+ 15276 1
+ 15246 397
= 15277 15278
imp 15279 89
all 15280
imp 15281 89
* 1951 8
+ 15283 15102
* 8 8
+ 397 15285
= 15284 15286
* 1979 18
+ 15288 1
* 18 18
+ 1982 15290
= 15289 15291
imp 15292 89
spec 15293 15102 3034
+ 15288 397
= 15295 1
+ 397 397
+ 64 15297
+ 64 15298
+ 15102 15299
= 1 15291
= 15291 1
+ 64 397
+ 64 15303
+ 15102 15304
+ 397 15305
+ 3524 1982
+ 3524 15307
+ 397 15308
+ 1982 15309
= 15310 1
+ 397 15304
+ 15102 15312
+ 1982 15308
+ 397 15314
+ 397 1
= 15315 15316
= 15314 1
+ 397 15303
+ 64 15319
+ 1982 15307
+ 3524 15321
= 15322 15179
+ 1982 15179
+ 1982 1
+ 3524 15325
= 15324 15326
+ 15246 8
+ 15246 1
+ 5 15329
= 15328 15330
all 15331
spec 34 397 3034
spec 15332 64 15333
spec 15327 397 15334
refl 15320
law 15336
subst 15323 15319 15298 15335 15337
spec 15327 15303 15334
subst 15318 15320 15299 15338 15339
refl 15313
law 15341
subst 15317 15312 15299 15340 15342
+ 1982 15316
+ 397 15325
= 15344 15345
spec 15332 15102 15333
spec 15346 15304 15347
subst 15311 15313 15300 15343 15348
= 15291 15325
= 15290 1
* 13 13
* 2505 2505
= 15353 1
+ 15102 64
+ 15355 15303
+ 397 3524
+ 15357 1
+ 397 15179
= 15358 15359
+ 1982 5
+ 15361 1
+ 1982 8
= 15362 15363
all 15364
spec 23 15102 3034
spec 15365 64 15366
spec 15360 15303 15367
* 1 13
* 5 13
+ 15369 15370
* 5 2505
* 17 2505
+ 15372 15373
= 15374 1
+ 15355 15370
+ 15357 15373
= 15377 15358
= 15373 1
+ 59 397
+ 69 1982
+ 1 1982
= 15381 15382
refl 15380
law 15384
subst 15383 59 64 15183 15385
* 112 8
+ 148 311
= 15387 15388
all 15389
spec 74 5 3034
spec 15390 1 15391
spec 72 5 15392
subst 15379 15380 15303 15386 15393
refl 15376
law 15395
subst 15378 15370 15303 15394 15396
+ 1 15373
= 15374 15398
* 5 8
+ 397 59
= 15400 15401
spec 74 1 3034
spec 73 1 15403
spec 15402 5 15404
refl 15371
law 15406
subst 15399 15369 15355 15405 15407
subst 15375 15376 15356 15397 15408
* 2505 1
+ 59 70
= 15410 15411
spec 79 5 15138
spec 15412 13 15413
subst 15354 15371 15356 15409 15414
subst 15354 15356 15305 15368 15415
* 13 8
* 2505 18
= 15418 15410
spec 3806 1 3807
refl 15417
law 15421
subst 15419 8 13 15420 15422
* 1 18
= 15290 15424
refl 15285
law 15426
subst 15425 8 13 15420 15427
subst 15351 15417 15352 15423 15428
subst 15351 15352 15305 15416 15429
refl 15286
law 15431
subst 15350 15285 15305 15430 15432
subst 15302 15306 15300 15349 15433
subst 15301 15286 15300 15434 15432
+ 15299 15102
+ 1982 1982
+ 3524 15437
+ 3524 15438
+ 15439 397
= 15440 1
+ 15102 15298
+ 64 15442
+ 3524 15316
= 15444 15359
+ 3541 8
+ 5 3542
= 15446 15447
all 15448
spec 34 64 3034
spec 15449 15102 15450
spec 15445 15298 15451
+ 15298 15102
+ 64 15453
+ 15438 397
+ 3524 15455
= 15456 15179
= 15455 1
+ 15102 15297
+ 64 15459
spec 15445 15297 15451
+ 15297 15102
+ 64 15462
+ 15437 397
+ 3524 15464
= 15465 15179
= 15464 1
+ 397 15272
spec 15346 397 15347
+ 397 15103
+ 1982 1983
= 15471 15325
= 15325 15382
spec 15 397 3034
spec 15473 15102 15474
refl 15470
law 15476
subst 15472 15103 15272 15475 15477
+ 15437 1
+ 1982 15325
= 15479 15480
+ 15246 5
+ 15482 1
= 15483 15328
all 15484
spec 23 397 3034
spec 15485 397 15486
spec 15481 15102 15487
subst 15467 15470 15468 15478 15488
subst 15467 15468 15459 15469 15489
refl 15463
law 15491
subst 15466 15462 15459 15490 15492
+ 15438 1
+ 3524 15479
= 15494 15495
+ 3541 5
+ 15497 1
= 15498 15446
all 15499
spec 23 64 3034
spec 15500 15297 15501
spec 15496 15102 15502
subst 15458 15463 15460 15493 15503
subst 15458 15460 15442 15461 15504
refl 15454
law 15506
subst 15457 15453 15442 15505 15507
+ 15439 1
+ 3524 15494
= 15509 15510
spec 15500 15298 15501
spec 15511 15102 15512
subst 15441 15454 15443 15508 15513
subst 15441 15443 15300 15452 15514
+ 1 397
= 15295 15516
= 15288 1
* 15134 13
* 15172 2505
= 15520 1
+ 15303 15303
+ 15307 15307
= 15523 1
+ 15307 1
= 15525 15326
spec 15500 397 15501
spec 15526 15303 15527
subst 15524 15320 15299 15338 15528
+ 15370 15370
+ 15373 15373
= 15531 1
+ 15303 15370
+ 15307 15373
= 15534 15525
refl 15533
law 15536
subst 15535 15370 15303 15394 15537
= 15531 15398
refl 15530
law 15540
subst 15539 15370 15303 15394 15541
subst 15532 15533 15522 15538 15542
spec 15195 13 15201
subst 15521 15530 15522 15543 15544
subst 15521 15522 15299 15529 15545
* 15134 8
* 15172 18
= 15548 15193
refl 15547
law 15550
subst 15549 8 13 15420 15551
= 15288 15424
refl 15283
law 15554
subst 15553 1951 15134 15228 15555
subst 15518 15547 15519 15552 15556
subst 15518 15519 15299 15546 15557
refl 15284
law 15559
subst 15517 15283 15299 15558 15560
subst 15296 15436 15300 15515 15561
subst 15296 15300 15286 15435 15562
mp 15287 15294 15563
intro 15564
subst 15282 8 17 3034 15565
mp 15251 3034 15566
intro 15567
gen 15568
mp 203 3034 15569
intro 15570
dne 15571
intro 15572
spec 10338 5 10340
mp 102 15574 10342
imp 345 480
spec 616 5 3034
spec 15576 1 15577
mp 200 15578 3034
mp 436 15575 15579
mp 204 15573 15580
mp 15245 15275 15581
= 15272 15103
= 15236 1
imp 15584 15256
spec 110 15272 3034
spec 15585 15103 15586
= 1 1983
refl 15103
law 15589
subst 15588 15103 15272 15475 15590
mp 15583 15587 15591
mp 15241 15582 15592
mp 15078 15235 15593
mp 1987 3034 15594
intro 15595
+ 15246 1982
= 15085 15597
imp 15598 89
all 15599
imp 15600 89
* 15104 5
+ 15602 1
* 127 127
+ 15604 397
= 15603 15605
imp 15606 89
all 15607
imp 15608 89
* 1979 25
+ 15610 15102
* 25 25
+ 1982 15612
= 15611 15613
* 15083 135
+ 15615 1
* 135 135
+ 15246 15617
= 15616 15618
imp 15619 89
spec 15620 15102 3034
+ 15615 397
= 15622 1
+ 15141 15437
+ 15141 15624
+ 15102 15625
= 1 15618
= 15618 1
+ 15141 1982
+ 15141 15629
+ 15102 15630
+ 1982 15631
* 5 112
+ 15633 15246
+ 15633 15634
+ 397 15635
+ 15246 15636
= 15637 1
+ 1982 15630
+ 15102 15639
+ 15246 15635
+ 397 15641
= 15642 15316
= 15641 1
+ 1982 15629
+ 15141 15645
+ 15246 15634
+ 15633 15647
+ 15633 1
= 15648 15649
+ 15246 15649
+ 15633 15329
= 15651 15652
+ 15604 8
+ 15604 1
+ 5 15655
= 15654 15656
all 15657
spec 34 1982 3034
spec 15658 15141 15659
spec 15653 1982 15660
refl 15646
law 15662
subst 15650 15645 15624 15661 15663
spec 15653 15629 15660
subst 15644 15646 15625 15664 15665
refl 15640
law 15667
subst 15643 15639 15625 15666 15668
+ 15246 15316
+ 397 15329
= 15670 15671
spec 15658 15102 15659
spec 15672 15630 15673
subst 15638 15640 15626 15669 15674
= 15618 15329
= 15617 1
* 42 42
* 8165 8165
= 15679 1
+ 15102 15141
+ 15681 15629
+ 397 15633
+ 15683 1
+ 397 15649
= 15684 15685
spec 15365 15141 15366
spec 15686 15629 15687
* 1 42
* 17 42
+ 15689 15690
* 5 8165
* 112 8165
+ 15692 15693
= 15694 1
+ 15681 15690
+ 15683 15693
= 15697 15684
= 15693 1
+ 70 1982
+ 148 15246
+ 1 15246
= 15701 15702
spec 3569 1 3570
refl 15700
law 15705
subst 15703 70 15141 15704 15706
spec 3582 1 3583
spec 15389 17 15708
subst 15699 15700 15629 15707 15709
refl 15696
law 15711
subst 15698 15690 15629 15710 15712
+ 1 15693
= 15694 15714
spec 15402 17 15404
refl 15691
law 15717
subst 15715 15689 15681 15716 15718
subst 15695 15696 15682 15713 15719
* 8165 1
+ 59 311
= 15721 15722
spec 79 17 15138
spec 15723 42 15724
subst 15680 15691 15682 15720 15725
subst 15680 15682 15631 15688 15726
* 42 25
* 8165 135
= 15729 15721
spec 3782 1 3783
refl 15728
law 15732
subst 15730 25 42 15731 15733
* 1 135
= 15617 15735
refl 15612
law 15737
subst 15736 25 42 15731 15738
subst 15677 15728 15678 15734 15739
subst 15677 15678 15631 15727 15740
refl 15613
law 15742
subst 15676 15612 15631 15741 15743
subst 15628 15632 15626 15675 15744
subst 15627 15613 15626 15745 15743
+ 15625 15102
+ 15246 15246
+ 15633 15748
+ 15633 15749
+ 15750 397
= 15751 1
+ 15102 15624
+ 15141 15753
+ 15633 15316
= 15755 15685
+ 3961 8
+ 3961 1
+ 5 15758
= 15757 15759
all 15760
spec 34 15141 3034
spec 15761 15102 15762
spec 15756 15624 15763
+ 15624 15102
+ 15141 15765
+ 15749 397
+ 15633 15767
= 15768 15649
= 15767 1
+ 15102 15437
+ 15141 15771
spec 15756 15437 15763
+ 15437 15102
+ 15141 15774
+ 15748 397
+ 15633 15776
= 15777 15649
= 15776 1
+ 15102 1982
+ 1982 15780
spec 15672 1982 15673
+ 1982 15102
+ 1982 15783
+ 15246 15278
= 15785 15329
= 15329 15702
spec 15 1982 3034
spec 15787 15102 15788
refl 15784
law 15790
subst 15786 15783 15780 15789 15791
+ 15748 1
+ 15246 15329
= 15793 15794
+ 15604 5
+ 15796 1
= 15797 15654
all 15798
spec 23 1982 3034
spec 15799 1982 15800
spec 15795 15102 15801
subst 15779 15784 15781 15792 15802
subst 15779 15781 15771 15782 15803
refl 15775
law 15805
subst 15778 15774 15771 15804 15806
+ 15749 1
+ 15633 15793
= 15808 15809
+ 3961 5
+ 15811 1
= 15812 15757
all 15813
spec 23 15141 3034
spec 15814 15437 15815
spec 15810 15102 15816
subst 15770 15775 15772 15807 15817
subst 15770 15772 15753 15773 15818
refl 15766
law 15820
subst 15769 15765 15753 15819 15821
+ 15750 1
+ 15633 15808
= 15823 15824
spec 15814 15624 15815
spec 15825 15102 15826
subst 15752 15766 15754 15822 15827
subst 15752 15754 15626 15764 15828
= 15622 15516
= 15615 1
* 15172 42
+ 112 112
* 15833 8165
= 15834 1
+ 15629 15629
+ 15634 15634
= 15837 1
+ 15634 1
= 15839 15652
spec 15814 1982 15815
spec 15840 15629 15841
subst 15838 15646 15625 15664 15842
+ 15690 15690
+ 15693 15693
= 15845 1
+ 15629 15690
+ 15634 15693
= 15848 15839
refl 15847
law 15850
subst 15849 15690 15629 15710 15851
= 15845 15714
refl 15844
law 15854
subst 15853 15690 15629 15710 15855
subst 15846 15847 15836 15852 15856
* 15833 1
+ 311 311
= 15858 15859
spec 11706 17 11707
spec 15860 42 15861
subst 15835 15844 15836 15857 15862
subst 15835 15836 15625 15843 15863
* 15172 25
* 15833 135
= 15866 15858
refl 15865
law 15868
subst 15867 25 42 15731 15869
= 15615 15735
= 15083 1
* 13271 112
= 15873 1
+ 7898 7898
= 15875 1
+ 112 7898
= 15877 113
refl 15210
law 15879
subst 15878 2534 17 11731 15880
+ 1 7898
= 15875 15882
refl 15208
law 15884
subst 15883 2534 17 11731 15885
subst 15876 15210 15172 15881 15886
spec 13295 17 13296
subst 15874 15208 15172 15887 15888
= 15083 1306
refl 1979
law 15891
subst 15890 216 13271 13315 15892
subst 15872 15206 15172 15889 15893
refl 15610
law 15895
subst 15871 1979 15172 15894 15896
subst 15831 15865 15832 15870 15897
subst 15831 15832 15625 15864 15898
refl 15611
law 15900
subst 15830 15610 15625 15899 15901
subst 15623 15747 15626 15829 15902
subst 15623 15626 15613 15746 15903
mp 15614 15621 15904
intro 15905
subst 15609 25 5 3034 15906
mp 15601 3034 15907
intro 15908
gen 15909
mp 107 3034 15910
intro 15911
dne 15912
mp 1987 3034 15913
intro 15914
mp 200 15596 15915
intro 15916
dne 15917
gen 15918
gen 15919
mp 1989 15072 15920
intro 15921
imp 1947 1333
all 15923
all 15924
imp 15925 1966
imp 15926 89
imp 15927 89
imp 232 15928
imp 15929 89
imp 15930 89
all 15931
imp 15932 89
imp 15933 89
all 15934
imp 15935 89
s 1992
+ 15937 1
= 15938 1952
imp 15939 89
all 15940
imp 15941 89
+ 1957 1992
= 17 15943
imp 15944 89
all 15945
imp 15946 89
imp 15947 89
imp 15942 15948
imp 15949 89
imp 15950 89
imp 15925 15951
imp 15952 89
imp 15953 89
imp 232 15954
imp 15955 89
imp 15956 89
all 15957
imp 15958 89
imp 15959 89
all 15960
imp 15961 89
imp 1360 15962
spec 887 1 3034
spec 886 0 15964
spec 15963 51 15965
spec 287 1 3034
mp 287 15966 15967
subst 15936 55 1 13200 15968
gen 15969
mp 1978 15922 15970
intro 15971
= 25 618
imp 15973 89
all 15974
imp 15975 89
= 4509 5
imp 15977 89
all 15978
imp 15979 89
imp 15980 89
imp 15976 15981
imp 15982 89
imp 15983 89
imp 1915 15984
imp 15985 89
imp 15986 89
imp 1872 15987
imp 15988 89
imp 15989 89
all 15990
imp 15991 89
imp 15992 89
all 15993
imp 15994 89
imp 15995 89
all 15996
imp 15997 89
imp 1941 15998
all 15999
imp 12470 830
all 16001
all 16002
imp 16003 12582
imp 16004 89
imp 16005 89
imp 232 16006
imp 16007 89
imp 16008 89
all 16009
imp 16010 89
imp 16011 89
all 16012
imp 16013 89
imp 12470 1888
all 16015
all 16016
imp 16017 12488
imp 16018 89
imp 16019 89
imp 232 16020
imp 16021 89
imp 16022 89
all 16023
imp 16024 89
imp 16025 89
all 16026
imp 16027 89
imp 302 89
imp 6498 16029
imp 16030 89
imp 16031 89
imp 16028 16032
imp 16033 89
imp 16034 89
imp 16014 16035
imp 16036 89
imp 16037 89
all 16038
imp 16039 89
imp 16040 89
all 16041
imp 16042 89
imp 16043 89
all 16044
imp 16045 89
ind 1941
imp 1774 1662
all 16048
all 16049
imp 16050 1793
imp 16051 89
imp 16052 89
imp 232 16053
imp 16054 89
imp 16055 89
all 16056
imp 16057 89
imp 16058 89
all 16059
imp 16060 89
imp 1774 1695
all 16062
all 16063
imp 16064 1820
imp 16065 89
imp 16066 89
imp 232 16067
imp 16068 89
imp 16069 89
all 16070
imp 16071 89
imp 16072 89
all 16073
imp 16074 89
imp 16075 16032
imp 16076 89
imp 16077 89
imp 16061 16078
imp 16079 89
imp 16080 89
all 16081
imp 16082 89
imp 16083 89
all 16084
imp 16085 89
spec 16044 0 3034
= 289 859
imp 16088 89
all 16089
imp 16090 89
+ 864 0
= 17 16092
imp 16093 89
all 16094
imp 16095 89
imp 16096 89
imp 16091 16097
imp 16098 89
imp 16099 89
imp 1665 16100
imp 16101 89
imp 16102 89
imp 232 16103
imp 16104 89
imp 16105 89
all 16106
imp 16107 89
imp 16108 89
all 16109
imp 16110 89
imp 850 1695
all 16112
all 16113
imp 16114 1244
imp 16115 89
imp 16116 89
imp 232 16117
imp 16118 89
imp 16119 89
all 16120
imp 16121 89
imp 16122 89
all 16123
imp 16124 89
= 2 0
imp 16126 89
all 16127
imp 16128 89
imp 16129 16029
imp 16130 89
imp 16131 89
imp 16125 16132
imp 16133 89
imp 16134 89
imp 16111 16135
imp 16136 89
imp 16137 89
all 16138
imp 16139 89
spec 16084 0 3034
= 169 620
imp 16142 89
all 16143
imp 16144 89
imp 16145 1662
all 16146
all 16147
* 1094 5
s 16149
= 289 16150
imp 16151 89
all 16152
imp 16153 89
* 1 16150
+ 16155 0
= 17 16156
imp 16157 89
all 16158
imp 16159 89
imp 16160 89
imp 16154 16161
imp 16162 89
imp 16163 89
imp 16148 16164
imp 16165 89
imp 16166 89
imp 232 16167
imp 16168 89
imp 16169 89
all 16170
imp 16171 89
imp 16172 89
all 16173
imp 16174 89
imp 16145 1695
all 16176
all 16177
= 217 16150
imp 16179 89
all 16180
imp 16181 89
+ 16155 51
= 17 16183
imp 16184 89
all 16185
imp 16186 89
imp 16187 89
imp 16182 16188
imp 16189 89
imp 16190 89
imp 16178 16191
imp 16192 89
imp 16193 89
imp 232 16194
imp 16195 89
imp 16196 89
all 16197
imp 16198 89
imp 16199 89
all 16200
imp 16201 89
= 289 51
imp 16203 89
all 16204
imp 16205 89
imp 16206 89
imp 16129 16207
imp 16208 89
imp 16209 89
imp 16202 16210
imp 16211 89
imp 16212 89
imp 16175 16213
imp 16214 89
spec 16138 51 3034
imp 1676 89
all 16217
imp 740 1662
all 16219
all 16220
imp 16221 834
imp 16222 89
imp 16223 89
imp 232 16224
imp 16225 89
imp 16226 89
all 16227
imp 16228 89
imp 16229 89
all 16230
imp 16231 89
imp 16232 89
all 16233
imp 16234 89
spec 892 0 3034
spec 16235 193 16236
imp 16050 1820
imp 16238 89
imp 16239 89
imp 232 16240
imp 16241 89
imp 16242 89
all 16243
imp 16244 89
imp 16245 89
all 16246
imp 16247 89
imp 16248 191
spec 1678 5 3034
spec 16249 1 16250
mp 1676 16251 3034
subst 16248 1 0 16252 3034
mp 16111 3034 16253
intro 16254
gen 16255
mp 16218 16237 16256
intro 16257
dne 16258
mp 16175 3034 16259
spec 1725 193 3034
mp 16202 3034 16261
spec 92 0 3034
mp 16129 3034 16263
spec 293 0 3034
mp 16206 16264 16265
intro 16266
mp 16209 16262 16267
intro 16268
mp 16212 16260 16269
intro 16270
mp 16215 16216 16271
intro 16272
mp 16140 16141 16273
intro 16274
mp 16086 16087 16275
intro 16276
mp 16046 16047 16277
imp 1528 830
all 16279
all 16280
= 619 1533
imp 16282 89
all 16283
imp 16284 89
+ 1538 127
= 17 16286
imp 16287 89
all 16288
imp 16289 89
imp 16290 89
imp 16285 16291
imp 16292 89
imp 16293 89
imp 16281 16294
imp 16295 89
imp 16296 89
imp 232 16297
imp 16298 89
imp 16299 89
all 16300
imp 16301 89
imp 16302 89
all 16303
imp 16304 89
imp 1528 1888
all 16306
all 16307
= 722 1533
imp 16309 89
all 16310
imp 16311 89
+ 1538 112
= 17 16313
imp 16314 89
all 16315
imp 16316 89
imp 16317 89
imp 16312 16318
imp 16319 89
imp 16320 89
imp 16308 16321
imp 16322 89
imp 16323 89
imp 232 16324
imp 16325 89
imp 16326 89
all 16327
imp 16328 89
imp 16329 89
all 16330
imp 16331 89
= 25 620
imp 16333 89
all 16334
imp 16335 89
= 4553 5
imp 16337 89
all 16338
imp 16339 89
imp 16340 89
imp 16336 16341
imp 16342 89
imp 16343 89
imp 16332 16344
imp 16345 89
imp 16346 89
imp 16305 16347
imp 16348 89
imp 16349 89
all 16350
imp 16351 89
imp 16352 89
all 16353
imp 16354 89
imp 16355 89
all 16356
imp 16357 89
imp 947 830
all 16359
all 16360
imp 16361 14174
imp 16362 89
imp 16363 89
imp 232 16364
imp 16365 89
imp 16366 89
all 16367
imp 16368 89
imp 16369 89
all 16370
imp 16371 89
imp 947 1888
all 16373
all 16374
imp 16375 2115
imp 16376 89
imp 16377 89
imp 232 16378
imp 16379 89
imp 16380 89
all 16381
imp 16382 89
imp 16383 89
all 16384
imp 16385 89
= 25 846
imp 16387 89
all 16388
imp 16389 89
+ 1008 1
= 16391 5
imp 16392 89
all 16393
imp 16394 89
imp 16395 89
imp 16390 16396
imp 16397 89
imp 16398 89
imp 16386 16399
imp 16400 89
imp 16401 89
imp 16372 16402
imp 16403 89
imp 16404 89
all 16405
imp 16406 89
imp 16407 89
all 16408
imp 16409 89
imp 16410 89
all 16411
imp 16412 89
imp 2885 830
all 16414
all 16415
= 619 2889
imp 16417 89
all 16418
imp 16419 89
+ 2894 127
= 17 16421
imp 16422 89
all 16423
imp 16424 89
imp 16425 89
imp 16420 16426
imp 16427 89
imp 16428 89
imp 16416 16429
imp 16430 89
imp 16431 89
imp 232 16432
imp 16433 89
imp 16434 89
all 16435
imp 16436 89
imp 16437 89
all 16438
imp 16439 89
imp 2885 1888
all 16441
all 16442
= 722 2889
imp 16444 89
all 16445
imp 16446 89
+ 2894 112
= 17 16448
imp 16449 89
all 16450
imp 16451 89
imp 16452 89
imp 16447 16453
imp 16454 89
imp 16455 89
imp 16443 16456
imp 16457 89
imp 16458 89
imp 232 16459
imp 16460 89
imp 16461 89
all 16462
imp 16463 89
imp 16464 89
all 16465
imp 16466 89
= 25 1011
imp 16468 89
all 16469
imp 16470 89
+ 1012 1
= 16472 5
imp 16473 89
all 16474
imp 16475 89
imp 16476 89
imp 16471 16477
imp 16478 89
imp 16479 89
imp 16467 16480
imp 16481 89
imp 16482 89
imp 16440 16483
imp 16484 89
imp 16485 89
all 16486
imp 16487 89
imp 16488 89
all 16489
imp 16490 89
imp 16491 89
all 16492
imp 16493 89
= 1 356
imp 16495 89
imp 966 14174
imp 16497 89
imp 16498 89
imp 232 16499
imp 16500 89
imp 16501 89
all 16502
imp 16503 89
imp 16504 89
all 16505
imp 16506 89
imp 947 2162
all 16508
all 16509
imp 16510 2115
imp 16511 89
imp 16512 89
imp 232 16513
imp 16514 89
imp 16515 89
all 16516
imp 16517 89
imp 16518 89
all 16519
imp 16520 89
imp 16521 16399
imp 16522 89
imp 16523 89
imp 16507 16524
imp 16525 89
imp 16526 89
all 16527
imp 16528 89
imp 16529 89
all 16530
imp 16531 89
spec 16492 17 3034
imp 1528 4640
all 16534
all 16535
imp 16536 16321
imp 16537 89
imp 16538 89
imp 232 16539
imp 16540 89
imp 16541 89
all 16542
imp 16543 89
imp 16544 89
all 16545
imp 16546 89
= 113 620
imp 16548 89
all 16549
imp 16550 89
imp 16551 16341
imp 16552 89
imp 16553 89
imp 16547 16554
imp 16555 89
imp 16556 89
imp 1558 16557
imp 16558 89
imp 16559 89
all 16560
imp 16561 89
spec 16530 5 3034
spec 16560 1 3034
mp 1872 3034 3034
mp 1915 3034 3034
imp 1048 121
imp 10773 16567
spec 10183 112 10184
spec 16568 356 16569
mp 1919 16570 3034
spec 102 112 3034
mp 8917 16571 16572
mp 15976 3034 16573
imp 6060 89
= 967 5
imp 16576 89
all 16577
imp 16578 89
= 618 1
imp 16580 89
imp 16581 16340
imp 16579 16582
spec 210 356 3034
spec 16583 1 16584
mp 1923 16585 3034
= 1 618
refl 356
law 16588
subst 16587 356 1 3034 16589
mp 16495 3034 16590
intro 16591
mp 16575 16586 16592
mp 15980 16574 16593
intro 16594
mp 15983 16566 16595
intro 16596
mp 15986 16565 16597
intro 16598
mp 15989 16564 16599
intro 16600
mp 16562 16563 16601
intro 16602
mp 16532 16533 16603
intro 16604
mp 16494 3034 16605
intro 16606
* 5 1018
s 16608
+ 16609 1
= 16610 258
imp 16611 89
all 16612
imp 16613 89
+ 263 16608
= 127 16615
imp 16616 89
all 16617
imp 16618 89
imp 16619 89
imp 16614 16620
imp 16621 89
imp 251 16622
imp 1528 16623
all 16624
all 16625
imp 16626 16321
imp 16627 89
imp 16628 89
imp 232 16629
imp 16630 89
imp 16631 89
all 16632
imp 16633 89
imp 16634 89
all 16635
imp 16636 89
imp 16637 89
all 16638
* 5 969
s 16640
+ 16641 1
= 16642 258
imp 16643 89
all 16644
imp 16645 89
+ 263 16640
= 127 16647
imp 16648 89
all 16649
imp 16650 89
imp 16651 89
imp 16646 16652
imp 16653 89
imp 251 16654
imp 740 16655
all 16656
all 16657
imp 16658 834
imp 16659 89
imp 16660 89
imp 232 16661
imp 16662 89
imp 16663 89
all 16664
imp 16665 89
imp 16666 89
all 16667
imp 16668 89
imp 16669 89
all 16670
imp 16671 89
spec 892 256 3034
spec 16672 618 16673
imp 4188 830
all 16675
all 16676
= 619 4193
imp 16678 89
all 16679
imp 16680 89
+ 4198 127
= 17 16682
imp 16683 89
all 16684
imp 16685 89
imp 16686 89
imp 16681 16687
imp 16688 89
imp 16689 89
imp 16677 16690
imp 16691 89
imp 16692 89
imp 232 16693
imp 16694 89
imp 16695 89
all 16696
imp 16697 89
imp 16698 89
all 16699
imp 16700 89
imp 4188 1888
all 16702
all 16703
= 722 4193
imp 16705 89
all 16706
imp 16707 89
+ 4198 112
= 17 16709
imp 16710 89
all 16711
imp 16712 89
imp 16713 89
imp 16708 16714
imp 16715 89
imp 16716 89
imp 16704 16717
imp 16718 89
imp 16719 89
imp 232 16720
imp 16721 89
imp 16722 89
all 16723
imp 16724 89
imp 16725 89
all 16726
imp 16727 89
= 25 1017
imp 16729 89
all 16730
imp 16731 89
+ 1018 1
= 16733 5
imp 16734 89
all 16735
imp 16736 89
imp 16737 89
imp 16732 16738
imp 16739 89
imp 16740 89
imp 16728 16741
imp 16742 89
imp 16743 89
imp 16701 16744
imp 16745 89
imp 16746 89
all 16747
imp 16748 89
imp 16749 89
all 16750
imp 16751 89
imp 16752 89
all 16753
imp 16754 89
imp 2885 2424
all 16756
all 16757
imp 16758 16429
imp 16759 89
imp 16760 89
imp 232 16761
imp 16762 89
imp 16763 89
all 16764
imp 16765 89
imp 16766 89
all 16767
imp 16768 89
* 5 2166
s 16770
+ 16771 1
= 16772 258
imp 16773 89
all 16774
imp 16775 89
+ 263 16770
= 127 16777
imp 16778 89
all 16779
imp 16780 89
imp 16781 89
imp 16776 16782
imp 16783 89
imp 251 16784
imp 2885 16785
all 16786
all 16787
imp 16788 16456
imp 16789 89
imp 16790 89
imp 232 16791
imp 16792 89
imp 16793 89
all 16794
imp 16795 89
imp 16796 89
all 16797
imp 16798 89
imp 16799 16480
imp 16800 89
imp 16801 89
imp 16769 16802
imp 16803 89
imp 16804 89
all 16805
imp 16806 89
imp 16807 89
all 16808
imp 16809 89
spec 16753 356 3034
imp 16510 985
imp 16812 89
imp 16813 89
imp 232 16814
imp 16815 89
imp 16816 89
all 16817
imp 16818 89
imp 16819 89
all 16820
imp 16821 89
imp 947 16655
all 16823
all 16824
imp 16825 2115
imp 16826 89
imp 16827 89
imp 232 16828
imp 16829 89
imp 16830 89
all 16831
imp 16832 89
imp 16833 89
all 16834
imp 16835 89
= 113 846
imp 16837 89
all 16838
imp 16839 89
imp 16840 16396
imp 16841 89
imp 16842 89
imp 16836 16843
imp 16844 89
imp 16845 89
imp 16822 16846
imp 16847 89
imp 16848 89
all 16849
imp 16850 89
spec 16808 5 3034
imp 16536 16294
imp 16853 89
imp 16854 89
imp 232 16855
imp 16856 89
imp 16857 89
all 16858
imp 16859 89
imp 16860 89
all 16861
imp 16862 89
imp 16637 16344
imp 16864 89
imp 16865 89
imp 16863 16866
imp 16867 89
spec 16849 1 3034
mp 16863 3034 3034
mp 16637 3034 3034
= 5 618
imp 1450 121
spec 110 5 3034
spec 16873 618 16874
mp 16872 16875 3034
mp 16336 3034 16876
= 4509 857
imp 16878 89
all 16879
imp 16880 89
= 4553 1570
imp 16882 89
all 16883
imp 16884 89
imp 16836 4491
imp 16822 16886
imp 16885 16887
= 16391 1008
imp 16889 89
all 16890
imp 16891 89
imp 16799 186
imp 16769 16893
imp 16892 16894
all 16895
= 16472 1012
imp 16897 89
all 16898
imp 16899 89
imp 1774 6661
all 16901
all 16902
imp 16903 1793
imp 16904 89
imp 16905 89
imp 232 16906
imp 16907 89
imp 16908 89
all 16909
imp 16910 89
imp 16911 89
all 16912
imp 16913 89
* 5 1160
s 16915
+ 16916 1
= 16917 258
imp 16918 89
all 16919
imp 16920 89
+ 263 16915
= 127 16922
imp 16923 89
all 16924
imp 16925 89
imp 16926 89
imp 16921 16927
imp 16928 89
imp 251 16929
imp 1774 16930
all 16931
all 16932
imp 16933 1820
imp 16934 89
imp 16935 89
imp 232 16936
imp 16937 89
imp 16938 89
all 16939
imp 16940 89
imp 16941 89
all 16942
imp 16943 89
imp 16944 186
imp 16914 16945
imp 16900 16946
all 16947
all 16948
= 16733 127
imp 16950 89
all 16951
imp 16952 89
imp 1774 6908
all 16954
all 16955
imp 16956 1793
imp 16957 89
imp 16958 89
imp 232 16959
imp 16960 89
imp 16961 89
all 16962
imp 16963 89
imp 16964 89
all 16965
imp 16966 89
imp 16967 1832
imp 16953 16968
all 16969
all 16970
all 16971
spec 1838 356 3034
spec 16972 1094 16973
spec 16949 252 16974
spec 16896 5 16975
spec 16888 1 16976
spec 92 1094 3034
mp 16881 16977 16978
mp 16863 16979 3034
mp 16637 16980 3034
subst 436 5 618 3034 16981
mp 16340 16877 16982
intro 16983
mp 16343 16871 16984
intro 16985
mp 16865 16870 16986
intro 16987
mp 16868 16869 16988
intro 16989
mp 16851 16852 16990
intro 16991
mp 16810 16811 16992
intro 16993
mp 16755 3034 16994
intro 16995
gen 16996
mp 16639 16674 16997
intro 16998
dne 16999
mp 16494 3034 17000
intro 17001
mp 16496 16607 17002
intro 17003
dne 17004
intro 17005
mp 1923 3034 3034
intro 17007
intro 17008
mp 1925 3034 17009
intro 17010
dne 17011
mp 1923 17006 17012
intro 17013
mp 1919 3034 3034
intro 17015
intro 17016
mp 1925 3034 17017
intro 17018
dne 17019
mp 1919 17014 17020
intro 17021
mp 1926 3034 3034
intro 17023
intro 17024
mp 1928 3034 17025
intro 17026
dne 17027
mp 1926 17022 17028
intro 17029
intro 16566
intro 17031
mp 1928 3034 17032
intro 17033
dne 17034
mp 1915 17030 17035
intro 17036
mp 1929 3034 3034
intro 17038
intro 17039
mp 1931 3034 17040
intro 17041
dne 17042
mp 1929 17037 17043
intro 17044
intro 16565
intro 17046
mp 1931 3034 17047
intro 17048
dne 17049
mp 1872 17045 17050
intro 17051
mp 1932 17052 3034
mp 16494 3034 17053
intro 17054
gen 17055
mp 1934 3034 17056
intro 17057
dne 17058
mp 16413 3034 17059
intro 17060
gen 17061
mp 1937 3034 17062
intro 17063
dne 17064
mp 16358 3034 17065
intro 17066
gen 17067
mp 1940 3034 17068
intro 17069
dne 17070
intro 17071
gen 17072
mp 16000 16278 17073
gen 17074
mp 1943 15972 17075
intro 17076
imp 4884 12501
imp 17078 89
imp 17079 89
all 17080
imp 4951 5838
imp 17082 89
imp 17083 89
all 17084
imp 17085 89
imp 12499 17086
spec 5868 17 5869
spec 17087 5 17088
mp 1804 17089 3034
= 722 17
imp 17091 89
all 17092
imp 17093 89
s 3704
+ 17095 1
= 17096 5
imp 17097 89
all 17098
imp 17099 89
= 817 1318
imp 17101 89
all 17102
imp 17103 89
s 3702
+ 17105 1
= 17106 816
imp 17107 89
all 17108
imp 17109 89
* 17 747
s 17111
= 17096 17112
imp 17113 89
all 17114
imp 17115 89
+ 17112 1
= 17117 5
imp 17118 89
all 17119
imp 17120 89
imp 17121 17100
imp 17116 17122
* 127 780
s 17124
+ 17125 1
= 17126 17
imp 17127 89
all 17128
imp 17129 89
= 17126 5
imp 17131 89
all 17132
imp 17133 89
imp 108 17134
imp 17130 17135
all 17136
s 3726
spec 125 1319 3034
spec 17137 17138 17139
spec 17123 3996 17140
= 14366 815
imp 17142 89
all 17143
imp 17144 89
= 14378 5
imp 17146 89
all 17147
imp 17148 89
= 17096 6
imp 17150 89
all 17151
imp 17152 89
imp 17149 17153
spec 175 1318 3034
spec 17154 3726 17155
= 14378 69
imp 17157 89
all 17158
imp 17159 89
imp 9355 17160
imp 117 17161
= 3924 148
imp 17163 89
all 17164
imp 17165 89
imp 108 17166
imp 12064 17167
all 17168
all 17169
spec 157 5 3034
spec 17170 1 17171
spec 155 569 17172
spec 17162 569 17173
= 619 4832
imp 17175 89
all 17176
imp 17177 89
+ 4837 127
= 17 17179
imp 17180 89
all 17181
imp 17182 89
imp 17183 89
imp 17178 17184
imp 17185 89
imp 17186 89
imp 4927 17187
imp 17188 89
imp 17189 89
imp 232 17190
imp 17191 89
imp 17192 89
all 17193
imp 17194 89
imp 17195 89
all 17196
imp 17197 89
= 967 4899
imp 17199 89
all 17200
imp 17201 89
+ 4904 252
= 17 17203
imp 17204 89
all 17205
imp 17206 89
imp 17207 89
imp 17202 17208
imp 17209 89
imp 17210 89
imp 5131 17211
imp 17212 89
imp 17213 89
imp 232 17214
imp 17215 89
imp 17216 89
all 17217
imp 17218 89
imp 17219 89
all 17220
imp 17221 89
imp 12618 121
imp 17222 17223
imp 5432 108
imp 5198 17225
all 17226
imp 4344 108
imp 5255 17228
all 17229
all 17230
= 4418 569
imp 17232 89
all 17233
imp 17234 89
imp 11983 1377
imp 17236 89
imp 17237 89
imp 232 17238
imp 17239 89
imp 17240 89
all 17241
imp 17242 89
imp 17243 89
all 17244
imp 17245 89
imp 17246 1741
all 17247
all 17248
all 17249
imp 9355 17250
spec 1747 569 3034
spec 17251 252 17252
= 2195 569
imp 17254 89
all 17255
imp 17256 89
= 4418 1011
imp 17258 89
all 17259
imp 17260 89
= 4094 1017
imp 17262 89
all 17263
imp 17264 89
imp 2460 9355
imp 17265 17266
= 8389 17
imp 17268 89
all 17269
imp 17270 89
= 8389 5
imp 17272 89
all 17273
imp 17274 89
imp 108 17275
imp 17271 17276
all 17277
spec 125 569 3034
spec 17278 846 17279
spec 17267 252 17280
spec 102 569 3034
mp 17261 17281 17282
mp 17257 17283 3034
mp 17235 17253 17284
spec 17231 127 17285
spec 17227 5 17286
spec 17224 1 17287
mp 17198 17288 3034
mp 12562 17289 3034
mp 108 17174 17290
mp 11609 17291 11657
mp 17145 17156 17292
mp 17110 17141 17293
s 3737
+ 17295 1
= 17296 1318
imp 17297 89
all 17298
imp 17299 89
= 817 17295
imp 17301 89
all 17302
imp 17303 89
* 747 17
s 17305
= 17117 17306
imp 17307 89
all 17308
imp 17309 89
+ 17306 1
= 17311 5
imp 17312 89
all 17313
imp 17314 89
imp 17315 17121
imp 17310 17316
= 6221 17
imp 17318 89
all 17319
imp 17320 89
= 6221 5
imp 17322 89
all 17323
imp 17324 89
imp 108 17325
imp 17321 17326
all 17327
s 3711
spec 125 17138 3034
spec 17328 17329 17330
spec 17317 3996 17331
= 17138 17329
= 816 1
imp 17334 17121
spec 110 17138 3034
spec 17335 17329 17336
+ 51 3726
= 1 17295
= 17295 1
+ 3726 51
+ 815 1
+ 1 815
= 17342 17343
spec 15 3726 3034
spec 17344 51 17345
+ 815 51
= 1 17347
= 17347 1
+ 3726 0
s 17350
+ 815 0
s 17352
= 17353 193
add0 3726
law 17355
refl 17351
law 17357
subst 17354 17350 3726 17356 17358
addS 3726 0
law 17360
subst 17349 17351 17138 17359 17361
refl 17341
law 17363
subst 17348 17341 17138 17362 17364
= 17295 193
refl 17329
law 17367
subst 17366 3711 3726 13092 17368
subst 17340 17138 17341 17365 17369
subst 17340 17341 17338 17346 17370
subst 17339 17329 17338 17371 17368
subst 17334 17341 17338 17346 17365
subst 17334 17338 17329 17372 17373
mp 17333 17337 17374
mp 17304 17332 17375
+ 4007 1
= 17377 1318
imp 17378 89
all 17379
imp 17380 89
= 17296 4007
imp 17382 89
all 17383
imp 17384 89
= 17311 3748
imp 17386 89
all 17387
imp 17388 89
+ 3748 1
= 17390 5
imp 17391 89
all 17392
imp 17393 89
imp 17394 17315
imp 17389 17395
* 780 112
s 17397
+ 17398 1
= 17399 17
imp 17400 89
all 17401
imp 17402 89
= 17399 5
imp 17404 89
all 17405
imp 17406 89
imp 108 17407
imp 17403 17408
all 17409
spec 125 17329 3034
spec 17410 3988 17411
spec 17396 3996 17412
= 2456 576
imp 17414 89
all 17415
imp 17416 89
= 17311 3737
imp 17418 89
all 17419
imp 17420 89
imp 108 17421
imp 298 17422
imp 17417 17423
= 3348 747
imp 17425 89
all 17426
imp 17427 89
s 11629
+ 17429 1
= 17430 11142
imp 17431 89
all 17432
imp 17433 89
imp 108 17434
imp 298 17435
imp 17428 17436
all 17437
s 11643
+ 17439 1
= 17440 148
imp 17441 89
all 17442
imp 17443 89
imp 108 17444
imp 298 17445
imp 3369 17446
all 17447
all 17448
spec 1760 569 3034
spec 17449 252 17450
spec 17438 1 17451
spec 17424 1 17452
mp 17257 17453 3034
imp 12618 302
imp 2460 302
imp 2985 17456
spec 10351 846 10352
spec 17457 252 17458
= 2 576
imp 17460 89
all 17461
imp 17462 89
spec 4796 569 4797
mp 17463 17464 6477
mp 2064 17459 17465
mp 17257 17466 3034
mp 2881 3508 17467
spec 3507 127 17468
spec 17455 1 17469
mp 12562 17470 3034
mp 302 17454 17471
spec 92 1 3034
mp 92 17472 17473
mp 17385 17413 17474
= 4007 1
imp 17476 17394
spec 110 3988 3034
spec 17477 3996 17478
mp 3997 17479 13059
mp 17381 17475 17480
mp 17300 17376 17481
mp 17104 17294 17482
subst 17100 3996 17 12658 17483
subst 914 1318 112 12647 17484
intro 17485
mp 12500 17486 15023
intro 17487
mp 12562 17488 15031
intro 17489
mp 12564 17490 3034
mp 1484 3034 17491
intro 17492
gen 17493
mp 12566 12627 17494
intro 17495
dne 17496
intro 17497
mp 17078 3034 15020
intro 17499
dne 17500
mp 12500 17498 17501
intro 17502
mp 4884 3034 3034
intro 17504
intro 17505
mp 17078 3034 17506
intro 17507
dne 17508
mp 4884 17503 17509
intro 17510
mp 17079 17511 3034
mp 17094 3034 17512
intro 17513
gen 17514
mp 17081 17090 17515
intro 17516
dne 17517
intro 17518
intro 17519
intro 17520
gen 17521
gen 17522
gen 17523
gen 17524
gen 17525
mp 1839 17077 17526
intro 17527
imp 1255 302
all 17529
imp 1763 17530
all 17531
imp 1360 302
all 17533
ind 1763
imp 12264 1361
spec 1363 5 3034
spec 17536 1 17537
mp 1360 17538 3034
subst 5059 1 51 17539 5061
spec 92 51 3034
subst 302 51 1 17540 17541
intro 17542
gen 17543
mp 17534 17535 17544
imp 2783 4873
imp 17546 89
imp 17547 89
imp 232 17548
imp 17549 89
imp 17550 89
all 17551
imp 17552 89
imp 17553 89
all 17554
imp 17555 89
= 5 5973
imp 17557 89
imp 17556 17558
imp 17559 89
imp 17560 89
all 17561
imp 17562 89
imp 1831 17563
imp 5808 89
imp 5591 17565
all 17566
spec 1316 17 3034
spec 17567 5 17568
spec 17564 1 17569
mp 1255 17570 3034
mp 1307 3034 3034
intro 17572
intro 17573
mp 1309 3034 17574
intro 17575
dne 17576
subst 1414 5 1306 17577 5956
spec 309 1 3034
spec 308 112 17579
imp 17556 302
spec 17581 1 3034
mp 1305 3034 3034
intro 17583
intro 17584
mp 1309 3034 17585
intro 17586
dne 17587
mp 1305 17582 17588
mp 302 17580 17589
mp 417 17590 3034
subst 302 1306 5 17578 17591
mp 298 3034 17592
intro 17593
gen 17594
mp 1312 17571 17595
intro 17596
dne 17597
intro 17598
gen 17599
intro 17600
gen 17601
mp 17532 17545 17602
intro 17603
gen 17604
mp 1766 17528 17605
intro 17606
* 618 17
+ 17608 1
= 17609 148
imp 17610 89
all 17611
imp 17612 89
= 1750 17608
imp 17614 89
all 17615
imp 17616 89
* 620 112
= 2740 17618
imp 17619 89
all 17620
imp 17621 89
+ 17618 1
= 17623 5
imp 17624 89
all 17625
imp 17626 89
= 2740 5
imp 17628 89
all 17629
imp 17630 89
imp 17627 17631
imp 17622 17632
= 5883 17
imp 17634 89
all 17635
imp 17636 89
= 5883 5
imp 17638 89
all 17639
imp 17640 89
imp 108 17641
imp 17637 17642
all 17643
s 148
spec 125 17645 3034
spec 17644 1699 17646
spec 17633 70 17647
+ 146 51
+ 17649 1
= 17650 17608
imp 17651 89
all 17652
imp 17653 89
= 1750 17649
imp 17655 89
all 17656
imp 17657 89
+ 2738 51
= 2740 17659
imp 17660 89
all 17661
imp 17662 89
+ 17659 1
= 17664 5
imp 17665 89
all 17666
imp 17667 89
imp 17668 17631
imp 17663 17669
+ 148 51
spec 17644 17671 17646
spec 17670 1699 17672
= 17645 17671
= 1749 1
imp 17675 17631
spec 110 17645 3034
spec 17676 17671 17677
+ 51 15633
= 1 17649
= 17649 1
+ 15633 51
+ 1 3961
= 15758 17683
spec 15 15633 3034
spec 17684 51 17685
= 17649 10033
spec 5974 5 5975
refl 17671
law 17689
subst 17687 148 15633 17688 17690
subst 17681 17682 17679 17686 17691
subst 17680 17671 17679 17692 17690
s 15633
+ 3961 51
= 1 17695
= 17695 1
+ 15633 0
s 17698
+ 3961 0
s 17700
= 17701 193
add0 15633
law 17703
refl 17699
law 17705
subst 17702 17698 15633 17704 17706
addS 15633 0
law 17708
subst 17697 17699 17694 17707 17709
refl 17682
law 17711
subst 17696 17682 17694 17710 17712
= 1749 193
refl 17645
law 17715
subst 17714 148 15633 17688 17716
subst 17675 17694 17682 17713 17717
subst 17675 17682 17679 17686 17718
subst 17675 17679 17671 17693 17719
mp 17674 17678 17720
mp 17658 17673 17721
+ 146 17
+ 17723 1
= 17724 17608
imp 17725 89
all 17726
imp 17727 89
= 17650 17723
imp 17729 89
all 17730
imp 17731 89
+ 2738 112
= 17664 17733
imp 17734 89
all 17735
imp 17736 89
+ 17733 1
= 17738 5
imp 17739 89
all 17740
imp 17741 89
imp 17742 17668
imp 17737 17743
+ 5881 51
+ 17745 1
= 17746 17
imp 17747 89
all 17748
imp 17749 89
= 17746 5
imp 17751 89
all 17752
imp 17753 89
imp 108 17754
imp 17750 17755
all 17756
+ 148 5
spec 125 17671 3034
spec 17757 17758 17759
spec 17744 1699 17760
= 147 146
imp 17762 89
all 17763
imp 17764 89
+ 2738 1
= 17766 2738
imp 17767 89
all 17768
imp 17769 89
+ 2738 5
= 17664 17771
imp 17772 89
all 17773
imp 17774 89
imp 302 17775
imp 17770 17776
+ 5881 1
= 17778 5881
imp 17779 89
all 17780
imp 17781 89
+ 5881 17
+ 17783 1
+ 5881 5
= 17784 17785
imp 17786 89
all 17787
imp 17788 89
imp 108 17789
imp 17782 17790
all 17791
+ 2071 1
= 17793 112
imp 17794 89
all 17795
imp 17796 89
+ 2071 17
+ 17798 1
= 17799 135
imp 17800 89
all 17801
imp 17802 89
imp 108 17803
imp 17797 17804
all 17805
all 17806
spec 144 148 3034
spec 17807 148 17808
spec 17792 51 17809
spec 17777 5 17810
spec 92 148 3034
mp 17765 17811 17812
mp 298 17813 3034
mp 17732 17761 17814
= 17758 1699
= 17723 1
imp 17817 17742
spec 110 17758 3034
spec 17818 1699 17819
+ 5 15633
= 1 17608
= 17608 1
* 6035 5
* 6086 17
= 17825 1
+ 218 148
+ 2534 146
= 17828 1
+ 5 148
+ 17 146
= 17831 25
refl 17830
law 17833
subst 17832 148 15633 17688 17834
+ 1 146
= 17828 17836
refl 17827
law 17838
subst 17837 218 5 15212 17839
subst 17829 17830 17821 17835 17840
= 13185 13188
spec 4086 112 4087
spec 17842 5 17843
subst 17826 17827 17821 17841 17844
= 17608 15141
= 128 6533
spec 15 112 3034
spec 17847 51 17848
= 1 6093
= 6093 1
= 13215 193
refl 6065
law 17853
subst 17852 5777 112 8056 17854
addS 112 0
law 17856
subst 17851 6065 356 17855 17857
refl 6062
law 17859
subst 17850 6062 356 17858 17860
subst 16580 6062 6035 17849 17861
refl 1699
law 17863
subst 17846 356 6035 17862 17864
subst 17823 17824 17821 17845 17865
subst 17822 1699 17821 17866 17864
+ 15633 5
spec 17684 5 17685
= 17723 42
refl 17758
law 17871
subst 17870 148 15633 17688 17872
subst 17817 17868 17821 17869 17873
subst 17817 17821 1699 17867 17874
mp 17816 17820 17875
mp 17728 17815 17876
mp 17654 17722 17877
mp 17617 17648 17878
= 17623 1443
imp 17880 89
all 17881
imp 17882 89
imp 121 17883
imp 1770 17884
= 2017 252
imp 17886 89
all 17887
imp 17888 89
= 14218 3925
imp 17890 89
all 17891
imp 17892 89
imp 108 17893
imp 17889 17894
all 17895
= 2195 112
imp 17897 89
all 17898
imp 17899 89
= 2070 148
imp 17901 89
all 17902
imp 17903 89
imp 108 17904
imp 17900 17905
all 17906
all 17907
spec 157 356 3034
spec 17908 17 17909
spec 17896 5 17910
spec 17885 1 17911
mp 1484 17912 3034
mp 108 17913 3034
mp 17613 17879 17914
intro 17915
intro 17916
intro 17917
gen 17918
gen 17919
gen 17920
gen 17921
mp 1761 17607 17922
intro 17923
imp 1831 108
imp 1804 17925
all 17926
all 17927
imp 1744 17928
all 17929
imp 1089 89
imp 5635 17931
imp 17932 89
imp 17933 89
imp 232 17934
imp 17935 89
imp 17936 89
all 17937
imp 17938 89
imp 17939 89
all 17940
imp 17941 89
imp 12264 108
imp 17942 17943
all 17944
all 17945
ind 1744
spec 16873 1 16874
spec 5740 5 5741
mp 17942 17949 3034
subst 1414 5 51 17950 5956
= 51 1
refl 51
law 17953
subst 17952 51 1 12415 17954
subst 5059 51 5 17951 17955
mp 104 17948 17956
intro 17957
intro 17958
gen 17959
gen 17960
mp 17946 17947 17961
= 14366 112
imp 17963 89
all 17964
imp 17965 89
= 128 3702
imp 17967 89
all 17968
imp 17969 89
= 1044 3704
imp 17971 89
all 17972
imp 17973 89
imp 17149 1048
imp 17974 17975
spec 8067 1318 8068
spec 17976 17 17977
= 112 1318
imp 8203 1048
spec 110 112 3034
spec 17980 1318 17981
mp 17979 17982 3034
mp 17970 17978 17983
+ 1318 1
= 17985 112
imp 17986 89
all 17987
imp 17988 89
= 14366 1318
imp 17990 89
all 17991
imp 17992 89
= 14378 3702
imp 17994 89
all 17995
imp 17996 89
= 14366 5
imp 17998 89
all 17999
imp 18000 89
imp 18001 17149
imp 17997 18002
+ 17124 1
= 18004 17
imp 18005 89
all 18006
imp 18007 89
= 18004 5
imp 18009 89
all 18010
imp 18011 89
imp 108 18012
imp 18008 18013
all 18014
spec 125 1318 3034
spec 18015 3996 18016
spec 18003 17 18017
spec 17162 252 17173
spec 17227 5 3034
spec 17224 1 18020
mp 17198 18021 3034
mp 12562 18022 3034
mp 108 18019 18023
mp 17235 18024 3034
mp 17993 18018 18025
= 3996 17
= 1318 1
imp 18028 18001
spec 110 3996 3034
spec 18029 17 18030
mp 18027 18031 12658
mp 17989 18026 18032
mp 17966 17984 18033
intro 18034
mp 12500 18035 15023
intro 18036
mp 12562 18037 15031
intro 18038
mp 12564 18039 3034
mp 132 3034 18040
intro 18041
gen 18042
mp 12566 12627 18043
intro 18044
dne 18045
intro 18046
mp 12500 18047 17501
intro 18048
mp 4884 18049 17509
intro 18050
mp 17079 18051 3034
mp 117 3034 18052
intro 18053
gen 18054
mp 17081 17090 18055
intro 18056
dne 18057
intro 18058
intro 18059
gen 18060
gen 18061
intro 18062
gen 18063
mp 17930 17962 18064
intro 18065
gen 18066
gen 18067
mp 1748 17924 18068
intro 18069
imp 1725 16202
all 18071
imp 236 1695
all 18073
all 18074
imp 18075 276
imp 18076 89
imp 18077 89
imp 232 18078
imp 18079 89
imp 18080 89
all 18081
imp 18082 89
imp 18083 89
all 18084
imp 18085 89
ind 1725
spec 287 51 3034
mp 18086 18087 18088
* 51 51
spec 56 51 3034
imp 740 1695
all 18092
all 18093
imp 18094 834
imp 18095 89
imp 18096 89
imp 232 18097
imp 18098 89
imp 18099 89
all 18100
imp 18101 89
imp 18102 89
all 18103
imp 18104 89
s 3556
+ 18106 1
= 18107 859
imp 18108 89
all 18109
imp 18110 89
+ 864 3556
= 17 18112
imp 18113 89
all 18114
imp 18115 89
imp 18116 89
imp 18111 18117
imp 18118 89
imp 18119 89
imp 16114 18120
imp 18121 89
imp 18122 89
imp 232 18123
imp 18124 89
imp 18125 89
all 18126
imp 18127 89
imp 18128 89
all 18129
imp 18130 89
imp 18105 18131
all 18132
spec 887 51 3034
spec 18133 1 18134
spec 18132 51 18135
mp 1725 18136 3034
subst 16125 18090 51 18091 18137
intro 18138
gen 18139
mp 18072 18089 18140
mp 1726 18070 18141
intro 18142
imp 1259 1662
all 18144
all 18145
imp 18146 1294
imp 18147 89
imp 18148 89
imp 232 18149
imp 18150 89
imp 18151 89
all 18152
imp 18153 89
imp 18154 89
all 18155
imp 18156 89
* 1 0
= 5 18158
imp 18159 89
imp 18157 18160
imp 18161 89
imp 18162 89
all 18163
imp 2780 1662
all 18165
all 18166
imp 18167 4873
imp 18168 89
imp 18169 89
imp 232 18170
imp 18171 89
imp 18172 89
all 18173
imp 18174 89
imp 18175 89
all 18176
imp 18177 89
imp 18178 18160
imp 18179 89
imp 18180 89
all 18181
imp 18182 89
imp 16248 18183
imp 18164 89
imp 1676 18185
all 18186
spec 1316 0 3034
spec 18187 5 18188
spec 18184 1 18189
mp 1676 18190 3034
mul0 1
law 18192
subst 1450 18158 0 18193 3034
intro 18194
mp 18159 3034 3034
intro 18196
intro 18197
mp 18161 3034 18198
intro 18199
dne 18200
mp 18159 18195 18201
intro 18202
mp 18157 3034 3034
intro 18204
intro 18205
mp 18161 3034 18206
intro 18207
dne 18208
mp 18157 18203 18209
intro 18210
mp 18162 18211 3034
mp 909 3034 18212
intro 18213
gen 18214
mp 18164 18191 18215
intro 18216
dne 18217
intro 18218
gen 18219
gen 18220
mp 1679 18143 18221
intro 18222
imp 2885 2934
all 18224
all 18225
imp 18226 16456
imp 18227 89
imp 18228 89
imp 232 18229
imp 18230 89
imp 18231 89
all 18232
imp 18233 89
imp 18234 89
all 18235
imp 18236 89
imp 18237 5804
imp 18238 89
imp 18239 89
all 18240
imp 2146 2934
all 18242
all 18243
imp 18244 2183
imp 18245 89
imp 18246 89
imp 232 18247
imp 18248 89
imp 18249 89
all 18250
imp 18251 89
imp 18252 89
all 18253
imp 18254 89
imp 4188 3444
all 18256
all 18257
imp 18258 16717
imp 18259 89
imp 18260 89
imp 232 18261
imp 18262 89
imp 18263 89
all 18264
imp 18265 89
imp 18266 89
all 18267
imp 18268 89
imp 18269 5838
imp 18270 89
imp 18271 89
all 18272
imp 18273 89
imp 18255 18274
spec 5868 846 5869
spec 18275 1 18276
mp 1630 18277 3034
= 3933 127
imp 18279 89
all 18280
imp 18281 89
+ 11260 1
= 18283 576
imp 18284 89
all 18285
imp 18286 89
= 25 11260
imp 18288 89
all 18289
imp 18290 89
= 113 11277
imp 18292 89
all 18293
imp 18294 89
= 11278 5
imp 18296 89
all 18297
imp 18298 89
imp 18299 121
imp 18295 18300
spec 10183 12694 10184
spec 18301 569 18302
= 5 12694
spec 16873 12694 16874
= 1318 3726
refl 3996
law 18307
subst 18306 1 127 3034 18308
subst 1450 3996 12694 18309 3034
mp 18304 18305 18310
mp 18291 18303 18311
= 11278 747
imp 18313 89
all 18314
imp 18315 89
imp 9355 18299
imp 18316 18317
+ 11424 1
= 18319 17
imp 18320 89
all 18321
imp 18322 89
= 18319 5
imp 18324 89
all 18325
imp 18326 89
imp 108 18327
imp 18323 18328
all 18329
spec 125 12694 3034
spec 18330 569 18331
spec 18318 569 18332
= 9544 576
imp 18334 89
all 18335
imp 18336 89
= 18283 9543
imp 18338 89
all 18339
imp 18340 89
= 11278 9609
imp 18342 89
all 18343
imp 18344 89
= 9610 5
imp 18346 89
all 18347
imp 18348 89
imp 18349 18299
imp 18345 18350
spec 18330 1437 18331
spec 18351 569 18352
= 11278 4007
imp 18354 89
all 18355
imp 18356 89
imp 9303 18357
imp 6609 18358
= 17390 3737
imp 18360 89
all 18361
imp 18362 89
imp 108 18363
imp 11609 18364
all 18365
= 4094 112
imp 18367 89
all 18368
imp 18369 89
+ 17305 1
= 18371 148
imp 18372 89
all 18373
imp 18374 89
imp 108 18375
imp 18370 18376
all 18377
all 18378
spec 157 127 3034
spec 18379 127 18380
spec 18366 252 18381
spec 18359 112 18382
mp 3923 18383 7807
mp 18282 18384 3034
mp 18341 18353 18385
imp 9275 18335
imp 18387 89
imp 18388 89
all 18389
imp 18390 89
imp 2009 18391
imp 18392 89
imp 9542 18393
imp 18394 89
imp 9603 191
= 17377 747
imp 18397 89
imp 9608 18398
imp 18399 89
imp 18400 89
all 18401
imp 18402 89
imp 2881 18403
imp 18404 89
imp 18396 18405
imp 18406 89
all 18398
imp 18408 89
imp 18407 18409
all 3405
imp 18411 89
imp 3414 18412
all 18413
spec 1479 569 3034
spec 18414 127 18415
spec 18410 112 18416
mp 18395 18417 3034
mp 18337 18386 18418
mp 18287 18333 18419
= 569 569
= 576 1
imp 18422 9355
spec 110 569 3034
spec 18423 569 18424
refl 569
law 18426
mp 18421 18425 18427
mp 11609 18420 18428
mp 18287 18312 18429
intro 18430
* 1017 569
+ 569 18432
+ 18433 1
+ 127 18432
= 18434 18435
imp 18436 89
all 18437
imp 18438 89
= 11373 532
imp 18440 89
all 18441
imp 18442 89
= 4418 252
imp 18444 89
all 18445
imp 18446 89
imp 18443 18447
+ 4397 1
= 18449 18
imp 18450 89
all 18451
imp 18452 89
= 4094 17
imp 18454 89
all 18455
imp 18456 89
imp 18453 18457
all 18458
spec 166 252 3034
spec 18459 112 18460
spec 18448 1025 18461
* 1018 569
+ 18463 1
= 18464 18435
imp 18465 89
all 18466
imp 18467 89
= 18434 18463
imp 18469 89
all 18470
imp 18471 89
* 968 576
+ 576 18473
+ 18474 1
* 969 576
= 18475 18476
imp 18477 89
all 18478
imp 18479 89
+ 18476 1
= 18481 5
imp 18482 89
all 18483
imp 18484 89
= 18475 5
imp 18486 89
all 18487
imp 18488 89
imp 18485 18489
imp 18480 18490
+ 112 1025
* 1524 747
+ 747 18493
+ 18494 1
= 18495 17
imp 18496 89
all 18497
imp 18498 89
= 18495 5
imp 18500 89
all 18501
imp 18502 89
imp 108 18503
imp 18499 18504
all 18505
* 1012 252
+ 252 1025
spec 125 18508 3034
spec 18506 18507 18509
spec 18491 18492 18510
= 18508 18507
= 18433 1
imp 18513 18489
spec 110 18508 3034
spec 18514 18507 18515
+ 252 3525
+ 252 18517
= 1 18463
= 18463 1
+ 51 4054
* 18521 252
+ 51 4056
* 18523 569
= 18524 1
* 4054 252
+ 4062 18526
* 4056 569
+ 13275 18528
= 18529 1
+ 252 18526
+ 569 18528
= 18532 3933
= 18528 1
+ 4062 2071
+ 13275 2992
= 18536 1
+ 252 2071
+ 569 2992
= 18539 3933
refl 18538
law 18541
subst 18540 2071 3525 3668 18542
+ 1 2992
= 18536 18544
refl 18535
law 18546
subst 18545 4062 252 14543 18547
subst 18537 18538 18517 18543 18548
spec 4082 252 4088
subst 18534 18535 18517 18549 18550
refl 18531
law 18552
subst 18533 18526 18517 18551 18553
+ 1 18528
= 18529 18555
refl 18527
law 18557
subst 18556 4062 252 14543 18558
subst 18530 18531 18518 18554 18559
* 18523 1
+ 55 4080
= 18561 18562
spec 4086 4054 4087
spec 18563 252 18564
subst 18525 18527 18518 18560 18565
= 18463 3726
= 1018 1
+ 4054 51
+ 4056 51
= 18570 1
+ 51 4093
+ 51 4099
= 18573 289
refl 18572
law 18575
subst 18574 4093 4054 4098 18576
+ 4056 1
+ 51 4094
= 18578 18579
spec 10026 576 10027
spec 18580 51 18581
subst 18571 18572 18521 18577 18582
s 4054
= 1 18570
+ 4054 0
s 18586
+ 4056 0
s 18588
= 18589 193
add0 4054
law 18591
refl 18587
law 18593
subst 18590 18586 4054 18592 18594
addS 4054 0
law 18596
subst 18571 18587 18584 18595 18597
refl 18569
law 18599
subst 18585 18569 18584 18598 18600
= 1018 193
refl 1012
law 18603
subst 18602 1011 4054 4118 18604
subst 18568 18584 18569 18601 18605
subst 18568 18569 18521 18583 18606
refl 18507
law 18608
subst 18567 1012 18521 18607 18609
subst 18520 18522 18518 18566 18610
subst 18519 18507 18518 18611 18609
= 18433 3933
= 18432 1
= 18432 3726
refl 1025
law 18616
subst 18615 1011 4054 4118 18617
subst 18614 18526 18517 18551 18618
refl 18508
law 18620
subst 18613 1025 18517 18619 18621
subst 18513 18518 18507 18612 18622
mp 18512 18516 18623
mp 18472 18511 18624
+ 18435 1
= 18626 18435
imp 18627 89
all 18628
imp 18629 89
+ 252 18473
= 18481 18631
imp 18632 89
all 18633
imp 18634 89
+ 18631 1
= 18636 5
imp 18637 89
all 18638
imp 18639 89
imp 18640 18485
imp 18635 18641
* 2166 747
+ 18643 1
= 18644 17
imp 18645 89
all 18646
imp 18647 89
= 18644 5
imp 18649 89
all 18650
imp 18651 89
imp 108 18652
imp 18648 18653
all 18654
spec 125 18507 3034
spec 18655 18492 18656
spec 18642 18492 18657
imp 3937 18468
imp 18468 3937
imp 18660 89
imp 18659 18661
= 1012 0
imp 18663 908
= 289 1018
imp 18665 89
all 18666
imp 18667 89
= 7 969
imp 18669 89
all 18670
imp 18671 89
* 1018 112
+ 18673 1
= 18674 18435
imp 18675 89
imp 18672 18676
imp 18677 89
imp 18678 89
all 18679
imp 18680 89
imp 18668 18681
imp 18682 89
imp 18664 18683
imp 18684 89
= 289 969
imp 18686 89
all 18687
imp 18688 89
= 1018 0
imp 18690 2045
= 7 2166
imp 18692 89
all 18693
imp 18694 89
* 969 127
+ 18696 1
= 18697 18631
imp 18698 89
imp 18695 18699
imp 18700 89
imp 18701 89
all 18702
imp 18703 89
imp 18689 18704
imp 18705 89
imp 18691 18706
imp 18707 89
+ 970 1
= 18709 18631
imp 18710 89
all 18711
imp 18712 89
imp 421 18713
imp 18713 421
imp 18715 89
imp 18714 18716
imp 18717 89
imp 18708 18718
imp 18689 18719
imp 2296 909
* 2166 17
+ 18722 1
+ 569 18493
= 18723 18724
imp 18725 89
imp 2305 18726
imp 18727 89
imp 18728 89
all 18729
imp 18730 89
imp 2301 18731
imp 18732 89
imp 18721 18733
imp 18734 89
= 2307 18724
imp 18736 89
all 18737
imp 18738 89
imp 204 18739
imp 18739 204
imp 18741 89
imp 18740 18742
imp 18743 89
imp 18735 18744
imp 2301 18745
all 18746
* 943 780
+ 576 18748
= 915 18749
imp 18750 89
imp 914 18751
imp 18752 89
imp 18753 89
all 18754
imp 18755 89
imp 550 18756
imp 18757 89
imp 910 18758
imp 18759 89
= 1507 18749
imp 18761 89
all 18762
imp 18763 89
imp 204 18764
imp 18764 204
imp 18766 89
imp 18765 18767
imp 18768 89
imp 18760 18769
imp 550 18770
all 18771
all 18772
spec 1521 18492 3034
spec 18773 1012 18774
spec 18747 17 18775
spec 18720 252 18776
spec 293 1011 3034
mp 18668 18777 18778
mp 18685 18779 3034
mp 18659 3034 3034
intro 18781
intro 18782
mp 18662 18780 18783
intro 18784
dne 18785
mp 3937 18786 3034
mp 18468 18658 18787
= 18492 18492
= 18435 1
imp 18790 18640
spec 110 18492 3034
spec 18791 18492 18792
refl 18492
law 18794
mp 18789 18793 18795
mp 18630 18788 18796
mp 18468 18625 18797
mp 18439 18462 18798
mp 18282 18431 18799
intro 18800
= 2195 2889
imp 18802 89
all 18803
imp 18804 89
+ 2894 576
= 17 18806
imp 18807 89
all 18808
imp 18809 89
imp 18810 89
imp 18805 18811
imp 18812 89
imp 18813 89
imp 18226 18814
imp 18815 89
imp 18816 89
imp 232 18817
imp 18818 89
imp 18819 89
all 18820
imp 18821 89
imp 18822 89
all 18823
imp 18824 89
imp 18258 16690
imp 18826 89
imp 18827 89
imp 232 18828
imp 18829 89
imp 18830 89
all 18831
imp 18832 89
imp 18833 89
all 18834
imp 18835 89
imp 18269 104
imp 18836 18837
imp 2255 3491
all 18839
all 18840
imp 18841 4244
imp 18842 89
imp 18843 89
imp 232 18844
imp 18845 89
imp 18846 89
all 18847
imp 18848 89
imp 18849 89
all 18850
imp 18851 89
imp 18841 10474
imp 18853 89
imp 18854 89
imp 232 18855
imp 18856 89
imp 18857 89
all 18858
imp 18859 89
imp 18860 89
all 18861
imp 18862 89
imp 18863 104
imp 18852 18864
all 18865
imp 4333 1377
imp 18867 89
imp 18868 89
imp 232 18869
imp 18870 89
imp 18871 89
all 18872
imp 18873 89
imp 18874 89
all 18875
imp 18876 89
imp 4344 104
imp 18877 18878
all 18879
all 18880
spec 1393 252 3034
spec 18881 1011 18882
spec 18866 1 18883
spec 18838 127 18884
mp 18237 18885 3034
mp 18825 18886 3034
mp 9099 18801 18887
intro 18888
mp 18238 3034 6319
intro 18890
dne 18891
mp 5803 18889 18892
intro 18893
mp 18237 3034 3034
intro 18895
intro 18896
mp 18238 3034 18897
intro 18898
dne 18899
mp 18237 18894 18900
intro 18901
mp 18239 18902 3034
mp 6641 3034 18903
intro 18904
gen 18905
mp 18241 18278 18906
intro 18907
dne 18908
intro 18909
gen 18910
intro 18911
intro 18912
intro 18913
intro 18914
gen 18915
gen 18916
gen 18917
gen 18918
gen 18919
gen 18920
mp 1646 18223 18921
intro 18922
all 917
imp 18924 89
= 1507 406
imp 18926 89
all 18927
imp 18928 89
= 147 1437
imp 18930 89
all 18931
imp 18932 89
= 2047 5
imp 18934 89
all 18935
imp 18936 89
imp 18937 6366
imp 18933 18938
= 17766 17
imp 18940 89
all 18941
imp 18942 89
= 17766 5
imp 18944 89
all 18945
imp 18946 89
imp 108 18947
imp 18943 18948
all 18949
spec 125 70 3034
spec 18950 69 18951
spec 18939 112 18952
= 147 1443
imp 18954 89
all 18955
imp 18956 89
imp 108 18957
imp 3908 18958
spec 3932 1 3949
spec 18959 5 18960
mp 3904 18961 3952
mp 204 18962 3034
mp 18929 18953 18963
imp 1448 89
all 18965
imp 18966 89
imp 417 18967
imp 18968 89
imp 3385 18969
imp 18970 89
all 1446
imp 18972 89
imp 18971 18973
= 894 569
imp 18975 89
imp 480 18976
imp 18977 89
imp 18978 89
all 18979
imp 18980 89
imp 298 18981
imp 18982 89
imp 932 18983
imp 18984 89
all 18976
imp 18986 89
imp 18985 18987
all 18988
spec 1479 112 3034
spec 18989 17 18990
spec 18974 5 18991
mp 926 18992 3034
mp 18925 18964 18993
intro 18994
mp 1512 3034 18995
= 619 127
imp 18997 89
all 18998
imp 18999 89
spec 181 112 3034
= 619 148
imp 19002 89
all 19003
imp 19004 89
= 967 146
imp 19006 89
all 19007
imp 19008 89
imp 6366 16579
imp 19009 19010
= 2017 17
imp 19012 89
all 19013
imp 19014 89
imp 108 2130
imp 19015 19016
all 19017
spec 125 356 3034
spec 19018 70 19019
spec 19011 112 19020
+ 3296 1
= 19022 148
imp 19023 89
all 19024
imp 19025 89
= 619 3296
imp 19027 89
all 19028
imp 19029 89
= 967 3307
imp 19031 89
all 19032
imp 19033 89
+ 3307 1
= 19035 5
imp 19036 89
all 19037
imp 19038 89
imp 19039 16579
imp 19034 19040
spec 19018 1497 19019
spec 19041 70 19042
= 967 3397
imp 19044 89
all 19045
imp 19046 89
imp 18971 19047
imp 417 19048
= 2017 1497
imp 19050 89
all 19051
imp 19052 89
imp 18985 19053
imp 298 19054
all 19055
spec 1505 112 3034
spec 19056 17 19057
spec 19049 5 19058
mp 550 19059 3034
mp 926 19060 3034
mp 19030 19043 19061
= 19035 1443
imp 19063 89
all 19064
imp 19065 89
imp 4491 19066
imp 3908 19067
spec 3932 6 3949
spec 19068 1 19069
mp 3904 19070 3952
imp 204 89
spec 616 1 3034
spec 615 5 19073
mp 19072 19074 3034
mp 186 19071 19075
mp 19026 19062 19076
mp 19005 19021 19077
mp 1511 19078 3034
mp 19000 19001 19079
intro 19080
dne 19081
intro 19082
mp 1513 18996 19083
intro 19084
intro 19085
intro 19086
gen 19087
gen 19088
gen 19089
gen 19090
mp 1522 18923 19091
intro 19092
mp 933 3034 3034
intro 19094
intro 19095
mp 935 3034 19096
intro 19097
dne 19098
mp 298 19099 3034
+ 5 406
s 19101
+ 19102 1
= 19103 3296
imp 19104 89
all 19105
imp 19106 89
= 619 19102
imp 19108 89
all 19109
imp 19110 89
+ 17 1437
s 19112
= 967 19113
imp 19114 89
all 19115
imp 19116 89
+ 19113 1
= 19118 5
imp 19119 89
all 19120
imp 19121 89
imp 19122 16579
imp 19117 19123
s 15187
spec 19018 19125 19019
spec 19124 1497 19126
= 356 19125
imp 16580 16579
spec 110 356 3034
spec 19129 19125 19130
= 618 193
= 502 1
+ 1 3524
= 1 19101
= 19101 8
refl 15187
law 19137
subst 19136 69 3524 3571 19138
subst 19135 15187 19134 19139 19138
+ 1 3541
= 3542 19141
spec 15 3524 3034
spec 19142 1 19143
= 502 13
refl 894
law 19146
subst 19145 69 3524 3571 19147
subst 19133 15179 19134 19144 19148
subst 19133 19134 15187 19140 19149
= 1 502
subst 19151 894 112 3034 19147
subst 8203 894 15187 19150 19152
subst 19132 112 15187 19153 16589
mp 19128 19131 19154
mp 19111 19127 19155
+ 3789 1
= 19157 3296
imp 19158 89
all 19159
imp 19160 89
= 19103 3789
imp 19162 89
all 19163
imp 19164 89
+ 127 1437
= 19118 19166
imp 19167 89
all 19168
imp 19169 89
+ 19166 1
= 19171 5
imp 19172 89
all 19173
imp 19174 89
imp 19175 19122
imp 19170 19176
+ 112 9543
s 19178
+ 19179 1
= 19180 17
imp 19181 89
all 19182
imp 19183 89
= 19180 5
imp 19185 89
all 19186
imp 19187 89
imp 108 19188
imp 19184 19189
all 19190
spec 125 19125 3034
spec 19191 3788 19192
spec 19177 1497 19193
= 915 406
imp 19195 89
all 19196
imp 19197 89
= 169 127
imp 19199 89
all 19200
imp 19201 89
= 19118 6105
imp 19203 89
all 19204
imp 19205 89
imp 18937 19206
imp 19202 19207
+ 112 17
s 19209
+ 19210 1
= 19211 532
imp 19212 89
all 19213
imp 19214 89
imp 108 19215
imp 1436 19216
all 19217
spec 1495 1 3034
spec 1494 17 19219
spec 19218 69 19220
spec 19208 69 19221
mp 480 19222 3034
spec 92 69 3034
mp 19198 19223 19224
mp 19165 19194 19225
= 3788 1497
= 3789 1
imp 19228 19175
spec 110 3788 3034
spec 19229 1497 19230
= 1 3296
subst 19232 1497 3682 3832 3830
subst 19228 3780 3682 3784 3793
subst 19228 3682 1497 19233 19234
mp 19227 19231 19235
mp 19161 19226 19236
mp 19107 19156 19237
intro 19238
mp 895 3034 3034
intro 19240
intro 19241
mp 897 3034 19242
intro 19243
dne 19244
mp 895 19239 19245
intro 19246
mp 480 3034 3034
intro 19248
intro 19249
mp 897 3034 19250
intro 19251
dne 19252
mp 480 19247 19253
intro 19254
mp 898 19255 3034
mp 19030 3034 19256
intro 19257
gen 19258
mp 900 19100 19259
intro 19260
dne 19261
intro 19262
intro 19263
gen 19264
gen 19265
gen 19266
mp 1506 19093 19267
intro 19268
= 1486 10135
imp 19270 89
all 19271
imp 19272 89
+ 6027 1
+ 620 112
= 19274 19275
imp 19276 89
all 19277
imp 19278 89
+ 19275 1
= 19280 5
imp 19281 89
all 19282
imp 19283 89
= 19274 5
imp 19285 89
all 19286
imp 19287 89
imp 19284 19288
imp 19279 19289
+ 2742 1
= 19291 17
imp 19292 89
all 19293
imp 19294 89
= 19291 5
imp 19296 89
all 19297
imp 19298 89
imp 108 19299
imp 19295 19300
all 19301
+ 356 5
s 135
spec 125 19304 3034
spec 19302 19303 19305
spec 19290 25 19306
= 19304 19303
= 1485 1
imp 19309 19288
spec 110 19304 3034
spec 19310 19303 19311
= 1 10135
s 128
= 619 19314
spec 11 112 3034
spec 19315 5 19316
refl 19303
law 19318
subst 19313 19303 19304 19317 19319
mp 19308 19312 19320
mp 19273 19307 19321
= 19280 6105
imp 19323 89
all 19324
imp 19325 89
imp 121 19326
imp 1770 19327
+ 846 17
+ 19329 1
= 19330 532
imp 19331 89
all 19332
imp 19333 89
imp 108 19334
imp 17889 19335
all 19336
+ 1011 17
+ 19338 1
= 19339 135
imp 19340 89
all 19341
imp 19342 89
imp 108 19343
imp 17900 19344
all 19345
all 19346
spec 144 356 3034
spec 19347 17 19348
spec 19337 5 19349
spec 19328 1 19350
mp 1484 19351 3034
mp 108 19352 3034
mp 10140 19322 19353
intro 19354
intro 19355
gen 19356
gen 19357
gen 19358
gen 19359
mp 1496 19269 19360
intro 19361
imp 1408 89
all 19363
imp 909 9099
= 1416 252
imp 19366 89
all 19367
imp 19368 89
imp 19369 89
imp 436 19370
imp 19371 89
imp 298 19372
imp 19373 89
imp 19365 19374
imp 19375 89
imp 19376 89
all 19377
imp 19378 89
spec 1431 17 3034
spec 19379 5 19380
spec 917 1 3034
= 2047 252
imp 19383 89
imp 1041 19384
imp 19385 89
imp 19386 89
all 19387
imp 19388 89
imp 417 19389
imp 19390 89
imp 2046 19391
imp 19392 89
imp 2045 9099
+ 3579 5
= 19395 252
imp 19396 89
all 19397
imp 19398 89
imp 19399 89
imp 914 19400
imp 19401 89
imp 417 19402
imp 19403 89
imp 19394 19404
imp 19405 89
imp 19406 916
imp 19393 19407
= 3924 569
imp 19409 89
imp 9275 19410
imp 19411 89
imp 19412 89
all 19413
imp 19414 89
imp 2009 19415
imp 19416 89
imp 9271 19417
imp 19418 89
= 1 252
imp 9270 19420
+ 3988 5
= 19422 569
imp 19423 89
all 19424
imp 19425 89
imp 19426 89
imp 1041 19427
imp 19428 89
imp 2009 19429
imp 19430 89
imp 19421 19431
imp 19432 89
imp 19433 1445
imp 19419 19434
all 19435
= 1 569
imp 908 19437
= 1397 576
imp 19439 89
all 19440
imp 19441 89
imp 19442 89
imp 480 19443
imp 19444 89
imp 550 19445
imp 19446 89
imp 19438 19447
imp 19448 89
imp 19449 18975
imp 2979 19450
all 19451
all 19452
spec 1473 112 3034
spec 19453 17 19454
spec 19436 5 19455
spec 19408 1 19456
mp 926 19457 3034
mp 1408 19458 3034
mp 895 19382 19459
intro 19460
mp 18925 3034 19461
intro 19462
gen 19463
mp 19364 19381 19464
intro 19465
dne 19466
intro 19467
gen 19468
gen 19469
gen 19470
mp 1480 19362 19471
intro 19472
imp 908 89
imp 19406 919
imp 19393 19475
imp 417 19476
imp 19433 1448
imp 19419 19478
imp 2009 19479
all 19480
imp 19449 18978
imp 2979 19482
imp 550 19483
all 19484
all 19485
spec 1467 112 3034
spec 19486 17 19487
spec 19481 5 19488
spec 19477 1 19489
= 0 17
imp 19491 89
= 2 112
imp 19493 89
all 19494
imp 19495 89
spec 6387 17 6388
spec 97 17 3034
mp 19496 19497 19498
subst 191 0 17 3034 6393
mp 908 3034 19500
intro 19501
mp 19492 19499 19502
mp 550 19490 19503
mp 926 19504 3034
mp 1408 19505 3034
mp 897 19506 19242
intro 19507
dne 19508
mp 895 3034 19509
intro 19510
mp 1396 3034 3034
intro 19512
intro 19513
mp 1407 3034 19514
intro 19515
dne 19516
mp 908 19517 3034
spec 3 1 3034
= 406 1
* 0 5
spec 49 5 3034
= 406 15141
refl 69
law 19524
subst 19523 17 0 3034 19525
subst 19520 19521 0 19522 19526
subst 19145 69 0 19527 19147
subst 19133 2 1 19519 19528
subst 19133 1 112 19518 19529
mp 895 3034 19530
intro 19531
mp 19474 19511 19532
intro 19533
dne 19534
intro 19535
intro 19536
gen 19537
gen 19538
gen 19539
gen 19540
mp 1474 19473 19541
intro 19542
mp 923 3034 3034
intro 19544
intro 19545
mp 925 3034 19546
intro 19547
dne 19548
mp 550 19549 3034
= 502 127
imp 19551 89
imp 19202 19552
imp 19553 89
+ 3579 17
= 19555 252
imp 19556 89
all 19557
imp 19558 89
imp 19559 89
imp 19202 19560
imp 19561 89
imp 1436 19557
imp 19563 89
= 9544 569
imp 19565 89
imp 9275 19566
imp 19567 89
= 5 17
imp 19569 89
imp 1042 19570
+ 1437 5
= 19572 252
imp 19573 89
imp 568 19574
imp 19575 89
+ 9543 17
= 19577 569
imp 19578 89
imp 1093 19579
imp 19580 89
+ 3925 1
= 19582 569
imp 19583 89
imp 9275 19584
imp 19585 89
= 127 5
imp 19587 1451
imp 19588 89
imp 19586 19589
imp 19581 19590
= 619 576
imp 19592 89
all 19593
imp 19594 89
+ 9609 112
= 19596 576
imp 19597 89
imp 19595 19598
imp 19599 89
= 17377 576
imp 19601 89
imp 9608 19602
imp 19603 89
= 252 5
imp 1042 89
imp 19605 19606
imp 19607 89
imp 19604 19608
imp 19600 19609
all 19610
+ 11123 17
= 19612 747
imp 19613 89
imp 2552 19614
imp 19615 89
+ 3737 1
= 19617 747
imp 19618 89
imp 9678 19619
imp 19620 89
= 569 5
imp 19622 1451
imp 19623 89
imp 19621 19624
imp 19616 19625
all 19626
all 19627
+ 3750 17
= 19629 780
imp 19630 89
imp 6768 19631
imp 19632 89
= 11143 780
imp 19634 89
imp 11141 19635
imp 19636 89
imp 19637 1453
imp 19633 19638
all 19639
all 19640
all 19641
= 1438 1523
imp 19643 89
imp 1436 19644
imp 19645 89
= 1444 1523
imp 19647 89
imp 1041 19648
imp 19649 89
imp 19650 1453
imp 19646 19651
all 19652
all 19653
all 19654
all 19655
spec 1460 252 3034
spec 19656 127 19657
spec 19642 112 19658
spec 19628 5 19659
spec 19611 1 19660
spec 19591 17 19661
mp 19576 19662 3034
mp 19564 19663 3034
mp 19569 3034 3034
intro 19665
intro 19666
mp 19571 19664 19667
intro 19668
dne 19669
subst 19568 5 17 19670 3034
intro 19671
mp 1436 3034 3034
mp 19556 19673 3034
intro 19674
mp 19564 19672 19675
mp 1442 3034 19676
intro 19677
gen 19678
mp 19558 3034 19679
intro 19680
dne 19681
intro 19682
mp 19559 3034 3034
intro 19684
intro 19685
mp 19561 3034 19686
intro 19687
dne 19688
mp 19559 19683 19689
intro 19690
mp 19202 3034 3034
intro 19692
intro 19693
mp 19561 3034 19694
intro 19695
dne 19696
mp 19202 19691 19697
intro 19698
= 5 127
imp 2045 19700
imp 417 19562
imp 19702 89
imp 19701 19703
mp 19702 3034 3034
intro 19705
intro 19706
mp 19704 3034 19707
intro 19708
dne 19709
mp 417 19710 3034
mp 19562 19699 19711
intro 19712
mp 916 3034 3034
intro 19714
intro 19715
mp 918 3034 19716
intro 19717
dne 19718
mp 916 19713 19719
intro 19720
mp 914 3034 3034
intro 19722
intro 19723
mp 918 3034 19724
intro 19725
dne 19726
mp 914 19721 19727
intro 19728
mp 919 19729 3034
mp 19554 3034 19730
intro 19731
gen 19732
mp 921 19550 19733
intro 19734
dne 19735
intro 19736
intro 19737
intro 19738
gen 19739
gen 19740
gen 19741
gen 19742
mp 1468 19543 19743
intro 19744
= 252 193
imp 19746 89
all 19747
spec 395 127 3034
imp 1923 302
imp 4620 19750
spec 10351 168 10352
spec 19751 127 19752
spec 4796 17 4797
mp 19496 19754 19498
mp 4545 19753 19755
intro 19673
intro 19757
mp 1441 3034 19758
intro 19759
dne 19760
mp 1436 19756 19761
mp 2009 19749 19762
= 127 17
imp 1449 89
imp 19764 19765
imp 19766 89
* 193 127
+ 19768 112
= 19769 569
imp 19770 89
imp 10777 19771
imp 19772 89
* 193 17
+ 19774 5
= 19775 569
imp 19776 89
imp 173 19777
imp 19778 89
imp 1634 6564
imp 6557 19780
spec 214 127 3034
spec 19781 17 19782
= 722 168
imp 19784 89
all 19785
imp 19786 89
* 6 112
+ 19788 17
= 19789 576
+ 58 127
= 19791 576
imp 19792 421
imp 19790 19793
imp 19787 19794
= 619 356
imp 19796 89
all 19797
imp 19798 89
* 168 5
+ 19800 112
= 19801 747
* 168 1
+ 19803 252
= 19804 747
imp 19805 204
imp 19802 19806
imp 19799 19807
all 19808
= 967 618
imp 19810 89
all 19811
imp 19812 89
+ 1699 127
= 19814 780
= 644 780
imp 19816 204
imp 19815 19817
imp 19813 19818
all 19819
all 19820
= 626 1523
= 629 1523
imp 19823 204
imp 19822 19824
imp 624 19825
all 19826
all 19827
all 19828
= 626 942
= 629 942
imp 19831 204
imp 19830 19832
imp 624 19833
all 19834
all 19835
all 19836
all 19837
spec 638 569 3034
spec 19838 1 19839
spec 19829 5 19840
spec 19821 112 19841
spec 19809 17 19842
spec 19795 127 19843
mp 173 19844 3034
mp 19776 19845 3034
mp 19770 19846 3034
mp 12064 19783 19847
= 967 168
imp 19849 89
all 19850
imp 19851 89
* 6 252
+ 19853 127
= 19854 576
+ 58 17
= 19856 576
imp 19857 1634
imp 19855 19858
imp 19852 19859
= 2017 356
imp 19861 89
all 19862
imp 19863 89
+ 19800 252
= 19865 747
+ 19803 112
= 19867 747
imp 19868 204
imp 19866 19869
imp 19864 19870
all 19871
= 2195 618
imp 19873 89
all 19874
imp 19875 89
+ 1699 569
= 19877 780
imp 19878 19817
imp 19876 19879
all 19880
all 19881
spec 19829 112 19840
spec 19882 5 19883
spec 19872 127 19884
spec 19860 17 19885
mp 10777 19886 3034
mp 19770 19887 3034
mp 19776 19888 3034
mp 10773 19848 19889
mp 19764 3034 19890
+ 19768 5
= 19769 19892
= 6533 42
imp 19894 19764
= 6041 13
imp 19896 19605
all 19897
spec 46 112 3034
spec 19898 5 19899
spec 19895 19768 19900
= 19854 1
= 19789 19856
subst 19420 127 17 19890 8075
refl 19775
law 19905
subst 19903 17 127 19904 19906
= 1 19789
subst 19908 19775 569 3034 19906
subst 18422 19775 19892 19907 19909
subst 19902 569 19892 19910 3034
mp 19893 19901 19911
mp 1449 19891 19912
intro 19913
intro 19914
mp 19776 3034 3034
intro 19916
intro 19917
mp 19778 3034 19918
intro 19919
dne 19920
mp 19776 19915 19921
intro 19922
mp 173 3034 3034
intro 19924
intro 19925
mp 19778 3034 19926
intro 19927
dne 19928
mp 173 19923 19929
intro 19930
+ 1306 17
= 19932 576
imp 19933 89
imp 4491 19934
imp 19935 89
subst 19936 252 193 3034 3034
mp 19779 19931 19937
intro 19938
mp 19770 3034 3034
intro 19940
intro 19941
mp 19772 3034 19942
intro 19943
dne 19944
mp 19770 19939 19945
intro 19946
mp 10777 3034 3034
intro 19948
intro 19949
mp 19772 3034 19950
intro 19951
dne 19952
mp 10777 19947 19953
intro 19954
+ 3996 127
= 19956 576
imp 19957 89
imp 16579 19958
imp 19959 89
subst 19960 252 193 3034 3034
mp 19773 19955 19961
mp 19767 3034 19962
intro 19963
gen 19964
mp 19748 19763 19965
intro 19966
dne 19967
intro 19968
intro 19969
gen 19970
gen 19971
gen 19972
gen 19973
gen 19974
gen 19975
mp 1461 19745 19976
intro 19977
= 894 127
imp 19979 89
imp 480 19980
imp 19981 89
imp 19982 89
all 19983
imp 19984 89
imp 19985 89
all 19986
imp 19987 89
imp 302 19988
spec 906 5 3034
spec 19989 1 19990
mp 302 19991 6397
imp 19364 89
imp 19406 89
all 19994
imp 19995 89
spec 19994 1 3034
imp 919 19406
imp 1448 19433
all 19999
imp 18978 19449
all 20001
all 20002
spec 1412 112 3034
spec 20003 17 20004
spec 20000 5 20005
spec 19998 1 20006
mp 898 20007 3034
mp 1408 19997 20008
intro 20009
mp 19996 3034 20010
intro 20011
gen 20012
mp 900 3034 20013
intro 20014
dne 20015
mp 19993 3034 20016
intro 20017
gen 20018
mp 903 19992 20019
intro 20020
dne 20021
mp 1430 3034 20022
intro 20023
= 5 5
imp 191 20025
+ 59 17
= 20027 17
imp 20028 89
all 20029
imp 20030 89
imp 20031 89
imp 186 20032
imp 20033 89
imp 302 20034
imp 20035 89
imp 20026 20036
imp 20037 89
spec 1428 5 3034
intro 5956
mp 20026 3034 20040
mp 302 5035 3034
mp 5031 20042 5062
intro 20043
dne 20044
intro 20045
mp 20035 20041 20046
intro 20047
mp 20038 20039 20048
intro 20049
mp 1430 3034 20050
intro 20051
mp 192 20024 20052
intro 20053
dne 20054
gen 20055
gen 20056
mp 1432 19978 20057
intro 20058
spec 5033 17 5034
spec 10348 17 10353
mp 293 20061 10356
mp 480 20062 19253
mp 550 20060 20063
subst 1395 17 0 3034 12657
mp 19491 20064 20065
intro 20066
dne 20067
intro 20068
mp 1396 3034 20069
mp 480 3034 19253
spec 1399 5 3034
mp 895 20072 19245
intro 20073
mp 1401 20071 20074
intro 20075
intro 20076
mp 1405 20070 20077
intro 20078
intro 20079
gen 20080
gen 20081
gen 20082
gen 20083
mp 1413 20059 20084
intro 20085
imp 1807 1793
imp 20087 89
imp 20088 89
imp 232 20089
imp 20090 89
imp 20091 89
all 20092
imp 20093 89
imp 20094 89
all 20095
imp 20096 89
imp 1831 104
imp 20097 20098
all 20099
all 20100
imp 1392 20101
all 20102
imp 12253 17931
imp 20104 89
imp 20105 89
imp 232 20106
imp 20107 89
imp 20108 89
all 20109
imp 20110 89
imp 20111 89
all 20112
imp 20113 89
imp 12264 104
imp 20114 20115
all 20116
all 20117
ind 1392
spec 12411 5 12412
mp 20114 20120 3034
subst 1450 51 1 12415 20121
intro 20122
intro 20123
gen 20124
gen 20125
mp 20118 20119 20126
= 17 5973
imp 20128 89
imp 17556 20129
imp 20130 89
imp 20131 89
all 20132
imp 12569 12488
imp 20134 89
imp 20135 89
imp 232 20136
imp 20137 89
imp 20138 89
all 20139
imp 20140 89
imp 20141 89
all 20142
imp 20143 89
imp 12562 5804
imp 20145 89
imp 20146 89
all 20147
imp 20148 89
imp 20144 20149
imp 850 2934
all 20151
all 20152
imp 20153 1244
imp 20154 89
imp 20155 89
imp 232 20156
imp 20157 89
imp 20158 89
all 20159
imp 20160 89
imp 20161 89
all 20162
imp 20163 89
imp 12390 5838
imp 20165 89
imp 20166 89
all 20167
imp 20168 89
imp 20164 20169
all 20170
spec 1316 112 3034
spec 20171 17 20172
spec 20150 5 20173
mp 20097 20174 3034
= 112 17
= 11666 1
subst 1395 17 3996 15023 12657
= 11666 3726
imp 4830 17187
imp 20180 89
imp 20181 89
imp 232 20182
imp 20183 89
imp 20184 89
all 20185
imp 20186 89
imp 20187 89
all 20188
imp 20189 89
imp 4898 17211
imp 20191 89
imp 20192 89
imp 232 20193
imp 20194 89
imp 20195 89
all 20196
imp 20197 89
imp 20198 89
all 20199
imp 20200 89
imp 12618 1450
imp 20201 20202
imp 5432 104
imp 4982 20204
all 20205
spec 20206 5 3034
spec 20203 1 20207
= 112 253
imp 20209 89
imp 20190 20210
mp 20190 3034 3034
intro 20212
intro 20213
mp 20211 3034 20214
intro 20215
dne 20216
mp 20190 20208 20217
mp 12562 20218 15031
refl 253
law 20220
subst 20179 5 1 20219 20221
subst 20177 3996 17 20178 20222
mp 20209 3034 3034
intro 20224
intro 20225
mp 20211 3034 20226
intro 20227
dne 20228
subst 8203 253 17 20223 20229
mp 20176 3034 20230
intro 20231
gen 20232
mp 12566 12627 20233
intro 20234
dne 20235
mp 37 3034 20236
intro 20237
gen 20238
mp 20133 20175 20239
intro 20240
dne 20241
intro 20242
intro 20243
gen 20244
gen 20245
intro 20246
gen 20247
mp 20103 20127 20248
gen 20249
mp 1394 20086 20250
intro 20251
= 5 51
= 17 51
imp 7874 1042
imp 2548 20255
all 7926
= 569 519
imp 20258 89
all 20259
imp 20260 89
imp 20261 89
imp 517 20262
imp 20263 89
= 569 674
imp 20265 89
all 20266
imp 20267 89
imp 20268 89
imp 673 20269
imp 20270 89
imp 20271 104
imp 20264 20272
all 20273
all 20274
all 20275
spec 687 5 3034
spec 20276 1 20277
spec 685 0 20278
spec 20257 17 20279
spec 20256 51 20280
mp 1348 20281 3034
mp 232 20282 3034
intro 20283
mp 1348 3034 3034
intro 20285
intro 20286
mp 1350 3034 20287
intro 20288
dne 20289
mp 1348 20284 20290
intro 20291
mp 1336 3034 3034
intro 20293
intro 20294
mp 1350 3034 20295
intro 20296
dne 20297
mp 1336 20292 20298
intro 20299
mp 1351 3034 3034
intro 20301
intro 20302
mp 1353 3034 20303
intro 20304
dne 20305
mp 1351 20300 20306
intro 20307
mp 232 3034 3034
intro 20309
intro 20310
mp 1353 3034 20311
intro 20312
dne 20313
mp 232 20308 20314
intro 20315
mp 1354 20316 3034
mp 20254 3034 20317
intro 20318
gen 20319
mp 1356 3034 20320
intro 20321
dne 20322
mp 20253 3034 20323
intro 20324
gen 20325
mp 1359 3034 20326
intro 20327
dne 20328
intro 20329
gen 20330
gen 20331
mp 1364 20252 20332
intro 20333
imp 20133 89
= 112 3996
imp 20336 89
imp 12562 20337
imp 20338 89
imp 20339 89
all 20340
imp 20341 89
imp 2693 89
all 20343
= 252 244
imp 20345 89
all 20346
imp 20347 89
imp 20348 89
imp 242 20349
imp 20350 89
imp 20351 89
all 20352
imp 20353 89
all 20354
spec 393 5 3034
spec 20355 1 20356
spec 391 112 20357
= 127 3726
imp 20359 89
imp 12618 20360
imp 20361 89
imp 20362 89
all 20363
imp 20364 89
spec 20363 1 3034
= 127 225
imp 20367 89
all 20368
imp 20369 89
imp 20370 89
imp 223 20371
imp 20372 89
= 569 955
imp 20374 89
all 20375
imp 20376 89
imp 20377 89
imp 954 20378
imp 20379 89
imp 6888 20380
imp 2780 20381
all 20382
all 20383
= 169 2785
imp 20385 89
all 20386
imp 20387 89
+ 2790 17
= 127 20389
imp 20390 89
all 20391
imp 20392 89
imp 20393 89
imp 20388 20394
imp 20395 89
imp 20396 89
imp 20384 20397
imp 20398 89
imp 20399 89
imp 20373 20400
imp 20401 89
imp 20402 89
all 20403
imp 20404 89
spec 12560 17 3034
= 217 2535
imp 20407 89
all 20408
imp 20409 89
+ 2540 51
= 112 20411
imp 20412 89
all 20413
imp 20414 89
imp 20415 89
imp 20410 20416
imp 20417 89
* 256 127
s 20419
= 1262 20420
imp 20421 89
all 20422
imp 20423 89
* 1 20420
+ 20425 1260
= 252 20426
imp 20427 89
all 20428
imp 20429 89
imp 20430 89
imp 20424 20431
imp 20432 89
imp 804 20433
imp 1259 20434
all 20435
all 20436
imp 20437 20343
imp 20438 89
imp 20439 89
imp 20418 20440
imp 20441 89
spec 20403 5 3034
mp 20418 3034 3034
= 722 1017
imp 20445 89
all 20446
imp 20447 89
= 950 2567
imp 20449 89
all 20450
imp 20451 89
+ 2572 948
= 569 20453
imp 20454 89
all 20455
imp 20456 89
imp 20457 89
imp 20452 20458
imp 20459 89
imp 7967 20460
imp 20448 20461
* 256 569
s 20463
= 2921 20464
imp 20465 89
all 20466
imp 20467 89
* 1 20464
+ 20469 2919
= 576 20470
imp 20471 89
all 20472
imp 20473 89
imp 20474 89
imp 20468 20475
imp 20476 89
imp 585 20477
imp 1843 20478
all 20479
spec 20480 5 3034
spec 20462 1 20481
imp 9355 4491
imp 2552 20483
spec 4500 569 4501
spec 20484 846 20485
mp 1259 20486 3034
mp 17261 20487 17282
mp 1774 20482 20488
mp 804 20489 3034
intro 20490
intro 20491
gen 20492
gen 20493
mp 20437 3034 20494
mp 2693 20495 3034
intro 20496
mp 20439 20444 20497
intro 20498
mp 20442 20443 20499
intro 20500
mp 20405 20406 20501
intro 20502
mp 12562 3034 20503
* 1570 17
s 20505
= 1320 20506
imp 20507 89
all 20508
imp 20509 89
* 1 20506
+ 20511 1318
= 112 20512
imp 20513 89
all 20514
imp 20515 89
imp 20516 89
imp 20510 20517
imp 20518 89
= 619 20506
imp 20520 89
all 20521
imp 20522 89
+ 20511 127
= 112 20524
imp 20525 89
all 20526
imp 20527 89
imp 20528 89
imp 20523 20529
imp 20530 89
* 1008 112
s 20532
= 967 20533
imp 20534 89
all 20535
imp 20536 89
* 1 20533
+ 20538 252
= 127 20539
imp 20540 89
all 20541
imp 20542 89
imp 20543 89
imp 20537 20544
imp 20545 89
= 7 20533
imp 20547 89
all 20548
imp 20549 89
+ 20538 5
= 127 20551
imp 20552 89
all 20553
imp 20554 89
imp 20555 89
imp 20550 20556
imp 20557 89
imp 20558 8203
imp 20546 20559
* 1012 127
s 20561
= 169 20562
imp 20563 89
all 20564
imp 20565 89
* 1 20562
+ 20567 17
= 252 20568
imp 20569 89
all 20570
imp 20571 89
imp 20572 89
imp 20566 20573
imp 20574 89
= 7 20562
imp 20576 89
all 20577
imp 20578 89
+ 20567 5
= 252 20580
imp 20581 89
all 20582
imp 20583 89
imp 20584 89
imp 20579 20585
imp 20586 89
imp 20587 104
imp 20575 20588
all 20589
spec 7971 618 7985
spec 20590 112 20591
spec 20560 3996 20592
mp 20531 20593 3034
= 967 620
imp 20595 89
all 20596
imp 20597 89
= 2017 846
imp 20599 89
all 20600
imp 20601 89
= 817 20533
imp 20603 89
all 20604
imp 20605 89
+ 20538 815
= 127 20607
imp 20608 89
all 20609
imp 20610 89
imp 20611 89
imp 20606 20612
imp 20613 89
imp 6624 20614
imp 20602 20615
imp 1774 20434
all 20617
spec 20618 127 3034
spec 20616 1 20619
spec 92 618 3034
mp 20598 20620 20621
mp 2693 20622 3034
mp 20519 20594 20623
mp 20336 20504 20624
intro 20625
mp 20339 20366 20626
intro 20627
mp 20365 3034 20628
intro 20629
gen 20630
mp 20344 20358 20631
intro 20632
dne 20633
intro 20634
mp 1243 3034 3034
intro 20636
intro 20637
mp 1245 3034 20638
intro 20639
dne 20640
mp 1243 20635 20641
intro 20642
mp 853 3034 3034
intro 20644
intro 20645
mp 1245 3034 20646
intro 20647
dne 20648
mp 853 20643 20649
intro 20650
mp 1246 3034 3034
intro 20652
intro 20653
mp 1248 3034 20654
intro 20655
dne 20656
mp 1246 20651 20657
intro 20658
mp 1248 3034 20311
intro 20660
dne 20661
mp 232 20659 20662
intro 20663
mp 1249 20664 3034
mp 20342 3034 20665
intro 20666
gen 20667
mp 1251 3034 20668
intro 20669
dne 20670
mp 20335 3034 20671
intro 20672
gen 20673
mp 1254 3034 20674
intro 20675
dne 20676
intro 20677
gen 20678
gen 20679
gen 20680
mp 1317 20334 20681
intro 20682
mp 186 3034 19075
intro 20684
dne 20685
intro 20686
gen 20687
gen 20688
mp 1231 20683 20689
intro 20690
= 722 846
imp 20692 89
all 20693
imp 20694 89
imp 20695 1210
all 20696
all 20697
all 20698
imp 20699 89
imp 1089 20700
imp 20701 89
imp 20702 89
all 20703
imp 20704 89
imp 20705 89
all 20706
imp 20707 89
imp 1223 20708
all 20709
= 722 0
imp 20711 89
all 20712
imp 20713 89
imp 9158 963
all 20715
all 20716
imp 20717 11892
imp 20718 89
imp 20719 89
imp 232 20720
imp 20721 89
imp 20722 89
all 20723
imp 20724 89
imp 20725 89
all 20726
imp 20727 89
= 915 1523
imp 20729 89
imp 914 20730
imp 20731 89
imp 20732 89
all 20733
imp 20734 89
imp 550 20735
imp 20736 89
imp 910 20737
imp 20738 89
* 943 252
+ 17 20740
= 9209 20741
imp 20742 89
imp 9208 20743
imp 20744 89
imp 20745 89
all 20746
imp 20747 89
imp 9204 20748
imp 20749 89
imp 9200 20750
imp 20751 89
imp 20752 1054
imp 20753 89
imp 20754 89
imp 20739 20755
imp 20756 89
imp 20757 89
imp 20728 20758
imp 20759 89
imp 20760 89
all 20761
imp 20762 89
imp 20763 89
all 20764
imp 20765 89
imp 20766 89
all 20767
imp 20768 89
imp 1109 20769
imp 526 20770
imp 20714 20771
all 20772
all 20773
all 20774
imp 20775 89
imp 1348 20776
imp 20777 89
imp 20778 89
all 20779
imp 20780 89
imp 20781 89
all 20782
imp 20783 89
ind 1223
* 168 0
s 20786
= 7 20787
imp 20788 89
all 20789
imp 20790 89
* 1 20787
+ 20792 5
= 0 20793
imp 20794 89
all 20795
imp 20796 89
imp 20797 89
imp 20791 20798
imp 20799 89
imp 20800 251
imp 236 20801
all 20802
all 20803
imp 20804 89
imp 1348 20805
imp 20806 89
imp 20807 89
all 20808
imp 20809 89
imp 20810 89
all 20811
imp 20812 89
imp 740 20801
all 20814
all 20815
imp 20816 89
imp 736 20817
imp 20818 89
imp 20819 89
all 20820
imp 20821 89
imp 20822 89
all 20823
imp 20824 89
all 20825
= 0 749
imp 20827 89
all 20828
imp 20829 89
imp 20830 89
imp 746 20831
imp 20832 89
imp 20833 251
imp 740 20834
all 20835
all 20836
imp 20837 89
imp 736 20838
imp 20839 89
imp 20840 89
all 20841
imp 20842 89
imp 20843 89
all 20844
imp 20845 89
all 20846
all 20847
spec 772 0 3034
spec 20848 0 20849
spec 20826 0 20850
spec 20813 1 20851
imp 20714 1210
all 20853
all 20854
all 20855
imp 20856 89
imp 1089 20857
imp 20858 89
imp 20859 89
all 20860
imp 20861 89
imp 20862 89
all 20863
imp 20864 89
= 17 6757
imp 20866 89
all 20867
imp 20868 89
imp 20869 89
imp 6756 20870
imp 20871 89
imp 1109 2672
imp 526 20873
imp 20714 20874
all 20875
all 20876
all 20877
imp 20878 89
imp 20872 20879
imp 20880 89
imp 20881 89
all 20882
imp 20883 89
imp 20884 89
all 20885
imp 20886 89
= 112 1082
imp 20888 89
all 20889
imp 20890 89
imp 20891 89
imp 1081 20892
imp 20893 89
= 569 1102
imp 20895 89
all 20896
imp 20897 89
imp 20898 89
imp 1100 20899
imp 20900 89
imp 20901 1208
imp 20264 20902
imp 20714 20903
all 20904
all 20905
all 20906
imp 20907 89
imp 20894 20908
imp 20909 89
imp 20910 89
all 20911
imp 20912 89
spec 20885 5 3034
spec 20911 1 3034
= 722 112
imp 20916 89
all 20917
imp 20918 89
spec 181 17 3034
= 619 0
imp 20921 89
all 20922
imp 20923 89
imp 97 1923
imp 20924 20925
= 967 17
imp 20927 89
all 20928
imp 20929 89
imp 108 16579
imp 20930 20931
all 20932
spec 125 168 3034
spec 20933 0 20934
spec 20926 17 20935
mp 20714 20936 3034
mp 19496 20937 19498
mp 20919 20920 20938
intro 20939
dne 20940
intro 20941
intro 20942
intro 20943
gen 20944
gen 20945
gen 20946
mp 20775 20285 20947
intro 20948
mp 20778 20915 20949
intro 20950
mp 20913 20914 20951
intro 20952
intro 20953
mp 20804 3034 3034
intro 20955
intro 20956
mp 20806 3034 20957
intro 20958
dne 20959
mp 20804 20954 20960
intro 20961
mp 20806 3034 20287
intro 20963
dne 20964
mp 1348 20962 20965
intro 20966
mp 20807 20967 3034
mp 20887 3034 20968
intro 20969
gen 20970
mp 20809 3034 20971
intro 20972
dne 20973
mp 20865 3034 20974
intro 20975
gen 20976
mp 20812 20852 20977
intro 20978
dne 20979
mp 20784 20785 20980
= 722 1011
imp 20982 89
all 20983
imp 20984 89
imp 20985 20874
all 20986
all 20987
all 20988
imp 20989 89
imp 20872 20990
imp 20991 89
imp 20992 89
all 20993
imp 20994 89
imp 20995 89
all 20996
imp 20997 89
imp 1109 6871
imp 526 20999
imp 20448 21000
all 21001
all 21002
all 21003
imp 21004 89
imp 7014 21005
imp 21006 89
imp 21007 89
all 21008
imp 21009 89
imp 21010 89
all 21011
imp 21012 89
s 17608
= 7 21014
imp 21015 89
all 21016
imp 21017 89
* 1 21014
+ 21019 5
= 112 21020
imp 21021 89
all 21022
imp 21023 89
imp 21024 89
imp 21018 21025
imp 21026 89
imp 21027 89
all 21028
spec 391 17 20357
= 2195 219
imp 21031 89
all 21032
imp 21033 89
+ 224 576
= 17 21035
imp 21036 89
all 21037
imp 21038 89
imp 21039 89
imp 21034 21040
imp 21041 89
= 722 968
imp 21043 89
all 21044
imp 21045 89
imp 21046 7109
all 21047
all 21048
all 21049
imp 21050 89
imp 21042 21051
imp 21052 89
imp 21053 89
all 21054
imp 21055 89
imp 21056 89
all 21057
imp 21058 89
imp 20769 89
all 21060
imp 1208 89
all 21062
imp 21063 89
imp 1007 2658
imp 21065 89
imp 21066 89
imp 2619 21067
imp 21068 89
imp 21069 89
all 21070
imp 21071 89
imp 21072 89
all 21073
imp 21074 89
imp 21075 89
all 21076
imp 21077 89
imp 21078 89
all 21079
imp 21080 89
all 21081
spec 1076 569 3034
spec 21082 252 21083
spec 21064 1 21084
= 2456 219
imp 21086 89
all 21087
imp 21088 89
+ 224 747
= 17 21090
imp 21091 89
all 21092
imp 21093 89
imp 21094 89
imp 21089 21095
imp 21096 89
= 722 1524
imp 21098 89
all 21099
imp 21100 89
imp 21101 7328
all 21102
all 21103
all 21104
imp 21105 89
imp 21097 21106
imp 21107 89
imp 21108 89
all 21109
imp 21110 89
imp 21111 89
all 21112
imp 21113 89
imp 1843 757
all 21115
all 21116
imp 21117 89
imp 1903 21118
imp 21119 89
imp 21120 89
all 21121
imp 21122 89
imp 21123 89
all 21124
imp 789 251
imp 1528 21126
all 21127
all 21128
imp 21129 89
imp 16320 21130
imp 21131 89
imp 21132 89
all 21133
imp 21134 89
imp 21135 89
all 21136
imp 21137 89
* 168 780
s 21139
= 7 21140
imp 21141 89
all 21142
imp 21143 89
* 1 21140
+ 21145 5
= 1523 21146
imp 21147 89
all 21148
imp 21149 89
imp 21150 89
imp 21144 21151
imp 21152 89
imp 21153 251
imp 740 21154
all 21155
all 21156
imp 21157 89
imp 736 21158
imp 21159 89
imp 21160 89
all 21161
imp 21162 89
imp 21163 89
all 21164
imp 21165 89
all 21166
= 942 749
imp 21168 89
all 21169
imp 21170 89
imp 21171 89
imp 746 21172
imp 21173 89
imp 21174 251
imp 740 21175
all 21176
all 21177
imp 21178 89
imp 736 21179
imp 21180 89
imp 21181 89
all 21182
imp 21183 89
imp 21184 89
all 21185
imp 21186 89
all 21187
all 21188
spec 772 112 3034
spec 21189 17 21190
spec 21167 618 21191
spec 21138 1 21192
= 3348 219
imp 21194 89
all 21195
imp 21196 89
+ 224 780
= 17 21198
imp 21199 89
all 21200
imp 21201 89
imp 21202 89
imp 21197 21203
imp 21204 89
= 722 943
imp 21206 89
all 21207
imp 21208 89
imp 21209 7528
all 21210
all 21211
all 21212
imp 21213 89
imp 21205 21214
imp 21215 89
imp 21216 89
all 21217
imp 21218 89
imp 21219 89
all 21220
imp 21221 89
= 3365 219
imp 21223 89
all 21224
imp 21225 89
+ 224 1523
= 17 21227
imp 21228 89
all 21229
imp 21230 89
imp 21231 89
imp 21226 21232
imp 21233 89
= 722 1164
imp 21235 89
all 21236
imp 21237 89
= 915 2581
imp 21239 89
imp 914 21240
imp 21241 89
imp 21242 89
all 21243
imp 21244 89
imp 550 21245
imp 21246 89
imp 910 21247
imp 21248 89
imp 21249 7690
imp 21250 89
imp 21251 89
imp 7663 21252
imp 21253 89
imp 21254 89
all 21255
imp 21256 89
imp 21257 89
all 21258
imp 21259 89
imp 21260 89
all 21261
imp 21262 89
imp 1109 21263
imp 526 21264
imp 21238 21265
all 21266
all 21267
all 21268
imp 21269 89
imp 21234 21270
imp 21271 89
imp 21272 89
all 21273
imp 21274 89
imp 21275 89
all 21276
imp 21277 89
= 112 21198
imp 21279 89
all 21280
imp 21281 89
imp 21282 89
imp 21197 21283
imp 21284 89
imp 20901 7526
imp 20264 21286
imp 21209 21287
all 21288
all 21289
all 21290
imp 21291 89
imp 21285 21292
imp 21293 89
imp 21294 89
all 21295
imp 21296 89
spec 21276 5 3034
spec 21295 1 3034
s 4062
= 2456 21300
imp 21301 89
all 21302
imp 21303 89
* 1 21300
+ 21305 747
= 569 21306
imp 21307 89
all 21308
imp 21309 89
imp 21310 89
imp 21304 21311
imp 21312 89
s 13275
= 7 21314
imp 21315 89
all 21316
imp 21317 89
* 1 21314
+ 21319 5
= 576 21320
imp 21321 89
all 21322
imp 21323 89
imp 21324 89
imp 21318 21325
imp 21326 89
imp 21327 7874
imp 2985 21328
spec 21116 0 3034
spec 21329 576 21330
spec 293 569 3034
mp 2064 21331 21332
mp 21313 21333 3034
mp 21097 3034 21334
= 17 780
imp 21336 89
* 618 780
s 21338
= 7 21339
imp 21340 89
all 21341
imp 21342 89
* 1 21339
+ 21344 5
= 1523 21345
imp 21346 89
all 21347
imp 21348 89
imp 21349 89
imp 21343 21350
imp 21351 89
imp 21352 89
all 21353
* 168 1523
s 21355
= 7 21356
imp 21357 89
all 21358
imp 21359 89
* 1 21356
+ 21361 5
= 942 21362
imp 21363 89
all 21364
imp 21365 89
imp 21366 89
imp 21360 21367
imp 21368 89
imp 21369 89
all 21370
imp 21371 89
= 1163 244
imp 21373 89
all 21374
imp 21375 89
imp 21376 89
imp 242 21377
imp 21378 89
imp 21379 89
all 21380
imp 21381 89
all 21382
spec 393 747 3034
spec 21383 576 21384
spec 21372 17 21385
imp 7443 2934
all 21387
all 21388
imp 21389 7463
imp 21390 89
imp 21391 89
imp 232 21392
imp 21393 89
imp 21394 89
all 21395
imp 21396 89
imp 21397 89
all 21398
imp 21399 89
* 2582 569
+ 17 21401
= 7496 21402
imp 21403 89
imp 7495 21404
imp 21405 89
imp 21406 89
all 21407
imp 21408 89
imp 7491 21409
imp 21410 89
imp 7487 21411
imp 21412 89
imp 9275 8203
= 127 252
imp 6557 21415
imp 21416 89
imp 21414 21417
imp 21418 89
imp 21419 89
imp 21413 21420
imp 21421 89
imp 21422 89
imp 7485 21423
imp 21424 89
imp 21425 89
imp 21400 21426
imp 21427 89
imp 21428 89
all 21429
imp 21430 89
imp 21431 89
all 21432
imp 21433 89
imp 21434 89
all 21435
imp 21436 89
* 1570 1523
s 21438
= 7 21439
imp 21440 89
all 21441
imp 21442 89
* 1 21439
+ 21444 5
= 942 21445
imp 21446 89
all 21447
imp 21448 89
imp 21449 89
imp 21443 21450
imp 21451 89
imp 21452 89
all 21453
* 168 942
s 21455
= 7 21456
imp 21457 89
all 21458
imp 21459 89
* 1 21456
+ 21461 5
= 1163 21462
imp 21463 89
all 21464
imp 21465 89
imp 21466 89
imp 21460 21467
imp 21468 89
imp 21469 89
all 21470
imp 21471 89
= 1170 244
imp 21473 89
all 21474
imp 21475 89
imp 21476 89
imp 242 21477
imp 21478 89
imp 21479 89
all 21480
imp 21481 89
all 21482
spec 393 780 3034
spec 21483 747 21484
spec 21472 356 21485
imp 7632 3444
all 21487
all 21488
imp 21489 7652
imp 21490 89
imp 21491 89
imp 232 21492
imp 21493 89
imp 21494 89
all 21495
imp 21496 89
imp 21497 89
all 21498
imp 21499 89
* 6784 576
+ 17 21501
= 7674 21502
imp 21503 89
imp 7673 21504
imp 21505 89
imp 21506 89
all 21507
imp 21508 89
imp 7669 21509
imp 21510 89
imp 7665 21511
imp 21512 89
imp 9608 6564
= 252 569
imp 9303 21515
imp 21516 89
imp 21514 21517
imp 21518 89
imp 21519 89
imp 21513 21520
imp 21521 89
imp 21522 89
imp 21249 21523
imp 21524 89
imp 21525 89
imp 21500 21526
imp 21527 89
imp 21528 89
all 21529
imp 21530 89
imp 21531 89
all 21532
imp 21533 89
imp 21534 89
all 21535
imp 21536 89
= 5 112
v n23
s 21539
= 169 21540
imp 21541 89
all 21542
imp 21543 89
imp 21544 1275
all 21545
all 21546
* 9881 5
s 21548
= 967 21549
imp 21550 89
all 21551
imp 21552 89
* 1 21549
+ 21554 252
= 17 21555
imp 21556 89
all 21557
imp 21558 89
imp 21559 89
imp 21553 21560
imp 21561 89
imp 21562 89
imp 21547 21563
imp 21564 89
imp 21565 89
imp 232 21566
imp 21567 89
imp 21568 89
all 21569
imp 21570 89
imp 21571 89
all 21572
imp 21573 89
= 915 6783
imp 21575 89
imp 914 21576
imp 21577 89
imp 21578 89
all 21579
imp 21580 89
imp 550 21581
imp 21582 89
imp 910 21583
imp 21584 89
= 7247 0
imp 21586 191
= 289 7447
imp 21588 89
all 21589
imp 21590 89
= 7 7636
imp 21592 89
all 21593
imp 21594 89
+ 7448 1
* 7020 127
+ 17 21597
= 21596 21598
imp 21599 89
imp 21595 21600
imp 21601 89
imp 21602 89
all 21603
imp 21604 89
imp 21591 21605
imp 21606 89
imp 21587 21607
imp 21608 89
= 569 1
imp 914 21610
= 569 112
imp 692 21612
imp 21613 89
imp 21611 21614
imp 21615 89
imp 21616 89
imp 21609 21617
imp 21618 89
imp 21619 89
imp 21585 21620
imp 21621 89
imp 21622 89
imp 21574 21623
imp 21624 89
imp 21625 89
all 21626
imp 21627 89
imp 21628 89
all 21629
imp 21630 89
imp 21631 89
all 21632
imp 21633 89
imp 21544 2934
all 21635
all 21636
imp 21637 21563
imp 21638 89
imp 21639 89
imp 232 21640
imp 21641 89
imp 21642 89
all 21643
imp 21644 89
imp 21645 89
all 21646
imp 21647 89
* 7020 569
+ 17 21649
= 21596 21650
imp 21651 89
imp 21595 21652
imp 21653 89
imp 21654 89
all 21655
imp 21656 89
imp 21591 21657
imp 21658 89
imp 21587 21659
imp 21660 89
imp 9275 1042
= 112 252
imp 6557 21663
imp 21664 89
imp 21662 21665
imp 21666 89
imp 21667 89
imp 21661 21668
imp 21669 89
imp 21670 89
imp 21585 21671
imp 21672 89
imp 21673 89
imp 21648 21674
imp 21675 89
imp 21676 89
all 21677
imp 21678 89
imp 21679 89
all 21680
imp 21681 89
imp 21682 89
all 21683
imp 21684 89
* 620 1523
s 21686
= 169 21687
imp 21688 89
all 21689
imp 21690 89
* 1 21687
+ 21692 17
= 942 21693
imp 21694 89
all 21695
imp 21696 89
imp 21697 89
imp 21691 21698
imp 21699 89
= 967 1163
imp 21701 89
all 21702
imp 21703 89
= 2017 1170
imp 21705 89
all 21706
imp 21707 89
* 846 942
s 21709
= 722 21710
imp 21711 89
all 21712
imp 21713 89
* 1 21710
+ 21715 112
= 1163 21716
imp 21717 89
all 21718
imp 21719 89
imp 21720 89
imp 21714 21721
imp 21722 89
* 1008 942
s 21724
= 7 21725
imp 21726 89
all 21727
imp 21728 89
* 1 21725
+ 21730 5
= 1163 21731
imp 21732 89
all 21733
imp 21734 89
imp 21735 89
imp 21729 21736
imp 21737 89
imp 21738 21685
imp 21723 21739
imp 21708 21740
= 2195 1119
imp 21742 89
all 21743
imp 21744 89
* 1011 1163
s 21746
= 169 21747
imp 21748 89
all 21749
imp 21750 89
* 1 21747
+ 21752 17
= 1170 21753
imp 21754 89
all 21755
imp 21756 89
imp 21757 89
imp 21751 21758
imp 21759 89
* 1012 1163
s 21761
= 7 21762
imp 21763 89
all 21764
imp 21765 89
* 1 21762
+ 21767 5
= 1170 21768
imp 21769 89
all 21770
imp 21771 89
imp 21772 89
imp 21766 21773
imp 21774 89
v n24
s 21776
= 169 21777
imp 21778 89
all 21779
imp 21780 89
imp 21781 963
all 21782
all 21783
s 7628
* 21785 5
s 21786
= 967 21787
imp 21788 89
all 21789
imp 21790 89
* 1 21787
+ 21792 252
= 17 21793
imp 21794 89
all 21795
imp 21796 89
imp 21797 89
imp 21791 21798
imp 21799 89
imp 21800 89
imp 21784 21801
imp 21802 89
imp 21803 89
imp 232 21804
imp 21805 89
imp 21806 89
all 21807
imp 21808 89
imp 21809 89
all 21810
imp 21811 89
= 915 7019
imp 21813 89
imp 914 21814
imp 21815 89
imp 21816 89
all 21817
imp 21818 89
imp 550 21819
imp 21820 89
imp 910 21821
imp 21822 89
= 7447 0
imp 21824 191
= 289 7636
imp 21826 89
all 21827
imp 21828 89
= 7 9881
imp 21830 89
all 21831
imp 21832 89
+ 7637 1
* 7239 252
+ 17 21835
= 21834 21836
imp 21837 89
imp 21833 21838
imp 21839 89
imp 21840 89
all 21841
imp 21842 89
imp 21829 21843
imp 21844 89
imp 21825 21845
imp 21846 89
imp 21847 1054
imp 21848 89
imp 21849 89
imp 21823 21850
imp 21851 89
imp 21852 89
imp 21812 21853
imp 21854 89
imp 21855 89
all 21856
imp 21857 89
imp 21858 89
all 21859
imp 21860 89
imp 21861 89
all 21862
imp 21863 89
imp 21775 21864
imp 21760 21865
imp 21745 21866
all 21867
= 722 2590
imp 21869 89
all 21870
imp 21871 89
* 356 1170
s 21873
= 169 21874
imp 21875 89
all 21876
imp 21877 89
* 1 21874
+ 21879 17
= 1119 21880
imp 21881 89
all 21882
imp 21883 89
imp 21884 89
imp 21878 21885
imp 21886 89
* 1094 1170
s 21888
= 7 21889
imp 21890 89
all 21891
imp 21892 89
* 1 21889
+ 21894 5
= 1119 21895
imp 21896 89
all 21897
imp 21898 89
imp 21899 89
imp 21893 21900
imp 21901 89
v n25
s 21903
= 169 21904
imp 21905 89
all 21906
imp 21907 89
imp 21908 963
all 21909
all 21910
s 21540
* 21912 5
s 21913
= 967 21914
imp 21915 89
all 21916
imp 21917 89
* 1 21914
+ 21919 252
= 17 21920
imp 21921 89
all 21922
imp 21923 89
imp 21924 89
imp 21918 21925
imp 21926 89
imp 21927 89
imp 21911 21928
imp 21929 89
imp 21930 89
imp 232 21931
imp 21932 89
imp 21933 89
all 21934
imp 21935 89
imp 21936 89
all 21937
imp 21938 89
= 915 7238
imp 21940 89
imp 914 21941
imp 21942 89
imp 21943 89
all 21944
imp 21945 89
imp 550 21946
imp 21947 89
imp 910 21948
imp 21949 89
= 7636 0
imp 21951 191
= 289 9881
imp 21953 89
all 21954
imp 21955 89
= 7 21785
imp 21957 89
all 21958
imp 21959 89
+ 21548 1
* 7439 252
+ 17 21962
= 21961 21963
imp 21964 89
imp 21960 21965
imp 21966 89
imp 21967 89
all 21968
imp 21969 89
imp 21956 21970
imp 21971 89
imp 21952 21972
imp 21973 89
imp 21974 1054
imp 21975 89
imp 21976 89
imp 21950 21977
imp 21978 89
imp 21979 89
imp 21939 21980
imp 21981 89
imp 21982 89
all 21983
imp 21984 89
imp 21985 89
all 21986
imp 21987 89
imp 21988 89
all 21989
imp 21990 89
imp 21902 21991
imp 21887 21992
imp 21872 21993
all 21994
all 21995
spec 21996 127 3034
spec 21868 5 21997
spec 21741 1 21998
mp 21704 21999 3034
mp 21700 22000 3034
mp 21452 22001 3034
subst 21685 1 17 3034 22002
subst 21634 5 112 3034 22003
intro 22004
= 722 8799
imp 22006 89
all 22007
imp 22008 89
+ 8804 112
= 576 22010
imp 22011 89
all 22012
imp 22013 89
imp 22014 89
imp 22009 22015
imp 22016 89
* 1008 576
s 22018
= 169 22019
imp 22020 89
all 22021
imp 22022 89
* 1 22019
+ 22024 17
= 747 22025
imp 22026 89
all 22027
imp 22028 89
imp 22029 89
imp 22023 22030
imp 22031 89
= 7 22019
imp 22033 89
all 22034
imp 22035 89
+ 22024 5
= 747 22037
imp 22038 89
all 22039
imp 22040 89
imp 22041 89
imp 22036 22042
imp 22043 89
imp 22044 104
imp 22032 22045
* 1012 747
s 22047
= 169 22048
imp 22049 89
all 22050
imp 22051 89
* 1 22048
+ 22053 17
= 780 22054
imp 22055 89
all 22056
imp 22057 89
imp 22058 89
imp 22052 22059
imp 22060 89
= 7 22048
imp 22062 89
all 22063
imp 22064 89
+ 22053 5
= 780 22066
imp 22067 89
all 22068
imp 22069 89
imp 22070 89
imp 22065 22071
imp 22072 89
imp 22073 104
imp 22061 22074
all 22075
s 4373
= 169 22077
imp 22078 89
all 22079
imp 22080 89
* 1 22077
+ 22082 17
= 1523 22083
imp 22084 89
all 22085
imp 22086 89
imp 22087 89
imp 22081 22088
imp 22089 89
= 7 22077
imp 22091 89
all 22092
imp 22093 89
+ 22082 5
= 1523 22095
imp 22096 89
all 22097
imp 22098 89
imp 22099 89
imp 22094 22100
imp 22101 89
imp 22102 104
imp 22090 22103
all 22104
all 22105
= 942 519
imp 22107 89
all 22108
imp 22109 89
imp 22110 89
imp 517 22111
imp 22112 89
= 942 674
imp 22114 89
all 22115
imp 22116 89
imp 22117 89
imp 673 22118
imp 22119 89
imp 22120 104
imp 22113 22121
all 22122
all 22123
all 22124
spec 687 569 3034
spec 22125 252 22126
spec 22106 618 22127
spec 22076 1 22128
spec 22046 17 22129
= 4553 1164
imp 22131 89
all 22132
imp 22133 89
= 16391 1171
imp 22135 89
all 22136
imp 22137 89
imp 21738 22044
imp 22138 22139
* 168 1163
s 22141
= 7 22142
imp 22143 89
all 22144
imp 22145 89
* 1 22142
+ 22147 5
= 1170 22148
imp 22149 89
all 22150
imp 22151 89
imp 22152 89
imp 22146 22153
imp 22154 89
imp 22155 789
imp 2255 22156
all 22157
spec 22158 618 3034
spec 22140 1 22159
= 16391 6
imp 22161 89
all 22162
imp 22163 89
imp 2130 22164
spec 175 618 3034
spec 22165 942 22166
mp 21704 22167 3034
mp 22134 22160 22168
mp 21452 22169 3034
mp 8812 22130 22170
mp 22017 22171 3034
mp 1414 22005 22172
intro 22173
= 619 8784
imp 22175 89
all 22176
imp 22177 89
+ 8789 127
= 576 22179
imp 22180 89
all 22181
imp 22182 89
imp 22183 89
imp 22178 22184
imp 22185 89
s 12640
= 722 22187
imp 22188 89
all 22189
imp 22190 89
* 1 22187
+ 22192 112
= 747 22193
imp 22194 89
all 22195
imp 22196 89
imp 22197 89
imp 22191 22198
imp 22199 89
= 7 22187
imp 22201 89
all 22202
imp 22203 89
+ 22192 5
= 747 22205
imp 22206 89
all 22207
imp 22208 89
imp 22209 89
imp 22204 22210
imp 22211 89
imp 22212 1450
imp 22200 22213
* 1011 747
s 22215
= 169 22216
imp 22217 89
all 22218
imp 22219 89
* 1 22216
+ 22221 17
= 780 22222
imp 22223 89
all 22224
imp 22225 89
imp 22226 89
imp 22220 22227
imp 22228 89
= 7 22216
imp 22230 89
all 22231
imp 22232 89
+ 22221 5
= 780 22234
imp 22235 89
all 22236
imp 22237 89
imp 22238 89
imp 22233 22239
imp 22240 89
imp 22241 104
imp 22229 22242
all 22243
spec 22106 127 22127
spec 22244 5 22245
spec 22214 112 22246
= 967 1164
imp 22248 89
all 22249
imp 22250 89
= 2017 1171
imp 22252 89
all 22253
imp 22254 89
= 7 21710
imp 22256 89
all 22257
imp 22258 89
+ 21715 5
= 1163 22260
imp 22261 89
all 22262
imp 22263 89
imp 22264 89
imp 22259 22265
imp 22266 89
imp 22267 22212
imp 22255 22268
spec 22158 127 3034
spec 22269 5 22270
+ 1163 1
= 22272 1164
imp 22273 89
all 22274
imp 22275 89
+ 1170 1
= 22277 5
imp 22278 89
all 22279
imp 22280 89
imp 22281 2130
imp 21708 22282
imp 108 2199
imp 10576 22284
all 22285
spec 125 618 3034
spec 22286 942 22287
spec 22283 943 22288
mp 21704 22289 3034
spec 102 942 3034
mp 22276 22290 22291
mp 22251 22271 22292
mp 21700 22293 3034
mp 8797 22247 22294
mp 22186 22295 3034
mp 21538 22174 22296
mp 21537 3034 22297
intro 22298
gen 22299
mp 21454 21486 22300
intro 22301
dne 22302
mp 21437 3034 22303
intro 22304
gen 22305
mp 21354 21386 22306
intro 22307
dne 22308
intro 22309
imp 19606 1923
imp 692 22311
spec 210 17 3034
spec 22312 780 22313
imp 10777 692
spec 325 17 3034
spec 22315 780 22316
mp 21101 22317 3034
mp 12045 22314 22318
mp 21337 22319 3034
mp 7018 22310 22320
mp 7326 3034 22321
intro 22322
= 5 569
imp 7443 1275
all 22325
all 22326
imp 22327 7463
imp 22328 89
imp 22329 89
imp 232 22330
imp 22331 89
imp 22332 89
all 22333
imp 22334 89
imp 22335 89
all 22336
imp 22337 89
* 2582 127
+ 17 22339
= 7496 22340
imp 22341 89
imp 7495 22342
imp 22343 89
imp 22344 89
all 22345
imp 22346 89
imp 7491 22347
imp 22348 89
imp 7487 22349
imp 22350 89
imp 22351 8210
imp 22352 89
imp 22353 89
imp 7485 22354
imp 22355 89
imp 22356 89
imp 22338 22357
imp 22358 89
imp 22359 89
all 22360
imp 22361 89
imp 22362 89
all 22363
imp 22364 89
imp 22365 89
all 22366
imp 22367 89
subst 1414 5 569 3034 5956
imp 7443 5503
all 22370
all 22371
imp 22372 7463
imp 22373 89
imp 22374 89
imp 232 22375
imp 22376 89
imp 22377 89
all 22378
imp 22379 89
imp 22380 89
all 22381
imp 22382 89
* 2582 942
+ 17 22384
= 7496 22385
imp 22386 89
imp 7495 22387
imp 22388 89
imp 22389 89
all 22390
imp 22391 89
imp 7491 22392
imp 22393 89
imp 7487 22394
imp 22395 89
= 7 942
imp 22397 89
all 22398
imp 22399 89
imp 22400 1042
+ 942 1
= 22402 5
imp 22403 89
all 22404
imp 22405 89
= 112 1523
imp 22406 22407
imp 22408 89
imp 22401 22409
imp 22410 89
imp 22411 89
imp 22396 22412
imp 22413 89
imp 22414 89
imp 7485 22415
imp 22416 89
imp 22417 89
imp 22383 22418
imp 22419 89
imp 22420 89
all 22421
imp 22422 89
imp 22423 89
all 22424
imp 22425 89
imp 22426 89
all 22427
imp 22428 89
subst 5059 1 252 3034 5061
subst 22429 252 1 22430 3034
subst 22368 569 5 22369 22431
intro 22432
* 2166 127
s 22434
= 2017 22435
imp 22436 89
all 22437
imp 22438 89
* 1 22435
+ 22440 569
= 252 22441
imp 22442 89
all 22443
imp 22444 89
imp 22445 89
imp 22439 22446
imp 22447 89
= 7 22435
imp 22449 89
all 22450
imp 22451 89
+ 22440 5
= 252 22453
imp 22454 89
all 22455
imp 22456 89
imp 22457 89
imp 22452 22458
imp 22459 89
* 1160 252
s 22461
= 169 22462
imp 22463 89
all 22464
imp 22465 89
* 1 22462
+ 22467 17
= 569 22468
imp 22469 89
all 22470
imp 22471 89
imp 22472 89
imp 22466 22473
imp 22474 89
= 7 22462
imp 22476 89
all 22477
imp 22478 89
+ 22467 5
= 569 22480
imp 22481 89
all 22482
imp 22483 89
imp 22484 89
imp 22479 22485
imp 22486 89
imp 22487 104
imp 22475 22488
* 1165 569
s 22490
= 169 22491
imp 22492 89
all 22493
imp 22494 89
* 1 22491
+ 22496 17
= 576 22497
imp 22498 89
all 22499
imp 22500 89
imp 22501 89
imp 22495 22502
imp 22503 89
= 7 22491
imp 22505 89
all 22506
imp 22507 89
+ 22496 5
= 576 22509
imp 22510 89
all 22511
imp 22512 89
imp 22513 89
imp 22508 22514
imp 22515 89
imp 22516 104
imp 22504 22517
all 22518
= 7 8818
imp 22520 89
all 22521
imp 22522 89
+ 8823 5
= 747 22524
imp 22525 89
all 22526
imp 22527 89
imp 22528 89
imp 22523 22529
imp 22530 89
imp 22531 104
imp 8831 22532
all 22533
all 22534
= 780 519
imp 22536 89
all 22537
imp 22538 89
imp 22539 89
imp 517 22540
imp 22541 89
= 780 674
imp 22543 89
all 22544
imp 22545 89
imp 22546 89
imp 673 22547
imp 22548 89
imp 22549 104
imp 22542 22550
all 22551
all 22552
all 22553
spec 687 127 3034
spec 22554 112 22555
spec 22535 968 22556
spec 22519 1 22557
spec 22489 252 22558
s 6
* 22560 252
s 22561
= 169 22562
imp 22563 89
all 22564
imp 22565 89
* 1 22562
+ 22567 17
= 569 22568
imp 22569 89
all 22570
imp 22571 89
imp 22572 89
imp 22566 22573
imp 22574 89
subst 22575 17 780 3034 3034
mp 22460 22559 22576
mp 22448 22577 3034
mp 19420 22433 22578
intro 22579
* 1524 127
s 22581
= 2195 22582
imp 22583 89
all 22584
imp 22585 89
* 1 22582
+ 22587 576
= 252 22588
imp 22589 89
all 22590
imp 22591 89
imp 22592 89
imp 22586 22593
imp 22594 89
= 169 22582
imp 22596 89
all 22597
imp 22598 89
+ 22587 17
= 252 22600
imp 22601 89
all 22602
imp 22603 89
imp 22604 89
imp 22599 22605
imp 22606 89
s 20740
= 722 22608
imp 22609 89
all 22610
imp 22611 89
* 1 22608
+ 22613 112
= 569 22614
imp 22615 89
all 22616
imp 22617 89
imp 22618 89
imp 22612 22619
imp 22620 89
= 7 22608
imp 22622 89
all 22623
imp 22624 89
+ 22613 5
= 569 22626
imp 22627 89
all 22628
imp 22629 89
imp 22630 89
imp 22625 22631
imp 22632 89
imp 22633 1450
imp 22621 22634
* 1164 569
s 22636
= 169 22637
imp 22638 89
all 22639
imp 22640 89
* 1 22637
+ 22642 17
= 576 22643
imp 22644 89
all 22645
imp 22646 89
imp 22647 89
imp 22641 22648
imp 22649 89
= 7 22637
imp 22651 89
all 22652
imp 22653 89
+ 22642 5
= 576 22655
imp 22656 89
all 22657
imp 22658 89
imp 22659 89
imp 22654 22660
imp 22661 89
imp 22662 104
imp 22650 22663
all 22664
spec 22535 780 22556
spec 22665 5 22666
spec 22635 569 22667
s 19853
= 722 22669
imp 22670 89
all 22671
imp 22672 89
* 1 22669
+ 22674 112
= 569 22675
imp 22676 89
all 22677
imp 22678 89
imp 22679 89
imp 22673 22680
imp 22681 89
subst 22682 17 780 3034 3034
mp 22607 22668 22683
s 18493
= 2195 22685
imp 22686 89
all 22687
imp 22688 89
* 1 22685
+ 22690 576
= 780 22691
imp 22692 89
all 22693
imp 22694 89
imp 22695 89
imp 22689 22696
imp 22697 89
= 3365 1524
imp 22699 89
all 22700
imp 22701 89
= 7169 943
imp 22703 89
all 22704
imp 22705 89
s 18748
= 7 22707
imp 22708 89
all 22709
imp 22710 89
* 1 22707
+ 22712 5
= 1523 22713
imp 22714 89
all 22715
imp 22716 89
imp 22717 89
imp 22711 22718
imp 22719 89
imp 22720 22633
imp 22706 22721
imp 21369 585
imp 2885 22723
all 22724
spec 22725 780 3034
spec 22722 569 22726
spec 92 968 3034
mp 22702 22727 22728
mp 22698 22729 3034
mp 22595 22684 22730
mp 22324 22580 22731
mp 7326 3034 22732
intro 22733
mp 21337 22323 22734
intro 22735
dne 22736
intro 22737
intro 22738
intro 22739
gen 22740
gen 22741
gen 22742
mp 21105 21335 22743
intro 22744
mp 21108 21299 22745
intro 22746
mp 21297 21298 22747
intro 22748
intro 22749
mp 21117 3034 3034
intro 22751
intro 22752
mp 21119 3034 22753
intro 22754
dne 22755
mp 21117 22750 22756
intro 22757
mp 1903 3034 3034
intro 22759
intro 22760
mp 21119 3034 22761
intro 22762
dne 22763
mp 1903 22758 22764
intro 22765
mp 21120 22766 3034
mp 21278 3034 22767
intro 22768
gen 22769
mp 21122 3034 22770
intro 22771
dne 22772
mp 21222 3034 22773
intro 22774
gen 22775
mp 21125 21193 22776
intro 22777
dne 22778
mp 21114 3034 22779
intro 22780
gen 22781
mp 21061 21085 22782
intro 22783
dne 22784
mp 21059 3034 22785
intro 22786
gen 22787
mp 21029 21030 22788
intro 22789
dne 22790
intro 22791
mp 1214 3034 3034
intro 22793
intro 22794
mp 1216 3034 22795
intro 22796
dne 22797
mp 1214 22792 22798
intro 22799
mp 1089 3034 3034
intro 22801
intro 22802
mp 1216 3034 22803
intro 22804
dne 22805
mp 1089 22800 22806
intro 22807
mp 1217 22808 3034
mp 21013 3034 22809
intro 22810
gen 22811
mp 1219 3034 22812
intro 22813
dne 22814
mp 20998 3034 22815
intro 22816
gen 22817
mp 1222 3034 22818
intro 22819
dne 22820
intro 22821
gen 22822
mp 20710 20981 22823
gen 22824
gen 22825
gen 22826
mp 1227 20691 22827
intro 22828
imp 12470 1333
all 22830
all 22831
imp 22832 12488
imp 22833 89
imp 22834 89
imp 232 22835
imp 22836 89
imp 22837 89
all 22838
imp 22839 89
imp 22840 89
all 22841
imp 22842 89
imp 22843 89
all 22844
spec 892 1 3034
spec 891 168 22846
= 967 2889
imp 22848 89
all 22849
imp 22850 89
+ 2894 252
= 17 22852
imp 22853 89
all 22854
imp 22855 89
imp 22856 89
imp 22851 22857
imp 22858 89
imp 22859 89
imp 18226 22860
imp 22861 89
imp 22862 89
imp 232 22863
imp 22864 89
imp 22865 89
all 22866
imp 22867 89
imp 22868 89
all 22869
imp 22870 89
imp 18663 191
+ 1532 1
+ 17 18432
= 22873 22874
imp 22875 89
imp 18672 22876
imp 22877 89
imp 22878 89
all 22879
imp 22880 89
imp 18668 22881
imp 22882 89
imp 22872 22883
imp 22884 89
imp 22885 21668
imp 22886 89
imp 22887 89
imp 2979 22888
imp 22889 89
imp 22890 89
imp 22871 22891
imp 22892 89
imp 22893 89
all 22894
imp 22895 89
imp 22896 89
all 22897
imp 22898 89
imp 22899 89
all 22900
imp 22901 89
imp 22902 89
all 22903
imp 22904 89
imp 298 19985
imp 22906 89
imp 932 22907
imp 22908 89
imp 22909 89
all 22910
= 894 252
imp 22912 89
imp 480 22913
imp 22914 89
imp 22915 89
all 22916
imp 22917 89
imp 298 22918
imp 22919 89
imp 932 22920
imp 22921 89
imp 22922 89
all 22923
imp 22924 89
spec 940 17 3034
spec 22925 1 22926
= 967 4193
imp 22928 89
all 22929
imp 22930 89
+ 4198 252
= 17 22932
imp 22933 89
all 22934
imp 22935 89
imp 22936 89
imp 22931 22937
imp 22938 89
imp 22939 89
imp 18258 22940
imp 22941 89
imp 22942 89
imp 232 22943
imp 22944 89
imp 22945 89
all 22946
imp 22947 89
imp 22948 89
all 22949
imp 22950 89
= 915 747
imp 22952 89
imp 914 22953
imp 22954 89
imp 22955 89
all 22956
imp 22957 89
imp 550 22958
imp 22959 89
imp 910 22960
imp 22961 89
imp 18690 191
+ 17 18473
= 18709 22964
imp 22965 89
imp 18695 22966
imp 22967 89
imp 22968 89
all 22969
imp 22970 89
imp 18689 22971
imp 22972 89
imp 22963 22973
imp 22974 89
imp 9608 1042
= 112 569
imp 9303 22977
imp 22978 89
imp 22976 22979
imp 22980 89
imp 22981 89
imp 22975 22982
imp 22983 89
imp 22984 89
imp 22962 22985
imp 22986 89
imp 22987 89
imp 22951 22988
imp 22989 89
imp 22990 89
all 22991
imp 22992 89
imp 22993 89
all 22994
imp 22995 89
imp 22996 89
all 22997
imp 22998 89
imp 22999 89
all 23000
imp 23001 89
imp 1595 89
all 23003
= 894 18492
imp 23005 89
imp 480 23006
imp 23007 89
imp 23008 89
all 23009
imp 23010 89
imp 298 23011
imp 23012 89
imp 932 23013
imp 23014 89
imp 23015 89
all 23016
imp 23017 89
+ 1 17608
spec 940 23019 3034
spec 23018 857 23020
imp 18841 2273
imp 23022 89
imp 23023 89
imp 232 23024
imp 23025 89
imp 23026 89
all 23027
imp 23028 89
imp 23029 89
all 23030
imp 23031 89
+ 17 18493
= 2307 23033
imp 23034 89
imp 2305 23035
imp 23036 89
imp 23037 89
all 23038
imp 23039 89
imp 2301 23040
imp 23041 89
imp 2297 23042
imp 23043 89
imp 9678 1042
= 112 576
imp 9355 23046
imp 23047 89
imp 23045 23048
imp 23049 89
imp 23050 89
imp 23044 23051
imp 23052 89
imp 23053 89
imp 2295 23054
imp 23055 89
imp 23056 89
imp 23032 23057
imp 23058 89
imp 23059 89
all 23060
imp 23061 89
imp 23062 89
all 23063
imp 23064 89
imp 23065 89
all 23066
imp 23067 89
imp 23068 89
all 23069
imp 23070 89
imp 914 89
imp 9608 21610
imp 9303 18421
imp 23074 89
imp 23073 23075
imp 23076 89
imp 23077 89
imp 22975 23078
imp 23079 89
imp 23080 89
imp 22962 23081
imp 23082 89
imp 23083 89
imp 22951 23084
imp 23085 89
imp 23086 89
all 23087
imp 23088 89
imp 23089 89
all 23090
imp 23091 89
imp 23092 89
all 23093
imp 23094 89
spec 23069 112 3034
= 3924 576
imp 23097 89
imp 9275 23098
imp 23099 89
imp 23100 89
all 23101
imp 23102 89
imp 2009 23103
imp 23104 89
imp 9271 23105
imp 23106 89
imp 9275 6564
= 252 252
imp 6557 23109
imp 23110 89
imp 23108 23111
imp 23112 89
imp 23113 89
imp 22885 23114
imp 23115 89
imp 23116 89
imp 23107 23117
imp 23118 89
imp 23119 89
imp 18825 23120
imp 23121 89
imp 23122 89
all 23123
imp 23124 89
imp 23125 89
all 23126
imp 23127 89
spec 23093 17 3034
= 2017 971
imp 23130 89
all 23131
imp 23132 89
+ 976 569
= 17 23134
imp 23135 89
all 23136
imp 23137 89
imp 23138 89
imp 23133 23139
imp 23140 89
imp 23141 89
imp 966 23142
imp 23143 89
imp 23144 89
imp 232 23145
imp 23146 89
imp 23147 89
all 23148
imp 23149 89
imp 23150 89
all 23151
imp 23152 89
= 1024 18492
imp 23154 89
imp 1022 23155
imp 23156 89
imp 23157 89
all 23158
imp 23159 89
imp 1016 23160
imp 23161 89
imp 1010 23162
imp 23163 89
imp 1041 8203
imp 1048 8072
imp 23166 89
imp 23165 23167
imp 23168 89
imp 23169 89
imp 23164 23170
imp 23171 89
imp 23172 89
imp 2058 23173
imp 23174 89
imp 23175 89
imp 23153 23176
imp 23177 89
imp 23178 89
all 23179
imp 23180 89
spec 23126 5 3034
imp 914 1042
= 112 112
imp 692 23184
imp 23185 89
imp 23183 23186
imp 23187 89
imp 23188 89
imp 1595 23189
imp 23190 89
imp 23191 89
imp 1569 23192
imp 23193 89
imp 23194 89
imp 1558 23195
imp 23196 89
spec 23179 1 3034
mp 1558 3034 3034
mp 1569 3034 3034
mp 1595 3034 3034
dne 19723
intro 23202
mp 23183 3034 23203
intro 9108
mp 23185 23204 23205
intro 23206
mp 23188 23201 23207
intro 23208
mp 23191 23200 23209
intro 23210
mp 23194 23199 23211
intro 23212
mp 23197 23198 23213
intro 23214
mp 23181 23182 23215
intro 23216
mp 23128 23129 23217
intro 23218
mp 23095 23096 23219
intro 23220
mp 23071 3034 23221
intro 23222
spec 23069 1 3034
imp 9275 1450
= 17 252
imp 6557 23226
imp 23227 89
imp 23225 23228
imp 23229 89
imp 23230 89
imp 22885 23231
imp 23232 89
imp 23233 89
imp 23107 23234
imp 23235 89
imp 23236 89
imp 18825 23237
imp 23238 89
imp 23239 89
all 23240
imp 23241 89
imp 23242 89
all 23243
imp 23244 89
spec 22997 17 3034
imp 1041 104
imp 1048 19700
imp 23248 89
imp 23247 23249
imp 23250 89
imp 23251 89
imp 23164 23252
imp 23253 89
imp 23254 89
imp 2058 23255
imp 23256 89
imp 23257 89
imp 23153 23258
imp 23259 89
imp 23260 89
all 23261
imp 23262 89
spec 23243 5 3034
= 1 1
imp 914 23265
imp 692 1395
imp 23267 89
imp 23266 23268
imp 23269 89
imp 23270 89
imp 1595 23271
imp 23272 89
imp 23273 89
imp 1569 23274
imp 23275 89
imp 23276 89
imp 1558 23277
imp 23278 89
spec 23261 1 3034
intro 5061
mp 23266 3034 23281
spec 181 1 3034
imp 1048 186
imp 568 23284
imp 108 4491
imp 17094 23286
all 23287
spec 125 193 3034
spec 23288 112 23289
spec 23285 1 23290
mp 914 23291 3034
mp 692 23292 3034
mp 180 23283 23293
intro 23294
dne 23295
intro 23296
mp 23267 23282 23297
intro 23298
mp 23270 23201 23299
intro 23300
mp 23273 23200 23301
intro 23302
mp 23276 23199 23303
intro 23304
mp 23279 23280 23305
intro 23306
mp 23263 23264 23307
intro 23308
mp 23245 23246 23309
intro 23310
mp 22999 23224 23311
intro 23312
mp 23071 3034 23313
intro 23314
mp 23072 23223 23315
intro 23316
dne 23317
mp 23071 3034 23318
intro 23319
gen 23320
mp 23004 23021 23321
intro 23322
dne 23323
mp 23002 3034 23324
intro 23325
gen 23326
mp 22911 22927 23327
intro 23328
dne 23329
mp 22905 3034 23330
intro 23331
gen 23332
mp 22845 22847 23333
intro 23334
dne 23335
gen 23336
gen 23337
gen 23338
mp 1077 22829 23339
intro 23340
imp 908 191
imp 914 1509
imp 23343 89
imp 23344 89
all 23345
imp 23346 89
imp 550 23347
imp 23348 89
imp 23342 23349
imp 23350 89
imp 23351 89
all 23352
imp 23353 89
imp 18971 89
all 23355
imp 23356 89
spec 23355 5 3034
imp 919 19393
imp 1448 19419
all 23360
imp 18978 2979
all 23362
all 23363
spec 930 112 3034
spec 23364 17 23365
spec 23361 5 23366
spec 23359 1 23367
mp 898 23368 3034
mp 926 23358 23369
intro 23370
mp 23357 3034 23371
intro 23372
gen 23373
mp 900 3034 23374
intro 23375
dne 23376
mp 23354 3034 23377
intro 23378
gen 23379
mp 903 19992 23380
intro 23381
dne 23382
mp 939 3034 23383
intro 23384
= 0 0
imp 191 23386
+ 1647 1
= 23388 17
imp 23389 89
imp 436 23390
imp 23391 89
imp 23392 89
all 23393
imp 23394 89
imp 302 23395
imp 23396 89
imp 23387 23397
imp 23398 89
spec 937 0 3034
intro 6393
mp 23387 3034 23401
mp 23396 23402 20046
intro 23403
mp 23399 23400 23404
intro 23405
mp 939 3034 23406
intro 23407
mp 192 23385 23408
intro 23409
dne 23410
gen 23411
gen 23412
mp 941 23341 23413
intro 23414
mp 910 3034 20069
spec 920 1 3034
mp 898 23417 3034
intro 23418
intro 23419
mp 923 23416 23420
intro 23421
intro 23422
gen 23423
gen 23424
gen 23425
gen 23426
mp 931 23415 23427
intro 23428
spec 395 1 3034
mp 302 23430 3034
imp 23347 89
all 23432
imp 23433 89
imp 22918 89
all 23435
imp 23436 89
subst 1414 5 193 3034 5956
= 7 168
imp 23439 89
all 23440
imp 23441 89
+ 19803 5
= 23443 127
imp 23444 89
all 23445
imp 23446 89
imp 23447 89
imp 23442 23448
imp 23449 89
imp 23450 89
all 23451
spec 373 1 3034
spec 372 17 23453
= 7 618
imp 23455 89
all 23456
imp 23457 89
+ 1699 1
= 23459 252
imp 23460 89
imp 23458 23461
imp 23462 89
imp 23463 89
all 23464
imp 23465 89
imp 23466 89
all 23467
imp 23468 89
= 7 620
imp 23470 89
all 23471
imp 23472 89
+ 625 1
= 23474 569
imp 23475 89
imp 23473 23476
imp 23477 89
imp 23478 89
all 23479
imp 23480 89
imp 23481 89
all 23482
imp 23483 89
spec 23482 1 3034
imp 643 23445
imp 23486 89
spec 23464 5 3034
mp 643 3034 3034
mp 23444 23489 3034
intro 23490
mp 23487 23488 23491
intro 23492
mp 23466 23485 23493
intro 23494
mp 23484 3034 23495
intro 23496
gen 23497
mp 23446 3034 23498
intro 23499
dne 23500
intro 23501
mp 23447 3034 3034
intro 23503
intro 23504
mp 23449 3034 23505
intro 23506
dne 23507
mp 23447 23502 23508
intro 23509
mp 23442 3034 3034
intro 23511
intro 23512
mp 23449 3034 23513
intro 23514
dne 23515
mp 23442 23510 23516
intro 23517
mp 23450 23518 3034
mp 23469 3034 23519
intro 23520
gen 23521
mp 23452 23454 23522
intro 23523
dne 23524
subst 23437 193 5 23438 23525
mp 23434 3034 23526
intro 23527
gen 23528
mp 196 23431 23529
intro 23530
dne 23531
intro 23532
gen 23533
gen 23534
mp 907 23429 23535
intro 23536
imp 1255 89
all 23538
imp 23539 89
imp 891 23540
all 23541
imp 1360 89
all 23543
imp 23544 89
ind 891
spec 23543 51 3034
mp 287 23547 15967
intro 23548
mp 23545 23546 23549
imp 1831 89
all 23551
imp 23552 89
spec 23551 15141 3034
s 3709
+ 23555 1
= 23556 1779
imp 23557 89
all 23558
imp 23559 89
+ 1784 3709
= 17 23561
imp 23562 89
all 23563
imp 23564 89
imp 23565 89
imp 23560 23566
imp 23567 89
imp 23568 89
imp 1807 23569
imp 23570 89
imp 23571 89
imp 232 23572
imp 23573 89
imp 23574 89
all 23575
imp 23576 89
imp 23577 89
all 23578
imp 23579 89
imp 1305 23580
s 11679
+ 23582 1
= 23583 859
imp 23584 89
all 23585
imp 23586 89
+ 864 11679
= 17 23588
imp 23589 89
all 23590
imp 23591 89
imp 23592 89
imp 23587 23593
imp 23594 89
imp 23595 89
imp 5580 23596
imp 23597 89
imp 23598 89
imp 232 23599
imp 23600 89
imp 23601 89
all 23602
imp 23603 89
imp 23604 89
all 23605
imp 23606 89
imp 2729 23607
all 23608
spec 887 17 3034
spec 23609 5 23610
spec 23581 1 23611
mp 845 23612 3034
mp 884 23554 23613
intro 23614
mp 23553 3034 23615
intro 23616
gen 23617
mp 890 3034 23618
intro 23619
dne 23620
intro 23621
gen 23622
mp 23542 23550 23623
gen 23624
mp 893 23537 23625
intro 23626
s 13014
+ 23628 1
= 23629 1779
imp 23630 89
all 23631
imp 23632 89
+ 1784 13014
= 17 23634
imp 23635 89
all 23636
imp 23637 89
imp 23638 89
imp 23633 23639
imp 23640 89
imp 23641 89
imp 1807 23642
imp 23643 89
imp 23644 89
imp 232 23645
imp 23646 89
imp 23647 89
all 23648
imp 23649 89
imp 23650 89
all 23651
imp 23652 89
s 3525
+ 23654 1
= 23655 12474
imp 23656 89
all 23657
imp 23658 89
+ 12479 3525
= 17 23660
imp 23661 89
all 23662
imp 23663 89
imp 23664 89
imp 23659 23665
imp 23666 89
imp 23667 89
imp 12569 23668
imp 23669 89
imp 23670 89
imp 232 23671
imp 23672 89
imp 23673 89
all 23674
imp 23675 89
imp 23676 89
all 23677
imp 23678 89
imp 8102 251
imp 12470 23680
all 23681
all 23682
imp 23683 89
imp 23667 23684
imp 23685 89
imp 23686 89
all 23687
imp 23688 89
imp 23689 89
all 23690
imp 585 251
imp 1843 23692
all 23693
all 23694
imp 23695 89
imp 1903 23696
imp 23697 89
imp 23698 89
all 23699
imp 23700 89
imp 23701 89
all 23702
imp 23703 89
= 780 749
imp 23705 89
all 23706
imp 23707 89
imp 23708 89
imp 746 23709
imp 23710 89
imp 23711 251
imp 740 23712
all 23713
all 23714
imp 23715 89
imp 736 23716
imp 23717 89
imp 23718 89
all 23719
imp 23720 89
imp 23721 89
all 23722
imp 23723 89
all 23724
all 23725
spec 772 5 3034
spec 23726 1 23727
spec 770 356 23728
spec 23704 3961 23729
s 3534
+ 23731 1
= 23732 1847
imp 23733 89
all 23734
imp 23735 89
+ 1852 3534
= 17 23737
imp 23738 89
all 23739
imp 23740 89
imp 23741 89
imp 23736 23742
imp 23743 89
imp 23744 89
imp 12596 23745
imp 23746 89
imp 23747 89
imp 232 23748
imp 23749 89
imp 23750 89
all 23751
imp 23752 89
imp 23753 89
all 23754
imp 23755 89
imp 1528 3444
all 23757
all 23758
s 11261
+ 23760 1
= 23761 1533
imp 23762 89
all 23763
imp 23764 89
+ 1538 11261
= 17 23766
imp 23767 89
all 23768
imp 23769 89
imp 23770 89
imp 23765 23771
imp 23772 89
imp 23773 89
imp 23759 23774
imp 23775 89
imp 23776 89
imp 232 23777
imp 23778 89
imp 23779 89
all 23780
imp 23781 89
imp 23782 89
all 23783
imp 23784 89
= 112 225
imp 23786 89
all 23787
imp 23788 89
imp 23789 89
imp 223 23790
imp 23791 89
= 252 2926
imp 23793 89
all 23794
imp 23795 89
imp 23796 89
imp 2925 23797
imp 23798 89
imp 20351 23799
imp 1843 23800
all 23801
all 23802
= 112 23737
imp 23804 89
all 23805
imp 23806 89
imp 23807 89
imp 23736 23808
imp 23809 89
imp 23810 89
imp 23803 23811
imp 23812 89
imp 23813 89
imp 23792 23814
imp 23815 89
imp 23816 89
all 23817
imp 23818 89
spec 23783 5 3034
spec 23817 1 3034
= 217 7899
imp 23822 89
all 23823
imp 23824 89
+ 7904 51
= 127 23826
imp 23827 89
all 23828
imp 23829 89
imp 23830 89
imp 23825 23831
imp 23832 89
imp 7952 7874
imp 2064 23834
spec 23682 0 3034
spec 23835 51 23836
spec 293 252 3034
mp 4749 23837 23838
mp 23833 23839 3034
mp 232 3034 23840
= 5 576
imp 23842 89
* 256 252
s 23844
= 950 23845
imp 23846 89
all 23847
imp 23848 89
* 1 23845
+ 23850 948
= 569 23851
imp 23852 89
all 23853
imp 23854 89
imp 23855 89
imp 23849 23856
imp 23857 89
+ 256 1
= 23859 1017
imp 23860 89
all 23861
imp 23862 89
+ 1094 1
= 23864 968
imp 23865 89
all 23866
imp 23867 89
* 1094 569
s 23869
= 7 23870
imp 23871 89
all 23872
imp 23873 89
* 1 23870
+ 23875 5
= 576 23876
imp 23877 89
all 23878
imp 23879 89
imp 23880 89
imp 23874 23881
imp 23882 89
imp 23883 1109
imp 23868 23884
imp 756 8102
imp 1528 23886
all 23887
spec 23888 6 3034
spec 23885 3665 23889
= 23864 6
imp 23891 89
all 23892
imp 23893 89
imp 4491 23894
spec 175 6 3034
spec 23895 576 23896
mp 2780 23897 3034
mp 23863 23890 23898
s 11995
= 7 23900
imp 23901 89
all 23902
imp 23903 89
* 1 23900
+ 23905 5
= 576 23906
imp 23907 89
all 23908
imp 23909 89
imp 23910 89
imp 23904 23911
imp 23912 89
= 2921 23870
imp 23914 89
all 23915
imp 23916 89
+ 23875 2919
= 576 23918
imp 23919 89
all 23920
imp 23921 89
imp 23922 89
imp 23917 23923
imp 23924 89
imp 23913 23925
imp 6768 23926
* 256 576
s 23928
= 3431 23929
imp 23930 89
all 23931
imp 23932 89
* 1 23929
+ 23934 3429
= 747 23935
imp 23936 89
all 23937
imp 23938 89
imp 23939 89
imp 23933 23940
imp 23941 89
imp 756 23942
imp 4895 23943
all 23944
spec 23945 5 3034
spec 23927 1 23946
mp 2780 23947 3034
all 23888
imp 947 790
all 23950
all 23951
imp 681 23913
imp 21046 23953
imp 23952 23954
imp 21153 756
imp 2885 23956
all 23957
all 23958
imp 8102 756
imp 1528 23960
imp 23959 23961
all 23962
imp 21369 789
imp 568 23964
all 23965
all 23966
imp 585 789
imp 797 23968
imp 23967 23969
all 23970
all 23971
= 1523 578
imp 23973 89
all 23974
imp 23975 89
imp 23976 89
imp 575 23977
imp 23978 89
imp 21469 23979
imp 568 23980
all 23981
all 23982
= 747 700
imp 23984 89
all 23985
imp 23986 89
imp 23987 89
imp 698 23988
imp 23989 89
imp 23990 21153
imp 797 23991
imp 23983 23992
all 23993
all 23994
all 23995
imp 22155 585
imp 568 23997
all 23998
all 23999
imp 804 21369
imp 797 24001
imp 24000 24002
all 24003
all 24004
all 24005
all 24006
= 1119 782
imp 24008 89
all 24009
imp 24010 89
imp 24011 89
imp 779 24012
imp 24013 89
imp 24014 585
imp 568 24015
all 24016
all 24017
= 1163 578
imp 24019 89
all 24020
imp 24021 89
imp 24022 89
imp 575 24023
imp 24024 89
imp 804 24025
imp 797 24026
imp 24018 24027
all 24028
all 24029
all 24030
all 24031
all 24032
spec 813 252 3034
spec 24033 127 24034
spec 24007 112 24035
spec 23996 17 24036
spec 23972 1011 24037
spec 23963 5 24038
spec 23955 1 24039
mp 23949 24040 3034
mp 12470 24041 3034
mp 251 24042 3034
mp 8102 23948 24043
mp 23858 23899 24044
intro 24045
imp 1451 4491
imp 121 24047
spec 210 5 3034
spec 24048 576 24049
= 722 6
imp 24051 89
all 24052
imp 24053 89
imp 24054 121
spec 325 5 3034
spec 24055 576 24056
mp 12470 24057 3034
mp 6881 24050 24058
mp 23843 24059 3034
mp 2780 24046 24060
mp 962 3034 24061
intro 24062
* 17 1523
s 24064
+ 24065 1
* 22560 127
s 24067
= 24066 24068
imp 24069 89
all 24070
imp 24071 89
* 1 24068
+ 24073 24064
= 252 24074
imp 24075 89
all 24076
imp 24077 89
imp 24078 89
imp 24072 24079
imp 24080 89
subst 1414 5 576 3034 5956
s 18696
= 2921 24083
imp 24084 89
all 24085
imp 24086 89
* 1 24083
+ 24088 2919
= 252 24089
imp 24090 89
all 24091
imp 24092 89
imp 24093 89
imp 24087 24094
imp 24095 89
* 1017 112
s 24097
= 7 24098
imp 24099 89
all 24100
imp 24101 89
* 1 24098
+ 24103 5
= 127 24104
imp 24105 89
all 24106
imp 24107 89
imp 24108 89
imp 24102 24109
imp 24110 89
= 2195 24098
imp 24112 89
all 24113
imp 24114 89
+ 24103 576
= 127 24116
imp 24117 89
all 24118
imp 24119 89
imp 24120 89
imp 24115 24121
imp 24122 89
* 968 127
s 24124
= 2456 24125
imp 24126 89
all 24127
imp 24128 89
* 1 24125
+ 24130 747
= 252 24131
imp 24132 89
all 24133
imp 24134 89
imp 24135 89
imp 24129 24136
imp 24137 89
= 7 24125
imp 24139 89
all 24140
imp 24141 89
+ 24130 5
= 252 24143
imp 24144 89
all 24145
imp 24146 89
imp 24147 89
imp 24142 24148
imp 24149 89
imp 24150 18422
imp 24138 24151
s 2308
= 169 24153
imp 24154 89
all 24155
imp 24156 89
* 1 24153
+ 24158 17
= 569 24159
imp 24160 89
all 24161
imp 24162 89
imp 24163 89
imp 24157 24164
imp 24165 89
= 7 24153
imp 24167 89
all 24168
imp 24169 89
+ 24158 5
= 569 24171
imp 24172 89
all 24173
imp 24174 89
imp 24175 89
imp 24170 24176
imp 24177 89
imp 24178 104
imp 24166 24179
all 24180
= 169 23900
imp 24182 89
all 24183
imp 24184 89
+ 23905 17
= 576 24186
imp 24187 89
all 24188
imp 24189 89
imp 24190 89
imp 24185 24191
imp 24192 89
imp 23913 104
imp 24193 24194
all 24195
all 24196
= 747 519
imp 24198 89
all 24199
imp 24200 89
imp 24201 89
imp 517 24202
imp 24203 89
= 747 674
imp 24205 89
all 24206
imp 24207 89
imp 24208 89
imp 673 24209
imp 24210 89
imp 24211 104
imp 24204 24212
all 24213
all 24214
all 24215
spec 687 112 3034
spec 24216 17 24217
spec 24197 576 24218
spec 24181 569 24219
spec 24152 1 24220
s 3054
= 2195 24222
imp 24223 89
all 24224
imp 24225 89
* 1 24222
+ 24227 576
= 569 24228
imp 24229 89
all 24230
imp 24231 89
imp 24232 89
imp 24226 24233
imp 24234 89
= 2456 1017
imp 24236 89
all 24237
imp 24238 89
= 3348 968
imp 24240 89
all 24241
imp 24242 89
s 3210
= 7 24244
imp 24245 89
all 24246
imp 24247 89
* 1 24244
+ 24249 5
= 576 24250
imp 24251 89
all 24252
imp 24253 89
imp 24254 89
imp 24248 24255
imp 24256 89
imp 24257 24150
imp 24243 24258
spec 23888 576 3034
spec 24259 569 24260
spec 92 1011 3034
mp 24239 24261 24262
mp 24235 24263 3034
mp 24123 24221 24264
= 169 482
imp 24266 89
all 24267
imp 24268 89
* 1 482
+ 24270 17
= 252 24271
imp 24272 89
all 24273
imp 24274 89
imp 24275 89
imp 24269 24276
imp 24277 89
subst 24278 5 576 3034 3034
mp 24111 24265 24279
subst 24096 569 1 24280 3034
subst 24081 576 5 24082 24281
mp 962 3034 24282
intro 24283
mp 23843 24063 24284
intro 24285
dne 24286
intro 24287
intro 24288
gen 24289
gen 24290
mp 12569 3034 24291
mp 23667 24292 3034
intro 24293
mp 23670 23841 24294
intro 24295
mp 23673 23821 24296
intro 24297
mp 23819 23820 24298
intro 24299
intro 24300
mp 23683 3034 3034
intro 24302
intro 24303
mp 23685 3034 24304
intro 24305
dne 24306
mp 23683 24301 24307
intro 24308
mp 23667 3034 3034
intro 24310
intro 24311
mp 23685 3034 24312
intro 24313
dne 24314
mp 23667 24309 24315
intro 24316
mp 23686 24317 3034
mp 23785 3034 24318
intro 24319
gen 24320
mp 23688 3034 24321
intro 24322
dne 24323
mp 23756 3034 24324
intro 24325
gen 24326
mp 23691 23730 24327
intro 24328
dne 24329
intro 24330
mp 736 3034 3034
intro 24332
intro 24333
mp 835 3034 24334
intro 24335
dne 24336
mp 736 24331 24337
intro 24338
mp 833 3034 3034
intro 24340
intro 24341
mp 835 3034 24342
intro 24343
dne 24344
mp 833 24339 24345
intro 24346
mp 836 3034 3034
intro 24348
intro 24349
mp 838 3034 24350
intro 24351
dne 24352
mp 836 24347 24353
intro 24354
mp 838 3034 20311
intro 24356
dne 24357
mp 232 24355 24358
intro 24359
mp 839 24360 3034
mp 23679 3034 24361
intro 24362
gen 24363
mp 841 3034 24364
intro 24365
dne 24366
mp 23653 3034 24367
intro 24368
gen 24369
mp 844 3034 24370
intro 24371
dne 24372
intro 24373
gen 24374
gen 24375
gen 24376
mp 888 23627 24377
intro 24378
imp 22531 89
all 24380
imp 789 89
all 24382
imp 24383 89
= 1523 244
imp 24385 89
all 24386
imp 24387 89
imp 24388 89
imp 242 24389
imp 24390 89
imp 24391 89
all 24392
imp 24393 89
all 24394
spec 393 569 3034
spec 24395 252 24396
spec 24384 5 24397
* 618 747
s 24399
= 7 24400
imp 24401 89
all 24402
imp 24403 89
* 1 24400
+ 24405 5
= 780 24406
imp 24407 89
all 24408
imp 24409 89
imp 24410 89
imp 24404 24411
imp 24412 89
s 12691
= 169 24414
imp 24415 89
all 24416
imp 24417 89
* 1 24414
+ 24419 17
= 576 24420
imp 24421 89
all 24422
imp 24423 89
imp 24424 89
imp 24418 24425
imp 24426 89
= 7 24414
imp 24428 89
all 24429
imp 24430 89
+ 24419 5
= 576 24432
imp 24433 89
all 24434
imp 24435 89
imp 24436 89
imp 24431 24437
imp 24438 89
imp 24439 104
imp 24427 24440
s 12660
= 169 24442
imp 24443 89
all 24444
imp 24445 89
* 1 24442
+ 24447 17
= 747 24448
imp 24449 89
all 24450
imp 24451 89
imp 24452 89
imp 24446 24453
imp 24454 89
= 7 24442
imp 24456 89
all 24457
imp 24458 89
+ 24447 5
= 747 24460
imp 24461 89
all 24462
imp 24463 89
imp 24464 89
imp 24459 24465
imp 24466 89
imp 24467 104
imp 24455 24468
all 24469
s 4345
= 169 24471
imp 24472 89
all 24473
imp 24474 89
* 1 24471
+ 24476 17
= 780 24477
imp 24478 89
all 24479
imp 24480 89
imp 24481 89
imp 24475 24482
imp 24483 89
= 7 24471
imp 24485 89
all 24486
imp 24487 89
+ 24476 5
= 780 24489
imp 24490 89
all 24491
imp 24492 89
imp 24493 89
imp 24488 24494
imp 24495 89
imp 24496 104
imp 24484 24497
all 24498
all 24499
= 1523 519
imp 24501 89
all 24502
imp 24503 89
imp 24504 89
imp 517 24505
imp 24506 89
= 1523 674
imp 24508 89
all 24509
imp 24510 89
imp 24511 89
imp 673 24512
imp 24513 89
imp 24514 104
imp 24507 24515
all 24516
all 24517
all 24518
spec 687 252 3034
spec 24519 127 24520
spec 24500 17 24521
spec 24470 1 24522
spec 24441 5 24523
= 722 127
imp 24525 89
all 24526
imp 24527 89
= 619 252
imp 24529 89
all 24530
imp 24531 89
imp 24413 24439
imp 24532 24533
imp 740 23956
all 24535
spec 24536 17 3034
spec 24534 1 24537
mp 24528 24538 3034
mp 22531 24539 3034
mp 7967 24524 24540
mp 2565 24541 3034
subst 24413 1 5 24542 3034
mp 8831 3034 24543
intro 24544
gen 24545
mp 24381 24398 24546
intro 24547
dne 24548
intro 24549
intro 24550
intro 24551
gen 24552
gen 24553
gen 24554
gen 24555
gen 24556
gen 24557
gen 24558
mp 814 24379 24559
intro 24560
imp 421 341
imp 302 24562
all 24563
= 12066 5
imp 24565 89
all 24566
imp 24567 89
imp 24568 89
imp 24564 24569
imp 24570 89
imp 24571 89
imp 302 24572
imp 24573 89
imp 24574 89
all 24575
+ 569 112
+ 24577 1
= 24578 5
imp 24579 89
all 24580
imp 24581 89
imp 24582 89
imp 344 24583
imp 24584 89
imp 24585 89
imp 302 24586
imp 24587 89
imp 24588 89
all 24589
imp 24590 89
spec 354 113 3034
spec 24591 5 24592
imp 1259 21126
all 24594
all 24595
imp 24596 89
imp 1376 24597
imp 24598 89
imp 24599 89
all 24600
imp 24601 89
imp 24602 89
all 24603
imp 24604 89
imp 756 707
imp 740 24606
all 24607
all 24608
imp 24609 89
all 24610
imp 9507 341
imp 302 24612
all 24613
imp 789 707
imp 1259 24615
all 24616
all 24617
imp 24618 89
all 24619
imp 24620 89
imp 6557 24621
imp 24614 24622
imp 302 24623
imp 21153 707
imp 568 24625
all 24626
all 24627
imp 24628 89
all 24629
imp 24630 89
imp 9303 24631
imp 344 24632
imp 302 24633
all 24634
= 942 578
imp 24636 89
all 24637
imp 24638 89
imp 24639 89
imp 575 24640
imp 24641 89
imp 24642 707
imp 568 24643
all 24644
all 24645
imp 24646 89
all 24647
imp 24648 89
imp 9355 24649
imp 344 24650
imp 302 24651
all 24652
all 24653
spec 720 127 3034
spec 24654 112 24655
spec 24635 17 24656
spec 24624 1 24657
mp 302 24658 3034
mp 24564 24659 3034
= 1044 12065
imp 24661 89
all 24662
imp 24663 89
= 3933 24577
imp 24665 89
all 24666
imp 24667 89
imp 24582 6557
imp 24668 24669
= 4418 17
imp 24671 89
all 24672
imp 24673 89
imp 108 9303
imp 24674 24675
all 24676
spec 125 127 3034
spec 24677 6105 24678
spec 24670 1 24679
= 6105 6105
spec 24662 5 3034
refl 6105
law 24683
mp 24681 24682 24684
intro 24685
mp 24664 24680 24686
mp 24568 24687 3034
mp 1048 24660 24688
= 967 2785
imp 24690 89
all 24691
imp 24692 89
+ 2790 252
= 17 24694
imp 24695 89
all 24696
imp 24697 89
imp 24698 89
imp 24693 24699
imp 24700 89
imp 2780 21154
all 24702
all 24703
imp 24704 89
imp 24701 24705
imp 24706 89
imp 24707 89
all 24708
imp 24709 89
imp 24710 89
all 24711
imp 24712 89
s 17618
= 619 24714
imp 24715 89
all 24716
imp 24717 89
* 1 24714
+ 24719 127
= 5 24720
imp 24721 89
all 24722
imp 24723 89
imp 24724 89
imp 24718 24725
imp 24726 89
= 127 8095
imp 24728 89
all 24729
imp 24730 89
imp 24731 89
imp 8093 24732
imp 24733 89
= 112 8095
imp 24735 89
all 24736
imp 24737 89
imp 24738 89
imp 8093 24739
imp 24740 89
imp 24734 24741
imp 1259 24742
all 24743
all 24744
imp 24745 89
imp 24727 24746
imp 24747 89
imp 24748 89
all 24749
imp 9507 473
imp 302 24751
all 24752
imp 1634 554
imp 302 24754
all 24755
s 1583
= 169 24757
imp 24758 89
all 24759
imp 24760 89
* 1 24757
+ 24762 17
= 5 24763
imp 24764 89
all 24765
imp 24766 89
imp 24767 89
imp 24761 24768
imp 24769 89
= 252 578
imp 24771 89
all 24772
imp 24773 89
imp 24774 89
imp 575 24775
imp 24776 89
imp 24777 592
imp 2780 24778
all 24779
all 24780
imp 24781 89
imp 24770 24782
imp 24783 89
imp 24784 89
all 24785
imp 24786 89
imp 337 24787
imp 24756 24788
imp 550 24789
imp 337 425
imp 302 24791
all 24792
= 5 2558
imp 24794 89
all 24795
imp 24796 89
imp 24797 89
imp 2556 24798
imp 24799 89
= 569 749
imp 24801 89
all 24802
imp 24803 89
imp 24804 89
imp 746 24805
imp 24806 89
= 112 749
imp 24808 89
all 24809
imp 24810 89
imp 24811 89
imp 746 24812
imp 24813 89
imp 24807 24814
imp 568 24815
all 24816
all 24817
imp 24818 89
imp 24800 24819
imp 24820 89
imp 24821 89
all 24822
imp 24823 89
imp 421 24824
imp 24793 24825
imp 417 24826
all 24827
spec 608 1 3034
spec 607 5 24829
spec 24828 112 24830
spec 24790 17 24831
mp 298 24832 3034
mp 24753 24833 3034
= 24578 17
imp 24835 89
all 24836
imp 24837 89
= 113 24577
imp 24839 89
all 24840
imp 24841 89
+ 576 127
= 128 24843
imp 24844 89
all 24845
imp 24846 89
+ 24843 1
= 24848 5
imp 24849 89
all 24850
imp 24851 89
imp 24852 692
imp 24847 24853
spec 6375 12065 6376
spec 24854 5 24855
= 8317 12065
spec 24840 252 3034
spec 3782 252 3783
mp 24857 24858 24859
intro 24860
mp 24842 24856 24861
mp 24838 24862 3034
mp 117 24834 24863
= 2017 4832
imp 24865 89
all 24866
imp 24867 89
+ 4837 569
= 17 24869
imp 24870 89
all 24871
imp 24872 89
imp 24873 89
imp 24868 24874
imp 24875 89
imp 21369 251
imp 4827 24877
all 24878
all 24879
imp 24880 89
imp 24876 24881
imp 24882 89
imp 24883 89
all 24884
imp 24885 89
imp 24886 89
all 24887
imp 24888 89
spec 24887 1 3034
imp 789 24741
imp 1259 24891
all 24892
all 24893
imp 24894 89
imp 24727 24895
imp 24896 89
spec 24708 17 3034
mp 24727 3034 3034
= 252 23906
imp 24900 89
all 24901
imp 24902 89
imp 24903 89
imp 23904 24904
imp 24905 89
= 127 23906
imp 24907 89
all 24908
imp 24909 89
imp 24910 89
imp 23904 24911
imp 24912 89
imp 24906 24913
imp 2552 24914
= 252 749
imp 24916 89
all 24917
imp 24918 89
imp 24919 89
imp 746 24920
imp 24921 89
imp 24807 24922
imp 4827 24923
all 24924
spec 24925 5 3034
spec 24915 1 24926
mp 1259 24927 3034
imp 22102 24906
imp 2552 24929
imp 21369 24807
imp 4827 24931
all 24932
spec 24933 5 3034
spec 24930 1 24934
mp 1259 24935 3034
mp 789 24936 3034
mp 24734 24928 24937
intro 24938
intro 24939
gen 24940
gen 24941
mp 24894 24899 24942
intro 24943
mp 24897 24898 24944
intro 24945
mp 24710 24890 24946
intro 24947
intro 24948
mp 24745 3034 3034
intro 24950
intro 24951
mp 24747 3034 24952
intro 24953
dne 24954
mp 24745 24949 24955
intro 24956
intro 24899
intro 24958
mp 24747 3034 24959
intro 24960
dne 24961
mp 24727 24957 24962
intro 24963
mp 24748 24964 3034
mp 24889 3034 24965
intro 24966
gen 24967
mp 24750 24864 24968
intro 24969
dne 24970
mp 24713 3034 24971
intro 24972
gen 24973
mp 24611 24689 24974
intro 24975
dne 24976
intro 24977
mp 24568 3034 3034
intro 24979
intro 24980
mp 24570 3034 24981
intro 24982
dne 24983
mp 24568 24978 24984
intro 24985
mp 24564 3034 3034
intro 24987
intro 24988
mp 24570 3034 24989
intro 24990
dne 24991
mp 24564 24986 24992
intro 24993
mp 24571 3034 3034
intro 24995
intro 24996
mp 24573 3034 24997
intro 24998
dne 24999
mp 24571 24994 25000
intro 25001
mp 302 3034 3034
intro 25003
intro 25004
mp 24573 3034 25005
intro 25006
dne 25007
mp 302 25002 25008
intro 25009
mp 24574 25010 3034
mp 24605 3034 25011
intro 25012
gen 25013
mp 24576 24593 25014
intro 25015
dne 25016
gen 25017
gen 25018
gen 25019
gen 25020
mp 773 24561 25021
intro 25022
imp 756 24741
imp 19202 25024
all 25025
all 25026
imp 25027 89
all 25028
imp 25029 89
imp 337 25030
all 25031
= 25 17
imp 25033 89
all 25034
imp 25035 89
spec 25031 5 3034
spec 92 5 3034
mp 25036 25037 25038
intro 25039
= 169 618
imp 25041 89
all 25042
imp 25043 89
imp 25044 25024
all 25045
all 25046
imp 25047 89
all 25048
imp 25049 89
imp 480 25050
imp 25031 25051
all 25052
= 2 17
imp 25054 89
all 25055
imp 25056 89
imp 236 708
all 25058
all 25059
imp 25060 89
all 25061
imp 25062 89
imp 25057 25063
ind 25031
= 0 244
imp 25066 89
all 25067
imp 25068 89
imp 25069 89
imp 242 25070
imp 25071 89
imp 8102 25072
imp 236 25073
all 25074
all 25075
spec 25061 0 3034
= 169 17
imp 25078 89
all 25079
imp 25080 89
spec 181 5 3034
imp 97 4491
imp 20714 25083
spec 4500 0 4501
spec 25084 5 25085
mp 236 25086 3034
spec 97 5 3034
mp 25057 25087 25088
mp 25081 25082 25089
intro 25090
dne 25091
intro 25092
intro 25093
gen 25094
gen 25095
mp 25076 25077 25096
intro 25097
intro 25098
mp 25064 25065 25099
mp 337 3034 3034
imp 789 592
imp 16145 25102
all 25103
all 25104
imp 25105 89
all 25106
imp 25107 89
imp 23913 89
all 25109
imp 756 89
all 25111
imp 25112 89
= 780 244
imp 25114 89
all 25115
imp 25116 89
imp 25117 89
imp 242 25118
imp 25119 89
imp 25120 89
all 25121
imp 25122 89
all 25123
spec 393 252 3034
spec 25124 127 25125
spec 25113 5 25126
imp 21153 24814
imp 850 25128
all 25129
all 25130
imp 25131 89
all 25132
imp 25133 89
= 5 8753
imp 25135 89
all 25136
imp 25137 89
imp 25138 89
imp 8751 25139
imp 25140 89
imp 24922 24814
imp 740 25142
all 25143
all 25144
imp 25145 89
imp 25141 25146
imp 25147 89
imp 25148 89
all 25149
= 59 569
imp 25151 89
all 25152
imp 25153 89
imp 9507 25154
imp 302 25155
all 25156
= 5 8790
imp 25158 89
all 25159
imp 25160 89
imp 25161 89
imp 8788 25162
imp 25163 89
= 569 782
imp 25165 89
all 25166
imp 25167 89
imp 25168 89
imp 779 25169
imp 25170 89
= 112 782
imp 25172 89
all 25173
imp 25174 89
imp 25175 89
imp 779 25176
imp 25177 89
imp 25171 25178
imp 1259 25179
all 25180
all 25181
imp 25182 89
imp 25164 25183
imp 25184 89
imp 25185 89
all 25186
imp 25187 89
imp 9507 25188
imp 25157 25189
imp 2009 25190
= 59 576
imp 25192 89
all 25193
imp 25194 89
imp 337 25195
imp 302 25196
all 25197
= 5 8824
imp 25199 89
all 25200
imp 25201 89
imp 25202 89
imp 8822 25203
imp 25204 89
= 576 21146
imp 25206 89
all 25207
imp 25208 89
imp 25209 89
imp 21144 25210
imp 25211 89
= 112 21146
imp 25213 89
all 25214
imp 25215 89
imp 25216 89
imp 21144 25217
imp 25218 89
imp 25212 25219
imp 568 25220
all 25221
all 25222
imp 25223 89
imp 25205 25224
imp 25225 89
imp 25226 89
all 25227
imp 25228 89
imp 1634 25229
imp 25198 25230
imp 2881 25231
all 25232
= 747 578
imp 25234 89
all 25235
imp 25236 89
imp 25237 89
imp 575 25238
imp 25239 89
imp 25240 592
imp 568 25241
all 25242
all 25243
imp 25244 89
imp 564 25245
imp 25246 89
imp 25247 89
all 25248
imp 25249 89
imp 337 25250
imp 557 25251
imp 550 25252
all 25253
all 25254
spec 608 5 3034
spec 25255 112 25256
spec 25233 17 25257
spec 25191 1 25258
mp 417 25259 3034
imp 2240 25154
imp 302 25261
spec 25262 1 3034
mp 302 25263 3034
= 128 569
imp 25265 89
all 25266
imp 25267 89
= 25 252
imp 25269 89
all 25270
imp 25271 89
imp 1048 108
imp 25272 25273
spec 124 112 10339
spec 25274 252 25275
mp 421 25276 3034
mp 25268 25277 3034
mp 1634 25264 25278
intro 25279
intro 25280
gen 25281
mp 428 25260 25282
= 4418 127
imp 25284 89
all 25285
imp 25286 89
imp 9355 108
imp 6881 25288
spec 124 569 10339
spec 25289 112 25290
* 618 576
s 25292
= 7 25293
imp 25294 89
all 25295
imp 25296 89
* 1 25293
+ 25298 5
= 747 25299
imp 25300 89
all 25301
imp 25302 89
imp 25303 89
imp 25297 25304
imp 25305 89
imp 25306 2501
imp 789 6737
all 25308
imp 24391 6984
all 25310
all 25311
spec 613 569 3034
spec 25312 252 25313
spec 25309 17 25314
spec 25307 1 25315
mp 23913 25316 3034
mp 2240 25291 25317
mp 25287 25318 3034
mp 421 25283 25319
imp 21369 25178
imp 1774 25321
all 25322
all 25323
imp 25324 89
all 25325
imp 25326 89
spec 25325 1 3034
= 5 252
imp 25329 89
= 569 24489
imp 25331 89
all 25332
imp 25333 89
imp 25334 89
imp 24488 25335
imp 25336 89
= 127 24489
imp 25338 89
all 25339
imp 25340 89
imp 25341 89
imp 24488 25342
imp 25343 89
imp 25337 25344
imp 2396 25345
= 252 21146
imp 25347 89
all 25348
imp 25349 89
imp 25350 89
imp 21144 25351
imp 25352 89
imp 25212 25353
imp 2780 25354
all 25355
spec 25356 5 3034
spec 25346 1 25357
mp 740 25358 3034
* 356 1523
s 25360
= 7 25361
imp 25362 89
all 25363
imp 25364 89
* 1 25361
+ 25366 5
= 942 25367
imp 25368 89
all 25369
imp 25370 89
imp 25371 89
imp 25365 25372
imp 25373 89
imp 25374 25337
imp 2396 25375
imp 21469 25212
imp 2780 25377
all 25378
spec 25379 5 3034
spec 25376 1 25380
mp 740 25381 3034
mp 21153 25382 3034
mp 24922 25359 25383
intro 25384
spec 24048 252 24049
spec 24055 252 24056
mp 850 25387 3034
mp 2404 25386 25388
mp 25330 25389 3034
mp 740 25385 25390
mp 24814 3034 25391
intro 25392
* 6 747
s 25394
= 169 25395
imp 25396 89
all 25397
imp 25398 89
* 1 25395
+ 25400 17
= 127 25401
imp 25402 89
all 25403
imp 25404 89
imp 25405 89
imp 25399 25406
imp 25407 89
subst 1414 5 252 3034 5956
* 846 780
s 25410
= 7 25411
imp 25412 89
all 25413
imp 25414 89
* 1 25411
+ 25416 5
= 1523 25417
imp 25418 89
all 25419
imp 25420 89
imp 25421 89
imp 25415 25422
imp 25423 89
= 127 22234
imp 25425 89
all 25426
imp 25427 89
imp 25428 89
imp 22233 25429
imp 25430 89
= 619 25411
imp 25432 89
all 25433
imp 25434 89
+ 25416 127
= 1523 25436
imp 25437 89
all 25438
imp 25439 89
imp 25440 89
imp 25435 25441
imp 25442 89
* 1011 1523
s 25444
= 967 25445
imp 25446 89
all 25447
imp 25448 89
* 1 25445
+ 25450 252
= 942 25451
imp 25452 89
all 25453
imp 25454 89
imp 25455 89
imp 25449 25456
imp 25457 89
= 7 25445
imp 25459 89
all 25460
imp 25461 89
+ 25450 5
= 942 25463
imp 25464 89
all 25465
imp 25466 89
imp 25467 89
imp 25462 25468
imp 25469 89
imp 25470 8203
imp 25458 25471
* 1017 942
s 25473
= 169 25474
imp 25475 89
all 25476
imp 25477 89
* 1 25474
+ 25479 17
= 1163 25480
imp 25481 89
all 25482
imp 25483 89
imp 25484 89
imp 25478 25485
imp 25486 89
= 7 25474
imp 25488 89
all 25489
imp 25490 89
+ 25479 5
= 1163 25492
imp 25493 89
all 25494
imp 25495 89
imp 25496 89
imp 25491 25497
imp 25498 89
imp 25499 104
imp 25487 25500
all 25501
* 356 1163
s 25503
= 169 25504
imp 25505 89
all 25506
imp 25507 89
* 1 25504
+ 25509 17
= 1170 25510
imp 25511 89
all 25512
imp 25513 89
imp 25514 89
imp 25508 25515
imp 25516 89
= 7 25504
imp 25518 89
all 25519
imp 25520 89
+ 25509 5
= 1170 25522
imp 25523 89
all 25524
imp 25525 89
imp 25526 89
imp 25521 25527
imp 25528 89
imp 25529 104
imp 25517 25530
all 25531
all 25532
= 1119 519
imp 25534 89
all 25535
imp 25536 89
imp 25537 89
imp 517 25538
imp 25539 89
= 1119 674
imp 25541 89
all 25542
imp 25543 89
imp 25544 89
imp 673 25545
imp 25546 89
imp 25547 104
imp 25540 25548
all 25549
all 25550
all 25551
spec 687 780 3034
spec 25552 747 25553
spec 25533 252 25554
spec 25502 112 25555
spec 25472 1 25556
mp 25443 25557 3034
mp 25424 25558 3034
subst 25431 112 1 25559 3034
intro 25560
* 6 1523
s 25562
= 169 25563
imp 25564 89
all 25565
imp 25566 89
* 1 25563
+ 25568 17
= 942 25569
imp 25570 89
all 25571
imp 25572 89
imp 25573 89
imp 25567 25574
imp 25575 89
refl 252
law 25577
subst 19437 252 5 25409 25578
subst 25576 5 252 25579 3034
mp 25424 25561 25580
subst 25408 252 5 25409 25581
mp 24814 3034 25582
intro 25583
mp 25330 25393 25584
intro 25585
dne 25586
intro 25587
intro 25588
gen 25589
gen 25590
mp 25131 25328 25591
intro 25592
intro 25593
mp 25145 3034 3034
intro 25595
intro 25596
mp 25147 3034 25597
intro 25598
dne 25599
mp 25145 25594 25600
intro 25601
mp 25141 3034 3034
intro 25603
intro 25604
mp 25147 3034 25605
intro 25606
dne 25607
mp 25141 25602 25608
intro 25609
mp 25148 25610 3034
mp 25327 3034 25611
intro 25612
gen 25613
mp 25150 25320 25614
intro 25615
dne 25616
mp 25134 3034 25617
intro 25618
gen 25619
mp 25110 25127 25620
intro 25621
dne 25622
mp 25108 3034 25623
intro 25624
gen 25625
mp 25029 25101 25626
intro 25627
dne 25628
intro 25629
spec 10338 17 10340
mp 102 25631 10342
mp 480 25632 3034
mp 337 25630 25633
intro 25634
intro 25635
gen 25636
mp 25053 25100 25637
mp 25032 25040 25638
intro 25639
intro 25640
intro 25641
gen 25642
gen 25643
gen 25644
gen 25645
mp 721 25023 25646
intro 25647
+ 527 5
= 25649 252
imp 25650 89
all 25651
imp 25652 89
imp 25653 89
imp 673 25654
imp 25655 89
+ 527 17
= 25657 252
imp 25658 89
all 25659
imp 25660 89
imp 25661 89
imp 517 25662
imp 25663 89
= 722 8747
imp 25665 89
all 25666
imp 25667 89
* 8747 1
+ 25669 112
= 25670 569
imp 25671 89
all 25672
imp 25673 89
imp 25674 89
imp 25668 25675
imp 25676 89
+ 25669 5
= 25678 569
imp 25679 89
all 25680
imp 25681 89
imp 25682 89
imp 8887 25683
imp 25684 89
imp 25685 1450
imp 25677 25686
* 8784 1
+ 25688 17
= 25689 576
imp 25690 89
all 25691
imp 25692 89
imp 25693 89
imp 8788 25694
imp 25695 89
= 7 8784
imp 25697 89
all 25698
imp 25699 89
+ 25688 5
= 25701 576
imp 25702 89
all 25703
imp 25704 89
imp 25705 89
imp 25700 25706
imp 25707 89
imp 25708 104
imp 25696 25709
all 25710
= 644 747
imp 25712 89
all 25713
imp 25714 89
imp 25715 89
imp 643 25716
imp 25717 89
= 362 747
imp 25719 89
all 25720
imp 25721 89
imp 25722 89
imp 360 25723
imp 25724 89
imp 25725 104
imp 25718 25726
all 25727
all 25728
spec 663 127 3034
spec 25729 237 25730
spec 25711 5 25731
spec 25687 1 25732
imp 8895 25685
* 571 1
+ 25735 5
= 25736 576
imp 25737 89
all 25738
imp 25739 89
imp 25740 89
imp 575 25741
imp 25742 89
imp 585 25743
all 25744
= 747 244
imp 25746 89
all 25747
imp 25748 89
imp 25749 89
imp 242 25750
imp 25751 89
= 376 747
imp 25753 89
all 25754
imp 25755 89
imp 25756 89
imp 242 25757
imp 25758 89
imp 25752 25759
all 25760
all 25761
spec 668 127 3034
spec 25762 112 25763
spec 25745 17 25764
spec 25734 5 25765
mp 526 25766 3034
mp 25664 25733 25767
spec 25734 1 25765
mp 681 25769 3034
mp 25656 25768 25770
intro 25771
intro 25772
gen 25773
gen 25774
gen 25775
gen 25776
gen 25777
mp 688 25648 25778
intro 25779
mp 242 3034 3034
intro 25781
intro 25782
mp 250 3034 25783
intro 25784
dne 25785
mp 242 3034 25786
mp 248 3034 3034
intro 25788
intro 25789
mp 250 3034 25790
intro 25791
dne 25792
spec 25659 1 3034
* 485 5
+ 25795 17
= 25796 1
subst 19420 127 244 3034 8075
= 25796 42
= 527 518
spec 66 238 3034
spec 25800 1 25801
refl 376
law 25803
subst 25799 375 243 25802 25804
subst 25797 244 127 25798 25805
mp 377 25794 25806
intro 25807
mp 25661 3034 25808
intro 25809
gen 25810
mp 247 25793 25811
intro 25812
dne 25813
mp 380 25787 25814
intro 25815
intro 25816
gen 25817
gen 25818
gen 25819
gen 25820
mp 669 25780 25821
intro 25822
imp 630 89
all 25824
+ 625 17
= 626 25826
= 6533 3781
imp 25828 8205
spec 19898 17 19899
spec 25829 625 25830
+ 2679 127
= 25832 1
* 620 1
+ 25834 112
+ 2679 112
= 25835 25836
imp 337 1450
imp 121 25838
spec 214 5 3034
spec 25839 1 25840
= 619 846
imp 25842 89
all 25843
imp 25844 89
+ 1279 112
= 25846 569
+ 25834 127
= 25848 569
imp 25849 204
imp 25847 25850
imp 25845 25851
= 967 1011
imp 25853 89
all 25854
imp 25855 89
+ 2784 127
= 25857 576
* 846 1
+ 25859 252
= 25860 576
imp 25861 204
imp 25858 25862
imp 25856 25863
all 25864
= 2017 1017
imp 25866 89
all 25867
imp 25868 89
+ 4831 252
= 25870 747
* 1011 1
+ 25872 17
= 25873 747
imp 25874 204
imp 25871 25875
imp 25869 25876
all 25877
all 25878
= 619 968
imp 25880 89
all 25881
imp 25882 89
+ 2990 112
= 25884 780
* 1017 1
+ 25886 17
= 25887 780
imp 25888 204
imp 25885 25889
imp 25883 25890
all 25891
all 25892
all 25893
all 19829
spec 638 252 3034
spec 25895 127 25896
spec 25894 17 25897
spec 25879 112 25898
spec 25865 1 25899
spec 25852 5 25900
mp 10748 25901 3034
mp 630 25902 3034
mp 627 25903 3034
mp 108 25841 25904
= 967 846
imp 25906 89
all 25907
imp 25908 89
= 25832 569
= 25835 569
imp 25911 337
imp 25910 25912
imp 25909 25913
= 2017 1011
imp 25915 89
all 25916
imp 25917 89
+ 2784 252
= 25919 576
+ 25859 127
= 25921 576
imp 25922 204
imp 25920 25923
imp 25918 25924
all 25925
= 2195 1017
imp 25927 89
all 25928
imp 25929 89
+ 4831 569
= 25931 747
imp 25932 25875
imp 25930 25933
all 25934
all 25935
spec 25894 112 25897
spec 25936 17 25937
spec 25926 5 25938
spec 25914 1 25939
mp 624 25940 3034
mp 627 25941 3034
mp 630 25942 3034
mp 204 25905 25943
subst 1414 5 1 25944 5956
subst 5059 1 5 25945 5061
refl 25826
law 25947
subst 25837 5 1 25946 25948
= 1 25846
refl 629
law 25951
subst 25950 629 252 3034 25952
subst 21610 629 25826 25949 25953
subst 25833 252 25826 25954 3034
mp 25827 25831 25955
mp 20176 3034 25956
intro 25957
gen 25958
mp 25825 3034 25959
intro 25960
dne 25961
mp 37 3034 25962
intro 25963
gen 25964
mp 647 3034 25965
intro 25966
dne 25967
intro 25968
mp 655 3034 3034
intro 25970
intro 25971
mp 657 3034 25972
intro 25973
dne 25974
mp 655 25969 25975
intro 25976
mp 360 3034 3034
intro 25978
intro 25979
mp 657 3034 25980
intro 25981
dne 25982
mp 360 25977 25983
intro 25984
mp 658 25985 3034
intro 25986
mp 648 3034 3034
intro 25988
intro 25989
mp 650 3034 25990
intro 25991
dne 25992
mp 648 25987 25993
intro 25994
intro 23489
intro 25996
mp 650 3034 25997
intro 25998
dne 25999
mp 643 25995 26000
intro 26001
mp 651 26002 3034
intro 26003
intro 26004
gen 26005
gen 26006
gen 26007
gen 26008
mp 664 25823 26009
intro 26010
s 25832
+ 26012 1
= 26013 25832
imp 26014 89
all 26015
imp 26016 89
spec 181 626 3034
+ 25846 1
= 26019 25832
imp 26020 89
all 26021
imp 26022 89
= 26013 25846
imp 26024 89
all 26025
imp 26026 89
+ 6610 252
s 26028
+ 26029 1
+ 12746 127
= 26030 26031
imp 26032 89
all 26033
imp 26034 89
+ 26031 1
= 26036 5
imp 26037 89
all 26038
imp 26039 89
= 26030 5
imp 26041 89
all 26042
imp 26043 89
imp 26040 26044
imp 26035 26045
+ 3242 569
s 26047
+ 26048 1
= 26049 17
imp 26050 89
all 26051
imp 26052 89
= 26049 5
imp 26054 89
all 26055
imp 26056 89
imp 108 26057
imp 26053 26058
all 26059
s 626
spec 125 26061 3034
spec 26060 629 26062
spec 26046 626 26063
+ 2679 620
+ 26065 1
= 26066 25846
imp 26067 89
all 26068
imp 26069 89
= 26013 26065
imp 26071 89
all 26072
imp 26073 89
+ 6610 846
= 26030 26075
imp 26076 89
all 26077
imp 26078 89
+ 26075 1
= 26080 5
imp 26081 89
all 26082
imp 26083 89
imp 26084 26044
imp 26079 26085
+ 625 618
spec 26060 26087 26062
spec 26086 629 26088
+ 2679 618
+ 26090 1
= 26091 26065
imp 26092 89
all 26093
imp 26094 89
= 26013 26090
imp 26096 89
all 26097
imp 26098 89
+ 6610 620
= 26030 26100
imp 26101 89
all 26102
imp 26103 89
+ 26100 1
= 26105 5
imp 26106 89
all 26107
imp 26108 89
imp 26109 26044
imp 26104 26110
+ 625 356
spec 26060 26112 26062
spec 26111 26087 26113
= 26061 26112
= 26012 1
imp 26116 26044
spec 110 26061 3034
spec 26117 26112 26118
= 1 26090
addS 625 112
law 26121
refl 26112
law 26123
subst 26120 26112 26061 26122 26124
mp 26115 26119 26125
mp 26099 26114 26126
+ 2679 1
= 26128 2679
imp 26129 89
all 26130
imp 26131 89
+ 6610 1
= 26133 6610
imp 26134 89
all 26135
imp 26136 89
+ 6610 5
= 26105 26138
imp 26139 89
all 26140
imp 26141 89
imp 16579 26142
imp 26137 26143
+ 3242 1
= 26145 3242
imp 26146 89
all 26147
imp 26148 89
+ 3242 17
+ 26150 1
+ 3242 5
= 26151 26152
imp 26153 89
all 26154
imp 26155 89
imp 108 26156
imp 26149 26157
all 26158
= 3055 112
imp 26160 89
all 26161
imp 26162 89
+ 3054 17
+ 26164 1
= 26165 135
imp 26166 89
all 26167
imp 26168 89
imp 108 26169
imp 26163 26170
all 26171
all 26172
spec 144 625 3034
spec 26173 625 26174
spec 26159 356 26175
spec 26144 618 26176
spec 92 625 3034
mp 26132 26177 26178
mp 624 26179 3034
mp 26095 26127 26180
mp 26074 26089 26181
= 14203 25846
imp 26183 89
all 26184
imp 26185 89
= 26066 1279
imp 26187 89
all 26188
imp 26189 89
= 26080 12746
imp 26191 89
all 26192
imp 26193 89
imp 14222 26084
imp 26194 26195
+ 3242 1011
+ 26197 1
= 26198 17
imp 26199 89
all 26200
imp 26201 89
= 26198 5
imp 26203 89
all 26204
imp 26205 89
imp 108 26206
imp 26202 26207
all 26208
spec 125 26087 3034
spec 26209 628 26210
spec 26196 629 26211
* 620 168
+ 26213 1
= 26214 1279
imp 26215 89
all 26216
imp 26217 89
= 26066 26213
imp 26219 89
all 26220
imp 26221 89
* 846 356
= 26080 26223
imp 26224 89
all 26225
imp 26226 89
+ 26223 1
= 26228 5
imp 26229 89
all 26230
imp 26231 89
imp 26232 26084
imp 26227 26233
* 618 6
spec 26209 26235 26210
spec 26234 628 26236
= 26087 26235
= 26065 1
imp 26239 26084
spec 110 26087 3034
spec 26240 26235 26241
= 1 26213
mulS 618 5
law 26244
refl 26235
law 26246
subst 26243 26235 26087 26245 26247
mp 26238 26242 26248
mp 26222 26237 26249
= 26228 2784
imp 26251 89
all 26252
imp 26253 89
imp 4491 26254
imp 20602 26255
= 2195 1011
imp 26257 89
all 26258
imp 26259 89
= 2070 4831
imp 26261 89
all 26262
imp 26263 89
imp 108 26264
imp 26260 26265
all 26266
* 1017 17
+ 26268 1
= 26269 148
imp 26270 89
all 26271
imp 26272 89
imp 108 26273
imp 10580 26274
all 26275
all 26276
spec 157 618 3034
spec 26277 618 26278
spec 26267 6 26279
spec 26256 1 26280
mp 20598 26281 20621
mp 186 26282 3034
mp 26218 26250 26283
mp 26190 26212 26284
= 629 629
spec 26184 17 3034
mp 26286 26287 25952
intro 26288
mp 26186 26285 26289
mp 26070 26182 26290
mp 26027 26064 26291
= 629 626
= 25846 1
imp 26294 26040
spec 110 629 3034
spec 26295 626 26296
= 1 25832
refl 626
law 26299
subst 26298 626 252 3034 26300
subst 26294 252 626 26301 3034
mp 26293 26297 26302
mp 26023 26292 26303
mp 26017 26018 26304
intro 26305
mp 186 26306 19075
intro 26307
dne 26308
intro 26309
intro 26310
intro 26311
gen 26312
gen 26313
gen 26314
gen 26315
gen 26316
gen 26317
mp 639 26011 26318
intro 26319
imp 5059 89
spec 210 1 3034
spec 209 5 26322
imp 345 337
spec 206 5 3034
spec 26324 1 26325
mp 200 26326 3034
mp 204 26323 26327
subst 5059 1 5 3034 5061
mp 104 17948 26329
mp 108 3034 26330
intro 26331
mp 26321 26328 26332
intro 26333
gen 26334
gen 26335
mp 617 26320 26336
intro 26337
+ 5 243
= 26339 127
spec 25270 243 3034
* 5 485
+ 17 26342
= 26343 1
spec 3806 243 3807
subst 26344 244 127 25798 26345
mp 26340 26341 26346
intro 26347
mp 25272 3034 26348
intro 26349
gen 26350
mp 247 25793 26351
intro 26352
dne 26353
intro 26354
gen 26355
gen 26356
gen 26357
gen 26358
mp 614 26338 26359
intro 26360
* 22669 1
* 8747 17
s 26363
= 26362 26364
imp 26365 89
all 26366
imp 26367 89
imp 914 26368
all 26369
imp 26370 89
all 26371
imp 204 425
imp 302 26373
all 26374
* 6 569
s 26376
* 26377 1
* 23900 17
s 26379
= 26378 26380
imp 26381 89
all 26382
imp 26383 89
imp 480 26384
all 26385
imp 26386 89
all 26387
imp 26388 89
imp 26375 26389
imp 417 26390
spec 499 17 3034
spec 26391 5 26392
mp 550 26393 3034
mp 557 26394 3034
+ 8752 112
= 5 26396
imp 26397 89
all 26398
imp 26399 89
imp 26400 89
imp 25668 26401
imp 26402 89
imp 756 24814
imp 740 26404
all 26405
all 26406
imp 26407 89
imp 26403 26408
imp 26409 89
imp 26410 89
all 26411
imp 26412 89
s 25795
* 484 252
+ 26415 17
* 26414 26416
+ 252 26417
= 26418 519
imp 26419 89
all 26420
imp 26421 89
imp 26422 89
imp 517 26423
imp 26424 89
* 8784 112
s 26426
* 8783 576
+ 26428 127
* 26427 26429
+ 576 26430
= 26431 578
imp 26432 89
all 26433
imp 26434 89
imp 26435 89
imp 575 26436
imp 26437 89
imp 585 26438
imp 568 26439
all 26440
all 26441
imp 26442 89
imp 26425 26443
imp 26444 89
s 375
* 237 127
+ 26447 5
* 26446 26448
+ 127 26449
spec 26411 26450 3034
= 25 484
imp 26452 89
all 26453
imp 26454 89
imp 121 24054
spec 175 5 3034
spec 26456 237 26457
= 128 484
imp 26459 89
all 26460
imp 26461 89
spec 16568 237 16569
mp 1919 26463 3034
+ 4059 1
= 26465 484
imp 26466 89
all 26467
imp 26468 89
= 128 4059
imp 26470 89
all 26471
imp 26472 89
= 1044 4062
imp 26474 89
all 26475
imp 26476 89
+ 4062 1
= 26478 5
imp 26479 89
all 26480
imp 26481 89
imp 26482 1048
imp 26477 26483
spec 8067 7898 8068
spec 26484 237 26485
= 112 7898
spec 17980 7898 17981
= 1 4059
refl 7898
law 26490
subst 26489 7898 112 12453 26491
mp 26487 26488 26492
mp 26473 26486 26493
= 26478 625
imp 26495 89
all 26496
imp 26497 89
imp 1048 26498
imp 4620 26499
+ 2534 1
= 26501 1279
imp 26502 89
all 26503
imp 26504 89
imp 108 26505
imp 4711 26506
all 26507
= 26501 148
imp 26509 89
all 26510
imp 26511 89
imp 108 26512
imp 550 26513
all 26514
all 26515
spec 157 51 3034
spec 26516 168 26517
spec 26508 112 26518
spec 26500 112 26519
spec 293 17 3034
mp 4545 26520 26521
spec 92 112 3034
mp 3908 26522 26523
mp 26469 26494 26524
mp 26462 26464 26525
mp 26455 26458 26526
mp 517 3034 26527
* 1 26448
+ 26529 127
* 26530 238
+ 26531 5
= 26450 26532
spec 26420 26530 3034
s 527
* 26535 26416
+ 252 26536
* 1 26416
+ 26538 252
* 26539 485
+ 26540 17
= 26537 26541
s 25669
* 8746 569
+ 26544 5
* 26543 26545
+ 569 26546
* 1 26545
+ 26548 569
* 26549 8747
+ 26550 5
= 26547 26551
all 26552
s 25688
* 8783 17
+ 26555 5
* 26554 26556
+ 17 26557
* 1 26556
+ 26559 17
* 26560 8784
+ 26561 5
= 26558 26562
all 26563
all 26564
spec 512 237 3034
spec 26565 127 26566
spec 26553 5 26567
spec 26542 1 26568
mp 26533 26534 26569
intro 26570
mp 26422 26528 26571
intro 26572
mp 26425 3034 26573
= 25735 26430
imp 26575 89
all 26576
imp 26577 89
* 8818 1
= 26579 5
imp 26580 89
all 26581
imp 26582 89
= 4397 8824
imp 26584 89
all 26585
imp 26586 89
imp 26587 89
imp 8822 26588
imp 26589 89
imp 26583 26590
imp 8831 26591
+ 26544 112
* 26364 26593
= 169 24400
imp 26595 89
all 26596
imp 26597 89
+ 24405 17
= 780 26599
imp 26600 89
all 26601
imp 26602 89
imp 26603 89
imp 26598 26604
imp 26605 89
* 24400 1
= 26607 5
imp 26608 89
all 26609
imp 26610 89
= 4410 26599
imp 26612 89
all 26613
imp 26614 89
imp 26615 89
imp 26598 26616
imp 26617 89
imp 26611 26618
imp 26606 26619
all 26620
* 22077 1
= 26622 5
imp 26623 89
all 26624
imp 26625 89
= 12046 22083
imp 26627 89
all 26628
imp 26629 89
imp 26630 89
imp 22081 26631
imp 26632 89
imp 26626 26633
imp 22090 26634
all 26635
all 26636
= 12053 519
imp 26638 89
all 26639
imp 26640 89
imp 26641 89
imp 517 26642
imp 26643 89
imp 531 26644
imp 22113 26645
all 26646
all 26647
all 26648
spec 545 569 3034
spec 26649 252 26650
spec 26637 5 26651
spec 26621 1 26652
spec 26592 26594 26653
mp 585 26654 3034
= 25735 26427
imp 26656 89
all 26657
imp 26658 89
* 22187 127
s 26660
= 26579 26661
imp 26662 89
all 26663
imp 26664 89
* 26661 5
= 26579 26666
imp 26667 89
all 26668
imp 26669 89
imp 26665 26670
= 26607 17
imp 26672 89
all 26673
imp 26674 89
= 26607 69
imp 26676 89
all 26677
imp 26678 89
imp 26675 26679
all 26680
spec 322 22669 3034
spec 26681 26364 26682
spec 26671 26593 26683
* 6 576
s 26685
* 26686 1
= 26687 26661
imp 26688 89
all 26689
imp 26690 89
imp 9275 26691
spec 26692 5 3034
mp 568 26693 3034
mp 26659 26684 26694
mp 26578 26655 26695
intro 26696
intro 26697
gen 26698
gen 26699
mp 26442 26574 26700
intro 26701
mp 26445 26451 26702
intro 26703
mp 26413 3034 26704
intro 26705
gen 26706
mp 26372 26395 26707
intro 26708
dne 26709
intro 26710
intro 26711
intro 26712
gen 26713
gen 26714
gen 26715
gen 26716
mp 609 26361 26717
intro 26718
mp 517 3034 3034
intro 26720
intro 26721
mp 525 3034 26722
intro 26723
dne 26724
mp 517 3034 26725
mp 523 3034 3034
intro 26727
intro 26728
mp 525 3034 26729
intro 26730
dne 26731
= 4408 26396
imp 26733 89
all 26734
imp 26735 89
= 25669 17
imp 26737 89
all 26738
+ 576 112
= 26740 22179
imp 26741 89
all 26742
imp 26743 89
* 8 8747
+ 26745 112
= 4408 26746
spec 26742 8 3034
* 18 8784
+ 26749 127
= 3781 26750
* 5 8747
+ 26752 112
= 1 576
subst 26754 569 26753 3034 18427
* 17 8784
+ 26756 127
+ 26757 1
= 26758 26750
* 8784 5
= 1 26760
refl 25669
law 26762
subst 26761 25669 17 3034 26763
subst 1395 17 25669 26764 12657
+ 26757 26760
= 26766 1
* 5 12694
+ 253 112
+ 26768 26769
+ 5 26770
+ 3996 26771
+ 14784 26772
+ 1 26773
= 1 26750
= 26750 1
+ 26768 253
+ 5 26777
+ 3996 26778
+ 14784 26779
+ 1 26780
+ 26781 112
* 17 11260
+ 26783 11666
+ 17 26784
+ 1318 26785
+ 14786 26786
+ 5 26787
+ 26788 127
= 26789 1
+ 26780 112
+ 1 26791
+ 26787 127
+ 5 26793
= 26794 8
= 26793 1
+ 26779 112
+ 14784 26797
+ 26786 127
+ 14786 26799
+ 14786 1
= 26800 26801
= 26799 1
+ 26778 112
+ 3996 26804
+ 26785 127
+ 1318 26806
= 26807 17985
= 26806 1
+ 26777 112
+ 5 26810
+ 26784 127
+ 17 26812
= 26813 25
+ 26784 1
+ 11666 1
+ 26783 26816
= 26815 26817
* 112 11277
+ 26819 5
+ 26820 1
+ 26819 8
= 26821 26822
all 26823
spec 23 26768 3034
spec 26824 253 26825
spec 26818 112 26826
refl 26811
law 26828
subst 26814 26810 26770 26827 26829
+ 26785 1
+ 17 26815
= 26831 26832
spec 3638 26777 3639
spec 26833 112 26834
subst 26809 26811 26771 26830 26835
refl 26805
law 26837
subst 26808 26804 26771 26836 26838
+ 26786 1
+ 1318 26831
= 26840 26841
+ 3702 5
+ 26843 1
+ 3702 8
= 26844 26845
all 26846
spec 23 3996 3034
spec 26847 26778 26848
spec 26842 112 26849
subst 26803 26805 26772 26839 26850
refl 26798
law 26852
subst 26802 26797 26772 26851 26853
+ 26787 1
+ 14786 26840
= 26855 26856
+ 14956 1
+ 14955 8
= 26858 26859
all 26860
spec 23 14784 3034
spec 26861 26779 26862
spec 26857 112 26863
subst 26796 26798 26773 26854 26864
refl 26792
law 26866
subst 26795 26791 26773 26865 26867
+ 26788 1
+ 5 26855
= 26869 26870
spec 23 1 3034
spec 22 26780 26872
spec 26871 112 26873
subst 26790 26792 26774 26868 26874
= 26750 6533
= 26749 1
+ 51 14457
* 13 26878
+ 51 11419
* 2505 26880
= 26881 1
+ 14784 3996
+ 1 26883
+ 26884 26778
+ 14786 1318
+ 5 26886
+ 26887 26785
= 26888 1
+ 26883 26778
+ 1 26890
+ 26886 26785
+ 5 26892
= 26893 8
+ 26886 1
+ 14786 17985
= 26895 26896
spec 26861 3996 26862
spec 26897 26778 26898
refl 26891
law 26900
subst 26894 26890 26780 26899 26901
+ 26887 1
+ 5 26895
= 26903 26904
spec 22 26883 26872
spec 26905 26778 26906
subst 26889 26891 26781 26902 26907
* 1 26878
* 5 26878
+ 26909 26910
* 5 26880
* 17 26880
+ 26912 26913
= 26914 1
+ 26884 26910
+ 26887 26913
= 26917 26903
= 26913 1
* 5 14457
+ 1680 26920
* 17 11419
+ 3553 26922
= 26923 1
+ 5 26920
+ 17 26922
= 26926 25
* 17 18283
+ 26783 70
= 26928 26929
spec 15390 12694 15391
spec 26930 252 26931
refl 26925
law 26933
subst 26927 26920 26777 26932 26934
+ 1 26922
= 26923 26936
refl 26921
law 26938
subst 26937 1680 5 5745 26939
subst 26924 26925 26778 26935 26940
* 17 289
+ 3553 70
= 26942 26943
spec 15390 51 15391
spec 26944 14457 26945
subst 26919 26921 26778 26941 26946
refl 26916
law 26948
subst 26918 26910 26778 26947 26949
+ 1 26913
= 26914 26951
= 26912 1
* 1 14457
+ 52 26954
* 5 11419
+ 1680 26956
= 26957 1
+ 1 26954
+ 5 26956
= 26960 8
* 5 18283
+ 14786 59
= 26962 26963
spec 73 12694 15403
spec 26964 252 26965
refl 26959
law 26967
subst 26961 26954 26883 26966 26968
+ 1 26956
= 26957 26970
spec 53 1 3034
refl 26955
law 26973
subst 26971 52 1 26972 26974
subst 26958 26959 26884 26969 26975
* 5 289
+ 1680 59
= 26977 26978
spec 73 51 15403
spec 26979 14457 26980
subst 26953 26955 26884 26976 26981
refl 26911
law 26983
subst 26952 26909 26884 26982 26984
subst 26915 26916 26885 26950 26985
spec 15412 26878 15413
subst 26882 26911 26885 26986 26987
subst 26882 26885 26781 26908 26988
* 13 8747
* 2505 8784
= 26991 15410
= 8784 1
+ 14457 51
+ 11419 51
= 26995 1
+ 12694 10058
+ 11260 289
+ 51 18283
= 26998 26999
+ 11277 8
+ 5 11278
= 27001 27002
all 27003
spec 34 12694 3034
spec 27004 51 27005
spec 27000 252 27006
+ 12694 6095
+ 11260 10070
= 27009 18283
refl 27008
law 27011
subst 27010 6095 10058 10069 27012
+ 11419 1
+ 11260 3933
= 27014 27015
+ 14523 1
= 27017 27001
all 27018
spec 23 12694 3034
spec 27019 252 27020
spec 27016 51 27021
subst 26996 27008 26997 27013 27022
subst 26996 26997 26878 27007 27023
s 14457
= 1 26995
+ 14457 0
s 27027
+ 11419 0
s 27029
= 27030 193
add0 14457
law 27032
refl 27028
law 27034
subst 27031 27027 14457 27033 27035
addS 14457 0
law 27037
subst 26996 27028 27025 27036 27038
refl 26994
law 27040
subst 27026 26994 27025 27039 27041
= 8784 193
refl 8747
law 27044
subst 27043 8746 14457 14554 27045
subst 26993 27025 26994 27042 27046
subst 26993 26994 26878 27024 27047
refl 26990
law 27049
subst 26992 8747 26878 27048 27050
= 26749 8789
refl 26745
law 27053
subst 27052 8 13 15420 27054
subst 26877 26990 26879 27051 27055
subst 26877 26879 26781 26989 27056
refl 26746
law 27058
subst 26876 26745 26781 27057 27059
subst 26776 26782 26774 26875 27060
subst 26775 26746 26774 27061 27059
+ 26771 26884
+ 11666 127
+ 26783 27064
+ 17 27065
+ 27066 26887
= 27067 1
+ 3996 26770
+ 14784 27069
+ 1 27070
+ 5 27071
+ 1318 27065
+ 14786 27073
+ 5 27074
+ 17 27075
= 27076 1
+ 5 27070
+ 1 27078
+ 17 27074
+ 5 27080
= 27081 8
= 27080 1
+ 5 27069
+ 14784 27084
+ 17 27073
+ 14786 27086
= 27087 26801
+ 17 17985
+ 1318 25
= 27089 27090
spec 3617 3996 3618
spec 27091 26770 27092
refl 27085
law 27094
subst 27088 27084 26772 27093 27095
+ 17 26801
+ 14786 25
= 27097 27098
spec 3617 14784 3618
spec 27099 27069 27100
subst 27083 27085 26773 27096 27101
refl 27079
law 27103
subst 27082 27078 26773 27102 27104
spec 3617 1 3618
spec 32 27070 27106
subst 27077 27079 26774 27105 27107
+ 26770 26884
+ 5 27109
+ 27065 26887
+ 17 27111
= 27112 25
= 27111 1
+ 3996 26769
+ 14784 27115
+ 1 27116
+ 26768 27117
+ 1318 27064
+ 14786 27119
+ 5 27120
+ 26783 27121
= 27122 1
+ 26768 27116
+ 1 27124
+ 26783 27120
+ 5 27126
= 27127 8
= 27126 1
+ 26768 27115
+ 14784 27130
+ 26783 27119
+ 14786 27132
= 27133 26801
+ 26783 17985
+ 26783 1
+ 1318 27136
= 27135 27137
+ 26819 1
+ 5 27139
= 26822 27140
all 27141
spec 34 26768 3034
spec 27142 3996 27143
spec 27138 26769 27144
refl 27131
law 27146
subst 27134 27130 27069 27145 27147
+ 26783 26801
+ 14786 27136
= 27149 27150
spec 27142 14784 27143
spec 27151 27115 27152
subst 27129 27131 27070 27148 27153
refl 27125
law 27155
subst 27128 27124 27070 27154 27156
+ 26783 8
+ 5 27136
= 27158 27159
spec 27142 1 27143
spec 27160 27116 27161
subst 27123 27125 27071 27157 27162
+ 26769 26884
+ 26768 27164
+ 27064 26887
+ 26783 27166
= 27167 27136
= 27166 1
+ 3996 112
+ 14784 27170
+ 1 27171
+ 253 27172
+ 1318 127
+ 14786 27174
+ 5 27175
+ 11666 27176
= 27177 1
+ 253 27171
+ 1 27179
+ 11666 27175
+ 5 27181
= 27182 8
= 27181 1
+ 253 27170
+ 14784 27185
+ 11666 27174
+ 14786 27187
= 27188 26801
+ 11666 17985
+ 1318 26816
= 27190 27191
+ 11679 8
+ 5 11682
= 27193 27194
all 27195
spec 34 253 3034
spec 27196 3996 27197
spec 27192 112 27198
refl 27186
law 27200
subst 27189 27185 27115 27199 27201
+ 11666 26801
+ 14786 26816
= 27203 27204
spec 27196 14784 27197
spec 27205 27170 27206
subst 27184 27186 27116 27202 27207
refl 27180
law 27209
subst 27183 27179 27116 27208 27210
+ 11666 8
+ 5 26816
= 27212 27213
spec 27196 1 27197
spec 27214 27171 27215
subst 27178 27180 27117 27211 27216
+ 112 26884
+ 253 27218
+ 127 26887
+ 11666 27220
= 27221 26816
= 27220 1
+ 112 26883
+ 1 27224
+ 127 26886
+ 5 27226
= 27227 8
= 27226 1
+ 112 3996
+ 14784 27230
+ 127 1318
+ 14786 27232
= 27233 26801
spec 17847 3996 17848
refl 27231
law 27236
subst 27234 27230 27170 27235 27237
+ 127 26801
+ 14786 128
= 27239 27240
+ 252 8
+ 5 1044
= 27242 27243
all 27244
spec 34 112 3034
spec 27245 14784 27246
spec 27241 3996 27247
subst 27229 27231 27171 27238 27248
refl 27225
law 27250
subst 27228 27224 27171 27249 27251
spec 27245 1 27246
spec 3548 26883 27253
subst 27223 27225 27172 27252 27254
refl 27219
law 27256
subst 27222 27218 27172 27255 27257
+ 27064 1
+ 11666 128
= 27259 27260
+ 11679 5
+ 27262 1
= 27263 27193
all 27264
spec 23 253 3034
spec 27265 112 27266
spec 27261 26884 27267
subst 27169 27219 27173 27258 27268
subst 27169 27173 27117 27217 27269
refl 27165
law 27271
subst 27168 27164 27117 27270 27272
+ 27065 1
+ 26783 27259
= 27274 27275
spec 26824 26769 26825
spec 27276 26884 27277
subst 27114 27165 27118 27273 27278
subst 27114 27118 27071 27163 27279
refl 27110
law 27281
subst 27113 27109 27071 27280 27282
+ 27066 1
+ 17 27274
= 27284 27285
spec 3638 26770 3639
spec 27286 26884 27287
subst 27068 27110 27072 27283 27288
subst 27068 27072 26774 27108 27289
+ 26771 25669
+ 27066 26760
= 27292 27284
= 26760 1
* 26878 1
* 26880 5
= 27296 1
* 14457 1
+ 55 27298
* 11419 5
+ 218 27300
= 27301 1
+ 1 27298
+ 5 27300
= 27304 8
= 27300 1
+ 13997 3988
+ 13946 4007
= 27308 1
+ 14784 3988
+ 14786 4007
= 27311 26801
refl 27310
law 27313
subst 27312 3988 3996 13059 27314
+ 1 4007
= 27308 27316
refl 27307
law 27318
subst 27317 13997 14784 14996 27319
subst 27309 27310 26883 27315 27320
spec 14522 1 14529
subst 27306 27307 26883 27321 27322
refl 27303
law 27324
subst 27305 27298 26883 27323 27325
+ 1 27300
= 27301 27327
refl 27299
law 27329
subst 27328 55 1 13200 27330
subst 27302 27303 26884 27326 27331
* 26880 1
+ 55 14520
= 27333 27334
spec 4086 14457 4087
spec 27335 1 27336
subst 27297 27299 26884 27332 27337
= 26760 64
subst 27339 8747 26878 27048 26763
subst 27294 27295 26884 27338 27340
refl 27291
law 27342
subst 27293 25669 26884 27341 27343
+ 1 26760
= 26766 27345
= 26757 1
= 26757 6533
= 26756 1
= 26756 70
refl 26752
law 27351
subst 27350 8747 26878 27048 27352
subst 27349 26910 26778 26947 27353
refl 26753
law 27355
subst 27348 26752 26778 27354 27356
subst 27347 26804 26771 26836 27357
+ 26753 25669
refl 27359
law 27360
subst 27346 26753 26771 27358 27361
subst 26767 27291 27063 27344 27362
subst 26767 27063 26774 27290 27363
subst 26767 26774 26746 27062 27364
subst 26759 25669 17 26765 27365
subst 26751 26753 569 26755 27366
mp 26747 26748 27367
intro 27368
mp 26744 3034 27369
intro 27370
gen 27371
mp 26739 3034 27372
intro 27373
dne 27374
mp 26736 3034 27375
intro 27376
gen 27377
mp 522 26732 27378
intro 27379
dne 27380
mp 536 26726 27381
intro 27382
intro 27383
intro 27384
gen 27385
gen 27386
gen 27387
gen 27388
gen 27389
mp 546 26719 27390
intro 27391
* 723 1438
+ 112 27393
= 27394 1
* 1 15633
* 1 3541
* 17 15246
* 1 27398
+ 17 3541
+ 5 27400
+ 27399 27401
+ 27397 27402
+ 27396 27403
+ 64 27404
* 5 1438
+ 27406 112
* 27407 618
+ 27408 17
= 1 27409
= 27409 1
+ 27399 27400
+ 27397 27412
+ 27396 27413
+ 64 27414
+ 27415 5
* 5 3961
* 5 1992
* 112 15604
* 5 27419
+ 112 1992
+ 27420 27421
+ 27418 27422
+ 27417 27423
+ 3524 27424
+ 27425 17
= 27426 1
+ 27414 5
+ 64 27428
+ 27424 17
+ 3524 27430
= 27431 15179
= 27430 1
+ 27413 5
+ 27396 27434
+ 27423 17
+ 27417 27436
+ 27417 1
= 27437 27438
= 27436 1
+ 27412 5
+ 27397 27441
+ 27422 17
+ 27418 27443
+ 27418 1
= 27444 27445
= 27443 1
+ 27400 5
+ 27399 27448
+ 27421 17
+ 27420 27450
+ 27420 1
= 27451 27452
= 27450 1
+ 5 3541
+ 17 27455
+ 112 25
+ 17 113
= 27457 27458
spec 3549 5 3550
spec 27459 3541 27460
+ 17 15497
+ 1992 17
+ 112 27463
= 27464 113
+ 1992 1
+ 1 1992
= 27466 27467
spec 15 3541 3034
spec 27468 5 27469
refl 27462
law 27471
subst 27465 15497 27455 27470 27472
+ 27421 1
+ 112 27466
= 27474 27475
spec 6108 3541 6109
spec 27476 5 27477
subst 27454 27462 27456 27473 27478
subst 27454 27456 27401 27461 27479
refl 27449
law 27481
subst 27453 27448 27401 27480 27482
+ 27422 1
+ 27420 27474
= 27484 27485
* 17 14287
+ 27487 5
+ 27488 1
+ 27487 8
= 27489 27490
all 27491
spec 23 27399 3034
spec 27492 27400 27493
spec 27486 5 27494
subst 27447 27449 27402 27483 27495
refl 27442
law 27497
subst 27446 27441 27402 27496 27498
+ 27423 1
+ 27418 27484
= 27500 27501
* 17 12694
+ 27503 5
+ 27504 1
+ 27503 8
= 27505 27506
all 27507
spec 23 27397 3034
spec 27508 27412 27509
spec 27502 5 27510
subst 27440 27442 27403 27499 27511
refl 27435
law 27513
subst 27439 27434 27403 27512 27514
+ 27424 1
+ 27417 27500
= 27516 27517
* 17 854
+ 27519 5
+ 27520 1
+ 27519 8
= 27521 27522
all 27523
spec 23 27396 3034
spec 27524 27413 27525
spec 27518 5 27526
subst 27433 27435 27404 27515 27527
refl 27429
law 27529
subst 27432 27428 27404 27528 27530
+ 27425 1
+ 3524 27516
= 27532 27533
spec 15500 27414 15501
spec 27534 5 27535
subst 27427 27429 27405 27531 27536
= 27409 42
= 27408 1
+ 27397 17
+ 64 27540
* 27541 6035
+ 27418 112
+ 3524 27543
* 27544 6086
= 27545 1
+ 64 27396
+ 27547 27413
+ 3524 27417
+ 27549 1
+ 3524 27438
= 27550 27551
spec 15500 27396 15501
spec 27552 27413 27553
* 64 6035
* 27540 6035
+ 27555 27556
* 3524 6086
* 27543 6086
+ 27558 27559
= 27560 1
+ 27547 27556
+ 27549 27559
= 27563 27550
= 27559 1
+ 27397 27399
+ 27566 27400
+ 27418 27420
+ 27568 1
+ 27418 27452
= 27569 27570
spec 27508 27399 27509
spec 27571 27400 27572
* 27397 6035
* 17 6035
+ 27574 27575
* 27418 6086
* 112 6086
+ 27577 27578
= 27579 1
+ 27566 27575
+ 27568 27578
= 27582 27569
= 27578 1
+ 3553 3541
+ 3556 1992
= 27586 27467
refl 27585
law 27588
subst 27587 3553 17 3592 27589
spec 3599 112 3600
subst 27584 27585 27400 27590 27591
refl 27581
law 27593
subst 27583 27575 27400 27592 27594
+ 1 27578
= 27579 27596
= 27577 1
* 27397 51
* 27397 112
+ 27599 27600
* 27418 51
* 27418 127
+ 27602 27603
= 27604 1
+ 27397 27600
+ 27418 27603
= 27607 27445
= 27603 1
* 3541 112
* 1 27610
* 1992 127
* 5 27612
= 27613 59
* 1992 1
* 112 3579
= 27615 27616
spec 3717 112 3718
spec 27617 112 27618
refl 27611
law 27620
subst 27614 27610 27398 27619 27621
* 27418 1
* 5 27615
= 27623 27624
spec 85 3541 5969
spec 27625 112 27626
subst 27609 27611 27399 27622 27627
refl 27606
law 27629
subst 27608 27600 27399 27628 27630
+ 1 27603
= 27604 27632
spec 53 27397 3034
refl 27601
law 27635
subst 27633 27599 27397 27634 27636
subst 27605 27606 27566 27631 27637
* 27418 289
+ 27602 27623
= 27639 27640
* 27503 8
* 27503 5
* 27503 1
+ 27643 27644
= 27642 27645
all 27646
spec 74 27397 3034
spec 27647 51 27648
spec 27641 112 27649
subst 27598 27601 27566 27638 27650
refl 27576
law 27652
subst 27597 27574 27566 27651 27653
subst 27580 27581 27567 27595 27654
* 27543 1
+ 27623 311
= 27656 27657
* 27504 1
+ 27644 59
= 27659 27660
all 27661
spec 80 27397 3034
spec 27662 17 27663
spec 27658 6035 27664
subst 27565 27576 27567 27655 27665
subst 27565 27567 27413 27573 27666
refl 27562
law 27668
subst 27564 27556 27413 27667 27669
+ 1 27559
= 27560 27671
= 27558 1
* 64 51
* 64 112
+ 27674 27675
* 3524 51
* 3524 127
+ 27677 27678
= 27679 1
+ 64 27675
+ 3524 27678
= 27682 15179
* 3524 1
* 5 70
= 27684 27685
spec 85 5 5969
spec 27686 112 27687
refl 27681
law 27689
subst 27683 27675 27396 27688 27690
+ 1 27678
= 27679 27692
spec 53 64 3034
refl 27676
law 27695
subst 27693 27674 64 27694 27696
subst 27680 27681 27547 27691 27697
* 3524 289
+ 27677 27684
= 27699 27700
* 3541 8
* 3541 5
* 3541 1
+ 27703 27704
= 27702 27705
all 27706
spec 74 64 3034
spec 27707 51 27708
spec 27701 112 27709
subst 27673 27676 27547 27698 27710
refl 27557
law 27712
subst 27672 27555 27547 27711 27713
subst 27561 27562 27548 27670 27714
* 27544 1
+ 27684 27656
= 27716 27717
* 15497 1
+ 27704 59
= 27719 27720
all 27721
spec 80 64 3034
spec 27722 27540 27723
spec 27718 6035 27724
subst 27546 27557 27548 27715 27725
subst 27546 27548 27415 27554 27726
* 27541 356
* 27544 618
= 27729 27716
refl 27728
law 27731
subst 27730 356 6035 17862 27732
* 1 618
= 27408 27734
= 27407 1
+ 64 27397
+ 27737 17
+ 3524 27418
+ 27739 1
+ 3524 27445
= 27740 27741
spec 15500 27397 15501
spec 27742 17 27743
= 27407 3781
= 27406 1
* 1 27455
* 5 25
+ 3524 59
= 27748 27749
spec 73 5 15403
spec 27750 3541 27751
= 27406 59
= 1438 1
= 1438 42
spec 5974 17 5975
refl 502
law 27757
subst 27755 406 3541 27756 27758
subst 27754 15497 27455 27470 27759
refl 505
law 27761
subst 27753 502 27455 27760 27762
subst 27746 27747 27737 27752 27763
refl 506
law 27765
subst 27745 505 27737 27764 27766
subst 27736 27738 27541 27744 27767
refl 507
law 27769
subst 27735 506 27541 27768 27770
subst 27539 27728 27542 27733 27771
subst 27539 27542 27415 27727 27772
refl 508
law 27774
subst 27538 507 27415 27773 27775
subst 27411 27416 27405 27537 27776
subst 27410 508 27405 27777 27775
+ 27399 27455
+ 27397 27779
+ 27396 27780
+ 64 27781
+ 17 27782
+ 17 1992
+ 27420 27784
+ 27418 27785
+ 27417 27786
+ 3524 27787
+ 112 27788
= 27789 1
+ 17 27781
+ 64 27791
+ 112 27787
+ 3524 27793
= 27794 15179
= 27793 1
+ 17 27780
+ 27396 27797
+ 112 27786
+ 27417 27799
= 27800 27438
= 27799 1
+ 17 27779
+ 27397 27803
+ 112 27785
+ 27418 27805
= 27806 27445
= 27805 1
+ 27399 27456
+ 112 27784
+ 27420 27810
= 27811 27452
refl 27809
law 27813
subst 27812 27456 27401 27461 27814
+ 112 27452
+ 27420 113
= 27816 27817
spec 3549 27399 3550
spec 27818 27455 27819
subst 27808 27809 27402 27815 27820
refl 27804
law 27822
subst 27807 27803 27402 27821 27823
+ 112 27445
+ 27418 113
= 27825 27826
spec 3549 27397 3550
spec 27827 27779 27828
subst 27802 27804 27403 27824 27829
refl 27798
law 27831
subst 27801 27797 27403 27830 27832
+ 112 27438
+ 27417 113
= 27834 27835
spec 3549 27396 3550
spec 27836 27780 27837
subst 27796 27798 27404 27833 27838
refl 27792
law 27840
subst 27795 27791 27404 27839 27841
+ 112 15179
+ 3524 113
= 27843 27844
spec 3549 64 3550
spec 27845 27781 27846
subst 27790 27792 27405 27842 27847
= 27394 113
= 27393 1
+ 1 1306
+ 51 27851
* 27852 27455
+ 5 5965
+ 51 27854
* 27855 27784
= 27856 1
+ 27396 27566
+ 64 27858
+ 27455 27859
+ 27417 27568
+ 3524 27861
+ 27784 27862
= 27863 1
+ 27399 3541
+ 27397 27865
+ 27396 27866
+ 64 27867
+ 5 27868
+ 27420 1992
+ 27418 27870
+ 27417 27871
+ 3524 27872
+ 17 27873
= 27874 1
+ 5 27867
+ 64 27876
+ 17 27872
+ 3524 27878
= 27879 15179
= 27878 1
+ 5 27866
+ 27396 27882
+ 17 27871
+ 27417 27884
= 27885 27438
= 27884 1
+ 5 27865
+ 27397 27888
+ 17 27870
+ 27418 27890
= 27891 27445
+ 17 27452
+ 27420 25
= 27893 27894
spec 3617 27399 3618
spec 27895 3541 27896
refl 27889
law 27898
subst 27892 27888 27779 27897 27899
+ 17 27445
+ 27418 25
= 27901 27902
spec 3617 27397 3618
spec 27903 27865 27904
subst 27887 27889 27780 27900 27905
refl 27883
law 27907
subst 27886 27882 27780 27906 27908
+ 17 27438
+ 27417 25
= 27910 27911
spec 3617 27396 3618
spec 27912 27866 27913
subst 27881 27883 27781 27909 27914
refl 27877
law 27916
subst 27880 27876 27781 27915 27917
+ 17 15179
+ 3524 25
= 27919 27920
spec 3617 64 3618
spec 27921 27867 27922
subst 27875 27877 27782 27918 27923
+ 3541 27859
+ 5 27925
+ 1992 27862
+ 17 27927
= 27928 25
= 27927 1
+ 3541 27858
+ 64 27931
+ 1992 27861
+ 3524 27933
= 27934 15179
= 27933 1
+ 3541 27566
+ 27396 27937
+ 1992 27568
+ 27417 27939
= 27940 27438
= 27939 1
+ 3541 27399
+ 27397 27943
+ 1992 27420
+ 27418 27945
= 27946 27445
spec 27468 27399 27469
refl 27944
law 27949
subst 27947 27943 27865 27948 27950
+ 1992 27445
+ 27418 27466
= 27952 27953
+ 12694 8
+ 12694 1
+ 5 27956
= 27955 27957
all 27958
spec 34 3541 3034
spec 27959 27397 27960
spec 27954 27399 27961
subst 27942 27944 27866 27951 27962
refl 27938
law 27964
subst 27941 27937 27866 27963 27965
+ 1992 27438
+ 27417 27466
= 27967 27968
spec 27959 27396 27960
spec 27969 27566 27970
subst 27936 27938 27867 27966 27971
refl 27932
law 27973
subst 27935 27931 27867 27972 27974
+ 1992 15179
+ 3524 27466
= 27976 27977
spec 27959 64 27960
spec 27978 27858 27979
subst 27930 27932 27868 27975 27980
refl 27926
law 27982
subst 27929 27925 27868 27981 27983
+ 27784 1
+ 17 27466
= 27985 27986
spec 3638 3541 3639
spec 27987 27859 27988
subst 27864 27926 27869 27984 27989
subst 27864 27869 27782 27924 27990
* 51 27455
* 27851 27455
+ 27992 27993
* 51 27784
* 27854 27784
+ 27995 27996
= 27997 1
+ 27455 27993
+ 27784 27996
= 28000 27985
= 27996 1
+ 27396 27399
+ 27737 28003
+ 27417 27420
+ 27739 28005
= 28006 1
+ 27397 28003
+ 64 28008
+ 27418 28005
+ 3524 28010
= 28011 15179
+ 27418 27438
+ 27417 27445
= 28013 28014
+ 27503 1
+ 5 28016
= 27506 28017
all 28018
spec 34 27397 3034
spec 28019 27396 28020
spec 28015 27399 28021
refl 28009
law 28023
subst 28012 28008 27858 28022 28024
spec 27742 28003 27743
subst 28007 28009 27859 28025 28026
* 1306 27455
+ 27747 28028
* 5 27784
* 5965 27784
+ 28030 28031
= 28032 1
+ 27737 28028
+ 27739 28031
= 28035 27740
= 28031 1
* 1306 5
* 1306 3541
+ 28038 28039
* 5965 17
* 5965 1992
+ 28041 28042
= 28043 1
+ 27396 28039
+ 27417 28042
= 28046 27438
= 28042 1
* 112 3541
* 1 28049
* 127 1992
* 5 28051
= 28052 59
= 28051 1
* 406 112
* 1437 127
= 28056 5973
refl 28055
law 28058
subst 28057 406 3541 27756 28059
= 1 28056
* 1437 1
* 127 311
= 28062 28063
spec 5984 17 5985
spec 28064 112 28065
subst 28061 28055 28049 28066 28059
subst 28054 28055 27610 28060 28067
subst 28054 27610 27398 27619 28068
refl 28050
law 28070
subst 28053 28049 27398 28069 28071
spec 5968 3541 5970
subst 28048 28050 27399 28072 28073
refl 28045
law 28075
subst 28047 28039 27399 28074 28076
+ 1 28042
= 28043 28078
= 28041 1
* 1 148
* 5 146
= 28082 59
refl 28081
law 28084
subst 28083 148 15633 17688 28085
spec 5968 5 5970
subst 28080 28081 27396 28086 28087
refl 28040
law 28089
subst 28079 28038 27396 28088 28090
subst 28044 28045 28003 28077 28091
* 5965 25
+ 28041 5966
= 28093 28094
* 3707 8
* 3707 5
* 3707 1
+ 28097 28098
= 28096 28099
all 28100
spec 74 1306 3034
spec 28101 5 28102
spec 28095 3541 28103
subst 28037 28040 28003 28092 28104
refl 28034
law 28106
subst 28036 28028 28003 28105 28107
+ 1 28031
= 28032 28109
refl 28029
law 28111
subst 28110 27747 27737 27752 28112
subst 28033 28034 28004 28108 28113
* 27854 1
+ 59 5966
= 28115 28116
spec 79 1306 15138
spec 28117 27455 28118
subst 28002 28029 28004 28114 28119
subst 28002 28004 27859 28027 28120
refl 27999
law 28122
subst 28001 27993 27859 28121 28123
+ 1 27996
= 27997 28125
= 27995 1
* 51 3541
+ 218 28128
* 51 1992
+ 2534 28130
= 28131 1
+ 5 28128
+ 17 28130
= 28134 25
spec 56 3541 3034
refl 28133
law 28137
subst 28135 28128 3541 28136 28138
+ 1 28130
= 28131 28140
refl 28129
law 28142
subst 28141 218 5 15212 28143
subst 28132 28133 27455 28139 28144
* 51 25
+ 2534 55
= 28146 28147
* 51 8
+ 218 55
= 28149 28150
all 28151
spec 74 51 3034
spec 28152 5 28153
spec 28148 3541 28154
subst 28127 28129 27455 28145 28155
refl 27994
law 28157
subst 28126 27992 27455 28156 28158
subst 27998 27999 27860 28124 28159
* 27855 1
+ 55 28115
= 28161 28162
spec 4086 27851 4087
spec 28163 27455 28164
subst 27857 27994 27860 28160 28165
subst 27857 27860 27782 27991 28166
* 27852 502
* 27855 1438
= 28169 28161
refl 28168
law 28171
subst 28170 502 27455 27760 28172
* 1 1438
= 27393 28174
= 723 1
+ 27851 51
+ 27854 51
= 28178 1
+ 51 1306
+ 1 28180
spec 10061 1306 10063
+ 1306 51
+ 1 28183
+ 5965 51
+ 5 28185
= 28186 8
+ 5965 1
+ 1 5965
= 28188 28189
spec 15 1306 3034
spec 28190 51 28191
refl 28184
law 28193
subst 28187 28183 28180 28192 28194
+ 27854 1
+ 5 28188
= 28196 28197
spec 22 1306 26872
spec 28198 51 28199
subst 28179 28184 28181 28195 28200
subst 28179 28181 27852 28182 28201
s 27851
= 1 28178
+ 27851 0
s 28205
+ 27854 0
s 28207
= 28208 193
add0 27851
law 28210
refl 28206
law 28212
subst 28209 28205 27851 28211 28213
addS 27851 0
law 28215
subst 28179 28206 28203 28214 28216
refl 28177
law 28218
subst 28204 28177 28203 28217 28219
= 723 193
= 625 1
* 6035 1
* 6086 5
= 28224 1
+ 55 311
+ 218 1443
= 28227 1
+ 1 311
+ 5 1443
= 28230 8
refl 28229
law 28232
subst 28231 311 1306 5976 28233
+ 1 1443
= 28227 28235
refl 28226
law 28237
subst 28236 55 1 13200 28238
subst 28228 28229 27851 28234 28239
spec 17842 1 17843
subst 28225 28226 27851 28240 28241
= 625 64
refl 361
law 28244
subst 28243 356 6035 17862 28245
subst 28222 28223 27851 28242 28246
refl 501
law 28248
subst 28221 361 27851 28247 28249
subst 28176 28203 28177 28220 28250
subst 28176 28177 27852 28202 28251
refl 503
law 28253
subst 28175 501 27852 28252 28254
subst 27850 28168 27853 28173 28255
subst 27850 27853 27782 28167 28256
refl 504
law 28258
subst 27849 503 27782 28257 28259
subst 27395 27783 27405 27848 28260
subst 27395 27405 508 27778 28261
gen 28262
gen 28263
gen 28264
gen 28265
mp 513 27392 28266
intro 28267
imp 480 26368
all 28269
imp 28270 89
all 28271
imp 28272 89
imp 204 28273
all 28274
spec 28274 1 3034
mp 92 28276 17473
intro 28277
imp 360 26368
all 28279
imp 28280 89
all 28281
imp 28282 89
imp 436 28283
imp 28274 28284
all 28285
= 7 0
imp 28287 89
all 28288
imp 28289 89
imp 28290 491
all 28291
imp 28292 89
all 28293
imp 28294 89
imp 97 28295
ind 28274
s 19788
* 28298 1
* 238 0
s 28300
= 28299 28301
imp 28302 89
all 28303
imp 28304 89
imp 28290 28305
all 28306
spec 28293 0 3034
imp 97 186
imp 236 28309
spec 23288 0 23289
spec 28310 1 28311
mp 28290 28312 3034
mp 97 28313 6390
mp 180 23283 28314
intro 28315
dne 28316
intro 28317
gen 28318
mp 28307 28308 28319
intro 28320
intro 28321
mp 28296 28297 28322
mp 436 15575 3034
mp 204 3034 28324
* 8784 17
s 28326
= 26378 28327
imp 28328 89
all 28329
imp 28330 89
imp 23458 28331
all 28332
imp 28333 89
all 28334
imp 28335 89
* 441 5
= 28337 26543
imp 28338 89
all 28339
imp 28340 89
imp 28341 89
all 28342
* 571 5
= 28344 26554
imp 28345 89
all 28346
imp 28347 89
imp 28348 89
all 28349
imp 28350 89
imp 914 28351
imp 3908 28352
imp 25157 28353
imp 2009 28354
imp 1634 25195
imp 302 28356
all 28357
* 742 5
s 26579
= 28359 28360
imp 28361 89
all 28362
imp 28363 89
imp 28364 89
all 28365
imp 28366 89
imp 436 28367
imp 25272 28368
imp 28358 28369
imp 2881 28370
all 28371
= 59 747
imp 28373 89
all 28374
imp 28375 89
imp 421 28376
imp 302 28377
all 28378
* 775 5
* 24471 1
s 28381
= 28380 28382
imp 28383 89
all 28384
imp 28385 89
imp 28386 89
all 28387
imp 28388 89
imp 436 28389
imp 432 28390
imp 28379 28391
imp 9541 28392
all 28393
all 28394
spec 457 112 3034
spec 28395 17 28396
spec 28372 17 28397
spec 28355 5 28398
mp 417 28399 3034
mp 428 28400 3034
mp 3904 28401 3952
mp 797 28402 3034
* 22187 17
s 28404
= 26687 28405
imp 28406 89
all 28407
imp 28408 89
imp 23473 28409
all 28410
imp 28411 89
all 28412
imp 28413 89
= 7 846
imp 28415 89
all 28416
imp 28417 89
* 25395 1
* 22216 17
s 28420
= 28419 28421
imp 28422 89
all 28423
imp 28424 89
imp 28418 28425
all 28426
imp 28427 89
all 28428
imp 28429 89
* 127 28405
+ 28431 17
* 22187 28432
s 28433
= 26687 28434
imp 28435 89
all 28436
imp 28437 89
imp 23473 28438
all 28439
* 17 26543
+ 28441 1
spec 28428 28442 3034
* 775 1
= 28444 5
imp 28445 89
all 28446
imp 28447 89
s 26760
* 26427 28449
* 112 28449
+ 28451 5
* 8784 28452
s 28453
= 1 28434
* 22187 1
s 28456
* 127 28457
+ 28458 1
* 22187 28459
s 28460
* 26661 28457
= 28461 28462
* 22216 1
s 28464
* 5 28465
+ 28466 1
* 22216 28467
s 28468
* 22216 5
s 28470
* 28471 28465
= 28469 28472
all 28473
spec 468 8784 3034
spec 28474 112 28475
spec 28463 5 28476
refl 28454
law 28478
subst 28455 28454 28450 28477 28479
imp 9099 89
* 26661 28405
= 26687 28482
imp 28483 89
all 28484
imp 28485 89
* 22216 252
s 28487
= 28444 28488
imp 28489 89
all 28490
imp 28491 89
* 28488 5
= 28444 28493
imp 28494 89
all 28495
imp 28496 89
imp 28492 28497
= 26622 17
imp 28499 89
all 28500
imp 28501 89
= 26622 69
imp 28503 89
all 28504
imp 28505 89
imp 28502 28506
all 28507
* 193 569
s 28509
spec 322 28510 3034
spec 28508 26427 28511
spec 28498 28449 28512
= 28419 28488
imp 28514 89
all 28515
imp 28516 89
imp 9275 28517
spec 28518 1 3034
spec 209 127 26322
spec 325 1 3034
spec 324 127 28521
mp 23473 28522 3034
mp 9507 28520 28523
mp 28481 28524 3034
mp 1041 28519 28525
mp 26691 28513 28526
mp 28486 3034 28527
intro 28528
* 22216 112
s 28530
* 28488 28531
= 28419 28532
imp 28533 89
all 28534
imp 28535 89
subst 5059 1 127 3034 5061
s 12734
* 28538 1
= 28539 5
imp 28540 89
all 28541
imp 28542 89
* 28449 26427
= 1 28482
* 26661 1
* 1 26661
= 28546 28547
spec 66 26427 3034
spec 28548 28449 28549
refl 28450
law 28551
subst 28545 28450 28544 28550 28552
* 24442 1
= 28554 28405
imp 28555 89
all 28556
imp 28557 89
= 28539 28531
imp 28559 89
all 28560
imp 28561 89
* 28531 5
= 28539 28563
imp 28564 89
all 28565
imp 28566 89
imp 28562 28567
s 12765
* 28569 1
= 28570 17
imp 28571 89
all 28572
imp 28573 89
= 28570 69
imp 28575 89
all 28576
imp 28577 89
imp 28574 28578
all 28579
spec 322 24414 3034
spec 28580 28449 28581
spec 28568 26427 28582
* 24414 17
= 28584 28449
spec 28556 17 3034
mp 28585 28586 3034
intro 28587
mp 28558 28583 28588
subst 28543 28544 28450 28553 28589
subst 28536 127 1 28537 28590
mp 28486 3034 28591
intro 28592
mp 28481 28529 28593
intro 28594
dne 28595
subst 28448 28450 28454 28480 28596
intro 28597
gen 28598
mp 28440 28443 28599
intro 28600
mp 28430 3034 28601
intro 28602
gen 28603
mp 28340 3034 28604
intro 28605
dne 28606
mp 28414 3034 28607
intro 28608
gen 28609
mp 28343 28403 28610
intro 28611
dne 28612
mp 28336 3034 28613
intro 28614
gen 28615
mp 28272 28325 28616
intro 28617
dne 28618
intro 28619
intro 28620
gen 28621
mp 28286 28323 28622
mp 28275 28278 28623
intro 28624
intro 28625
gen 28626
gen 28627
mp 500 28268 28628
intro 28629
* 17 17645
+ 28631 5
* 112 28632
s 28633
= 28634 1
* 5 1982
* 1 28636
+ 15141 3524
+ 28637 28638
+ 51 28639
s 406
* 28641 17645
= 1 28642
= 28642 1
+ 51 3524
+ 51 15141
* 28645 28646
+ 51 3541
* 28648 17679
= 28649 1
+ 28637 3524
+ 28646 28651
* 5 27398
+ 28653 3541
+ 17679 28654
= 28655 1
+ 15141 28651
+ 51 28657
+ 15633 28654
+ 51 28659
= 28660 289
+ 28653 1
+ 15633 28662
+ 28653 15649
= 28663 28664
spec 15761 28637 15762
spec 28665 3524 28666
refl 28658
law 28668
subst 28661 28657 28639 28667 28669
+ 17679 1
+ 51 15649
= 28671 28672
spec 10026 15141 10027
spec 28673 28651 28674
subst 28656 28658 28640 28670 28675
* 51 28646
* 3524 28646
+ 28677 28678
* 51 17679
* 3541 17679
+ 28680 28681
= 28682 1
+ 28646 28678
+ 17679 28681
= 28685 28671
= 28681 1
+ 3524 28637
spec 19142 28637 19143
* 3524 15141
+ 27677 28690
* 3541 51
* 3541 15633
+ 28692 28693
= 28694 1
+ 3524 28690
+ 3541 28693
= 28697 3542
= 28693 1
* 1 1982
* 5 28700
* 5 15246
* 17 28702
= 28703 1
* 64 1982
spec 27686 1982 27687
* 59 1982
* 69 15246
* 1 15246
= 28708 28709
refl 28707
law 28711
subst 28710 59 64 15183 28712
= 1 28708
* 148 1
* 112 59
= 28715 28716
all 28717
spec 86 5 3034
spec 28718 1 28719
spec 84 1982 28720
subst 28714 28707 28701 28721 28712
subst 28704 28707 28705 28713 28722
subst 28704 28705 28637 28706 28723
* 17 15141
* 5 28725
* 112 15633
* 17 28727
= 28728 70
= 28727 1
* 15141 17
* 15633 1
* 5 311
= 28732 28733
spec 85 17 5969
spec 28734 17 28735
* 70 17
* 148 112
= 28738 1306
refl 28737
law 28740
subst 28739 70 15141 15704 28741
= 1 28738
spec 3717 1 3718
spec 28717 17 28744
subst 28743 28737 28725 28745 28741
subst 28730 28737 28731 28742 28746
subst 28730 28731 28700 28736 28747
refl 28726
law 28749
subst 28729 28725 28700 28748 28750
* 17 311
= 27704 28752
spec 28718 17 28719
spec 28753 15141 28754
subst 28699 28726 28701 28751 28755
subst 28699 28701 28637 28724 28756
refl 28696
law 28758
subst 28698 28690 28637 28757 28759
+ 1 28693
= 28694 28761
spec 53 3524 3034
refl 28691
law 28764
subst 28762 27677 3524 28763 28765
subst 28695 28696 28688 28760 28766
* 3541 289
+ 28692 27704
= 28768 28769
* 1992 8
+ 1993 27615
= 28771 28772
all 28773
spec 74 3524 3034
spec 28774 51 28775
spec 28770 15141 28776
subst 28687 28691 28688 28767 28777
subst 28687 28688 28651 28689 28778
refl 28684
law 28780
subst 28686 28678 28651 28779 28781
+ 1 28681
= 28682 28783
= 28680 1
* 51 15141
+ 18090 28786
* 51 15633
+ 18090 28788
= 28789 1
+ 51 28786
+ 51 28788
= 28792 289
spec 56 15141 3034
refl 28791
law 28795
subst 28793 28786 15141 28794 28796
+ 1 28788
= 28789 28798
refl 28787
law 28800
subst 28799 18090 51 18091 28801
subst 28790 28791 28646 28797 28802
* 51 289
+ 18090 55
= 28804 28805
spec 28152 51 28153
spec 28806 15141 28807
subst 28785 28787 28646 28803 28808
refl 28679
law 28810
subst 28784 28677 28646 28809 28811
subst 28683 28684 28652 28782 28812
* 28648 1
+ 55 27704
= 28814 28815
spec 4086 3524 4087
spec 28816 28646 28817
subst 28650 28679 28652 28813 28818
subst 28650 28652 28640 28676 28819
* 28645 459
* 28648 17645
= 28822 28814
= 17645 1
+ 15141 51
+ 1 15633
= 15649 28826
spec 15 15141 3034
spec 28827 51 28828
s 15141
= 1 17682
= 17682 1
+ 15141 0
s 28833
= 17699 193
add0 15141
law 28836
refl 28834
law 28838
subst 28835 28833 15141 28837 28839
addS 15141 0
law 28841
subst 28832 28834 28830 28840 28842
refl 28825
law 28844
subst 28831 28825 28830 28843 28845
= 17645 193
refl 459
law 28848
subst 28847 70 15141 15704 28849
subst 28824 28830 28825 28846 28850
subst 28824 28825 28646 28829 28851
refl 28821
law 28853
subst 28823 459 28646 28852 28854
* 1 17645
= 28642 28856
= 28641 1
+ 3524 51
spec 19142 51 19143
s 3524
+ 3541 51
= 1 28862
= 28862 1
+ 3524 0
s 28865
+ 3541 0
s 28867
= 28868 193
add0 3524
law 28870
refl 28866
law 28872
subst 28869 28865 3524 28871 28873
addS 3524 0
law 28875
subst 28864 28866 28861 28874 28876
refl 28859
law 28878
subst 28863 28859 28861 28877 28879
= 28641 193
refl 464
law 28882
subst 28881 69 3524 3571 28883
subst 28858 28861 28859 28880 28884
subst 28858 28859 28645 28860 28885
refl 465
law 28887
subst 28857 464 28645 28886 28888
subst 28644 28821 28647 28855 28889
subst 28644 28647 28640 28820 28890
subst 28643 465 28640 28891 28888
+ 28639 51
+ 15633 3541
+ 28653 28894
+ 28895 51
= 28896 1
+ 51 28638
+ 28637 28898
+ 28653 289
+ 51 28662
= 28900 28901
* 17 27419
+ 28903 8
+ 28903 1
+ 5 28905
= 28904 28906
all 28907
spec 34 28637 3034
spec 28908 51 28909
spec 28902 28638 28910
+ 28638 51
+ 28637 28912
+ 28894 51
+ 28653 28914
= 28915 28662
= 28914 1
+ 15141 28645
+ 15633 289
= 28919 28672
spec 15761 51 15762
spec 28920 3524 28921
+ 15141 28859
+ 15633 28862
= 28924 15649
refl 28923
law 28926
subst 28925 28859 28645 28860 28927
+ 28894 1
+ 15633 3542
= 28929 28930
spec 15814 3524 15815
spec 28931 51 28932
subst 28917 28923 28918 28928 28933
subst 28917 28918 28898 28922 28934
refl 28913
law 28936
subst 28916 28912 28898 28935 28937
+ 28895 1
+ 28653 28929
= 28939 28940
+ 28903 5
+ 28942 1
= 28943 28904
all 28944
spec 23 28637 3034
spec 28945 28638 28946
spec 28941 51 28947
subst 28897 28913 28899 28938 28948
subst 28897 28899 28640 28911 28949
s 28639
= 1 28896
+ 28639 0
s 28953
+ 28895 0
s 28955
= 28956 193
add0 28639
law 28958
refl 28954
law 28960
subst 28957 28953 28639 28959 28961
addS 28639 0
law 28963
subst 28897 28954 28951 28962 28964
refl 28893
law 28966
subst 28952 28893 28951 28965 28967
= 28634 193
= 28633 1
* 1 3524
+ 28971 5
+ 1 28972
* 17 28973
* 5 3541
+ 28975 17
+ 5 28976
* 112 28977
= 28978 1
* 17 28972
+ 70 28980
* 112 28976
+ 148 28982
= 28983 1
+ 15141 28980
+ 15633 28982
= 28986 15649
= 28982 1
* 17 28971
+ 28989 69
* 112 28975
+ 28991 406
= 28992 1
+ 28637 69
+ 28653 406
= 28995 28662
refl 28994
law 28997
subst 28996 69 3524 3571 28998
= 28992 3794
= 28991 1
* 17 3524
* 1 29002
* 5 28049
= 29004 59
= 28049 1
* 3524 17
spec 28753 17 28754
* 69 17
= 28055 1306
refl 29009
law 29011
subst 29010 69 3524 3571 29012
= 1 28055
* 406 1
* 112 70
= 29015 29016
spec 3717 5 3718
spec 29017 17 29018
subst 29014 29009 29002 29019 29012
subst 29006 29009 29007 29013 29020
subst 29006 29007 28636 29008 29021
refl 29003
law 29023
subst 29005 29002 28636 29022 29024
* 15141 3524
spec 28734 3524 28735
* 70 3524
* 148 3541
= 29029 27397
refl 29028
law 29031
subst 29030 70 15141 15704 29032
= 1 29029
spec 28717 3524 28744
subst 29034 29028 28989 29035 29032
subst 29001 29028 29026 29033 29036
subst 29001 29026 29003 29027 29037
subst 29001 29003 28637 29025 29038
refl 28990
law 29040
subst 29000 28989 28637 29039 29041
subst 28993 28994 28651 28999 29042
+ 28975 1
* 112 29044
+ 28991 311
= 29045 29046
spec 3582 28971 3583
spec 29047 5 29048
subst 28988 28990 28651 29043 29049
refl 28985
law 29051
subst 28987 28980 28651 29050 29052
+ 1 28982
= 28983 29054
refl 28981
law 29056
subst 29055 70 15141 15704 29057
subst 28984 28985 28657 29053 29058
spec 15389 28972 15708
subst 28979 28981 28657 29059 29060
subst 28979 28657 28639 28667 29061
= 28633 311
= 28632 1
+ 28972 1
+ 28976 5
= 29066 1
+ 28971 13
+ 28975 8
+ 5 29044
= 29069 29070
* 17 1992
+ 29072 8
+ 29072 1
+ 5 29074
= 29073 29075
all 29076
spec 34 28971 3034
spec 29077 1 29078
spec 29071 5 29079
+ 28971 8
+ 28975 18
= 29082 29044
refl 29081
law 29084
subst 29083 8 13 15420 29085
+ 28976 1
+ 28975 25
= 29087 29088
+ 29072 5
+ 29090 1
= 29091 29073
all 29092
spec 23 28971 3034
spec 29093 5 29094
spec 29089 1 29095
subst 29067 29081 29068 29086 29096
subst 29067 29068 28973 29080 29097
= 28632 13
= 28631 1
* 5 28646
* 17 17679
= 29102 1
+ 5 28971
spec 3806 28971 3807
* 5 15141
+ 1680 29106
* 17 15633
+ 3553 29108
= 29109 1
+ 5 29106
+ 17 29108
= 29112 25
= 29108 1
* 64 17
spec 27686 17 27687
* 59 17
* 69 112
= 29118 1306
refl 29117
law 29120
subst 29119 59 64 15183 29121
= 1 29118
spec 84 17 28720
subst 29123 29117 29106 29124 29121
subst 29114 29117 29115 29122 29125
subst 29114 29115 28971 29116 29126
refl 29111
law 29128
subst 29113 29106 28971 29127 29129
+ 1 29108
= 29109 29131
refl 29107
law 29133
subst 29132 1680 5 5745 29134
subst 29110 29111 29104 29130 29135
spec 26944 15141 26945
subst 29103 29107 29104 29136 29137
subst 29103 29104 28972 29105 29138
= 28631 70
refl 460
law 29141
subst 29140 459 28646 28852 29142
subst 29100 29101 28972 29139 29143
refl 461
law 29145
subst 29099 460 28972 29144 29146
subst 29064 29065 28973 29098 29147
refl 462
law 29149
subst 29063 461 28973 29148 29150
subst 28970 28974 28639 29062 29151
refl 463
law 29153
subst 28969 462 28639 29152 29154
subst 28635 28951 28893 28968 29155
subst 28635 28893 28640 28950 29156
subst 28635 28640 465 28892 29157
gen 29158
gen 29159
gen 29160
mp 469 28630 29161
intro 29162
* 23900 5
* 24414 1
s 29165
= 29164 29166
imp 29167 89
all 29168
imp 29169 89
imp 29170 89
all 29171
imp 29172 89
= 58 252
imp 29174 89
all 29175
spec 25156 193 3034
spec 293 1 3034
mp 293 29177 29178
= 113 127
imp 29180 89
all 29181
imp 29182 89
imp 692 186
imp 19202 29184
spec 23288 17 23289
spec 29185 112 29186
+ 193 5
= 29188 17
spec 478 5 3034
+ 6 17
= 29191 1
+ 51 13
+ 168 5
= 1 29194
= 29194 1
+ 3777 5
= 29197 1
+ 51 18
= 29199 289
refl 10024
law 29201
subst 29200 8 13 15420 29202
+ 3777 1
= 29204 3612
spec 10026 5 10027
spec 29205 1 29206
subst 29198 10024 29193 29203 29207
= 29194 13
refl 7
law 29210
subst 29209 6 3775 3828 29211
subst 29196 10023 29193 29208 29212
subst 29195 7 29193 29213 29211
+ 289 5
spec 10025 5 10028
= 29191 42
refl 29188
law 29218
subst 29217 193 289 10052 29219
subst 29192 29215 29193 29216 29220
subst 29192 29193 7 29214 29221
subst 29192 7 17 3034 29222
mp 29189 29190 29223
intro 29224
mp 480 29187 29225
mp 29183 29226 3034
mp 914 29179 29227
* 25293 5
s 28554
= 29229 29230
imp 29231 89
all 29232
imp 29233 89
imp 29234 89
all 29235
imp 29236 89
* 23900 1
* 11995 11995
* 11995 29239
s 29240
= 29238 29241
imp 29242 89
all 29243
= 289 11995
imp 29245 89
all 29246
imp 29247 89
spec 404 437 3034
= 289 625
imp 29250 89
all 29251
imp 29252 89
imp 302 29253
imp 4620 29254
spec 309 168 3034
spec 29255 252 29256
mp 4545 29257 26521
mp 2881 29258 3034
mp 29248 29249 29259
* 620 747
s 29261
* 29262 5
s 28539
= 29263 29264
imp 29265 89
all 29266
imp 29267 89
imp 29268 89
all 29269
imp 29270 89
* 618 25292
* 17608 29272
+ 29273 5
* 25293 29274
= 29275 29230
imp 29276 89
all 29277
imp 29278 89
* 356 11995
* 1699 29280
+ 29281 1
spec 29269 29282 3034
* 23900 29282
* 24414 29281
s 29285
= 29284 29286
spec 29277 29281 3034
= 29275 1
* 23900 29281
+ 29290 29238
* 25293 29273
+ 29292 29229
= 29293 1
+ 29290 29241
* 25292 25292
* 25292 29296
s 29297
+ 29292 29298
= 29299 1
* 570 29281
s 29301
+ 29290 29302
* 8817 29273
s 29304
+ 29292 29305
= 29306 1
+ 23900 570
* 29308 29281
s 29309
+ 25293 8817
* 29311 29273
s 29312
* 1 29273
s 29314
= 29313 29315
= 1 24442
= 24442 1
+ 356 168
* 29319 569
s 29320
+ 618 356
* 29322 576
s 29323
= 29324 1
+ 11995 570
s 29326
= 1 29311
+ 25293 1
+ 25292 1
s 29330
= 29329 29331
spec 11 11995 3034
spec 29332 570 29333
refl 29308
law 29335
subst 29328 29308 29327 29334 29336
= 29324 193
* 29322 1
+ 628 361
= 29339 29340
+ 620 5
* 29342 1
+ 25834 59
= 29343 29344
all 29345
spec 80 356 3034
spec 29346 168 29347
spec 29341 569 29348
refl 29321
law 29350
subst 29338 29320 29326 29349 29351
subst 29325 29327 29308 29337 29352
s 5859
= 24442 29354
s 10125
= 1 29322
addS 356 17
law 29358
refl 29319
law 29360
subst 29357 29319 29356 29359 29361
= 620 193
+ 618 112
= 1 29364
refl 10125
law 29366
subst 29365 10125 127 3034 29367
refl 618
law 29369
subst 29363 127 10125 29368 29370
subst 13212 29356 29319 29362 29371
refl 24414
law 29373
subst 29355 618 29319 29372 29374
subst 29318 29321 29308 29353 29375
subst 29317 24414 29308 29376 29374
refl 29310
law 29378
subst 29316 29308 24414 29377 29379
+ 29290 29301
s 29381
+ 29292 29304
s 29383
= 29384 193
= 1 29312
* 29311 1
* 25293 1
* 8817 1
+ 29388 29389
= 29387 29390
+ 29262 5
* 29392 1
* 29262 1
+ 29394 59
= 29393 29395
all 29396
spec 80 23900 3034
spec 29397 570 29398
spec 29391 29281 29399
refl 29309
law 29401
subst 29386 29309 29381 29400 29402
refl 29382
law 29404
subst 29385 29381 29309 29403 29405
addS 29290 29301
law 29407
subst 29307 29382 29310 29406 29408
subst 29307 29310 29286 29380 29409
+ 29292 193
= 29299 29411
= 1 29304
= 29304 1
* 168 1699
* 569 29280
* 29415 29416
* 576 29272
* 1 29418
= 29419 29297
* 356 17608
= 1 29421
= 29421 1
* 356 19800
* 356 17
* 618 29425
= 29426 628
refl 29424
law 29428
subst 29427 19800 569 3034 29429
+ 28975 15633
+ 3524 29431
+ 5 29432
= 1 29426
= 29426 1
+ 5 3524
* 6035 29436
* 6086 27400
= 29438 1
+ 29436 29431
+ 27400 1
+ 17 3542
= 29441 29442
spec 3638 3524 3639
spec 29443 29431 29444
* 51 29436
* 112 29436
+ 29446 29447
* 51 27400
* 127 27400
+ 29449 29450
= 29451 1
+ 29436 29447
+ 27400 29450
= 29454 29441
= 29450 1
+ 15633 28975
spec 17684 28975 17685
* 112 3524
+ 148 29459
* 127 3541
+ 146 29461
= 29462 1
+ 15633 29459
+ 3961 29461
= 29465 15758
= 29461 1
* 5 406
* 17 1437
= 29469 70
refl 29468
law 29471
subst 29470 406 3541 27756 29472
* 15633 17
* 3961 1
* 17 3579
= 29475 29476
spec 28718 112 28719
spec 29477 17 29478
* 148 17
* 146 112
= 29481 1306
refl 29480
law 29483
subst 29482 148 15633 17688 29484
= 1 29481
* 146 1
* 127 70
= 29487 29488
spec 5984 5 5985
spec 29489 17 29490
subst 29486 29480 29459 29491 29484
subst 29467 29480 29474 29485 29492
subst 29467 29474 29468 29479 29493
subst 29467 29468 28975 29473 29494
refl 29464
law 29496
subst 29466 29459 28975 29495 29497
+ 1 29461
= 29462 29499
refl 29460
law 29501
subst 29500 148 15633 17688 29502
subst 29463 29464 29457 29498 29503
* 127 25
+ 146 3579
= 29505 29506
* 252 8
+ 3925 3988
= 29508 29509
all 29510
spec 74 112 3034
spec 29511 5 29512
spec 29507 3524 29513
subst 29456 29460 29457 29504 29514
subst 29456 29457 29431 29458 29515
refl 29453
law 29517
subst 29455 29447 29431 29516 29518
+ 1 29450
= 29451 29520
= 29449 1
* 51 3524
+ 218 29523
+ 2534 28128
= 29525 1
+ 5 29523
+ 17 28128
= 29528 25
spec 56 3524 3034
refl 29527
law 29531
subst 29529 29523 3524 29530 29532
+ 1 28128
= 29525 29534
refl 29524
law 29536
subst 29535 218 5 15212 29537
subst 29526 29527 29436 29533 29538
spec 28148 3524 28154
subst 29522 29524 29436 29539 29540
refl 29448
law 29542
subst 29521 29446 29436 29541 29543
subst 29452 29453 29440 29519 29544
spec 17842 29436 17843
subst 29439 29448 29440 29545 29546
subst 29439 29440 29433 29445 29547
* 6035 19800
* 6086 29425
= 29550 13185
= 29425 1
* 3777 5
* 6035 17
= 29554 1
+ 218 69
+ 2534 406
= 29557 1
+ 5 69
+ 17 406
= 29560 25
refl 29559
law 29562
subst 29561 69 3524 3571 29563
= 29557 3794
refl 29556
law 29566
subst 29565 218 5 15212 29567
subst 29558 29559 29436 29564 29568
= 28223 28226
spec 4086 17 4087
spec 29570 5 29571
subst 29555 29556 29436 29569 29572
= 29425 15141
refl 19800
law 29575
subst 29574 168 3777 6076 29576
subst 29552 29553 29436 29573 29577
refl 29549
law 29579
subst 29551 19800 29436 29578 29580
* 1 29425
= 29426 29582
subst 29583 356 6035 17862 29429
subst 29435 29549 29437 29581 29584
subst 29435 29437 29433 29548 29585
subst 29434 29424 29433 29586 29429
* 3777 17821
+ 17 3961
* 6035 29589
= 29590 1
+ 3524 28975
+ 17821 29592
+ 3541 29072
+ 29589 29594
= 29595 1
+ 15633 29592
+ 5 29597
+ 3961 29594
+ 17 29599
= 29600 25
= 29599 1
+ 3524 29457
+ 3961 29072
+ 3541 29604
= 29605 3542
refl 29603
law 29607
subst 29606 29457 29431 29458 29608
+ 3961 3542
+ 3541 15758
= 29610 29611
+ 854 8
+ 5 3980
= 29613 29614
all 29615
spec 34 15633 3034
spec 29616 3524 29617
spec 29612 28975 29618
subst 29602 29603 29432 29609 29619
refl 29598
law 29621
subst 29601 29597 29432 29620 29622
+ 29589 1
+ 17 15758
= 29624 29625
spec 3638 15633 3639
spec 29626 29592 29627
subst 29596 29598 29433 29623 29628
* 51 17821
* 17 17821
+ 29630 29631
* 51 29589
* 112 29589
+ 29633 29634
= 29635 1
+ 17821 29631
+ 29589 29634
= 29638 29624
= 29634 1
+ 69 29108
* 112 3961
+ 406 29642
= 29643 1
+ 3524 29108
+ 3541 29642
= 29646 3542
= 29642 1
* 3524 112
spec 28753 112 28754
* 406 127
= 29651 5973
refl 29118
law 29653
subst 29652 69 3524 3571 29654
= 1 29651
spec 29017 112 29018
subst 29656 29118 29108 29657 29654
subst 29648 29118 29649 29655 29658
subst 29648 29649 28975 29650 29659
refl 29645
law 29661
subst 29647 29108 28975 29660 29662
+ 1 29642
= 29643 29664
refl 29641
law 29666
subst 29665 69 3524 3571 29667
subst 29644 29645 29592 29663 29668
spec 3577 15633 3584
subst 29640 29641 29592 29669 29670
refl 29637
law 29672
subst 29639 29631 29592 29671 29673
+ 1 29634
= 29635 29675
= 29633 1
+ 218 28788
* 51 3961
+ 2534 29679
= 29680 1
+ 5 28788
+ 17 29679
= 29683 25
spec 56 15633 3034
refl 29682
law 29686
subst 29684 28788 15633 29685 29687
+ 1 29679
= 29680 29689
refl 29678
law 29691
subst 29690 218 5 15212 29692
subst 29681 29682 17821 29688 29693
spec 28148 15633 28154
subst 29677 29678 17821 29694 29695
refl 29632
law 29697
subst 29676 29630 17821 29696 29698
subst 29636 29637 29593 29674 29699
spec 29570 17821 29571
subst 29591 29632 29593 29700 29701
subst 29591 29593 29433 29629 29702
* 3777 1699
* 6035 17608
= 29705 28223
refl 29704
law 29707
subst 29706 1699 17821 17866 29708
* 1 17608
= 29421 29710
refl 29415
law 29712
subst 29711 168 3777 6076 29713
subst 29423 29704 29588 29709 29714
subst 29423 29588 29433 29703 29715
subst 29423 29433 29424 29587 29716
subst 29423 29424 11995 29430 29717
subst 29422 29415 11995 29718 29713
* 25292 1
= 29720 29297
= 1 29418
= 29418 1
* 569 356
* 29724 11995
* 576 618
* 29726 25292
* 1 25292
= 29727 29728
spec 11306 356 11307
refl 29725
law 29731
subst 29729 29724 11995 29730 29732
= 1 29727
* 29726 1
* 576 628
= 29735 29736
spec 11452 356 11453
spec 29737 11995 29738
subst 29734 29725 29416 29739 29732
subst 29723 29725 29239 29733 29740
refl 29416
law 29742
subst 29722 29416 29239 29741 29743
refl 29240
law 29745
subst 29721 29239 29416 29744 29746
subst 29420 11995 29415 29719 29747
* 17608 1
* 8817 29749
* 29421 11305
= 29750 29751
* 24399 59
* 625 3664
= 29753 29754
all 29755
* 2679 59
* 1279 70
= 29757 29758
all 29759
all 29760
spec 412 168 3034
spec 29761 569 29762
spec 29756 1699 29763
spec 29752 29280 29764
subst 29414 29417 29240 29748 29765
refl 29301
law 29767
subst 29413 29301 29240 29766 29768
refl 29295
law 29770
subst 29412 29240 29301 29769 29771
subst 29300 29303 29286 29410 29772
+ 29292 1
= 29293 29774
refl 29291
law 29776
subst 29775 29238 29241 3034 29777
subst 29294 29295 29286 29773 29778
+ 29273 1
* 25293 29780
+ 29292 29388
= 29781 29782
* 29262 8
+ 29263 29394
= 29784 29785
all 29786
spec 74 23900 3034
spec 29787 29281 29788
spec 29783 1 29789
subst 29289 29291 29286 29779 29790
mp 29287 29288 29791
intro 29792
mp 29279 29283 29793
intro 29794
mp 29271 3034 29795
intro 29796
gen 29797
mp 29244 29260 29798
intro 29799
dne 29800
mp 29237 3034 29801
intro 29802
gen 29803
mp 29176 29228 29804
intro 29805
dne 29806
mp 29173 3034 29807
intro 29808
gen 29809
mp 435 3034 29810
intro 29811
dne 29812
intro 29813
intro 29814
intro 29815
intro 29816
gen 29817
gen 29818
gen 29819
gen 29820
mp 458 29163 29821
intro 29822
* 1437 69
= 29824 1
* 112 83
* 112 69
* 127 29827
= 29828 1
* 112 27685
* 146 148
= 1 29831
spec 29489 70 29490
refl 408
law 29834
subst 29832 408 29830 29833 29835
= 29828 3579
= 29827 1
* 17 148
= 1 29839
= 29839 1
= 29839 70
refl 27685
law 29843
subst 29842 70 15141 15704 29844
subst 29841 29106 28971 29127 29845
subst 29840 27685 28971 29846 29844
* 17 64
= 29459 1
* 1 69
= 29468 59
refl 29850
law 29852
subst 29851 69 3524 3571 29853
* 15141 5
spec 28734 5 28735
* 70 5
= 29480 15141
refl 29857
law 29859
subst 29858 70 15141 15704 29860
= 1 29480
spec 28717 5 28744
subst 29862 29857 29848 29863 29860
subst 29849 29857 29855 29861 29864
subst 29849 29855 29850 29856 29865
subst 29849 29850 28971 29854 29866
= 29827 311
refl 83
law 29869
subst 29868 59 64 15183 29870
subst 29838 29848 28971 29867 29871
subst 29838 28971 27685 29847 29872
refl 29826
law 29874
subst 29837 83 27685 29873 29875
subst 29829 29830 408 29836 29876
spec 28064 59 28065
subst 29825 29826 408 29877 29878
gen 29879
gen 29880
gen 29881
gen 29882
mp 413 29823 29883
intro 29884
* 17 1982
s 29886
= 19803 29887
imp 29888 89
all 29889
imp 29890 89
s 59
* 6 29892
= 29893 399
spec 29889 29892 3034
s 64
* 193 29896
* 1 15102
s 29898
= 29897 29899
* 6 5
s 29901
* 22560 29902
= 29903 1
+ 15102 29898
+ 15102 29905
+ 15102 29906
+ 1 29907
+ 1 29908
+ 1 29909
+ 51 29910
+ 51 29911
* 193 193
* 193 29913
s 29914
* 6 6
* 6 29916
s 29917
= 1 29918
= 29918 1
+ 29911 51
+ 397 398
+ 397 29922
+ 397 29923
+ 5 29924
+ 5 29925
+ 5 29926
+ 51 29927
+ 29928 51
= 29929 1
+ 29910 51
+ 51 29931
+ 29927 51
+ 51 29933
= 29934 289
= 29933 1
+ 51 29909
+ 1 29937
spec 10061 29909 10063
+ 29909 51
+ 1 29940
+ 29926 51
+ 5 29942
= 29943 8
= 29942 1
+ 51 29908
+ 1 29946
spec 10061 29908 10063
+ 29908 51
+ 1 29949
+ 29925 51
+ 5 29951
= 29952 8
= 29951 1
+ 51 29907
+ 1 29955
spec 10061 29907 10063
+ 29907 51
+ 1 29958
+ 29924 51
+ 5 29960
= 29961 8
= 29960 1
+ 51 29906
+ 15102 29964
+ 397 289
+ 51 15316
= 29966 29967
+ 5 15325
= 15363 29969
all 29970
spec 34 15102 3034
spec 29971 51 29972
spec 29968 29906 29973
+ 29906 51
+ 15102 29975
+ 29923 51
+ 397 29977
= 29978 15316
= 29977 1
+ 51 29905
+ 15102 29981
spec 29968 29905 29973
+ 29905 51
+ 15102 29984
+ 29922 51
+ 397 29986
= 29987 15316
= 29986 1
+ 51 29898
+ 15102 29990
spec 29968 29898 29973
+ 29898 51
+ 15102 29993
+ 398 51
+ 397 29995
= 29996 15316
+ 398 1
+ 1 398
= 29998 29999
spec 15 29898 3034
spec 30000 51 30001
refl 29994
law 30003
subst 29997 29993 29990 30002 30004
+ 29922 1
+ 397 29998
= 30006 30007
spec 15365 29898 15366
spec 30008 51 30009
subst 29989 29994 29991 30005 30010
subst 29989 29991 29981 29992 30011
refl 29985
law 30013
subst 29988 29984 29981 30012 30014
+ 29923 1
+ 397 30006
= 30016 30017
spec 15365 29905 15366
spec 30018 51 30019
subst 29980 29985 29982 30015 30020
subst 29980 29982 29964 29983 30021
refl 29976
law 30023
subst 29979 29975 29964 30022 30024
+ 29924 1
+ 397 30016
= 30026 30027
spec 15365 29906 15366
spec 30028 51 30029
subst 29963 29976 29965 30025 30030
subst 29963 29965 29955 29974 30031
refl 29959
law 30033
subst 29962 29958 29955 30032 30034
+ 29925 1
+ 5 30026
= 30036 30037
spec 22 29907 26872
spec 30038 51 30039
subst 29954 29959 29956 30035 30040
subst 29954 29956 29946 29957 30041
refl 29950
law 30043
subst 29953 29949 29946 30042 30044
+ 29926 1
+ 5 30036
= 30046 30047
spec 22 29908 26872
spec 30048 51 30049
subst 29945 29950 29947 30045 30050
subst 29945 29947 29937 29948 30051
refl 29941
law 30053
subst 29944 29940 29937 30052 30054
+ 29927 1
+ 5 30046
= 30056 30057
spec 22 29909 26872
spec 30058 51 30059
subst 29936 29941 29938 30055 30060
subst 29936 29938 29911 29939 30061
refl 29932
law 30063
subst 29935 29931 29911 30062 30064
+ 29928 1
+ 51 30056
= 30066 30067
spec 10026 29910 10027
spec 30068 51 30069
subst 29930 29932 29912 30065 30070
s 29911
= 1 29929
+ 29911 0
s 30074
+ 29928 0
s 30076
= 30077 193
add0 29911
law 30079
refl 30075
law 30081
subst 30078 30074 29911 30080 30082
addS 29911 0
law 30084
subst 29930 30075 30072 30083 30085
refl 29921
law 30087
subst 30073 29921 30072 30086 30088
= 29918 193
= 29917 1
+ 1 15102
+ 1 30092
+ 51 30093
* 289 30094
+ 5 397
+ 5 30096
+ 51 30097
* 3775 30098
= 30099 1
+ 1 29906
+ 30094 30101
+ 5 29923
+ 30098 30103
= 30104 1
+ 30093 30101
+ 51 30106
+ 30097 30103
+ 51 30108
= 30109 289
= 30108 1
+ 30092 30101
+ 1 30112
+ 30096 30103
+ 5 30114
= 30115 8
= 30114 1
+ 15102 30101
+ 1 30118
+ 397 30103
+ 5 30120
= 30121 8
+ 397 8
+ 5 15316
= 30123 30124
spec 29971 1 29972
spec 30125 29906 30126
refl 30119
law 30128
subst 30122 30118 29908 30127 30129
+ 30096 1
= 30131 30124
spec 22 15102 26872
spec 30132 30101 30133
subst 30117 30119 29909 30130 30134
refl 30113
law 30136
subst 30116 30112 29909 30135 30137
+ 30097 1
+ 5 30131
= 30139 30140
spec 22 30092 26872
spec 30141 30101 30142
subst 30111 30113 29910 30138 30143
refl 30107
law 30145
subst 30110 30106 29910 30144 30146
+ 30098 1
+ 51 30139
= 30148 30149
spec 10026 30093 10027
spec 30150 30101 30151
subst 30105 30107 29911 30147 30152
* 51 30094
* 1 30094
+ 30154 30155
* 51 30098
* 5 30098
+ 30157 30158
= 30159 1
+ 30094 30155
+ 30098 30158
= 30162 30148
= 30158 1
* 1 30093
+ 52 30165
* 5 30097
+ 1680 30167
= 30168 1
+ 1 30165
+ 5 30167
= 30171 8
= 30167 1
* 1 30092
+ 15102 30174
* 5 30096
+ 397 30176
= 30177 15316
spec 15402 15102 15404
refl 30175
law 30180
subst 30178 30174 29905 30179 30181
spec 15402 30092 15404
subst 30173 30175 29906 30182 30183
refl 30170
law 30185
subst 30172 30165 29906 30184 30186
+ 1 30167
= 30168 30188
refl 30166
law 30190
subst 30189 52 1 26972 30191
subst 30169 30170 30101 30187 30192
spec 26979 30093 26980
subst 30164 30166 30101 30193 30194
refl 30161
law 30196
subst 30163 30155 30101 30195 30197
+ 1 30158
= 30159 30199
= 30157 1
* 51 30093
+ 18090 30202
* 51 30097
+ 18090 30204
= 30205 1
+ 51 30202
+ 51 30204
= 30208 289
= 30204 1
* 51 30092
+ 55 30211
* 51 30096
+ 218 30213
= 30214 1
+ 1 30211
+ 5 30213
= 30217 8
= 30213 1
* 51 15102
+ 55 30220
* 51 397
+ 218 30222
= 30223 1
+ 1 30220
+ 5 30222
= 30226 8
spec 56 15102 3034
refl 30225
law 30229
subst 30227 30220 15102 30228 30230
+ 1 30222
= 30223 30232
refl 30221
law 30234
subst 30233 55 1 13200 30235
subst 30224 30225 30092 30231 30236
spec 28152 1 28153
spec 28151 15102 30238
subst 30219 30221 30092 30237 30239
refl 30216
law 30241
subst 30218 30211 30092 30240 30242
+ 1 30213
= 30214 30244
refl 30212
law 30246
subst 30245 55 1 13200 30247
subst 30215 30216 30093 30243 30248
spec 28151 30092 30238
subst 30210 30212 30093 30249 30250
refl 30207
law 30252
subst 30209 30202 30093 30251 30253
+ 1 30204
= 30205 30255
refl 30203
law 30257
subst 30256 18090 51 18091 30258
subst 30206 30207 30094 30254 30259
spec 28806 30093 28807
subst 30201 30203 30094 30260 30261
refl 30156
law 30263
subst 30200 30154 30094 30262 30264
subst 30160 30161 30102 30198 30265
spec 4086 1 4087
spec 4085 30094 30267
subst 30100 30156 30102 30266 30268
subst 30100 30102 29911 30153 30269
* 289 29913
* 3775 29916
= 30272 4083
= 29916 1
* 289 289
* 3775 3775
= 30276 1
+ 289 30092
spec 10025 30092 10028
* 1 289
+ 28804 30280
* 51 3775
* 5 3775
+ 30282 30283
= 30284 1
+ 289 30280
+ 3775 30283
= 30287 10023
= 30283 1
+ 52 15102
+ 1680 397
= 30291 15516
refl 30290
law 30293
subst 30292 52 1 26972 30294
spec 26979 1 26980
subst 30289 30290 30092 30295 30296
refl 30286
law 30298
subst 30288 30280 30092 30297 30299
+ 1 30283
= 30284 30301
= 30282 1
+ 18090 218
= 30304 1
+ 51 55
+ 51 218
= 30307 289
refl 30306
law 30309
subst 30308 55 1 13200 30310
= 30304 15154
refl 28805
law 30313
subst 30312 18090 51 18091 30314
subst 30305 30306 289 30311 30315
spec 28806 1 28807
subst 30303 28805 289 30316 30317
refl 30281
law 30319
subst 30302 28804 289 30318 30320
subst 30285 30286 30278 30300 30321
spec 4085 289 30267
subst 30277 30281 30278 30322 30323
subst 30277 30278 30094 30279 30324
* 289 193
* 3775 6
= 30327 4083
refl 30326
law 30329
subst 30328 193 289 10052 30330
* 1 6
= 29916 30332
refl 29913
law 30334
subst 30333 193 289 10052 30335
subst 30274 30326 30275 30331 30336
subst 30274 30275 30094 30325 30337
refl 30271
law 30339
subst 30273 29913 30094 30338 30340
* 1 29916
= 29917 30342
refl 29914
law 30344
subst 30343 193 289 10052 30345
subst 30091 30271 30095 30341 30346
subst 30091 30095 29911 30270 30347
refl 29915
law 30349
subst 30090 29914 29911 30348 30350
subst 29920 30072 29921 30089 30351
subst 29920 29921 29912 30071 30352
subst 29919 29915 29912 30353 30350
+ 51 289
+ 51 30092
* 30355 30356
+ 51 3775
+ 51 30096
* 30358 30359
= 30360 1
+ 1 30101
+ 51 30362
+ 30356 30363
+ 5 30103
+ 51 30365
+ 30359 30366
= 30367 1
+ 30092 30363
+ 51 30369
+ 30096 30366
+ 51 30371
= 30372 289
= 30371 1
+ 15102 30363
+ 1 30375
+ 397 30366
+ 5 30377
= 30378 8
= 30377 1
+ 15102 30362
+ 51 30381
+ 397 30365
+ 51 30383
= 30384 289
= 30383 1
spec 30125 30101 30126
subst 30386 30119 29909 30130 30387
refl 30382
law 30389
subst 30385 30381 29909 30388 30390
spec 29968 30362 29973
subst 30380 30382 29937 30391 30392
refl 30376
law 30394
subst 30379 30375 29937 30393 30395
spec 30132 30363 30133
subst 30374 30376 29938 30396 30397
subst 30374 29938 29911 29939 30398
refl 30370
law 30400
subst 30373 30369 29911 30399 30401
+ 30359 1
+ 51 30131
= 30403 30404
spec 10026 30092 10027
spec 30405 30363 30406
subst 30368 30370 29912 30402 30407
* 51 30356
* 289 30356
+ 30409 30410
* 51 30359
* 3775 30359
+ 30412 30413
= 30414 1
+ 30356 30410
+ 30359 30413
= 30417 30403
= 30413 1
+ 1 29905
+ 30356 30420
+ 5 29922
+ 30359 30422
= 30423 1
+ 30092 30420
+ 51 30425
+ 30096 30422
+ 51 30427
= 30428 289
= 30427 1
+ 15102 30420
+ 1 30431
+ 397 30422
+ 5 30433
= 30434 8
spec 30125 29905 30126
refl 30432
law 30437
subst 30435 30431 30101 30436 30438
spec 30132 30420 30133
subst 30430 30432 30362 30439 30440
refl 30426
law 30442
subst 30429 30425 30362 30441 30443
spec 30405 30420 30406
subst 30424 30426 30363 30444 30445
* 1 30356
+ 30409 30447
* 5 30359
+ 30412 30449
= 30450 1
+ 30356 30447
+ 30359 30449
= 30453 30403
= 30449 1
+ 52 30174
+ 1680 30176
= 30457 1
+ 1 30174
+ 5 30176
= 30460 8
refl 30459
law 30462
subst 30461 30174 29905 30179 30463
+ 1 30176
= 30457 30465
refl 30456
law 30467
subst 30466 52 1 26972 30468
subst 30458 30459 30420 30464 30469
spec 26979 30092 26980
subst 30455 30456 30420 30470 30471
refl 30452
law 30473
subst 30454 30447 30420 30472 30474
+ 1 30449
= 30450 30476
= 30412 1
+ 18090 30211
+ 18090 30213
= 30480 1
+ 51 30211
+ 51 30213
= 30483 289
refl 30482
law 30485
subst 30484 30211 30092 30240 30486
= 30480 30244
refl 30479
law 30489
subst 30488 18090 51 18091 30490
subst 30481 30482 30356 30487 30491
spec 28806 30092 28807
subst 30478 30479 30356 30492 30493
refl 30448
law 30495
subst 30477 30409 30356 30494 30496
subst 30451 30452 30421 30475 30497
spec 4085 30356 30267
subst 30419 30448 30421 30498 30499
subst 30419 30421 30363 30446 30500
refl 30416
law 30502
subst 30418 30410 30363 30501 30503
+ 1 30413
= 30414 30505
refl 30411
law 30507
subst 30506 30409 30356 30494 30508
subst 30415 30416 30364 30504 30509
* 30358 1
+ 55 4083
= 30511 30512
spec 4086 289 4087
spec 30513 30356 30514
subst 30361 30411 30364 30510 30515
subst 30361 30364 29912 30408 30516
* 193 1
s 30518
* 30355 30519
* 30358 29902
= 30521 30511
= 29902 1
+ 30092 51
+ 30096 51
= 30525 1
+ 51 15102
+ 1 30527
spec 10061 15102 10063
+ 15102 51
+ 1 30530
+ 397 51
+ 5 30532
= 30533 8
= 15316 15516
spec 15 15102 3034
spec 30535 51 30536
refl 30531
law 30538
subst 30534 30530 30527 30537 30539
spec 30132 51 30133
subst 30526 30531 30528 30540 30541
subst 30526 30528 30356 30529 30542
s 30092
= 1 30525
+ 30092 0
s 30546
+ 30096 0
s 30548
= 30549 193
add0 30092
law 30551
refl 30547
law 30553
subst 30550 30546 30092 30552 30554
addS 30092 0
law 30556
subst 30526 30547 30544 30555 30557
refl 30524
law 30559
subst 30545 30524 30544 30558 30560
= 29902 193
= 29901 1
* 289 1
* 3775 5
= 30565 1
+ 55 15102
+ 218 397
= 30568 15516
refl 30567
law 30570
subst 30569 55 1 13200 30571
spec 4085 1 30267
subst 30566 30567 30092 30572 30573
= 29901 64
refl 30518
law 30576
subst 30575 193 289 10052 30577
subst 30563 30564 30092 30574 30578
refl 30519
law 30580
subst 30562 30518 30092 30579 30581
subst 30523 30544 30524 30561 30582
subst 30523 30524 30356 30543 30583
refl 30520
law 30585
subst 30522 30519 30356 30584 30586
* 1 29902
= 29903 30588
s 193
= 22560 1
+ 289 51
+ 3775 51
= 30593 1
+ 51 10033
+ 51 3805
= 30596 289
refl 30595
law 30598
subst 30597 10033 289 10035 30599
spec 10025 51 10028
subst 30594 30595 30355 30600 30601
s 289
= 1 30593
+ 289 0
s 30605
+ 3775 0
s 30607
= 30608 193
add0 289
law 30610
refl 30606
law 30612
subst 30609 30605 289 30611 30613
addS 289 0
law 30615
subst 30594 30606 30603 30614 30616
refl 30592
law 30618
subst 30604 30592 30603 30617 30619
= 22560 193
refl 30590
law 30622
subst 30621 193 289 10052 30623
subst 30591 30603 30592 30620 30624
subst 30591 30592 30355 30602 30625
* 30590 30519
refl 30627
law 30628
subst 30589 30590 30355 30626 30629
subst 29904 30520 30357 30587 30630
subst 29904 30357 29912 30517 30631
subst 29904 29912 29915 30354 30632
subst 29900 193 5 23438 30633
mp 29894 29895 30634
intro 30635
mp 29891 3034 30636
intro 30637
gen 30638
mp 196 23431 30639
intro 30640
dne 30641
intro 30642
gen 30643
mp 405 29885 30644
intro 30645
spec 198 1 3034
mp 192 30647 20044
intro 30648
gen 30649
mp 396 30646 30650
intro 30651
imp 383 89
all 30653
= 25649 17
imp 30655 89
all 30656
imp 30657 89
imp 30658 89
imp 673 30659
imp 30660 89
imp 30661 89
all 30662
imp 30663 89
* 193 5
spec 373 30665 3034
spec 30664 17 30666
imp 8089 89
spec 8088 1 3034
imp 25656 681
* 438 1
+ 30671 5
= 30672 569
imp 30673 89
all 30674
imp 30675 89
imp 30676 89
imp 8093 30677
imp 30678 89
imp 30679 8102
all 30680
= 376 576
imp 30682 89
all 30683
imp 30684 89
imp 30685 89
imp 242 30686
imp 30687 89
imp 30688 8112
all 30689
all 30690
spec 387 112 3034
spec 30691 17 30692
spec 30681 5 30693
spec 30670 1 30694
mp 383 30695 3034
mp 251 30669 30696
intro 30697
mp 30668 3034 30698
intro 30699
gen 30700
mp 30654 30667 30701
intro 30702
dne 30703
gen 30704
gen 30705
gen 30706
mp 394 30652 30707
intro 30708
mp 382 3034 25783
intro 30710
dne 30711
mp 242 3034 30712
mp 380 3034 3034
intro 30714
intro 30715
mp 382 3034 30716
intro 30717
dne 30718
spec 521 1 3034
= 1 25796
subst 30721 376 127 3034 25804
subst 6564 376 244 25805 30722
mp 245 30720 30723
intro 30724
mp 523 3034 30725
intro 30726
gen 30727
mp 379 30719 30728
intro 30729
dne 30730
mp 248 30713 30731
intro 30732
intro 30733
gen 30734
gen 30735
gen 30736
gen 30737
mp 388 30709 30738
intro 30739
= 362 168
imp 30741 89
all 30742
imp 30743 89
imp 30744 89
imp 360 30745
imp 30746 89
imp 30747 89
all 30748
imp 30749 89
imp 372 30750
all 30751
= 23443 0
imp 30753 89
all 30754
imp 30755 89
imp 30756 89
imp 23442 30757
imp 30758 89
imp 30759 89
all 30760
imp 30761 89
ind 372
+ 58 0
= 30764 0
imp 30765 89
all 30766
imp 30767 89
imp 30768 89
imp 293 30769
imp 30770 89
spec 30760 0 3034
mp 293 3034 29178
* 193 0
+ 30774 0
= 30775 0
spec 30766 0 3034
* 6 0
+ 30778 0
= 30779 1
mul0 193
law 30781
add0 30774
law 30783
subst 30780 30774 0 30782 30784
mp 30776 30777 30785
intro 30786
mp 30768 30773 30787
intro 30788
mp 30771 30772 30789
intro 30790
mp 30762 30763 30791
+ 628 5
= 30793 356
imp 30794 89
all 30795
imp 30796 89
imp 30797 89
imp 23458 30798
imp 30799 89
imp 30800 89
all 30801
imp 30802 89
mp 366 3034 3034
intro 30804
intro 30805
mp 368 3034 30806
intro 30807
dne 30808
+ 25834 5
= 30810 618
imp 30811 89
all 30812
imp 30813 89
imp 30814 89
imp 23473 30815
imp 30816 89
imp 30817 89
all 30818
imp 30819 89
= 6 356
imp 30821 89
= 23859 618
imp 30823 89
all 30824
imp 30825 89
+ 628 168
= 30827 356
imp 30828 89
all 30829
imp 30830 89
imp 30831 89
imp 30826 30832
imp 30833 89
spec 30818 6 3034
imp 3804 89
= 23864 5
imp 30837 89
all 30838
imp 30839 89
imp 30836 30840
imp 4491 30841
spec 210 6 3034
spec 30842 356 30843
mp 25044 30844 3034
mp 30822 30845 3034
mp 30826 3034 30846
+ 361 6
= 30848 168
spec 30829 1 3034
+ 625 168
= 30851 1
s 362
s 25826
= 30854 193
refl 30853
law 30856
subst 30855 362 17 3034 30857
addS 361 5
law 30859
subst 30852 30853 168 30858 30860
mp 30849 30850 30861
intro 30862
mp 30831 30847 30863
intro 30864
mp 30834 30835 30865
intro 30866
mp 30820 3034 30867
intro 30868
+ 628 0
= 30870 356
imp 30871 89
all 30872
imp 30873 89
imp 30874 89
imp 4620 30875
imp 30876 89
spec 30818 0 3034
spec 293 112 3034
mp 4620 3034 30879
* 356 193
+ 30881 0
= 30882 168
spec 30872 193 3034
+ 26235 0
= 30885 1
+ 361 356
= 26087 1
+ 64 1
+ 64 168
= 30889 30890
= 1 168
refl 6
law 30893
subst 30892 6 356 3034 30894
subst 16587 356 6 30895 16589
+ 58 6
refl 30897
law 30898
subst 30891 6 356 30896 30899
subst 30888 30848 168 30861 30900
mulS 356 1
law 30902
add0 30881
law 30904
subst 30886 30881 30887 30903 30905
subst 30886 30887 168 30901 30906
mp 30883 30884 30907
intro 30908
mp 30874 30880 30909
intro 30910
mp 30877 30878 30911
intro 30912
mp 30820 3034 30913
intro 30914
mp 30822 30869 30915
intro 30916
dne 30917
mp 30820 3034 30918
intro 30919
gen 30920
mp 365 30809 30921
intro 30922
dne 30923
intro 30924
mp 368 3034 25980
intro 30926
dne 30927
mp 360 30925 30928
mp 30803 3034 30929
intro 30930
gen 30931
mp 371 3034 30932
intro 30933
dne 30934
intro 30935
gen 30936
mp 30752 30792 30937
gen 30938
mp 374 30740 30939
intro 30940
= 8 356
imp 30942 89
all 30943
imp 30944 89
imp 30945 341
imp 302 30946
all 30947
imp 30948 345
imp 30949 89
imp 30950 89
imp 302 30951
imp 30952 89
imp 30953 89
all 30954
imp 30955 89
imp 353 30956
all 30957
imp 2531 341
imp 302 30959
all 30960
imp 30961 200
imp 30962 89
imp 30963 89
imp 302 30964
imp 30965 89
imp 30966 89
all 30967
imp 30968 89
ind 353
= 59 168
imp 30971 89
all 30972
imp 30973 89
imp 2531 30974
imp 302 30975
all 30976
imp 102 89
imp 30977 30978
imp 30979 89
imp 30980 89
imp 293 30981
imp 30982 89
spec 30967 193 3034
= 289 0
imp 30985 89
all 30986
imp 30987 89
spec 181 0 3034
spec 10351 1 10352
spec 10350 0 30990
mp 302 30991 3034
mp 2531 30992 3034
mp 30988 30989 30993
intro 30994
dne 30995
intro 30996
intro 30997
gen 30998
mp 30977 3034 30999
mp 102 31000 10342
intro 31001
mp 30980 30773 31002
intro 31003
mp 30983 30984 31004
intro 31005
mp 30969 30970 31006
= 8 618
imp 31008 89
all 31009
imp 31010 89
imp 31011 341
imp 302 31012
all 31013
imp 692 89
imp 31014 31015
imp 31016 89
imp 31017 89
imp 302 31018
imp 31019 89
imp 31020 89
all 31021
imp 31022 89
* 5 168
= 289 31024
imp 31025 89
all 31026
imp 31027 89
* 17 356
= 59 31029
imp 31030 89
all 31031
imp 31032 89
imp 30945 31033
imp 302 31034
all 31035
= 113 31024
imp 31037 89
all 31038
imp 31039 89
imp 31040 89
imp 31036 31041
imp 31042 89
imp 31043 89
imp 31028 31044
imp 31045 89
spec 31021 30332 3034
spec 308 6 17579
mp 302 31048 3034
mp 4541 31049 4790
mp 31028 3034 31050
imp 30892 89
= 70 112
imp 31053 89
all 31054
imp 31055 89
= 70 148
imp 31057 89
all 31058
imp 31059 89
imp 31056 31060
spec 322 1 3034
spec 321 5 31062
spec 31061 168 31063
imp 421 473
imp 302 31065
spec 31066 1 3034
mp 302 31067 3034
spec 324 17 28521
spec 209 168 26322
mp 30945 31070 3034
mp 31052 31071 3034
mp 360 31069 31072
mp 337 31068 31073
mp 341 31064 31074
mp 31033 3034 31075
intro 31076
= 64 31024
spec 31031 5 3034
= 15141 31029
subst 5059 1 168 3034 5061
* 1 356
= 361 31082
spec 66 168 3034
spec 31083 5 31084
subst 31080 168 1 31081 31085
mp 31078 31079 31086
intro 31087
mp 31033 3034 31088
intro 31089
mp 31052 31077 31090
intro 31091
dne 31092
intro 31093
intro 31094
gen 31095
mp 31036 3034 31096
= 8 31024
imp 31098 89
all 31099
imp 31100 89
spec 6375 1 6376
spec 10182 30332 31102
mp 121 31103 3034
spec 332 1 3034
spec 331 6 31105
mp 4541 31106 4790
mp 31101 31104 31107
mp 31040 31097 31108
intro 31109
mp 31043 31051 31110
intro 31111
mp 31046 31047 31112
intro 31113
intro 31114
mp 121 3034 3034
intro 31116
intro 31117
mp 346 3034 31118
intro 31119
dne 31120
mp 121 31115 31121
intro 31122
mp 344 3034 3034
intro 31124
intro 31125
mp 346 3034 31126
intro 31127
dne 31128
mp 344 31123 31129
intro 31130
mp 347 3034 3034
intro 31132
intro 31133
mp 349 3034 31134
intro 31135
dne 31136
mp 347 31131 31137
intro 31138
mp 349 3034 25005
intro 31140
dne 31141
mp 302 31139 31142
intro 31143
mp 350 31144 3034
mp 31023 3034 31145
intro 31146
gen 31147
mp 352 3034 31148
intro 31149
dne 31150
intro 31151
gen 31152
mp 30958 31007 31153
gen 31154
mp 355 30941 31155
intro 31156
+ 3553 1
= 31158 69
imp 31159 89
all 31160
imp 31161 89
= 25 3553
imp 31163 89
all 31164
imp 31165 89
= 113 3556
imp 31167 89
all 31168
imp 31169 89
+ 3556 1
= 31171 5
imp 31172 89
all 31173
imp 31174 89
imp 31175 121
imp 31170 31176
spec 10183 1680 10184
spec 31177 59 31178
= 5 1680
spec 16873 1680 16874
= 1 3553
refl 1680
law 31183
subst 31182 1680 5 5745 31184
mp 31180 31181 31185
mp 31166 31179 31186
= 31171 148
imp 31188 89
all 31189
imp 31190 89
imp 302 31191
imp 3904 31192
all 18959
spec 17170 5 17171
spec 31194 51 31195
spec 31193 1 31196
mp 25036 31197 25038
mp 302 31198 3034
mp 31162 31187 31199
intro 31200
gen 31201
gen 31202
mp 333 31157 31203
intro 31204
+ 3809 1
= 31206 3805
imp 31207 89
all 31208
imp 31209 89
= 6106 18
imp 31211 89
all 31212
imp 31213 89
imp 31214 10180
all 31215
spec 166 5 3034
spec 31216 1 31217
spec 164 51 31218
= 169 3805
imp 31220 89
all 31221
imp 31222 89
= 31206 168
imp 31224 89
all 31225
imp 31226 89
+ 6062 1
= 31228 356
imp 31229 89
all 31230
imp 31231 89
= 31228 5
imp 31233 89
all 31234
imp 31235 89
imp 4491 31236
imp 31232 31237
+ 6093 1
= 31239 17
imp 31240 89
all 31241
imp 31242 89
= 31239 5
imp 31244 89
all 31245
imp 31246 89
imp 108 31247
imp 31243 31248
all 31249
spec 125 3805 3034
spec 31250 6 31251
spec 31238 10033 31252
= 3805 6
imp 3811 31236
spec 110 3805 3034
spec 31255 6 31256
subst 30892 6 3775 3828 30894
subst 3811 3775 6 31258 3808
mp 31254 31257 31259
mp 31227 31253 31260
= 7 3805
imp 31262 89
all 31263
imp 31264 89
imp 186 4491
imp 19787 31266
spec 4500 193 4501
spec 31267 10033 31268
mp 173 31269 3034
= 193 10033
imp 10032 186
spec 110 193 3034
spec 31272 10033 31273
subst 10036 10033 289 10035 10050
subst 10032 289 10033 31275 10052
mp 31271 31274 31276
mp 31265 31270 31277
mp 31223 31261 31278
mp 31210 31219 31279
intro 31280
gen 31281
gen 31282
mp 326 31205 31283
intro 31284
= 3579 406
imp 31286 89
all 31287
imp 31288 89
* 112 64
= 31290 69
spec 31287 64 3034
* 127 3524
= 31293 1
* 311 5
* 1443 17
= 31296 15141
refl 31295
law 31298
subst 31297 311 17 3034 31299
= 1 31296
spec 3716 5 5986
subst 31301 31295 31290 31302 31299
subst 31294 31295 69 31300 31303
mp 31291 31292 31304
intro 31305
mp 31289 3034 31306
intro 31307
gen 31308
mp 314 3034 31309
intro 31310
dne 31311
intro 31312
gen 31313
gen 31314
gen 31315
mp 323 31285 31316
intro 31317
+ 18090 1
= 31319 69
imp 31320 89
all 31321
imp 31322 89
= 289 18090
imp 31324 89
all 31325
imp 31326 89
= 31319 5
imp 31328 89
all 31329
imp 31330 89
imp 31331 302
imp 31327 31332
spec 10351 18090 10352
spec 31333 59 31334
= 51 18090
imp 17952 302
spec 110 51 3034
spec 31337 18090 31338
= 1 18090
refl 18090
law 31341
subst 31340 18090 51 18091 31342
mp 31336 31339 31343
mp 31327 31335 31344
= 31319 148
imp 31346 89
all 31347
imp 31348 89
imp 302 31349
imp 550 31350
= 26501 1443
imp 31352 89
all 31353
imp 31354 89
imp 108 31355
imp 417 31356
all 31357
spec 26516 5 26517
spec 31358 51 31359
spec 31351 1 31360
mp 298 31361 3034
mp 302 31362 3034
mp 31323 31345 31363
intro 31364
intro 31365
gen 31366
gen 31367
mp 310 31318 31368
intro 31369
gen 10356
mp 294 31370 31371
intro 31372
= 51 225
imp 31374 89
all 31375
imp 31376 89
imp 31377 89
imp 223 31378
imp 31379 89
= 51 244
imp 31381 89
all 31382
imp 31383 89
imp 31384 89
imp 242 31385
imp 31386 89
s 5965
+ 31388 1
= 31389 258
imp 31390 89
all 31391
imp 31392 89
+ 263 5965
= 51 31394
imp 31395 89
all 31396
imp 31397 89
imp 31398 89
imp 31393 31399
imp 31400 89
imp 31387 31401
imp 236 31402
all 31403
all 31404
imp 31380 89
imp 31405 31406
imp 31407 89
imp 31408 89
imp 31380 31409
imp 31410 89
imp 31411 89
all 31412
imp 31413 89
spec 285 51 3034
s 18090
= 217 31416
imp 31417 89
all 31418
imp 31419 89
* 1 31416
+ 31421 51
= 51 31422
imp 31423 89
all 31424
imp 31425 89
imp 31426 89
imp 31420 31427
imp 31428 89
* 168 51
s 31430
= 7 31431
imp 31432 89
all 31433
imp 31434 89
* 1 31431
+ 31436 5
= 51 31437
imp 31438 89
all 31439
imp 31440 89
imp 31441 89
imp 31435 31442
imp 31443 89
+ 17694 1
* 256 51
s 31446
= 31445 31447
imp 31448 89
all 31449
imp 31450 89
* 1 31447
+ 31452 15633
= 51 31453
imp 31454 89
all 31455
imp 31456 89
imp 31457 89
imp 31451 31458
imp 31459 89
imp 31444 31460
imp 236 31461
all 31462
all 31463
imp 31429 89
imp 31464 31465
imp 31466 89
imp 31467 89
imp 31429 31468
imp 31469 89
spec 31412 51 3034
+ 216 0
= 31472 31416
spec 31418 0 3034
= 31472 1
= 1 31416
= 31416 1
= 31416 193
refl 31416
law 31479
subst 31478 18090 51 18091 31480
subst 31477 216 13271 13315 31481
subst 31476 31416 13271 31482 31480
+ 13271 0
add0 13271
law 31485
= 31472 10038
refl 31472
law 31488
subst 31487 216 13271 13315 31489
subst 31475 31484 13271 31486 31490
subst 31475 13271 31416 31483 31491
mp 31473 31474 31492
intro 31493
mp 31420 3034 31494
* 0 31416
+ 31496 51
= 51 31497
spec 31424 0 3034
= 1 31497
= 31497 1
+ 0 51
spec 3 51 3034
= 31497 10033
= 31496 1
* 0 13271
spec 49 13271 3034
= 31496 48
refl 31496
law 31509
subst 31508 31416 13271 31482 31510
subst 31505 31506 0 31507 31511
refl 31497
law 31513
subst 31504 31496 0 31512 31514
subst 31501 31502 51 31503 31515
subst 31500 31497 51 31516 31514
mp 31498 31499 31517
intro 31518
mp 31426 31495 31519
intro 31520
mp 31429 3034 31521
mp 31464 3034 25096
mp 31429 31523 31521
intro 31524
mp 31467 31522 31525
intro 31526
mp 31470 31471 31527
intro 31528
mp 31414 31415 31529
intro 31530
gen 31531
mp 288 31373 31532
intro 31533
spec 4500 1 4501
spec 23287 5 31535
spec 24048 1 24049
mp 108 31537 3034
mp 187 31538 3034
mp 186 31536 31539
mp 204 31540 3034
mp 25081 25082 31541
intro 31542
dne 31543
intro 31544
intro 31545
gen 31546
gen 31547
mp 215 31534 31548
intro 31549
mp 192 30647 3034
spec 1482 1 3034
+ 618 5
= 31553 1
= 1 133
refl 135
law 31556
subst 31555 135 17 3034 31557
subst 1395 17 135 31558 12657
= 31553 128
+ 51 3781
+ 112 193
+ 127 6
= 1 31563
= 31563 1
+ 127 3775
= 31566 1
+ 51 6105
= 31568 289
spec 17847 1 17848
refl 6089
law 31571
subst 31569 113 3781 31570 31572
+ 127 289
+ 51 128
= 31574 31575
spec 27245 51 27246
spec 31576 1 31577
subst 31567 6089 31561 31573 31578
= 31563 128
refl 31562
law 31581
subst 31580 193 289 10052 31582
subst 31565 6088 31561 31579 31583
subst 31564 31562 31561 31584 31582
+ 6035 1
+ 6086 5
= 31587 1
+ 6086 1
= 31589 31575
spec 10026 112 10027
spec 31590 1 31591
subst 31588 6089 31561 31573 31592
= 31553 13
refl 722
law 31595
subst 31594 356 6035 17862 31596
subst 31554 31586 31561 31593 31597
subst 31554 31561 31562 31585 31598
subst 31560 193 5 23438 31599
subst 31554 135 17 31559 31600
mp 17091 31552 31601
intro 31602
mp 1484 3034 31603
intro 31604
gen 31605
mp 196 31551 31606
intro 31607
dne 31608
mp 17094 3034 31609
intro 31610
= 112 113
subst 31612 0 1 5062 5783
subst 1042 25 5 3034 31613
mp 37 3034 31614
intro 31615
dne 31616
mp 17094 3034 31617
intro 31618
mp 192 31611 31619
intro 31620
dne 31621
mp 17094 3034 31622
intro 31623
gen 31624
mp 107 3034 31625
intro 31626
dne 31627
intro 31628
intro 31629
gen 31630
gen 31631
mp 211 31550 31632
intro 31633
= 8 168
imp 31635 89
all 31636
imp 31637 89
imp 1228 31638
all 31639
imp 206 31640
all 31641
imp 97 89
imp 31643 2531
all 31644
ind 206
mp 97 3034 6390
intro 31647
dne 31648
intro 31649
gen 31650
mp 31645 31646 31651
= 25 356
imp 31653 89
all 31654
imp 31655 89
spec 175 1 3034
spec 174 17 31657
imp 31015 421
spec 31659 1 3034
spec 10778 1 10779
mp 121 31661 3034
subst 1923 193 5 23438 31662
mp 17094 3034 31663
intro 31664
mp 345 31660 31665
mp 337 31658 31666
subst 31011 193 5 23438 31667
mp 31656 3034 31668
intro 31669
gen 31670
mp 196 31551 31671
intro 31672
dne 31673
mp 31638 3034 31674
intro 31675
spec 97 6 3034
subst 30945 0 1 5062 31677
mp 31638 3034 31678
intro 31679
mp 192 31676 31680
intro 31681
dne 31682
intro 31683
gen 31684
intro 31685
gen 31686
mp 31642 31652 31687
mp 207 31634 31688
intro 31689
= 193 0
imp 31691 89
= 6 193
imp 31693 89
all 31694
imp 31695 89
imp 31692 31696
imp 198 31697
all 31698
imp 23386 89
= 0 193
imp 31701 89
all 31702
imp 31703 89
imp 31700 31704
ind 198
mp 23386 3034 6393
intro 31707
dne 31708
intro 31709
mp 31705 31706 31710
= 193 193
spec 31694 1 3034
refl 193
law 31714
mp 31712 31713 31715
intro 31716
intro 31717
intro 31718
gen 31719
mp 31699 31711 31720
mp 199 31690 31721
intro 31722
mp 186 31536 3034
spec 110 1 3034
spec 109 5 31725
subst 1414 5 1 3034 5956
mp 5059 31726 31727
mp 204 31724 31728
mp 25081 25082 31729
intro 31730
intro 31731
gen 31732
gen 31733
mp 190 31723 31734
intro 31735
nz 1
law 31737
+ 5 193
= 31739 3812
+ 1 6
= 31741 10038
= 6 0
imp 31742 31743
+ 1 168
= 31745 13
= 168 5
imp 31746 31747
all 31748
spec 46 193 3034
spec 31749 0 31750
spec 31744 5 31751
+ 17 6
= 31753 1
= 1 3814
refl 3812
law 31756
subst 31755 3812 5 3818 31757
subst 29196 5 3812 31758 3034
+ 17 3775
= 31760 1
spec 3613 1 3619
subst 31761 10024 29193 29203 31762
= 31753 25
refl 31739
law 31765
subst 31764 193 289 10052 31766
subst 31754 10060 29193 31763 31767
subst 31754 29193 7 29214 31768
subst 31754 7 3812 31759 31769
mp 31740 31752 31770
mp 31691 31738 31771
mp 89 3034 31772
intro 31773
gen 31774
mp 179 3034 31775
intro 31776
dne 31777
intro 31778
gen 31779
mp 182 31736 31780
intro 31781
spec 19785 1 3034
= 19303 193
= 1 135
refl 25
law 31786
subst 31785 25 5 3034 31787
subst 1414 5 25 31788 5956
= 19303 1
+ 51 42
s 25
= 1 19304
= 19304 1
+ 42 51
+ 8165 51
= 31796 1
+ 1 3777
spec 10061 17 10063
+ 1 3809
+ 5 6062
= 31801 8
refl 31800
law 31803
subst 31802 3809 3777 6061 31804
= 8166 3615
spec 22 17 26872
spec 31806 51 31807
subst 31797 31800 31798 31805 31808
subst 31797 31798 31791 31799 31809
s 42
= 1 31796
+ 42 0
s 31813
+ 8165 0
s 31815
= 31816 193
add0 42
law 31818
refl 31814
law 31820
subst 31817 31813 42 31819 31821
addS 42 0
law 31823
subst 31797 31814 31811 31822 31824
refl 31795
law 31826
subst 31812 31795 31811 31825 31827
= 19304 193
refl 31792
law 31830
subst 31829 25 42 15731 31831
subst 31794 31811 31795 31828 31832
subst 31794 31795 31791 31810 31833
subst 31793 31792 31791 31834 31831
+ 6035 5
= 31836 1
+ 51 135
= 31838 289
refl 3612
law 31840
subst 31839 25 42 15731 31841
= 31586 6089
spec 10026 17 10027
spec 31843 1 31844
subst 31837 3612 31791 31842 31845
= 19303 13
refl 169
law 31848
subst 31847 168 3777 6076 31849
subst 31790 29204 31791 31846 31850
subst 31790 31791 31792 31835 31851
subst 31784 25 5 31789 31852
mp 170 31783 31853
intro 31854
mp 19787 3034 31855
intro 31856
gen 31857
mp 107 3034 31858
intro 31859
dne 31860
intro 31861
gen 31862
gen 31863
mp 176 31782 31864
intro 31865
spec 130 1 3034
+ 113 5
= 31868 18
= 6106 113
= 6105 112
imp 31870 31871
= 12066 8
= 12065 5
imp 31873 31874
all 31875
spec 40 113 3034
spec 31876 17 31877
spec 31872 5 31878
+ 6105 17
= 31880 1
+ 1 8165
+ 133 5
= 1 31883
= 31883 1
+ 6029 5
= 31886 1
+ 5 3781
spec 32 112 27106
+ 17 6105
= 31890 25
refl 3615
law 31892
subst 31891 113 3781 31570 31893
+ 17 128
= 8262 31895
spec 3638 112 3639
spec 31896 1 31897
subst 31887 3615 31888 31894 31898
subst 31887 31888 31882 31889 31899
= 31883 13
spec 17847 5 17848
refl 159
law 31903
subst 31901 135 8165 31902 31904
subst 31885 8166 31882 31900 31905
subst 31884 159 31882 31906 31904
+ 3781 5
+ 8896 17
= 31909 1
+ 1 135
+ 5 133
= 31912 8
refl 31911
law 31914
subst 31913 135 8165 31902 31915
= 8897 3547
spec 22 112 26872
spec 31917 5 31918
subst 31910 31911 31882 31916 31919
= 31880 42
refl 31868
law 31922
subst 31921 113 3781 31570 31923
subst 31881 31908 31882 31920 31924
subst 31881 31882 159 31907 31925
subst 31881 159 18 3034 31926
mp 31869 31879 31927
mp 114 31867 31928
intro 31929
mp 132 3034 31930
intro 31931
gen 31932
mp 162 3034 31933
intro 31934
dne 31935
intro 31936
gen 31937
gen 31938
gen 31939
mp 167 31866 31940
intro 31941
= 17766 146
imp 31943 89
all 31944
imp 31945 89
= 17778 2738
imp 31947 89
all 31948
imp 31949 89
+ 15633 3579
+ 2738 31951
= 31952 146
spec 31948 31951 3034
+ 3961 64
+ 5881 31955
= 31956 1306
= 1 4408
refl 532
law 31959
subst 31958 532 127 3034 31960
subst 19420 127 532 31961 8075
* 4408 5
+ 3961 31963
+ 5881 31964
* 4408 1
= 31965 31966
= 1 6105
refl 113
law 31969
subst 31968 113 17 3034 31970
subst 1395 17 113 31971 12657
= 31965 1
+ 15633 854
+ 3996 31974
+ 64 31975
* 532 113
* 4408 6105
= 1 31978
= 31978 1
* 6433 3781
* 6507 8896
= 31982 1
+ 64 15633
+ 3996 854
+ 31984 31985
+ 3524 3961
+ 1318 13014
+ 31987 31988
= 31989 1
+ 15633 31985
+ 64 31991
+ 3961 31988
+ 3524 31993
= 31994 15179
+ 3961 17985
+ 1318 15758
= 31996 31997
spec 29616 3996 29617
spec 31998 854 31999
refl 31992
law 32001
subst 31995 31991 31975 32000 32002
+ 31987 1
+ 3524 15758
= 32004 32005
spec 15500 15633 15501
spec 32006 31985 32007
subst 31990 31992 31976 32003 32008
* 5 3781
* 252 3781
+ 32010 32011
* 17 8896
* 569 8896
+ 32013 32014
= 32015 1
+ 31984 32011
+ 31987 32014
= 32018 32004
= 32014 1
+ 3988 2738
+ 4007 5881
= 32022 1
+ 3996 2738
+ 1318 5881
= 32025 17985
spec 3727 112 3728
refl 32024
law 32028
subst 32026 2738 854 32027 32029
+ 1 5881
= 32022 32031
refl 32021
law 32033
subst 32032 3988 3996 13059 32034
subst 32023 32024 31985 32030 32035
* 569 8
+ 4007 3711
= 32037 32038
* 576 8
+ 3737 11305
= 32040 32041
all 32042
spec 74 252 3034
spec 32043 1 32044
spec 32039 112 32045
subst 32020 32021 31985 32036 32046
refl 32017
law 32048
subst 32019 32011 31985 32047 32049
+ 1 32014
= 32015 32051
= 32013 1
+ 59 15633
+ 69 3961
= 32055 17683
refl 32054
law 32057
subst 32056 59 64 15183 32058
spec 72 112 15392
subst 32053 32054 31984 32059 32060
refl 32012
law 32062
subst 32052 32010 31984 32061 32063
subst 32016 32017 31986 32050 32064
* 6507 1
+ 70 3711
= 32066 32067
spec 15199 252 15200
spec 32068 3781 32069
subst 31983 32012 31986 32065 32070
subst 31983 31986 31976 32009 32071
* 6433 113
* 6507 6105
= 32074 32066
refl 32073
law 32076
subst 32075 113 3781 31570 32077
* 1 6105
= 31978 32079
spec 10067 5 10068
refl 31977
law 32082
subst 32080 532 6433 32081 32083
subst 31980 32073 31981 32078 32084
subst 31980 31981 31976 32072 32085
subst 31979 31977 31976 32086 32083
+ 3996 15633
+ 64 32088
+ 854 32089
+ 1318 3961
+ 3524 32091
+ 13014 32092
= 32093 1
+ 854 32088
+ 64 32095
+ 13014 32091
+ 3524 32097
= 32098 15179
= 32097 1
+ 854 15633
+ 3996 32101
+ 13014 3961
+ 1318 32103
= 32104 17985
+ 13014 1
+ 1 13014
= 32106 32107
spec 15 854 3034
spec 32108 15633 32109
refl 32102
law 32111
subst 32105 32101 31974 32110 32112
+ 13014 17985
+ 1318 32106
= 32114 32115
+ 3525 8
+ 5 13862
= 32117 32118
all 32119
spec 34 854 3034
spec 32120 3996 32121
spec 32116 15633 32122
subst 32100 32102 31975 32113 32123
refl 32096
law 32125
subst 32099 32095 31975 32124 32126
+ 13014 15179
+ 3524 32106
= 32128 32129
spec 32120 64 32121
spec 32130 32088 32131
subst 32094 32096 31976 32127 32132
* 532 1
+ 15633 32134
+ 854 32135
+ 13014 31964
= 32137 32106
= 31964 1
+ 64 3996
+ 15633 32140
+ 3524 1318
+ 3961 32142
= 32143 1
+ 15633 3996
+ 64 32145
+ 3961 1318
+ 3524 32147
= 32148 15179
spec 17684 3996 17685
refl 32146
law 32151
subst 32149 32145 32088 32150 32152
+ 3961 15179
= 32154 32005
spec 29616 64 29617
spec 32155 3996 32156
subst 32144 32146 32089 32153 32157
= 31964 15758
= 31963 1
* 6433 1
* 6507 5
= 32162 1
+ 59 3988
+ 69 4007
= 32165 1
+ 64 3988
+ 3524 4007
= 32168 15179
refl 32167
law 32170
subst 32169 3988 3996 13059 32171
= 32165 27316
refl 32164
law 32174
subst 32173 59 64 15183 32175
subst 32166 32167 32140 32172 32176
spec 32068 1 32069
subst 32163 32164 32140 32177 32178
= 31963 64
refl 32134
law 32181
subst 32180 532 6433 32081 32182
subst 32160 32161 32140 32179 32183
refl 32135
law 32185
subst 32159 32134 32140 32184 32186
subst 32139 32141 32089 32158 32187
refl 32136
law 32189
subst 32138 32135 32089 32188 32190
+ 1 31964
= 31965 32192
+ 2738 32135
refl 32194
law 32195
subst 32193 2738 854 32027 32196
subst 31973 32136 32090 32191 32197
subst 31973 32090 31976 32133 32198
subst 31973 31976 31977 32087 32199
subst 31967 113 17 31972 32200
subst 31957 532 127 31962 32201
mp 31953 31954 32202
intro 32203
mp 31950 3034 32204
intro 32205
gen 32206
mp 116 3034 32207
intro 32208
dne 32209
mp 31946 3034 32210
intro 32211
gen 32212
mp 131 3034 32213
intro 32214
dne 32215
intro 32216
intro 32217
gen 32218
gen 32219
gen 32220
gen 32221
mp 158 31942 32222
intro 32223
+ 6026 1
= 32225 133
imp 32226 89
all 32227
imp 32228 89
+ 2741 1
= 32230 6026
imp 32231 89
all 32232
imp 32233 89
+ 6026 8
= 32235 133
spec 32232 8 3034
+ 2741 18
= 32238 3781
= 32238 4409
= 32238 1
+ 5 6083
+ 1 32242
+ 532 113
+ 4408 6105
= 1 32245
= 32245 1
+ 6433 3781
+ 6507 8896
= 32249 1
+ 1 6083
+ 5 32251
spec 32 6083 27106
+ 252 3781
+ 5 32254
+ 569 8896
+ 17 32256
= 32257 25
= 32256 1
+ 1 6026
+ 5 2741
= 32261 8
spec 10067 112 10068
refl 32260
law 32264
subst 32262 6026 6083 32263 32265
spec 11353 1 11354
spec 6053 112 32267
subst 32259 32260 32251 32266 32268
refl 32255
law 32270
subst 32258 32254 32251 32269 32271
+ 17 3933
= 6508 32273
spec 3638 252 3639
spec 32274 3781 32275
subst 32250 32255 32252 32272 32276
subst 32250 32252 32243 32253 32277
+ 6433 113
+ 6507 6105
= 32280 6508
refl 32279
law 32282
subst 32281 113 3781 31570 32283
+ 1 6105
= 32245 32285
refl 32244
law 32287
subst 32286 532 6433 32081 32288
subst 32247 32279 32248 32284 32289
subst 32247 32248 32243 32278 32290
subst 32246 32244 32243 32291 32288
+ 6083 13
+ 127 569
+ 32294 2505
= 32295 1
+ 1 6433
+ 112 32297
+ 5 6507
+ 127 32299
= 32300 1
+ 112 6433
+ 1 32302
+ 127 6507
+ 5 32304
= 32305 8
+ 127 25
= 32307 31895
spec 27245 5 27246
spec 32308 252 32309
refl 32303
law 32311
subst 32306 32302 32242 32310 32312
spec 3548 6433 27253
subst 32301 32303 32243 32313 32314
+ 252 13
+ 112 32316
+ 569 2505
+ 127 32318
= 32319 128
= 32318 1
+ 1 532
+ 5 4408
= 32323 8
refl 32322
law 32325
subst 32324 532 6433 32081 32326
spec 6053 5 32267
subst 32321 32322 32297 32327 32328
refl 32317
law 32330
subst 32320 32316 32297 32329 32331
+ 32294 1
+ 127 3933
= 32333 32334
+ 532 1
= 32336 27242
all 32337
spec 23 112 3034
spec 32338 252 32339
spec 32335 13 32340
subst 32296 32317 32298 32332 32341
subst 32296 32298 32243 32315 32342
+ 6083 8
+ 32294 18
= 32345 32333
refl 32344
law 32347
subst 32346 8 13 15420 32348
+ 1 18
= 32238 32350
refl 32235
law 32352
subst 32351 6026 6083 32263 32353
subst 32241 32344 32293 32349 32354
subst 32241 32293 32243 32343 32355
subst 32241 32243 32244 32292 32356
subst 32240 113 17 31972 32357
subst 32239 532 127 31962 32358
mp 32236 32237 32359
intro 32360
mp 32234 3034 32361
intro 32362
gen 32363
mp 116 3034 32364
intro 32365
dne 32366
mp 32229 3034 32367
intro 32368
gen 32369
mp 131 3034 32370
intro 32371
dne 32372
intro 32373
intro 32374
gen 32375
gen 32376
gen 32377
gen 32378
mp 145 32224 32379
intro 32380
= 3546 17
spec 12062 8 3034
+ 252 18
= 32384 1
= 32384 13
= 1 12065
subst 32387 6105 112 3034 24684
subst 9099 112 6105 32388 9108
+ 1 8896
+ 12065 5
= 1 32391
= 32391 1
+ 8317 5
= 32394 1
+ 5 6533
spec 32 127 27106
+ 17 532
= 32398 25
spec 6042 1 6043
refl 3547
law 32401
subst 32399 128 6533 32400 32402
+ 17 1044
= 8318 32404
spec 3638 127 3639
spec 32405 1 32406
subst 32395 3547 32396 32403 32407
subst 32395 32396 32390 32397 32408
= 32391 13
spec 6042 5 6043
refl 6106
law 32412
subst 32410 6105 8896 32411 32413
subst 32393 8897 32390 32409 32414
subst 32392 6106 32390 32415 32413
+ 127 13
+ 252 2505
= 32418 1
+ 5 12065
= 32420 8
refl 32285
law 32422
subst 32421 6105 8896 32411 32423
spec 6054 1 6055
spec 27244 5 32425
subst 32419 32285 32390 32424 32426
= 32384 1044
refl 3546
law 32429
subst 32428 8 13 15420 32430
subst 32385 32417 32390 32427 32431
subst 32385 32390 6106 32416 32432
subst 32386 6105 112 32389 32433
subst 32385 113 17 31972 32434
mp 32382 32383 32435
intro 32436
mp 12064 3034 32437
intro 32438
gen 32439
mp 116 3034 32440
intro 32441
dne 32442
mp 10180 3034 32443
intro 32444
gen 32445
mp 116 3034 32446
intro 32447
dne 32448
intro 32449
intro 32450
gen 32451
gen 32452
gen 32453
mp 126 32381 32454
intro 32455
= 3812 1
spec 106 0 3034
= 3814 1
subst 32459 5 1 3034 3818
mp 32457 32458 32460
intro 32461
intro 32462
gen 32463
gen 32464
mp 111 32456 32465
intro 32466
= 10033 193
spec 100 51 3034
= 1 6
subst 32470 193 289 10052 31715
subst 10037 289 193 32471 10035
mp 32468 32469 32472
intro 32473
gen 32474
mp 103 32467 32475
intro 32476
spec 95 1 3034
mp 3 32478 19519
intro 32479
gen 32480
mp 98 32477 32481
intro 32482
= 10038 1
spec 90 0 3034
mp 32484 32485 10042
intro 32486
gen 32487
mp 93 32483 32488
intro 32489
* 69 193
* 5 193
* 17 32492
= 32491 32493
imp 84 32494
all 32495
* 59 0
* 5 18158
= 32497 32498
ind 84
* 69 0
= 32501 1
= 6407 70
= 1 1647
refl 18158
law 32505
subst 32504 18158 0 18193 32506
refl 1647
law 32508
subst 32503 0 18158 32507 32509
= 1 6407
mul0 5
law 32512
subst 32511 1647 0 32513 32509
subst 5031 1647 32498 32510 32514
mul0 59
law 32516
subst 32502 0 32498 32515 32517
mp 32499 32500 32518
* 406 6
= 32520 1
+ 82 69
* 406 5
+ 32523 406
= 32524 1
+ 83 69
+ 29827 406
= 32527 1
+ 59 5
* 17 32529
+ 69 17
* 112 32531
= 32532 311
= 1 1497
mulS 5 1
law 32535
refl 32492
law 32537
subst 32534 32492 32529 32536 32538
refl 32530
law 32540
subst 32533 32529 32492 32539 32541
= 1 32532
* 112 894
+ 29827 311
= 32544 32545
spec 3582 59 3583
spec 32546 5 32547
subst 32543 32530 32526 32548 32541
subst 32528 32530 32493 32542 32549
= 32524 3794
refl 32522
law 32552
subst 32551 82 83 3034 32553
subst 32525 32526 32493 32550 32554
mulS 69 1
law 32556
subst 32521 32522 32493 32555 32557
intro 32558
gen 32559
mp 32496 32519 32560
gen 32561
gen 32562
mp 87 32490 32563
intro 32564
* 19209 5
= 32566 1
* 5 19209
= 32568 1
+ 15141 64
+ 15633 3524
= 32571 1
+ 70 64
+ 148 3524
= 32574 1507
spec 66 1 3034
spec 65 5 32576
refl 32573
law 32578
subst 32575 64 59 32577 32579
= 32571 19134
spec 65 17 32576
refl 32570
law 32583
subst 32581 15141 70 32582 32584
subst 32572 32573 77 32580 32585
* 5 113
+ 15633 59
= 32587 32588
spec 73 17 15403
spec 32589 5 32590
subst 32569 32570 77 32586 32591
* 19209 1
* 1 19209
= 32593 32594
spec 66 18 3034
spec 32595 1 32596
subst 32567 15424 77 32592 32597
gen 32598
gen 32599
gen 32600
mp 81 32565 32601
intro 32602
* 17 31739
* 17 193
+ 69 32605
= 32604 32606
imp 72 32607
all 32608
* 5 10038
+ 59 1647
= 32610 32611
ind 72
* 17 3812
= 32614 1
= 69 1
+ 59 0
+ 69 0
= 32618 894
refl 32617
law 32620
subst 32619 0 1647 32514 32621
= 1 32618
add0 59
law 32624
subst 32623 32617 59 32625 32621
subst 32616 32617 32611 32622 32626
= 32614 70
refl 32610
law 32629
subst 32628 10038 1 10042 32630
subst 32615 59 32611 32627 32631
mp 32612 32613 32632
* 112 31753
= 32634 1
* 17 9
s 18
* 112 32637
= 32638 1
+ 68 17
* 112 18
+ 32641 112
= 32642 1
+ 71 17
+ 406 148
+ 32645 112
= 32646 1
+ 70 17
+ 69 32648
+ 148 112
+ 406 32650
= 32651 915
* 112 6
= 1 32653
mulS 17 1
law 32655
refl 32605
law 32657
subst 32654 32605 32648 32656 32658
refl 32649
law 32660
subst 32652 32648 32605 32659 32661
+ 32645 1
+ 406 1507
= 32663 32664
+ 19572 1
+ 1437 8
= 32666 32667
all 32668
spec 23 69 3034
spec 32669 70 32670
spec 32665 17 32671
subst 32647 32649 32606 32662 32672
= 32642 3781
refl 32640
law 32675
subst 32674 68 71 3034 32676
subst 32643 32644 32606 32673 32677
mulS 17 8
law 32679
subst 32639 32640 32606 32678 32680
= 32634 311
addS 5 1
law 32683
refl 32604
law 32685
subst 32682 31739 9 32684 32686
subst 32635 32636 32606 32681 32687
intro 32688
gen 32689
mp 32609 32633 32690
gen 32691
gen 32692
mp 75 32603 32693
intro 32694
= 32492 30665
imp 65 32696
all 32697
= 18158 48
ind 65
= 1647 1
= 1 19521
spec 49 1 3034
refl 48
law 32704
subst 32702 48 0 32703 32705
subst 32701 0 48 32706 18193
mp 32699 32700 32707
= 1497 1
= 32531 1
+ 64 5
* 6 17
= 1 32712
spec 62 1 3034
spec 61 5 32714
refl 30665
law 32716
subst 32713 30665 32711 32715 32717
= 32531 42
refl 32529
law 32720
subst 32719 59 64 3034 32721
subst 32710 32711 30665 32718 32722
subst 32709 32529 30665 32723 32536
intro 32724
gen 32725
mp 32698 32708 32726
gen 32727
mp 67 32695 32728
intro 32729
* 6 193
+ 32492 193
= 32731 32732
imp 61 32733
all 32734
+ 18158 0
= 30774 32736
ind 61
= 30778 1
+ 1647 0
= 1 32740
add0 18158
law 32742
refl 32736
law 32744
subst 32741 32736 18158 32743 32745
subst 5031 18158 32736 32746 32507
subst 32739 0 32736 32747 30782
mp 32737 32738 32748
* 168 6
= 32750 1
+ 19800 168
= 32752 1
+ 60 6
+ 69 5
+ 32755 168
= 32756 1
+ 60 5
s 32758
+ 32755 17
s 32760
= 32761 1
+ 32529 1
s 32763
+ 32531 5
s 32765
= 32766 1
+ 32529 193
+ 32531 6
= 32769 31741
refl 32768
law 32771
subst 32770 32529 32492 32539 32772
= 1 32769
addS 32529 1
law 32775
subst 32774 32768 32764 32776 32772
subst 32767 32768 32732 32773 32777
= 32761 193
+ 32755 1
+ 894 5
= 32780 32781
+ 502 1
+ 915 5
= 32783 32784
all 32785
spec 29 59 3034
spec 32786 1 32787
spec 32782 5 32788
refl 32759
law 32790
subst 32779 32758 32763 32789 32791
subst 32762 32764 32732 32778 32792
addS 60 5
law 32794
subst 32757 32759 32732 32793 32795
= 32752 31745
subst 32797 58 60 3034 30899
subst 32753 32754 32732 32796 32798
mulS 6 1
law 32800
subst 32751 30897 32732 32799 32801
intro 32802
gen 32803
mp 32735 32749 32804
gen 32805
mp 63 32730 32806
intro 32807
* 51 193
= 32809 193
imp 56 32810
all 32811
* 51 0
= 32813 0
ind 56
mul0 51
law 32816
mp 32814 32815 32817
* 51 6
= 32819 1
+ 55 51
+ 218 51
= 32822 1
+ 55 0
s 32824
+ 218 0
s 32826
= 32827 1
s 55
= 219 193
refl 32829
law 32831
subst 32830 55 1 3034 32832
= 32827 193
add0 55
law 32835
refl 32825
law 32837
subst 32834 32824 55 32836 32838
subst 32828 32829 193 32833 32839
addS 55 0
law 32841
subst 32823 32825 193 32840 32842
mulS 51 1
law 32844
subst 32820 32821 193 32843 32845
intro 32846
gen 32847
mp 32812 32818 32848
mp 57 32808 32849
intro 32850
= 1680 1
+ 18158 1
+ 1647 5
= 32854 1
= 32854 13
refl 32853
law 32857
subst 32856 18158 0 18193 32858
subst 32855 2 1 19519 32859
mulS 1 0
law 32861
subst 32852 32853 1 32860 32862
gen 32863
mp 54 32851 32864
intro 32865
* 0 193
= 32867 0
imp 49 32868
all 32869
* 0 0
= 32871 0
ind 49
mul0 0
law 32874
mp 32872 32873 32875
* 0 6
= 32877 1
+ 48 0
+ 19521 0
= 32880 1
add0 48
law 32882
subst 32881 48 0 3034 32883
mulS 0 1
law 32885
subst 32878 32879 0 32884 32886
intro 32887
gen 32888
mp 32870 32876 32889
mp 50 32866 32890
intro 32891
= 113 25
imp 32893 20176
= 128 8
imp 32895 19587
all 32896
spec 40 17 3034
spec 32897 5 32898
spec 32894 1 32899
= 135 1
= 8165 1
spec 14 5 10034
subst 32902 13 8 32903 3034
subst 32901 42 8 32904 15731
mp 36 32900 32905
intro 32906
gen 32907
gen 32908
gen 32909
mp 47 32892 32910
intro 32911
+ 17 193
= 32913 31739
imp 32914 37
imp 38 32915
all 32916
= 3812 10038
imp 32918 104
ind 38
subst 32459 10038 1 10042 3034
subst 1450 3812 1 32921 31758
intro 32922
mp 32919 32920 32923
= 31792 9
inj 25 8
law 32926
+ 112 6
= 32928 1
subst 32929 31739 9 32684 3034
= 1 32928
addS 17 1
law 32932
refl 32913
law 32934
subst 32931 32913 31792 32933 32935
subst 31794 32913 9 32930 32936
mp 32925 32927 32937
mp 36 3034 32938
intro 32939
intro 32940
gen 32941
mp 32917 32924 32942
gen 32943
gen 32944
mp 41 32912 32945
intro 32946
+ 112 18
= 32948 1
+ 19209 5
= 32950 1
= 2245 27458
spec 3638 17 3639
spec 32952 1 32953
= 32950 13
spec 3782 5 3783
refl 19
law 32957
subst 32955 18 2505 32956 32958
subst 32951 2506 31 32954 32959
= 1 32950
+ 19209 1
= 32962 27457
spec 6108 5 6109
spec 32963 1 32964
subst 32961 19 20 32965 32958
subst 32949 19 31 32960 32966
gen 32967
gen 32968
gen 32969
mp 35 32947 32970
intro 32971
+ 17 13
+ 135 17
= 1 32974
spec 6108 1 6109
spec 3637 5 32976
refl 26
law 32978
subst 32975 26 32973 32977 32979
= 32948 113
refl 20
law 32982
subst 32981 8 13 15420 32983
subst 32949 32973 26 32980 32984
subst 32951 20 26 32985 32965
gen 32986
gen 32987
gen 32988
mp 30 32972 32989
intro 32990
+ 18 193
+ 17 31739
= 32992 32993
imp 21 32994
all 32995
+ 8 0
+ 5 10038
= 32997 32998
ind 21
+ 18 0
= 33001 1
= 18 25
= 1 3812
refl 10038
law 33005
subst 33004 10038 1 10042 33006
refl 8
law 33008
subst 33003 1 10038 33007 33009
add0 8
law 33011
subst 33002 8 32998 33010 33012
mp 32999 33000 33013
+ 19209 6
= 33015 1
s 19
s 32950
= 33018 1
s 20
s 32948
= 33021 1
+ 17 9
+ 112 32637
= 33024 113
= 1 31753
subst 33026 31739 9 32684 31766
refl 33023
law 33028
subst 33025 9 31739 33027 33029
= 1 33024
addS 17 8
law 33032
subst 33031 33023 33020 33033 33029
subst 33022 33023 32993 33030 33034
= 33018 193
refl 33017
law 33037
subst 33036 19 20 3034 33038
subst 33019 33020 32993 33035 33039
addS 18 1
law 33041
subst 33016 33017 32993 33040 33042
intro 33043
gen 33044
mp 32996 33014 33045
gen 33046
gen 33047
mp 24 32991 33048
intro 33049
= 31739 29188
imp 14 33051
all 33052
= 10038 2
ind 14
= 1 6490
refl 2
law 33057
subst 33056 2 1 19519 33058
subst 32457 1 2 33059 10042
mp 33054 33055 33060
= 32637 1
s 13
= 1 29191
spec 11 1 3034
spec 10 5 33065
subst 33064 29188 33063 33066 29219
= 32637 193
refl 9
law 33069
subst 33068 8 13 3034 33070
subst 33062 33063 29188 33067 33071
subst 31754 9 29188 33072 32684
intro 33073
gen 33074
mp 33053 33061 33075
gen 33076
mp 16 33050 33077
intro 33078
+ 6 193
s 31739
= 33080 33081
imp 10 33082
all 33083
+ 193 0
= 33085 10039
ind 10
+ 6 0
= 33088 1
subst 31693 1 10038 33007 31715
add0 193
law 33091
subst 33089 193 10039 33090 33092
mp 33086 33087 33093
+ 168 6
= 33095 1
s 7
s 29194
= 33098 1
s 9
s 32637
= 33101 193
refl 33100
law 33103
subst 33102 9 31739 33027 33104
= 33098 193
refl 33097
law 33107
subst 33106 7 9 3034 33108
subst 33099 33100 33081 33105 33109
addS 6 1
law 33111
subst 33096 33097 33081 33110 33112
intro 33113
gen 33114
mp 33084 33094 33115
gen 33116
mp 12 33079 33117
intro 33118
+ 0 193
= 33120 193
imp 3 33121
all 33122
+ 0 0
= 33124 0
ind 3
add0 0
law 33127
mp 33125 33126 33128
+ 0 6
= 33130 1
s 2
s 6490
= 33133 193
refl 33132
law 33135
subst 33134 2 1 3034 33136
addS 0 1
law 33138
subst 33131 33132 193 33137 33139
intro 33140
gen 33141
mp 33123 33129 33142
mp 4 33119 33143"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 8
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 6
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 3
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 1
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 1
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 1
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 5
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 5
theorem result17 : part17.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part17.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 6 result9
    (link Peanis.Theory.pa target part9.rest 8 result10
    (link Peanis.Theory.pa target part10.rest 6 result11
    (link Peanis.Theory.pa target part11.rest 3 result12
    (link Peanis.Theory.pa target part12.rest 1 result13
    (link Peanis.Theory.pa target part13.rest 1 result14
    (link Peanis.Theory.pa target part14.rest 1 result15
    (link Peanis.Theory.pa target part15.rest 5 result16
    (link Peanis.Theory.pa target part16.rest 5 result17 bodyOk))))))))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + n2)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ n0)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (n15 * n7)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n7))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n9 = 0) → (n10 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n9) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n9) → False)) → False) → ((((n9 * n10) + n12) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((((((((Nat.succ (Nat.succ n0)) = 0) → (n11 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ (Nat.succ n0))) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ (Nat.succ n0))) → False)) → False) → (((((Nat.succ (Nat.succ n0)) * n11) + n12) = (n10 + ((Nat.succ n0) * n7))) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n7) → False)) → False) → (n8 = n11)) → ((((∀ n12 : Nat, (((n7 + n12) = n11) → False)) → False) → (n8 = n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n7 : Nat, ((n4 = ((n7 * (Nat.succ ((Nat.succ 0) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n5))) → False)) → False) → (((∀ n10 : Nat, ((n4 = ((n10 * (Nat.succ ((Nat.succ n7) * n5))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) → False)) → False) → (((∀ n10 : Nat, ((n4 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ n0)) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ (n16 * n8)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * n8))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n10 = 0) → (n11 = 0)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n10) → False)) → False) → ((∀ n13 : Nat, (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n10) → False)) → False) → ((((n10 * n11) + n13) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((((((((Nat.succ (Nat.succ n0)) = 0) → (n12 = 0)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = (Nat.succ (Nat.succ n0))) → False)) → False) → ((∀ n13 : Nat, (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ (Nat.succ n0))) → False)) → False) → (((((Nat.succ (Nat.succ n0)) * n12) + n13) = (n11 + ((Nat.succ n0) * n8))) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n8) → False)) → False) → (n9 = n12)) → ((((∀ n13 : Nat, (((n8 + n13) = n12) → False)) → False) → (n9 = n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n7 : Nat, ((n4 = ((n7 * (Nat.succ ((Nat.succ n2) * n5))) + n6)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((n3 + n7) = n2) → False)) → False) → (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ (Nat.succ n0))) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n6)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n6))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((n7 + n8) = n1) → False)) → False)))) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ (Nat.succ n0))) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * (Nat.succ n3))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * (Nat.succ n3)))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n8 : Nat, ((((Nat.succ n1) + n8) = n7) → False)) → False))) → (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ (Nat.succ n0))) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * (Nat.succ n6))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * (Nat.succ n6)))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n8 : Nat, ((((Nat.succ n1) + n8) = n7) → False)) → False)))) → False)) → False))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ (Nat.succ n0))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ n1))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ n1)))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n2) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n1) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ n2)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ n2)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n4) → False)) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n2) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n3 = 0) → (n4 = 0)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n3) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n3) → False)) → False) → ((((n3 * n4) + n7) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ n0) = 0) → (n5 = 0)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ n0)) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ n0)) → False)) → False) → (((((Nat.succ n0) * n5) + n7) = (n4 + (n0 * n2))) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ n0)) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * (Nat.succ n5))) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * (Nat.succ n5)))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n7 : Nat, ((((Nat.succ n1) + n7) = n6) → False)) → False))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n2) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ n0)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n3)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n9))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n2)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((n4 + n8) = n1) → False)) → False) → (((((n5 = 0) → (n6 = 0)) → ((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n5) → False)) → False) → ((∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n5) → False)) → False) → ((((n5 * n6) + n8) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ n0) = 0) → (n7 = 0)) → ((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ n0)) → False)) → False) → ((∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ n0)) → False)) → False) → (((((Nat.succ n0) * n7) + n8) = (n6 + (n0 * n2))) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n8 : Nat, (((n3 + n8) = n7) → False)) → False))))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + n2)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ n0))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ (n15 * n7)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n7))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n13))) + n9)))))))) ∧ ((((n9 = 0) → (n10 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n9)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n9)) ∧ (((n9 * n10) + n12) = n1))))) ∧ (((((Nat.succ (Nat.succ n0)) = 0) → (n11 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ (Nat.succ n0)))) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ (Nat.succ n0)))) ∧ ((((Nat.succ (Nat.succ n0)) * n11) + n12) = (n10 + ((Nat.succ n0) * n7))))))) ∧ (((∃ n12 : Nat, (((Nat.succ n11) + n12) = n7)) → (n8 = n11)) ∧ ((∃ n12 : Nat, ((n7 + n12) = n11)) → (n8 = n7)))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n7 : Nat, (n4 = ((n7 * (Nat.succ ((Nat.succ 0) * n5))) + n3)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n5)))) ∧ (∃ n10 : Nat, (n4 = ((n10 * (Nat.succ ((Nat.succ n7) * n5))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n5)))) ∧ (∃ n10 : Nat, (n4 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) + n9)))) → (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ n0))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ (n16 * n8)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * n8))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n14))) + n10)))))))) ∧ ((((n10 = 0) → (n11 = 0)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n10)) → (∃ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n10)) ∧ (((n10 * n11) + n13) = n1))))) ∧ (((((Nat.succ (Nat.succ n0)) = 0) → (n12 = 0)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = (Nat.succ (Nat.succ n0)))) → (∃ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ (Nat.succ n0)))) ∧ ((((Nat.succ (Nat.succ n0)) * n12) + n13) = (n11 + ((Nat.succ n0) * n8))))))) ∧ (((∃ n13 : Nat, (((Nat.succ n12) + n13) = n8)) → (n9 = n12)) ∧ ((∃ n13 : Nat, ((n8 + n13) = n12)) → (n9 = n8))))))))))))))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n7 : Nat, (n4 = ((n7 * (Nat.succ ((Nat.succ n2) * n5))) + n6)))) → (((∃ n7 : Nat, ((n3 + n7) = n2)) → (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ (Nat.succ n0)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n6)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n6))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n9))) + n7)))))))) → (∃ n8 : Nat, ((n7 + n8) = n1))))) ∧ ((∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ (Nat.succ n0)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * (Nat.succ n3))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * (Nat.succ n3)))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n9))) + n7)))))))) → (∃ n8 : Nat, (((Nat.succ n1) + n8) = n7)))) → (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ (Nat.succ n0)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * (Nat.succ n6))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * (Nat.succ n6)))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n9))) + n7)))))))) → (∃ n8 : Nat, (((Nat.succ n1) + n8) = n7)))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ (Nat.succ n0)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ n1))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ n1)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n4))) + n2)))))))) → (∃ n3 : Nat, (((Nat.succ n1) + n3) = n2)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n0) + n5) = n1)) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ n2))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ n2))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) + n4)))))))) → (∃ n5 : Nat, (((Nat.succ n3) + n5) = n4)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n2)) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n3)))))))) → ((((n3 = 0) → (n4 = 0)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n3)) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n3)) ∧ (((n3 * n4) + n7) = n1))))) → (((((Nat.succ n0) = 0) → (n5 = 0)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ n0))) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ n0))) ∧ ((((Nat.succ n0) * n5) + n7) = (n4 + (n0 * n2))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ n0))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * (Nat.succ n5))) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * (Nat.succ n5)))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n8))) + n6)))))))) → (∃ n7 : Nat, (((Nat.succ n1) + n7) = n6)))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n2)) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ n0))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n3)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n3))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n9))) + n4)))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n2)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n2))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) → ((∃ n8 : Nat, ((n4 + n8) = n1)) → ((((n5 = 0) → (n6 = 0)) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n5)) → (∃ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n5)) ∧ (((n5 * n6) + n8) = n1))))) → (((((Nat.succ n0) = 0) → (n7 = 0)) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ n0))) → (∃ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ n0))) ∧ ((((Nat.succ n0) * n7) + n8) = (n6 + (n0 * n2))))))) → (∃ n8 : Nat, ((n3 + n8) = n7)))))))))))))))))))))) :=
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
