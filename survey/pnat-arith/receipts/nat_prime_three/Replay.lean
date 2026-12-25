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
s 2
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
= 12 5
imp 13 7
all 14
imp 15 7
= 3 1
imp 17 7
= 3 5
imp 18 19
imp 16 20
all 21
imp 22 7
imp 10 23
imp 24 7"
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
= 8 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 2 5
imp 88 83
all 89
imp 90 83
all 91
= 8 6
imp 93 83
all 94
imp 95 83
all 96
= 5 1
= 25 5
imp 99 83
all 100
imp 101 83
imp 98 102
all 103
all 104
v n3
+ 106 1
= 107 17
imp 108 83
all 109
imp 110 83
= 107 5
imp 112 83
all 113
imp 114 83
imp 102 115
imp 111 116
all 117
all 118
all 119
v n4
+ 121 1
= 122 106
imp 123 83
all 124
imp 125 83
+ 121 17
+ 127 1
+ 106 5
= 128 129
imp 130 83
all 131
imp 132 83
imp 102 133
imp 126 134
all 135
all 136
all 137
all 138
* 121 17
+ 140 1
* 106 5
= 141 142
imp 143 83
all 144
imp 145 83
imp 102 146
imp 126 147
all 148
all 149
all 150
all 151
s 17
+ 153 1
= 154 6
imp 155 83
all 156
imp 157 83
imp 102 158
all 159
all 160
= 7 5
imp 162 83
all 163
imp 164 83
imp 165 83
all 166
= 154 5
imp 168 83
all 169
imp 170 83
imp 98 83
imp 171 172
all 173
all 174
= 1 0
imp 176 83
s 1
= 5 178
imp 179 83
all 180
imp 181 83
imp 177 182
all 183
imp 102 83
= 8 17
imp 186 83
all 187
imp 188 83
imp 185 189
all 190
all 191
imp 172 171
imp 102 193
all 194
all 195
imp 189 98
imp 102 197
all 198
all 199
* 0 0
+ 201 1
= 202 0
imp 203 83
all 204
imp 205 83
+ 51 1
* 51 51
= 207 208
imp 209 83
all 210
imp 211 83
imp 212 83
imp 206 213
imp 214 83
= 7 17
imp 216 83
all 217
imp 218 83
imp 185 219
all 220
all 221
imp 171 83
imp 223 189
all 224
all 225
* 5 5
s 227
+ 228 1
* 6 6
= 229 230
imp 231 83
all 232
imp 233 83
all 234
+ 227 1
= 236 227
imp 237 83
all 238
imp 239 83
imp 234 83
imp 240 241
imp 242 83
all 243
= 236 17
imp 245 83
all 246
imp 247 83
= 154 230
imp 249 83
all 250
imp 251 83
imp 252 83
imp 248 253
imp 254 83
s 106
= 236 256
imp 257 83
all 258
imp 259 83
s 256
+ 261 1
= 262 230
imp 263 83
all 264
imp 265 83
imp 266 83
imp 260 267
imp 268 83
imp 269 83
all 270
imp 271 83
imp 255 272
all 273
all 274
imp 255 83
all 276
imp 277 83
all 278
= 70 5
imp 280 83
all 281
imp 282 83
= 5 51
imp 284 83
s 51
+ 286 1
= 287 5
imp 288 83
all 289
imp 290 83
= 59 17
imp 292 83
all 293
imp 294 83
= 1 51
imp 296 83
= 1 5
imp 297 298
imp 295 299
all 300
imp 301 83
imp 291 302
imp 303 83
imp 304 83
imp 172 305
imp 285 306
imp 283 307
all 308
all 309
= 287 17
imp 311 83
all 312
imp 313 83
imp 171 305
imp 314 315
imp 283 316
all 317
all 318
s 121
+ 320 1
= 321 106
imp 322 83
all 323
imp 324 83
= 207 17
imp 326 83
all 327
imp 328 83
s 140
+ 330 1
= 331 142
imp 332 83
all 333
imp 334 83
imp 102 335
imp 329 336
imp 325 337
all 338
all 339
all 340
all 341
= 7 227
imp 343 83
all 344
imp 345 83
imp 291 346
all 347
imp 255 219
imp 314 349
all 350
all 351
all 349
imp 291 353
all 354
imp 298 83
imp 356 83
imp 297 357
imp 358 83
imp 359 83
imp 295 360
imp 361 83
imp 362 83
all 363
imp 364 83
imp 305 365
imp 291 366
all 367
= 48 5
imp 369 83
all 370
imp 371 83
imp 372 176
all 373
= 5 0
imp 375 83
imp 177 376
imp 283 377
all 378
all 379
= 207 5
imp 381 83
all 382
imp 383 83
= 25 69
imp 385 83
all 386
imp 387 83
imp 384 388
all 389
all 390
imp 177 102
imp 283 392
all 393
all 394
imp 219 83
imp 291 396
imp 397 83
imp 398 83
imp 295 399
imp 400 83
imp 401 83
all 402
imp 403 83
imp 305 404
imp 291 405
all 406
* 17 17
+ 408 1
= 409 106
imp 410 83
all 411
imp 412 83
= 236 106
imp 414 83
all 415
imp 416 83
+ 256 1
= 418 230
imp 419 83
all 420
imp 421 83
imp 422 83
imp 417 423
imp 424 83
imp 425 102
imp 413 426
all 427
all 428
all 429
all 426
imp 295 83
imp 431 432
imp 291 433
all 434
imp 435 83
imp 291 436
imp 437 83
imp 304 438
imp 438 304
imp 440 83
imp 439 441
imp 442 83
all 443
= 59 106
imp 445 83
all 446
imp 447 83
imp 448 83
imp 189 449
imp 291 450
all 451
= 1 17
imp 297 453
imp 448 454
all 455
imp 456 83
imp 314 457
imp 458 83
imp 452 459
imp 252 460
imp 314 461
all 462
all 463
= 8 51
imp 465 83
all 466
imp 467 83
s 286
= 59 469
imp 470 83
all 471
imp 472 83
imp 473 83
imp 468 474
imp 291 475
all 476
s 469
+ 478 1
* 286 286
= 479 480
imp 481 83
all 482
imp 483 83
= 287 469
imp 485 83
all 486
imp 487 83
= 479 230
imp 489 83
all 490
imp 491 83
imp 189 474
imp 291 493
all 494
= 1 469
imp 297 496
imp 473 497
all 498
imp 499 83
imp 488 500
imp 501 83
imp 495 502
imp 492 503
imp 488 504
hyp
spec 463 469 506
spec 505 51 507
+ 286 51
= 509 469
spec 486 51 506
= 509 1
+ 51 51
+ 51 513
= 469 1
+ 513 51
+ 513 1
+ 51 207
= 517 518
+ 51 5
+ 520 1
+ 51 8
= 521 522
all 523
spec 23 51 506
spec 524 51 525
spec 519 51 526
s 513
= 1 516
= 516 1
+ 513 0
s 531
= 532 178
add0 513
law 534
refl 532
law 536
subst 533 531 513 535 537
addS 513 0
law 539
subst 530 532 528 538 540
refl 516
law 542
subst 529 516 528 541 543
= 469 178
= 1 513
= 513 1
+ 51 0
s 548
= 549 178
add0 51
law 551
refl 549
law 553
subst 550 548 51 552 554
addS 51 0
law 556
subst 547 549 286 555 557
refl 513
law 559
subst 546 513 286 558 560
refl 469
law 562
subst 545 286 513 561 563
subst 515 528 516 544 564
subst 515 516 514 527 565
subst 496 469 514 566 563
+ 1 51
= 509 568
refl 509
law 570
subst 569 286 513 561 571
subst 512 516 514 527 572
subst 512 514 469 567 573
mp 510 511 574
intro 575
mp 488 508 576
+ 478 0
= 578 480
spec 482 0 506
= 578 1
+ 51 514
= 1 480
= 480 1
* 513 513
= 585 1
+ 513 513
spec 519 513 526
* 51 513
+ 589 589
= 590 1
+ 513 589
= 592 517
= 589 1
+ 208 208
= 595 1
+ 51 208
= 597 207
spec 56 51 506
refl 597
law 600
subst 598 208 51 599 601
+ 1 208
= 595 603
refl 595
law 605
subst 604 208 51 599 606
subst 596 597 513 602 607
* 51 207
+ 208 55
= 609 610
* 51 8
* 51 5
+ 613 55
= 612 614
all 615
spec 74 51 506
spec 616 51 617
spec 611 51 618
subst 594 595 513 608 619
refl 592
law 621
subst 593 589 513 620 622
+ 1 589
= 590 624
refl 590
law 626
subst 625 589 513 620 627
subst 591 592 587 623 628
* 513 1
+ 55 55
= 630 631
* 520 1
+ 55 59
= 633 634
all 635
spec 80 51 506
spec 636 51 637
spec 632 513 638
subst 586 590 587 629 639
subst 586 587 582 588 640
* 513 286
= 642 630
refl 642
law 644
subst 643 286 513 561 645
* 1 286
= 480 647
refl 480
law 649
subst 648 286 513 561 650
subst 584 642 585 646 651
subst 584 585 582 641 652
subst 583 480 582 653 650
+ 582 0
add0 582
law 656
+ 1 0
= 578 658
= 478 1
+ 514 51
= 661 1
+ 51 516
= 663 207
refl 663
law 665
subst 664 516 514 527 666
+ 514 1
+ 51 517
= 668 669
spec 524 513 525
spec 670 51 671
subst 662 663 582 667 672
s 514
= 1 661
+ 514 0
s 676
= 677 178
add0 514
law 679
refl 677
law 681
subst 678 676 514 680 682
addS 514 0
law 684
subst 662 677 674 683 685
refl 661
law 687
subst 675 661 674 686 688
= 478 178
refl 478
law 691
subst 690 469 514 566 692
subst 660 674 661 689 693
subst 660 661 582 673 694
refl 578
law 696
subst 659 478 582 695 697
subst 581 655 582 657 698
subst 581 582 480 654 699
mp 579 580 700
intro 701
mp 484 577 702
= 287 51
imp 704 83
all 705
imp 706 83
spec 166 51 506
imp 102 291
imp 314 709
all 710
spec 119 286 506
spec 711 1 712
spec 710 51 713
mp 291 714 506
mp 468 715 506
mp 707 708 716
intro 717
intro 718
intro 719
gen 720
mp 477 703 721
intro 722
= 236 121
imp 724 83
all 725
imp 726 83
= 321 230
imp 728 83
all 729
imp 730 83
imp 731 83
imp 727 732
imp 733 83
imp 734 102
all 735
imp 736 449
imp 291 737
all 738
imp 739 83
imp 314 740
imp 741 83
imp 459 742
imp 742 459
imp 744 83
imp 743 745
spec 443 5 506
mp 744 506 506
intro 748
intro 749
mp 746 747 750
intro 751
dne 752
mp 314 506 506
= 8 106
imp 755 83
all 756
imp 757 83
= 59 121
imp 759 83
all 760
imp 761 83
imp 762 83
imp 758 763
imp 291 764
spec 765 1 506
mp 291 766 506
= 418 5
imp 768 83
all 769
imp 770 83
imp 771 83
imp 772 758
spec 225 5 506
spec 773 1 774
imp 734 83
all 776
spec 278 17 506
= 321 121
imp 779 83
all 780
imp 781 83
spec 166 106 506
* 256 256
+ 784 1
= 785 121
imp 786 83
all 787
imp 788 83
= 321 784
imp 790 83
all 791
imp 792 83
v n5
s 794
+ 795 1
* 320 320
= 796 797
imp 798 83
all 799
imp 800 83
+ 797 1
= 802 5
imp 803 83
all 804
imp 805 83
= 796 5
imp 807 83
all 808
imp 809 83
imp 806 810
imp 801 811
v n6
s 813
+ 814 1
= 815 17
imp 816 83
all 817
imp 818 83
= 815 5
imp 820 83
all 821
imp 822 83
imp 102 823
imp 819 824
all 825
* 153 153
spec 119 256 506
spec 826 827 828
spec 812 106 829
mp 793 830 506
= 785 227
imp 832 83
all 833
imp 834 83
= 802 408
imp 836 83
all 837
imp 838 83
= 409 5
imp 840 83
all 841
imp 842 83
imp 843 806
imp 839 844
* 795 795
+ 846 1
= 847 17
imp 848 83
all 849
imp 850 83
= 847 5
imp 852 83
all 853
imp 854 83
imp 102 855
imp 851 856
all 857
* 1 1
spec 119 827 506
spec 858 859 860
spec 845 106 861
= 321 17
imp 863 83
all 864
imp 865 83
= 321 5
imp 867 83
all 868
imp 869 83
= 802 69
imp 871 83
all 872
imp 873 83
imp 870 874
imp 866 875
= 796 106
imp 877 83
all 878
imp 879 83
* 795 17
+ 881 1
= 882 142
imp 883 83
all 884
imp 885 83
imp 102 886
imp 880 887
all 888
= 815 106
imp 890 83
all 891
imp 892 83
* 814 17
+ 894 1
= 895 142
imp 896 83
all 897
imp 898 83
imp 102 899
imp 893 900
all 901
all 902
spec 151 153 506
spec 903 1 904
spec 889 153 905
spec 876 1 906
= 418 17
imp 908 83
all 909
imp 910 83
imp 115 870
imp 325 912
= 796 17
imp 914 83
all 915
imp 916 83
imp 102 810
imp 917 918
all 919
spec 119 153 506
spec 920 5 921
spec 913 1 922
mp 911 923 506
= 236 794
imp 925 83
all 926
imp 927 83
= 796 230
imp 929 83
all 930
imp 931 83
imp 932 83
imp 928 933
imp 934 83
imp 935 115
spec 936 1 506
mp 734 937 506
mp 102 924 938
mp 771 907 939
mp 771 940 939
mp 835 862 941
mp 727 506 506
intro 943
intro 944
mp 733 506 945
intro 946
dne 947
mp 727 942 948
mp 789 831 949
mp 782 783 950
mp 83 506 951
intro 952
gen 953
mp 777 778 954
intro 955
dne 956
intro 957
mp 223 775 958
mp 189 767 959
mp 448 960 506
intro 961
intro 962
intro 963
gen 964
mp 739 754 965
intro 966
mp 742 753 967
intro 968
intro 969
intro 970
gen 971
gen 972
mp 464 723 973
intro 974
mp 291 506 506
intro 976
intro 977
mp 303 506 978
intro 979
dne 980
mp 291 506 981
imp 425 83
all 983
spec 278 5 506
= 287 106
imp 986 83
all 987
imp 988 83
= 1 106
imp 297 990
imp 762 991
all 992
imp 993 83
imp 989 994
imp 995 83
= 154 106
imp 997 83
all 998
imp 999 83
= 70 106
imp 1001 83
all 1002
imp 1003 83
* 106 1
= 1005 5
imp 1006 83
all 1007
imp 1008 83
imp 771 305
imp 989 1010
imp 1009 1011
spec 318 5 506
spec 1012 17 1013
mp 1004 1014 506
mp 314 1015 506
= 7 106
imp 1017 83
all 1018
imp 1019 83
= 418 153
imp 1021 83
all 1022
imp 1023 83
imp 171 771
imp 1024 1025
imp 102 870
imp 866 1027
all 1028
spec 119 6 506
spec 1029 178 1030
spec 1026 17 1031
= 418 6
imp 1033 83
all 1034
imp 1035 83
imp 115 1036
spec 160 5 506
spec 1037 1 1038
imp 734 115
spec 1040 1 506
mp 425 1041 506
mp 102 1039 1042
mp 158 1032 1043
= 7 121
imp 1045 83
all 1046
imp 1047 83
imp 734 1048
spec 354 17 506
mp 989 506 506
intro 1051
intro 1052
mp 995 506 1053
intro 1054
dne 1055
mp 989 1050 1056
spec 1049 1 1057
mp 425 1058 506
mp 1020 1044 1059
mp 1000 1016 1060
mp 996 1061 506
mp 83 506 1062
intro 1063
gen 1064
mp 984 985 1065
intro 1066
dne 1067
intro 1068
intro 1069
intro 1070
gen 1071
mp 435 982 1072
intro 1073
intro 1074
mp 439 506 1075
spec 406 1 506
mp 291 1077 506
mp 305 1078 506
imp 935 102
all 1080
imp 1081 763
imp 291 1082
spec 1083 1 506
= 51 1
imp 1085 83
imp 1086 291
imp 384 1087
spec 195 51 506
spec 1088 1 1089
= 0 1
imp 1091 83
imp 1092 384
imp 91 1093
spec 195 0 506
spec 1094 1 1095
spec 91 1 506
mp 91 1096 1097
= 17 0
imp 1099 83
spec 379 1 506
spec 378 17 1101
= 64 17
spec 446 5 506
* 5 17
= 1105 1
= 1 69
* 1 17
= 70 1108
spec 66 5 506
spec 1109 1 1110
refl 59
law 1112
subst 1107 59 64 1111 1113
subst 1106 59 17 506 1114
mp 1103 1104 1115
intro 1116
mp 448 1102 1117
= 0 17
= 207 106
imp 1120 83
all 1121
imp 1122 83
imp 384 1092
spec 174 0 506
spec 1124 17 1125
= 207 286
imp 1127 83
all 1128
imp 1129 83
imp 291 384
imp 1130 1131
imp 102 384
imp 329 1133
all 1134
spec 119 51 506
spec 1135 286 1136
spec 1132 17 1137
spec 96 51 506
mp 1130 1138 1139
mp 989 1140 506
mp 1123 1126 1141
refl 17
law 1143
subst 990 17 0 506 1144
mp 1119 1142 1145
intro 1146
mp 1100 1118 1147
refl 0
law 1149
subst 176 0 1 506 1150
mp 176 1148 1151
intro 1152
mp 1092 1098 1153
mp 384 1090 1154
= 5 17
= 17 1
imp 1157 83
imp 771 1158
spec 174 5 506
spec 1159 17 1160
mp 1000 1161 506
= 70 17
refl 1
law 1164
subst 298 1 51 506 1165
spec 53 5 506
subst 1163 51 1 1166 1167
subst 1107 59 5 1168 1113
subst 1157 59 17 506 1169
mp 1156 1162 1170
intro 1171
refl 51
law 1173
subst 296 51 1 506 1174
mp 296 1172 1175
intro 1176
mp 1086 1155 1177
mp 291 1084 1178
= 409 121
imp 1180 83
all 1181
imp 1182 83
* 106 106
+ 1184 1
= 1185 794
imp 1186 83
all 1187
imp 1188 83
imp 1189 936
= 409 813
imp 1191 83
all 1192
imp 1193 83
= 236 813
imp 1195 83
all 1196
imp 1197 83
= 815 230
imp 1199 83
all 1200
imp 1201 83
imp 1202 83
imp 1198 1203
imp 1204 83
imp 1205 102
imp 1194 1206
all 1207
spec 429 106 506
spec 1208 5 1209
spec 1190 1 1210
* 106 17
+ 1212 1
= 1213 121
imp 1214 83
all 1215
imp 1216 83
= 409 1212
imp 1218 83
all 1219
imp 1220 83
* 121 106
= 1185 1222
imp 1223 83
all 1224
imp 1225 83
+ 1222 1
= 1227 5
imp 1228 83
all 1229
imp 1230 83
= 1185 5
imp 1232 83
all 1233
imp 1234 83
imp 1231 1235
imp 1226 1236
* 121 121
+ 1238 1
= 1239 17
imp 1240 83
all 1241
imp 1242 83
= 1239 5
imp 1244 83
all 1245
imp 1246 83
imp 102 1247
imp 1243 1248
all 1249
spec 119 227 506
spec 1250 69 1251
spec 1237 106 1252
= 25 17
imp 1254 83
all 1255
imp 1256 83
= 25 106
imp 1258 83
all 1259
imp 1260 83
= 107 121
imp 1262 83
all 1263
imp 1264 83
* 121 5
= 1185 1266
imp 1267 83
all 1268
imp 1269 83
imp 115 1270
imp 1265 1271
= 122 794
imp 1273 83
all 1274
imp 1275 83
* 794 5
= 141 1277
imp 1278 83
all 1279
imp 1280 83
imp 102 1281
imp 1276 1282
all 1283
+ 794 1
= 1285 106
imp 1286 83
all 1287
imp 1288 83
* 794 17
+ 1290 1
= 1291 142
imp 1292 83
all 1293
imp 1294 83
imp 102 1295
imp 1289 1296
all 1297
all 1298
spec 151 5 506
spec 1299 17 1300
spec 1284 5 1301
spec 1272 5 1302
imp 111 83
= 122 5
imp 1305 83
all 1306
imp 1307 83
imp 1308 83
= 8 121
imp 1310 83
all 1311
imp 1312 83
imp 1309 1313
spec 191 17 506
spec 1314 5 1315
mp 1304 1316 506
mp 1261 1303 1317
spec 86 5 506
mp 1257 1318 1319
mp 1221 1253 1320
= 69 106
= 1212 1
imp 1323 1231
spec 104 69 506
spec 1324 106 1325
mp 1322 1326 506
mp 1217 1321 1327
mp 1183 1211 1328
mp 734 1329 506
intro 1330
gen 1331
mp 736 1179 1332
mp 448 1333 1117
mp 83 506 1334
intro 1335
all 1040
spec 1083 5 506
mp 314 1338 506
= 1185 121
imp 1340 83
all 1341
imp 1342 83
= 1239 794
imp 1344 83
all 1345
imp 1346 83
imp 935 1308
imp 1347 1348
spec 1208 17 1209
spec 1349 1 1350
= 1185 1212
imp 1352 83
all 1353
imp 1354 83
= 1239 1222
imp 1356 83
all 1357
imp 1358 83
imp 1231 1247
imp 1359 1360
* 794 794
+ 1362 1
= 1363 17
imp 1364 83
all 1365
imp 1366 83
= 1363 5
imp 1368 83
all 1369
imp 1370 83
imp 102 1371
imp 1367 1372
all 1373
spec 119 408 506
spec 1374 69 1375
spec 1361 106 1376
= 107 106
imp 1378 83
all 1379
imp 1380 83
= 122 121
imp 1382 83
all 1383
imp 1384 83
= 1239 1266
imp 1386 83
all 1387
imp 1388 83
imp 1308 1389
imp 1385 1390
= 1285 794
imp 1392 83
all 1393
imp 1394 83
= 1291 1277
imp 1396 83
all 1397
imp 1398 83
imp 102 1399
imp 1395 1400
all 1401
+ 813 1
= 1403 106
imp 1404 83
all 1405
imp 1406 83
* 813 17
+ 1408 1
= 1409 142
imp 1410 83
all 1411
imp 1412 83
imp 102 1413
imp 1407 1414
all 1415
all 1416
spec 151 17 506
spec 1417 17 1418
spec 1402 17 1419
spec 1391 5 1420
spec 86 17 506
mp 1381 1421 1422
mp 111 1423 506
mp 1355 1377 1424
mp 1217 1425 1327
mp 1343 1351 1426
mp 734 1427 506
intro 1428
gen 1429
mp 1337 1339 1430
mp 1004 1431 506
mp 83 506 1432
intro 1433
mp 185 1336 1434
intro 1435
dne 1436
mp 83 506 1437
intro 1438
gen 1439
mp 294 506 1440
intro 1441
dne 1442
intro 1443
mp 219 506 506
intro 1445
intro 1446
mp 397 506 1447
intro 1448
dne 1449
mp 219 1444 1450
intro 1451
mp 397 506 978
intro 1453
dne 1454
mp 291 1452 1455
intro 1456
mp 398 506 506
intro 1458
intro 1459
mp 400 506 1460
intro 1461
dne 1462
mp 398 1457 1463
intro 1464
mp 295 506 506
intro 1466
intro 1467
mp 400 506 1468
intro 1469
dne 1470
mp 295 1465 1471
intro 1472
mp 401 1473 506
mp 83 506 1474
intro 1475
gen 1476
mp 403 1079 1477
intro 1478
dne 1479
intro 1480
dne 1481
intro 1482
mp 435 506 506
intro 1484
intro 1485
mp 437 506 1486
intro 1487
dne 1488
mp 435 1483 1489
intro 1490
mp 437 506 978
intro 1492
dne 1493
mp 291 1491 1494
intro 1495
mp 438 1496 506
intro 1497
mp 440 1076 1498
intro 1499
gen 1500
mp 444 975 1501
intro 1502
spec 225 1 506
spec 224 5 1504
= 418 106
imp 1506 83
all 1507
imp 1508 83
spec 166 17 506
+ 230 1
= 1511 106
imp 1512 83
all 1513
imp 1514 83
= 321 827
imp 1516 83
all 1517
imp 1518 83
+ 827 1
= 1520 5
imp 1521 83
all 1522
imp 1523 83
imp 1524 870
imp 1519 1525
* 178 178
spec 920 1527 921
spec 1526 17 1528
mp 422 506 506
intro 1530
intro 1531
mp 424 506 1532
intro 1533
dne 1534
mp 422 1529 1535
= 1511 408
imp 1537 83
all 1538
imp 1539 83
= 1520 1184
imp 1541 83
all 1542
imp 1543 83
imp 1235 1524
imp 1544 1545
= 785 17
imp 1547 83
all 1548
imp 1549 83
= 785 5
imp 1551 83
all 1552
imp 1553 83
imp 102 1554
imp 1550 1555
all 1556
spec 119 1527 506
spec 1557 227 1558
spec 1546 17 1559
= 1520 142
imp 1561 83
all 1562
imp 1563 83
imp 171 1564
imp 1000 1565
= 418 121
imp 1567 83
all 1568
imp 1569 83
* 256 17
+ 1571 1
= 1572 1266
imp 1573 83
all 1574
imp 1575 83
imp 102 1576
imp 1570 1577
all 1578
* 320 17
+ 1580 1
= 1581 142
imp 1582 83
all 1583
imp 1584 83
imp 102 1585
imp 325 1586
all 1587
all 1588
spec 151 178 506
spec 1589 5 1590
spec 1579 178 1591
spec 1566 5 1592
mp 219 1593 506
mp 219 1594 506
mp 1540 1560 1595
mp 413 1596 506
mp 1515 1536 1597
mp 1509 1510 1598
intro 1599
mp 396 1505 1600
intro 1601
intro 1602
gen 1603
gen 1604
gen 1605
mp 430 1503 1606
intro 1607
spec 367 1 506
mp 291 1609 506
mp 305 1610 506
imp 1020 83
imp 291 1612
imp 1613 83
imp 1614 83
imp 448 1615
imp 1616 83
imp 1617 83
all 1618
imp 1619 83
spec 1618 1 506
spec 378 5 1101
mp 295 1622 506
= 0 5
spec 1124 5 1125
spec 1132 5 1137
mp 1130 1626 1139
mp 314 1627 506
mp 329 1625 1628
refl 5
law 1630
subst 453 5 0 506 1631
mp 1624 1629 1632
intro 1633
mp 376 1623 1634
mp 176 1635 1151
intro 1636
mp 1092 1098 1637
mp 384 1090 1638
mp 296 506 1175
intro 1640
mp 1086 1639 1641
mp 291 506 1642
spec 195 1 506
spec 194 5 1644
spec 394 1 506
spec 393 5 1646
mp 295 1647 506
mp 376 1648 1634
mp 189 1645 1649
mp 356 1650 506
mp 219 1643 1651
intro 1652
mp 398 1466 1653
intro 1654
mp 401 1621 1655
intro 1656
intro 1657
mp 356 506 506
intro 1659
intro 1660
mp 358 506 1661
intro 1662
dne 1663
mp 356 1658 1664
intro 1665
mp 297 506 506
intro 1667
intro 1668
mp 358 506 1669
intro 1670
dne 1671
mp 297 1666 1672
intro 1673
mp 359 506 506
intro 1675
intro 1676
mp 361 506 1677
intro 1678
dne 1679
mp 359 1674 1680
intro 1681
mp 361 506 1468
intro 1683
dne 1684
mp 295 1682 1685
intro 1686
mp 362 1687 506
mp 1620 506 1688
intro 1689
gen 1690
mp 364 1611 1691
intro 1692
dne 1693
intro 1694
intro 1695
gen 1696
mp 407 1608 1697
intro 1698
+ 142 1
= 1700 17
imp 1701 83
all 1702
imp 1703 83
= 107 142
imp 1705 83
all 1706
imp 1707 83
= 122 140
imp 1709 83
all 1710
imp 1711 83
= 141 5
imp 1713 83
all 1714
imp 1715 83
imp 1716 1308
imp 1712 1717
= 1285 17
imp 1719 83
all 1720
imp 1721 83
= 1285 5
imp 1723 83
all 1724
imp 1725 83
imp 102 1726
imp 1722 1727
all 1728
spec 119 17 506
spec 1729 70 1730
spec 1718 5 1731
= 122 1266
imp 1733 83
all 1734
imp 1735 83
imp 384 1736
spec 390 17 506
spec 1737 1 1738
mp 176 506 1151
intro 1740
mp 1092 1098 1741
mp 384 1739 1742
mp 1708 1732 1743
= 142 1
imp 1745 1716
spec 104 70 506
spec 1746 5 1747
mp 280 1748 506
mp 1704 1744 1749
intro 1750
* 17 0
mul0 17
law 1753
= 142 1005
refl 70
law 1756
subst 1755 1 0 506 1757
subst 1745 1752 0 1754 1758
= 1 142
subst 1760 70 5 506 1757
subst 1157 70 0 1759 1761
mp 375 506 1762
intro 1763
mp 177 1751 1764
mp 111 506 1765
intro 1766
gen 1767
mp 282 506 1768
intro 1769
dne 1770
intro 1771
intro 1772
gen 1773
gen 1774
mp 395 1699 1775
intro 1776
* 17 51
+ 1778 1
= 1779 69
imp 1780 83
all 1781
imp 1782 83
= 25 1778
imp 1784 83
all 1785
imp 1786 83
* 106 51
= 107 1788
imp 1789 83
all 1790
imp 1791 83
+ 1788 1
= 1793 5
imp 1794 83
all 1795
imp 1796 83
imp 1797 115
imp 1792 1798
= 122 17
imp 1800 83
all 1801
imp 1802 83
imp 102 1308
imp 1803 1804
all 1805
* 5 51
spec 119 5 506
spec 1806 1807 1808
spec 1799 59 1809
= 5 1807
imp 1157 115
spec 104 5 506
spec 1812 1807 1813
= 1 1778
refl 1807
law 1816
subst 1815 1807 5 1167 1817
mp 1811 1814 1818
mp 1787 1810 1819
= 1793 142
imp 1821 83
all 1822
imp 1823 83
imp 384 1824
imp 1381 1825
= 141 1266
imp 1827 83
all 1828
imp 1829 83
imp 102 1830
imp 1385 1831
all 1832
spec 1299 5 1300
spec 1833 51 1834
spec 1826 1 1835
mp 1257 1836 1319
mp 384 1837 506
mp 1783 1820 1838
intro 1839
gen 1840
gen 1841
mp 391 1777 1842
intro 1843
spec 373 1 506
subst 295 5 0 506 506
mp 372 1845 1846
mp 176 506 1847
intro 1848
intro 1849
intro 1850
gen 1851
gen 1852
mp 380 1844 1853
intro 1854
spec 49 1 506
* 0 5
= 1 1857
refl 48
law 1859
subst 1858 48 5 506 1860
subst 1157 48 0 1856 1861
mp 375 506 1862
intro 1863
gen 1864
mp 371 506 1865
intro 1866
dne 1867
intro 1868
gen 1869
mp 374 1855 1870
intro 1871
imp 453 83
imp 1873 83
imp 297 1874
imp 1875 83
imp 1876 83
imp 448 1877
imp 1878 83
imp 1879 83
all 1880
imp 1881 83
spec 1880 1 506
mp 356 1667 506
intro 1884
mp 359 1466 1885
intro 1886
mp 362 1883 1887
intro 1888
mp 1882 506 1889
intro 1890
dne 1891
intro 1892
intro 1893
gen 1894
mp 301 976 1895
intro 1896
mp 304 506 1897
intro 1898
dne 1899
intro 1900
intro 1901
gen 1902
mp 368 1872 1903
intro 1904
imp 425 1020
imp 989 1906
spec 351 5 506
spec 1907 1 1908
mp 314 1909 506
mp 255 1910 506
intro 1911
gen 1912
intro 1913
gen 1914
mp 355 1905 1915
intro 1916
imp 115 83
imp 1918 1020
spec 221 5 506
spec 1919 1 1920
= 154 17
imp 1922 83
all 1923
imp 1924 83
spec 166 5 506
= 409 17
imp 1927 83
all 1928
imp 1929 83
= 154 408
imp 1931 83
all 1932
imp 1933 83
= 418 1184
imp 1935 83
all 1936
imp 1937 83
imp 1235 771
imp 1938 1939
spec 1029 227 1030
spec 1940 5 1941
spec 347 5 506
mp 314 1943 506
mp 1934 1942 1944
= 409 227
imp 1946 83
all 1947
imp 1948 83
= 1185 408
imp 1950 83
all 1951
imp 1952 83
imp 843 1235
imp 1953 1954
spec 1250 859 1251
spec 1955 5 1956
= 1185 69
imp 1958 83
all 1959
imp 1960 83
imp 115 1961
imp 111 1962
spec 1299 1 1300
spec 149 5 1964
spec 1963 1 1965
mp 102 1966 506
mp 102 1967 506
mp 1949 1957 1968
mp 248 506 506
intro 1970
intro 1971
mp 254 506 1972
intro 1973
dne 1974
mp 248 1969 1975
mp 1930 1945 1976
mp 1925 1926 1977
intro 1978
mp 185 1921 1979
intro 1980
intro 1981
gen 1982
gen 1983
mp 352 1917 1984
intro 1985
s 613
+ 1987 1
= 1988 227
imp 1989 83
all 1990
imp 1991 83
= 7 1987
imp 1993 83
all 1994
imp 1995 83
* 51 17
s 1997
= 154 1998
imp 1999 83
all 2000
imp 2001 83
+ 1998 1
= 2003 5
imp 2004 83
all 2005
imp 2006 83
imp 2007 171
imp 2002 2008
imp 102 771
imp 911 2010
all 2011
s 55
spec 119 178 506
spec 2012 2013 2014
spec 2009 859 2015
= 178 2013
= 6 1
imp 2018 171
spec 104 178 506
spec 2019 2013 2020
= 1 1987
= 1987 1
spec 15 1 506
spec 14 51 2024
+ 5 51
= 1 2026
= 2026 1
s 658
+ 5 0
s 2030
= 2031 178
add0 1
law 2033
refl 2029
law 2035
subst 2032 658 1 2034 2036
addS 1 0
law 2038
subst 2028 2029 178 2037 2039
refl 568
law 2041
subst 2027 568 178 2040 2042
= 1987 178
spec 56 1 506
refl 2013
law 2046
subst 2044 55 1 2045 2047
subst 2023 178 568 2043 2048
subst 2023 568 207 2025 2049
subst 2022 2013 207 2050 2047
subst 2018 568 207 2025 2043
subst 2018 207 2013 2051 2052
mp 2017 2021 2053
mp 1996 2016 2054
= 2003 408
imp 2056 83
all 2057
imp 2058 83
imp 843 2007
imp 2059 2060
* 51 106
s 2062
+ 2063 1
= 2064 17
imp 2065 83
all 2066
imp 2067 83
= 2064 5
imp 2069 83
all 2070
imp 2071 83
imp 102 2072
imp 2068 2073
all 2074
spec 119 2013 506
spec 2075 859 2076
spec 2061 859 2077
= 2003 69
imp 2079 83
all 2080
imp 2081 83
imp 102 2082
imp 329 2083
imp 314 2084
= 2003 142
imp 2086 83
all 2087
imp 2088 83
imp 102 2089
imp 329 2090
imp 989 2091
all 2092
all 2093
spec 341 51 506
spec 2094 1 2095
spec 2093 1 2096
spec 2085 1 2097
mp 291 2098 506
spec 1132 1 1137
mp 1130 2100 1139
mp 291 2101 506
mp 384 2099 2102
spec 86 1 506
mp 86 2103 2104
mp 1992 2078 2105
= 859 859
= 227 1
imp 2108 843
spec 104 859 506
spec 2109 859 2110
refl 859
law 2112
mp 2107 2111 2113
mp 240 2106 2114
mp 1992 2055 2115
intro 2116
gen 2117
mp 348 1986 2118
intro 2119
= 331 1580
imp 2121 83
all 2122
imp 2123 83
* 794 106
s 2125
+ 2126 1
* 795 106
= 2127 2128
imp 2129 83
all 2130
imp 2131 83
+ 2128 1
= 2133 5
imp 2134 83
all 2135
imp 2136 83
= 2127 5
imp 2138 83
all 2139
imp 2140 83
imp 2137 2141
imp 2132 2142
* 813 121
s 2144
+ 2145 1
= 2146 17
imp 2147 83
all 2148
imp 2149 83
= 2146 5
imp 2151 83
all 2152
imp 2153 83
imp 102 2154
imp 2150 2155
all 2156
* 256 5
s 142
spec 119 2159 506
spec 2157 2158 2160
spec 2143 70 2161
+ 140 51
+ 2163 1
= 2164 1580
imp 2165 83
all 2166
imp 2167 83
= 331 2163
imp 2169 83
all 2170
imp 2171 83
+ 2125 51
= 2127 2173
imp 2174 83
all 2175
imp 2176 83
+ 2173 1
= 2178 5
imp 2179 83
all 2180
imp 2181 83
imp 2182 2141
imp 2177 2183
+ 142 51
spec 2157 2185 2160
spec 2184 2158 2186
= 2159 2185
= 330 1
imp 2189 2141
spec 104 2159 506
spec 2190 2185 2191
* 5 106
+ 51 2193
= 1 2163
= 2163 1
+ 2193 51
* 17 121
+ 2198 1
+ 1 2198
= 2199 2200
spec 15 2193 506
spec 2201 51 2202
= 2163 568
* 121 1
* 1 121
= 2205 2206
spec 66 106 506
spec 2207 5 2208
refl 2185
law 2210
subst 2204 142 2193 2209 2211
subst 2196 2197 2194 2203 2212
subst 2195 2185 2194 2213 2211
s 2193
+ 2198 51
= 1 2216
= 2216 1
+ 2193 0
s 2219
+ 2198 0
s 2221
= 2222 178
add0 2193
law 2224
refl 2220
law 2226
subst 2223 2219 2193 2225 2227
addS 2193 0
law 2229
subst 2218 2220 2215 2228 2230
refl 2197
law 2232
subst 2217 2197 2215 2231 2233
= 330 178
refl 2159
law 2236
subst 2235 142 2193 2209 2237
subst 2189 2215 2197 2234 2238
subst 2189 2197 2194 2203 2239
subst 2189 2194 2185 2214 2240
mp 2188 2192 2241
mp 2172 2187 2242
+ 140 17
+ 2244 1
= 2245 1580
imp 2246 83
all 2247
imp 2248 83
= 2164 2244
imp 2250 83
all 2251
imp 2252 83
+ 2125 106
= 2178 2254
imp 2255 83
all 2256
imp 2257 83
+ 2254 1
= 2259 5
imp 2260 83
all 2261
imp 2262 83
imp 2263 2182
imp 2258 2264
+ 2144 51
+ 2266 1
= 2267 17
imp 2268 83
all 2269
imp 2270 83
= 2267 5
imp 2272 83
all 2273
imp 2274 83
imp 102 2275
imp 2271 2276
all 2277
+ 142 5
spec 119 2185 506
spec 2278 2279 2280
spec 2265 2158 2281
= 141 140
imp 2283 83
all 2284
imp 2285 83
+ 2125 1
= 2287 2125
imp 2288 83
all 2289
imp 2290 83
+ 2125 5
= 2178 2292
imp 2293 83
all 2294
imp 2295 83
imp 384 2296
imp 2291 2297
+ 2144 1
= 2299 2144
imp 2300 83
all 2301
imp 2302 83
+ 2144 17
+ 2304 1
+ 2144 5
= 2305 2306
imp 2307 83
all 2308
imp 2309 83
imp 102 2310
imp 2303 2311
all 2312
v n7
* 2314 794
+ 2315 1
= 2316 106
imp 2317 83
all 2318
imp 2319 83
+ 2315 17
+ 2321 1
= 2322 129
imp 2323 83
all 2324
imp 2325 83
imp 102 2326
imp 2320 2327
all 2328
all 2329
spec 138 142 506
spec 2330 142 2331
spec 2313 51 2332
spec 2298 5 2333
spec 86 142 506
mp 2286 2334 2335
mp 329 2336 506
mp 2253 2282 2337
= 2279 2158
= 2244 1
imp 2340 2263
spec 104 2279 506
spec 2341 2158 2342
+ 5 2193
= 1 1580
= 1580 1
+ 51 106
* 2347 5
+ 51 121
* 2349 17
= 2350 1
+ 613 142
+ 1997 140
= 2353 1
+ 5 142
+ 17 140
= 2356 25
refl 2355
law 2358
subst 2357 142 2193 2209 2359
+ 1 140
= 2353 2361
spec 56 5 506
refl 2352
law 2364
subst 2362 613 5 2363 2365
subst 2354 2355 2344 2360 2366
* 2349 1
+ 55 2205
= 2368 2369
spec 636 106 637
spec 2370 5 2371
subst 2351 2352 2344 2367 2372
= 1580 1108
= 320 1
+ 106 51
+ 1 121
= 122 2377
spec 15 106 506
spec 2378 51 2379
+ 121 51
= 1 2381
= 2381 1
+ 106 0
s 2384
+ 121 0
s 2386
= 2387 178
add0 106
law 2389
refl 2385
law 2391
subst 2388 2384 106 2390 2392
addS 106 0
law 2394
subst 2383 2385 256 2393 2395
refl 2376
law 2397
subst 2382 2376 256 2396 2398
subst 2375 2376 2347 2380 2399
refl 2158
law 2401
subst 2374 256 2347 2400 2402
subst 2346 2348 2344 2373 2403
subst 2345 2158 2344 2404 2402
+ 2193 5
spec 2201 5 2202
= 2244 42
refl 2279
law 2409
subst 2408 142 2193 2209 2410
subst 2340 2406 2344 2407 2411
subst 2340 2344 2158 2405 2412
mp 2339 2343 2413
mp 2249 2338 2414
mp 2168 2243 2415
mp 2124 2162 2416
= 796 121
imp 2418 83
all 2419
imp 2420 83
= 2133 1266
imp 2422 83
all 2423
imp 2424 83
imp 115 2425
imp 2421 2426
= 815 794
imp 2428 83
all 2429
imp 2430 83
= 895 1277
imp 2432 83
all 2433
imp 2434 83
imp 102 2435
imp 2431 2436
all 2437
s 2314
+ 2439 1
= 2440 106
imp 2441 83
all 2442
imp 2443 83
* 2439 17
+ 2445 1
= 2446 142
imp 2447 83
all 2448
imp 2449 83
imp 102 2450
imp 2444 2451
all 2452
all 2453
spec 151 256 506
spec 2454 17 2455
spec 2438 5 2456
spec 2427 1 2457
mp 325 2458 506
mp 102 2459 506
mp 1585 2417 2460
intro 2461
intro 2462
intro 2463
gen 2464
gen 2465
gen 2466
gen 2467
mp 342 2120 2468
intro 2469
= 17 51
imp 2471 83
imp 1158 305
imp 2472 2473
imp 1009 2474
spec 309 5 506
spec 2475 1 2476
mp 283 2477 506
= 51 5
imp 291 1086
spec 174 51 506
spec 2480 5 2481
mp 314 2482 506
subst 453 5 51 506 1631
mp 2479 2483 2484
intro 2485
mp 285 2478 2486
spec 1159 1 1160
mp 171 2488 506
mp 172 2487 2489
intro 2490
intro 2491
intro 2492
gen 2493
gen 2494
mp 319 2470 2495
intro 2496
mp 301 506 506
intro 2498
intro 2499
mp 303 506 2500
intro 2501
dne 2502
spec 300 5 2503
mp 283 2504 506
mp 285 2505 506
mp 98 506 2506
intro 2507
intro 2508
intro 2509
intro 2510
gen 2511
gen 2512
mp 310 2497 2513
intro 2514
= 236 153
imp 2516 83
all 2517
imp 2518 83
s 153
+ 2520 1
= 2521 230
imp 2522 83
all 2523
imp 2524 83
imp 2525 83
imp 2519 2526
imp 2527 83
imp 2528 83
all 2529
imp 2530 83
imp 278 2531
all 2532
= 236 0
imp 2534 83
all 2535
imp 2536 83
= 207 230
imp 2538 83
all 2539
imp 2540 83
imp 2541 83
imp 2537 2542
imp 2543 83
imp 2544 83
all 2545
imp 2546 83
ind 278
spec 2545 0 506
mp 215 2549 506
intro 2550
mp 2547 2548 2551
= 236 320
imp 2553 83
all 2554
imp 2555 83
s 320
+ 2557 1
= 2558 230
imp 2559 83
all 2560
imp 2561 83
imp 2562 83
imp 2556 2563
imp 2564 83
imp 2565 83
all 2566
imp 2567 83
imp 425 2568
spec 274 5 506
spec 2569 1 2570
mp 255 2571 506
mp 272 506 2572
intro 2573
gen 2574
mp 277 506 2575
intro 2576
dne 2577
intro 2578
gen 2579
mp 2533 2552 2580
mp 279 2515 2581
intro 2582
= 1511 153
imp 2584 83
all 2585
imp 2586 83
s 6
* 2588 2588
= 2521 2589
imp 2590 83
all 2591
imp 2592 83
imp 2593 83
imp 2587 2594
imp 2595 83
spec 270 178 506
* 2520 2520
= 7 2598
imp 2599 83
all 2600
imp 2601 83
imp 2602 83
imp 1524 2603
imp 2604 83
= 8 827
imp 2606 83
all 2607
imp 2608 83
= 230 1
imp 2609 2610
imp 1524 2611
spec 199 1527 506
spec 2612 6 2613
= 262 5
imp 2615 83
all 2616
imp 2617 83
imp 2618 83
= 8 256
imp 2620 83
all 2621
imp 2622 83
imp 2619 2623
spec 225 6 506
spec 2624 1527 2625
mp 2526 2626 506
mp 2587 2614 2627
mp 252 506 506
intro 2629
intro 2630
mp 254 506 2631
intro 2632
dne 2633
mp 252 2628 2634
spec 243 178 506
subst 2605 1527 6 2635 2636
mp 2596 2597 2637
intro 2638
mp 272 506 2639
intro 2640
spec 270 1 506
= 25 153
imp 2643 83
all 2644
imp 2645 83
imp 115 843
imp 413 2647
= 1185 17
imp 2649 83
all 2650
imp 2651 83
imp 102 1235
imp 2652 2653
all 2654
spec 119 859 506
spec 2655 5 2656
spec 2648 6 2657
mp 248 2658 1975
spec 96 5 506
mp 2646 2659 2660
mp 2519 506 2661
mp 2525 2662 506
intro 2663
mp 2528 2642 2664
intro 2665
mp 272 506 2666
intro 2667
mp 2526 2641 2668
intro 2669
dne 2670
intro 2671
gen 2672
gen 2673
mp 275 2583 2674
intro 2675
spec 86 859 506
mp 240 506 2677
spec 234 1 506
mp 234 2678 2679
intro 2680
gen 2681
mp 244 2676 2682
intro 2683
s 859
+ 1 1
+ 2685 2686
= 2687 1527
spec 232 2686 506
+ 5 5
+ 228 2690
= 2691 1
+ 1 859
+ 1 2693
+ 51 2694
= 1 230
* 207 207
* 520 520
= 2698 1
+ 207 2693
spec 524 1 525
spec 523 2693 2701
* 1 207
+ 609 2703
* 51 520
* 5 520
+ 2705 2706
= 2707 1
+ 207 2703
+ 520 2706
= 2710 521
= 2706 1
+ 52 859
+ 1807 227
+ 1 227
= 2714 2715
spec 53 1 506
refl 2713
law 2718
subst 2716 52 1 2717 2719
* 5 207
+ 1807 59
= 2721 2722
spec 74 1 506
spec 73 51 2724
spec 2723 1 2725
subst 2712 2713 2693 2720 2726
refl 2709
law 2728
subst 2711 2703 2693 2727 2729
+ 1 2706
= 2707 2731
= 2705 1
+ 208 613
= 2734 1
+ 51 55
+ 51 613
= 2737 207
refl 2736
law 2739
subst 2738 55 1 2045 2740
+ 1 613
= 2734 2742
refl 610
law 2744
subst 2743 208 51 599 2745
subst 2735 2736 207 2741 2746
spec 611 1 618
subst 2733 610 207 2747 2748
refl 2704
law 2750
subst 2732 609 207 2749 2751
subst 2708 2709 2700 2730 2752
spec 636 1 637
spec 635 207 2754
subst 2699 2704 2700 2753 2755
subst 2699 2700 2695 2702 2756
* 207 178
* 520 6
= 2759 633
refl 2758
law 2761
subst 2760 178 207 2052 2762
* 1 6
= 230 2764
refl 1527
law 2766
subst 2765 178 207 2052 2767
subst 2610 2758 2697 2763 2768
subst 2610 2697 2695 2757 2769
subst 2696 1527 2695 2770 2767
+ 51 859
+ 2772 2686
+ 51 227
+ 2774 2690
= 2775 1
+ 859 2686
+ 51 2777
+ 227 2690
+ 51 2779
= 2780 207
= 2779 1
+ 859 1
+ 1 2783
+ 227 5
+ 5 2785
= 2786 8
= 236 2715
spec 15 859 506
spec 2788 1 2789
refl 2784
law 2791
subst 2787 2783 2693 2790 2792
+ 227 8
+ 5 236
= 2794 2795
+ 408 8
+ 5 409
= 2797 2798
all 2799
spec 34 859 506
spec 2800 1 2801
spec 2796 1 2802
subst 2782 2784 2694 2793 2803
refl 2778
law 2805
subst 2781 2777 2694 2804 2806
+ 2774 1
+ 51 236
= 2808 2809
spec 524 859 525
spec 2810 2686 2811
subst 2776 2778 2695 2807 2812
+ 1 2690
= 2691 2814
= 228 1
+ 859 51
spec 2788 51 2789
+ 227 51
= 1 2819
= 2819 1
+ 859 0
s 2822
+ 227 0
s 2824
= 2825 178
add0 859
law 2827
refl 2823
law 2829
subst 2826 2822 859 2828 2830
addS 859 0
law 2832
subst 2821 2823 2685 2831 2833
refl 2817
law 2835
subst 2820 2817 2685 2834 2836
subst 2816 2817 2772 2818 2837
refl 2687
law 2839
subst 2815 2685 2772 2838 2840
subst 2692 2773 2695 2813 2841
subst 2692 2695 1527 2771 2842
mp 2688 2689 2843
intro 2844
gen 2845
mp 235 2684 2846
intro 2847
imp 189 83
spec 221 1 506
spec 220 5 2850
mp 2849 2851 506
mp 171 506 2852
intro 2853
dne 2854
intro 2855
gen 2856
gen 2857
mp 226 2848 2858
intro 2859
imp 1918 758
spec 191 5 506
spec 2861 1 2862
mp 185 2863 506
mp 189 1645 2864
spec 1812 1 1813
subst 298 1 5 506 1165
mp 98 2866 2867
mp 102 506 2868
intro 2869
mp 356 2865 2870
intro 2871
gen 2872
gen 2873
mp 222 2860 2874
intro 2875
+ 201 0
= 2877 0
spec 204 0 506
= 2877 1
+ 0 0
add0 0
law 2882
= 2877 658
mul0 0
law 2885
refl 2877
law 2887
subst 2884 201 0 2886 2888
subst 2880 2881 0 2883 2889
mp 2878 2879 2890
intro 2891
mp 206 506 2892
= 548 208
spec 210 0 506
= 548 1
= 1 208
refl 208
law 2898
subst 2897 208 51 599 2899
subst 2896 51 208 2900 552
mp 2894 2895 2901
intro 2902
mp 212 2893 2903
intro 2904
mp 215 2876 2905
intro 2906
spec 1029 1 1030
spec 2011 5 2908
imp 1158 771
imp 115 2910
spec 195 5 506
spec 2911 1 2912
mp 102 2913 506
mp 172 2914 506
mp 171 2909 2915
mp 189 2916 506
mp 1925 1926 2917
intro 2918
dne 2919
intro 2920
intro 2921
gen 2922
gen 2923
mp 200 2907 2924
intro 2925
spec 183 1 506
mp 177 2927 506
spec 323 1 506
+ 320 5
= 2930 1
= 1 127
refl 129
law 2933
subst 2932 129 17 506 2934
subst 990 17 129 2935 1144
= 2930 122
subst 453 5 178 506 1631
+ 1 106
+ 51 2939
+ 106 178
+ 121 6
= 1 2942
= 2942 1
+ 106 207
+ 121 520
= 2946 1
+ 51 107
+ 121 5
+ 51 2949
= 2950 207
spec 2378 1 2379
refl 2948
law 2953
subst 2951 107 2939 2952 2954
+ 121 207
+ 51 122
= 2956 2957
+ 794 8
+ 5 1285
= 2959 2960
all 2961
spec 34 106 506
spec 2962 51 2963
spec 2958 1 2964
subst 2947 2948 2940 2955 2965
= 2942 122
refl 2941
law 2968
subst 2967 178 207 2052 2969
subst 2944 2945 2940 2966 2970
subst 2943 2941 2940 2971 2969
+ 2347 1
+ 2349 5
= 2974 1
+ 2349 1
= 2976 2957
spec 524 106 525
spec 2977 1 2978
subst 2975 2948 2940 2955 2979
= 2930 13
refl 418
law 2982
subst 2981 256 2347 2400 2983
subst 2931 2973 2940 2980 2984
subst 2931 2940 2941 2972 2985
subst 2937 178 5 2938 2986
subst 2931 129 17 2936 2987
mp 908 2929 2988
intro 2989
mp 325 506 2990
intro 2991
gen 2992
mp 181 2928 2993
intro 2994
dne 2995
mp 911 506 2996
intro 2997
= 106 1
= 106 107
subst 298 1 0 506 1165
= 1 2384
+ 17 0
add0 17
law 3004
refl 3003
law 3006
subst 3002 3003 17 3005 3007
subst 3000 0 1 3001 3008
subst 2999 25 5 506 3009
mp 37 506 3010
intro 3011
dne 3012
mp 911 506 3013
intro 3014
mp 177 2998 3015
intro 3016
dne 3017
mp 911 506 3018
intro 3019
gen 3020
mp 101 506 3021
intro 3022
dne 3023
intro 3024
intro 3025
gen 3026
gen 3027
mp 196 2926 3028
intro 3029
= 8 153
imp 3031 83
all 3032
imp 3033 83
imp 223 3034
all 3035
imp 191 3036
all 3037
imp 91 83
= 8 0
imp 3040 83
all 3041
imp 3042 83
imp 3039 3043
all 3044
ind 191
mp 91 506 1097
intro 3047
dne 3048
intro 3049
gen 3050
mp 3045 3046 3051
= 25 256
imp 3053 83
all 3054
imp 3055 83
= 8 320
imp 3057 83
all 3058
imp 3059 83
spec 160 1 506
spec 159 17 3061
spec 1314 1 506
= 321 6
imp 3064 83
all 3065
imp 3066 83
imp 1308 3067
spec 160 17 506
spec 3068 1 3069
mp 115 3070 506
subst 870 178 5 2938 3071
mp 911 506 3072
intro 3073
mp 1918 3063 3074
mp 758 3062 3075
subst 3060 178 5 2938 3076
mp 3056 506 3077
intro 3078
gen 3079
mp 181 2928 3080
intro 3081
dne 3082
mp 3034 506 3083
intro 3084
spec 91 6 506
subst 2623 0 1 3001 3086
mp 3034 506 3087
intro 3088
mp 177 3085 3089
intro 3090
dne 3091
intro 3092
gen 3093
intro 3094
gen 3095
mp 3038 3052 3096
mp 192 3030 3097
intro 3098
= 178 0
imp 3100 83
= 6 178
imp 3102 83
all 3103
imp 3104 83
imp 3101 3105
imp 183 3106
all 3107
= 0 0
imp 3109 83
= 0 178
imp 3111 83
all 3112
imp 3113 83
imp 3110 3114
ind 183
mp 3109 506 1150
intro 3117
dne 3118
intro 3119
mp 3115 3116 3120
= 178 178
spec 3103 1 506
refl 178
law 3124
mp 3122 3123 3125
intro 3126
intro 3127
intro 3128
gen 3129
mp 3108 3121 3130
mp 184 3099 3131
intro 3132
mp 171 2909 506
spec 104 1 506
spec 103 5 3135
subst 453 5 1 506 1631
mp 298 3136 3137
mp 189 3134 3138
mp 1925 1926 3139
intro 3140
intro 3141
gen 3142
gen 3143
mp 175 3133 3144
intro 3145
nz 1
law 3147
+ 5 178
= 3149 2030
+ 1 6
= 3151 658
= 6 0
imp 3152 3153
+ 1 153
= 3155 13
= 153 5
imp 3156 3157
all 3158
spec 46 178 506
spec 3159 0 3160
spec 3154 5 3161
+ 17 6
= 3163 1
+ 153 5
= 3165 1
= 1 3003
add0 5
law 3168
refl 2030
law 3170
subst 3167 2030 5 3169 3171
subst 3166 5 2030 3172 506
+ 51 13
= 1 3165
+ 51 17
+ 3176 5
= 3177 1
+ 51 18
= 3179 207
= 25 42
spec 15 5 506
spec 3181 1 3182
refl 522
law 3184
subst 3180 8 13 3183 3185
+ 3176 1
+ 51 25
= 3187 3188
spec 524 5 525
spec 3189 1 3190
subst 3178 522 3174 3186 3191
= 3165 13
= 153 1
spec 3181 51 3182
+ 17 51
= 1 3196
= 3196 1
s 3003
= 3199 178
refl 2031
law 3201
subst 3200 2030 5 3169 3202
addS 5 0
law 3204
subst 3198 2031 6 3203 3205
refl 2026
law 3207
subst 3197 2026 6 3206 3208
subst 3194 2026 520 3195 3209
refl 7
law 3211
subst 3193 6 520 3210 3212
subst 3166 521 3174 3192 3213
subst 3175 7 3174 3214 3212
+ 5 207
+ 17 520
= 3217 1
+ 17 207
= 3219 3188
+ 106 8
+ 5 107
= 3221 3222
all 3223
spec 34 5 506
spec 3224 51 3225
spec 3220 1 3226
subst 3218 522 3174 3186 3227
= 3163 25
refl 3149
law 3230
subst 3229 178 207 2052 3231
subst 3164 3216 3174 3228 3232
subst 3164 3174 7 3215 3233
subst 3164 7 2030 3173 3234
mp 3150 3162 3235
mp 3100 3148 3236
mp 83 506 3237
intro 3238
gen 3239
mp 164 506 3240
intro 3241
dne 3242
intro 3243
gen 3244
mp 167 3146 3245
intro 3246
spec 1022 1 506
+ 256 5
= 3249 178
= 1 129
refl 25
law 3252
subst 3251 25 5 506 3253
subst 453 5 25 3254 1631
= 3249 1
+ 51 42
s 25
s 129
= 1 3259
= 3259 1
+ 42 51
+ 5 106
+ 3263 51
= 3264 1
+ 1 3176
= 3216 522
spec 34 1 506
spec 33 51 3268
spec 3267 17 3269
+ 1 3196
+ 5 2376
= 3272 8
= 107 2939
spec 15 17 506
spec 3274 51 3275
refl 3271
law 3277
subst 3273 3196 3176 3276 3278
+ 3263 1
= 3280 3222
spec 23 1 506
spec 22 17 3282
spec 3281 51 3283
subst 3265 3271 3266 3279 3284
subst 3265 3266 3257 3270 3285
s 42
= 1 3264
+ 42 0
s 3289
+ 3263 0
s 3291
= 3292 178
add0 42
law 3294
refl 3290
law 3296
subst 3293 3289 42 3295 3297
addS 42 0
law 3299
subst 3265 3290 3287 3298 3300
refl 3262
law 3302
subst 3288 3262 3287 3301 3303
= 3259 178
spec 3274 1 3275
refl 3258
law 3307
subst 3305 25 42 3306 3308
subst 3261 3287 3262 3304 3309
subst 3261 3262 3257 3286 3310
subst 3260 3258 3257 3311 3308
+ 2347 5
= 3313 1
+ 51 129
= 3315 207
refl 3188
law 3317
subst 3316 25 42 3306 3318
= 2973 2948
spec 524 17 525
spec 3320 1 3321
subst 3314 3188 3257 3319 3322
= 3249 13
= 256 1
= 1 2376
= 2376 1
= 2385 178
refl 3199
law 3329
subst 3328 3003 17 3005 3330
addS 17 0
law 3332
subst 3327 3199 153 3331 3333
refl 3196
law 3335
subst 3326 3196 153 3334 3336
subst 3325 3196 3176 3276 3337
refl 154
law 3339
subst 3324 153 3176 3338 3340
subst 3256 3187 3257 3323 3341
subst 3256 3257 3258 3312 3342
subst 3250 25 5 3255 3343
mp 155 3248 3344
intro 3345
mp 1024 506 3346
intro 3347
gen 3348
mp 101 506 3349
intro 3350
dne 3351
intro 3352
gen 3353
gen 3354
mp 161 3247 3355
intro 3356
= 2287 140
imp 3358 83
all 3359
imp 3360 83
= 2299 2125
imp 3362 83
all 3363
imp 3364 83
+ 2193 2205
+ 2125 3366
= 3367 140
spec 3363 3366 506
+ 2198 64
+ 2144 3370
* 1 106
= 3371 3372
+ 794 5
= 1 794
+ 813 17
= 1 3376
refl 3374
law 3378
subst 3377 3374 121 506 3379
refl 121
law 3381
subst 3375 121 3374 3380 3382
* 3376 5
+ 2198 3384
+ 2144 3385
* 3376 1
= 3386 3387
= 1 2949
refl 107
law 3390
subst 3389 107 17 506 3391
subst 990 17 107 3392 1144
= 3386 1
* 1 794
* 106 794
+ 2193 3396
+ 3395 3397
+ 64 3398
* 3374 107
* 3376 2949
= 1 3401
= 3401 1
+ 5 794
* 3404 2939
+ 17 813
+ 5 121
* 3406 3407
= 3408 1
+ 64 2193
+ 3395 3396
+ 3410 3411
+ 1105 2198
* 5 813
* 121 813
+ 3414 3415
+ 3413 3416
= 3417 1
+ 2193 3411
+ 64 3419
+ 2198 3416
+ 1105 3421
+ 1105 1
= 3422 3423
+ 3414 1
+ 2198 3425
+ 3414 2199
= 3426 3427
+ 3396 8
+ 3396 1
+ 5 3430
= 3429 3431
all 3432
spec 34 2193 506
spec 3433 3395 3434
spec 3428 3396 3435
refl 3420
law 3437
subst 3424 3419 3398 3436 3438
+ 3413 1
+ 1105 2199
= 3440 3441
* 17 106
+ 3443 5
+ 3444 1
+ 3443 8
= 3445 3446
all 3447
spec 23 64 506
spec 3448 2193 3449
spec 3442 3411 3450
subst 3418 3420 3399 3439 3451
* 5 2939
* 794 2939
+ 3453 3454
* 17 3407
* 813 3407
+ 3456 3457
= 3458 1
+ 3410 3454
+ 3413 3457
= 3461 3440
= 3457 1
* 794 1
+ 3464 2125
* 813 5
+ 3466 2144
= 3467 1
+ 3395 2125
+ 3414 2144
= 3470 3425
* 813 1
* 1 813
= 3472 3473
spec 66 794 506
spec 3474 106 3475
refl 3469
law 3477
subst 3471 2125 3396 3476 3478
+ 1 2144
= 3467 3480
spec 3474 1 3475
refl 3465
law 3483
subst 3481 3464 3395 3482 3484
subst 3468 3469 3411 3479 3485
* 813 8
+ 3466 3472
= 3487 3488
* 2314 8
* 2314 5
* 2314 1
+ 3491 3492
= 3490 3493
all 3494
spec 74 794 506
spec 3495 1 3496
spec 3489 106 3497
subst 3463 3465 3411 3486 3498
refl 3460
law 3500
subst 3462 3454 3411 3499 3501
+ 1 3457
= 3458 3503
= 3456 1
+ 59 2193
+ 69 2198
= 3507 2200
refl 3506
law 3509
subst 3508 59 64 1111 3510
* 106 8
+ 142 1005
= 3512 3513
all 3514
spec 74 5 506
spec 3515 1 3516
spec 72 106 3517
subst 3505 3506 3410 3511 3518
refl 3455
law 3520
subst 3504 3453 3410 3519 3521
subst 3459 3460 3412 3502 3522
* 3406 1
+ 70 3472
= 3524 3525
* 129 1
+ 1005 59
= 3527 3528
all 3529
spec 80 5 506
spec 3530 794 3531
spec 3526 2939 3532
subst 3409 3455 3412 3523 3533
subst 3409 3412 3399 3452 3534
* 3404 107
* 3406 2949
= 3537 3524
refl 3536
law 3539
subst 3538 107 2939 2952 3540
* 1 2949
= 3401 3542
+ 1 813
= 1403 3544
spec 15 794 506
spec 3545 5 3546
refl 3400
law 3548
subst 3543 3374 3404 3547 3549
subst 3403 3536 3405 3541 3550
subst 3403 3405 3399 3535 3551
subst 3402 3400 3399 3552 3549
+ 3395 2193
+ 64 3554
+ 3396 3555
+ 3414 2198
+ 1105 3557
+ 3415 3558
= 3559 1
+ 3396 3554
+ 64 3561
+ 3415 3557
+ 1105 3563
= 3564 3423
= 3563 1
+ 3396 2193
+ 3395 3567
+ 3415 2198
+ 3414 3569
= 3570 3425
+ 3415 1
+ 1 3415
= 3572 3573
spec 15 3396 506
spec 3574 2193 3575
refl 3568
law 3577
subst 3571 3567 3397 3576 3578
+ 3415 3425
+ 3414 3572
= 3580 3581
* 794 2314
+ 3583 8
+ 3583 1
+ 5 3585
= 3584 3586
all 3587
spec 34 3396 506
spec 3588 3395 3589
spec 3582 2193 3590
subst 3566 3568 3398 3579 3591
refl 3562
law 3593
subst 3565 3561 3398 3592 3594
+ 3415 3423
+ 1105 3572
= 3596 3597
spec 3588 64 3589
spec 3598 3554 3599
subst 3560 3562 3399 3595 3600
* 3374 1
+ 2193 3602
+ 3396 3603
+ 3415 3385
= 3605 3572
= 3385 1
+ 64 3395
+ 2193 3608
+ 1105 3414
+ 2198 3610
= 3611 1
+ 2193 3395
+ 64 3613
+ 2198 3414
+ 1105 3615
= 3616 3423
spec 2201 3395 2202
refl 3614
law 3619
subst 3617 3613 3554 3618 3620
+ 2198 3423
= 3622 3441
spec 3433 64 3434
spec 3623 3395 3624
subst 3612 3614 3555 3621 3625
= 3385 2199
= 3384 1
* 3404 1
* 3406 5
= 3630 1
+ 59 3464
+ 69 3466
= 3633 1
+ 64 3464
+ 1105 3466
= 3636 3423
refl 3635
law 3638
subst 3637 3464 3395 3482 3639
+ 1 3466
= 3633 3641
refl 3632
law 3643
subst 3642 59 64 1111 3644
subst 3634 3635 3608 3640 3645
spec 3526 1 3532
subst 3631 3632 3608 3646 3647
= 3384 64
refl 3602
law 3650
subst 3649 3374 3404 3547 3651
subst 3628 3629 3608 3648 3652
refl 3603
law 3654
subst 3627 3602 3608 3653 3655
subst 3607 3609 3555 3626 3656
refl 3604
law 3658
subst 3606 3603 3555 3657 3659
+ 1 3385
= 3386 3661
+ 2125 3603
refl 3663
law 3664
subst 3662 2125 3396 3476 3665
subst 3394 3604 3556 3660 3666
subst 3394 3556 3399 3601 3667
subst 3394 3399 3400 3553 3668
subst 3388 107 17 3393 3669
subst 3373 3374 121 3383 3670
mp 3368 3369 3671
intro 3672
mp 3365 506 3673
intro 3674
gen 3675
mp 110 506 3676
intro 3677
dne 3678
mp 3361 506 3679
intro 3680
gen 3681
mp 125 506 3682
intro 3683
dne 3684
intro 3685
intro 3686
gen 3687
gen 3688
gen 3689
gen 3690
mp 152 3357 3691
intro 3692
+ 794 106
+ 3694 1
= 3695 127
imp 3696 83
all 3697
imp 3698 83
+ 813 121
+ 3700 1
= 3701 3694
imp 3702 83
all 3703
imp 3704 83
+ 3694 8
= 3706 127
spec 3703 8 506
+ 3700 18
= 3709 2939
+ 3376 1
= 3709 3711
= 3709 1
+ 106 794
+ 5 3714
+ 1 3715
+ 3374 107
+ 3376 2949
= 1 3718
= 3718 1
+ 3404 2939
+ 3406 3407
= 3722 1
+ 1 3714
+ 5 3724
spec 3224 1 3225
spec 32 3714 3726
+ 794 2939
+ 5 3728
+ 813 3407
+ 17 3730
= 3731 25
= 3730 1
+ 1 3694
+ 5 3700
= 3735 8
spec 3545 106 3546
refl 3734
law 3738
subst 3736 3694 3714 3737 3739
+ 813 8
+ 5 1403
= 3741 3742
+ 2314 8
+ 2314 1
+ 5 3745
= 3744 3746
all 3747
spec 34 794 506
spec 3748 1 3749
spec 3743 106 3750
subst 3733 3734 3724 3740 3751
refl 3729
law 3753
subst 3732 3728 3724 3752 3754
+ 3406 1
+ 17 1403
= 3756 3757
+ 129 1
= 3759 3221
all 3760
spec 23 5 506
spec 3761 794 3762
spec 3758 2939 3763
subst 3723 3729 3725 3755 3764
subst 3723 3725 3716 3727 3765
+ 3404 107
+ 3406 2949
= 3768 3756
refl 3767
law 3770
subst 3769 107 2939 2952 3771
+ 1 2949
= 3718 3773
refl 3717
law 3775
subst 3774 3374 3404 3547 3776
subst 3720 3767 3721 3772 3777
subst 3720 3721 3716 3766 3778
subst 3719 3717 3716 3779 3776
+ 3714 13
+ 121 813
+ 5 17
+ 3782 3783
= 3784 1
+ 1 3404
+ 106 3786
+ 5 3406
+ 121 3788
= 3789 1
+ 106 3404
+ 1 3791
+ 121 3406
+ 5 3793
= 3794 8
+ 121 25
+ 17 122
= 3796 3797
spec 2962 5 2963
spec 3798 794 3799
refl 3792
law 3801
subst 3795 3791 3715 3800 3802
+ 121 8
+ 5 122
= 3804 3805
spec 2962 1 2963
spec 3806 3404 3807
subst 3790 3792 3716 3803 3808
+ 794 13
+ 106 3810
+ 813 3783
+ 121 3812
= 3813 122
= 3812 1
+ 1 3374
+ 5 3376
= 3817 8
refl 3816
law 3819
subst 3818 3374 3404 3547 3820
spec 3743 5 3750
subst 3815 3816 3786 3821 3822
refl 3811
law 3824
subst 3814 3810 3786 3823 3825
+ 3782 1
+ 121 1403
= 3827 3828
+ 3374 1
= 3830 2959
all 3831
spec 23 106 506
spec 3832 794 3833
spec 3829 13 3834
subst 3785 3811 3787 3826 3835
subst 3785 3787 3716 3809 3836
+ 3714 8
+ 3782 18
= 3839 3827
refl 3838
law 3841
subst 3840 8 13 3183 3842
+ 1 18
= 3709 3844
refl 3706
law 3846
subst 3845 3694 3714 3737 3847
subst 3713 3838 3781 3843 3848
subst 3713 3781 3716 3837 3849
subst 3713 3716 3717 3780 3850
subst 3712 107 17 3393 3851
subst 3710 3374 121 3383 3852
mp 3707 3708 3853
intro 3854
mp 3705 506 3855
intro 3856
gen 3857
mp 110 506 3858
intro 3859
dne 3860
mp 3699 506 3861
intro 3862
gen 3863
mp 125 506 3864
intro 3865
dne 3866
intro 3867
intro 3868
gen 3869
gen 3870
gen 3871
gen 3872
mp 139 3693 3873
intro 3874
= 3804 17
spec 1287 8 506
+ 794 18
= 3878 1
= 3878 13
= 1 121
+ 794 17
= 1 3882
refl 2949
law 3884
subst 3883 2949 106 506 3885
refl 106
law 3887
subst 3881 106 2949 3886 3888
+ 1 3407
+ 2949 1
+ 3882 5
= 1 3892
= 3892 1
+ 3407 1
+ 17 794
+ 3896 5
= 3897 1
+ 5 2377
spec 32 121 3726
+ 17 3374
= 3901 25
+ 1 794
= 1285 3903
spec 15 121 506
spec 3904 1 3905
refl 3805
law 3907
subst 3902 122 2377 3906 3908
+ 3896 1
+ 17 1285
= 3910 3911
spec 3761 121 3762
spec 3912 1 3913
subst 3898 3805 3899 3909 3914
subst 3898 3899 3890 3900 3915
= 3892 13
spec 3904 5 3905
refl 3891
law 3919
subst 3917 2949 3407 3918 3920
subst 3894 3895 3890 3916 3921
subst 3893 3891 3890 3922 3920
+ 121 13
+ 794 3783
= 3925 1
+ 5 3882
= 3927 8
refl 3773
law 3929
subst 3928 2949 3407 3918 3930
all 3743
spec 34 121 506
spec 3932 1 3933
spec 2961 5 3934
subst 3926 3773 3890 3931 3935
= 3878 1285
refl 3804
law 3938
subst 3937 8 13 3183 3939
subst 3879 3924 3890 3936 3940
subst 3879 3890 3891 3923 3941
subst 3880 2949 106 3889 3942
subst 3879 107 17 3393 3943
mp 3876 3877 3944
intro 3945
mp 1289 506 3946
intro 3947
gen 3948
mp 110 506 3949
intro 3950
dne 3951
mp 1803 506 3952
intro 3953
gen 3954
mp 110 506 3955
intro 3956
dne 3957
intro 3958
intro 3959
gen 3960
gen 3961
gen 3962
mp 120 3875 3963
intro 3964
= 2030 1
spec 100 0 506
= 3003 1
subst 3968 5 1 506 3169
mp 3966 3967 3969
intro 3970
intro 3971
gen 3972
gen 3973
mp 105 3965 3974
intro 3975
= 568 178
spec 94 51 506
= 1 6
subst 3979 178 207 2052 3125
subst 2028 207 178 3980 2025
mp 3977 3978 3981
intro 3982
gen 3983
mp 97 3976 3984
intro 3985
spec 89 1 506
spec 3 1 506
mp 3 3987 3988
intro 3989
gen 3990
mp 92 3986 3991
intro 3992
= 658 1
spec 84 0 506
mp 3994 3995 2034
intro 3996
gen 3997
mp 87 3993 3998
intro 3999
+ 106 17
* 4001 5
= 4002 1
* 1 18
* 5 4001
= 4005 1
+ 1108 64
+ 2193 1105
= 4008 1
+ 70 64
+ 142 1105
= 4011 1700
spec 66 1 506
spec 65 5 4013
refl 4010
law 4015
subst 4012 64 59 4014 4016
+ 1 1105
= 4008 4018
spec 65 17 4013
refl 4007
law 4021
subst 4019 1108 70 4020 4022
subst 4009 4010 77 4017 4023
* 5 107
+ 2193 59
= 4025 4026
spec 73 17 2724
spec 4027 5 4028
subst 4006 4007 77 4024 4029
* 4001 1
* 1 4001
= 4031 4032
spec 66 18 506
spec 4033 1 4034
subst 4003 4004 77 4030 4035
gen 4036
gen 4037
gen 4038
mp 81 4000 4039
intro 4040
* 17 3149
* 17 178
+ 69 4043
= 4042 4044
imp 72 4045
all 4046
* 5 658
* 5 0
+ 59 4049
= 4048 4050
ind 72
* 17 2030
= 4053 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 4057 4058
= 1 1752
mul0 5
law 4061
refl 4049
law 4063
subst 4060 4049 0 4062 4064
refl 4056
law 4066
subst 4059 0 4049 4065 4067
= 1 4057
add0 59
law 4070
subst 4069 4056 59 4071 4067
subst 4055 4056 4050 4068 4072
= 4053 70
refl 4048
law 4075
subst 4074 658 1 2034 4076
subst 4054 59 4050 4073 4077
mp 4051 4052 4078
* 106 3163
= 4080 1
* 17 9
s 18
* 106 4083
= 4084 1
+ 68 17
* 106 18
+ 4087 106
= 4088 1
+ 71 17
+ 1212 142
+ 4091 106
= 4092 1
+ 70 17
+ 69 4094
+ 142 106
+ 1212 4096
= 4097 1213
* 106 6
= 1 4099
mulS 17 1
law 4101
refl 4043
law 4103
subst 4100 4043 4094 4102 4104
refl 4095
law 4106
subst 4098 4094 4043 4105 4107
+ 4091 1
+ 1212 1700
= 4109 4110
+ 1222 5
+ 4112 1
+ 1222 8
= 4113 4114
all 4115
spec 23 69 506
spec 4116 70 4117
spec 4111 17 4118
subst 4093 4095 4044 4108 4119
= 4088 2939
refl 4086
law 4122
subst 4121 68 71 506 4123
subst 4089 4090 4044 4120 4124
mulS 17 8
law 4126
subst 4085 4086 4044 4125 4127
= 4080 1005
addS 5 1
law 4130
refl 4042
law 4132
subst 4129 3149 9 4131 4133
subst 4081 4082 4044 4128 4134
intro 4135
gen 4136
mp 4047 4079 4137
gen 4138
gen 4139
mp 75 4041 4140
intro 4141
* 5 178
* 178 5
= 4143 4144
imp 65 4145
all 4146
* 1 0
= 4148 48
ind 65
= 4049 1
subst 1858 48 0 1856 1860
mul0 1
law 4153
subst 4151 0 48 4152 4154
mp 4149 4150 4155
* 17 6
= 4157 1
+ 59 5
+ 69 17
= 4160 1
+ 64 5
* 6 17
= 1 4163
spec 62 1 506
spec 61 5 4165
refl 4144
law 4167
subst 4164 4144 4162 4166 4168
= 4160 42
refl 4159
law 4171
subst 4170 59 64 506 4172
subst 4161 4162 4144 4169 4173
mulS 5 1
law 4175
subst 4158 4159 4144 4174 4176
intro 4177
gen 4178
mp 4147 4156 4179
gen 4180
mp 67 4142 4181
intro 4182
* 6 178
+ 4143 178
= 4184 4185
imp 61 4186
all 4187
* 178 0
+ 4148 0
= 4189 4190
ind 61
* 6 0
= 4193 1
+ 4049 0
= 1 4195
add0 4148
law 4197
refl 4190
law 4199
subst 4196 4190 4148 4198 4200
= 1 4049
refl 4148
law 4203
subst 4202 4148 0 4154 4204
subst 1091 4148 4190 4201 4205
mul0 178
law 4207
subst 4194 0 4190 4206 4208
mp 4191 4192 4209
* 153 6
= 4211 1
+ 58 6
* 153 5
+ 4214 153
= 4215 1
+ 60 6
+ 69 5
+ 4218 153
= 4219 1
+ 60 5
s 4221
+ 4218 17
s 4223
= 4224 1
+ 4159 1
s 4226
+ 4160 5
s 4228
= 4229 1
+ 4159 178
+ 4160 6
= 4232 3151
= 1 4157
refl 4143
law 4235
subst 4234 4143 4159 4176 4236
refl 4231
law 4238
subst 4233 4159 4143 4237 4239
= 1 4232
addS 4159 1
law 4242
subst 4241 4231 4227 4243 4239
subst 4230 4231 4185 4240 4244
= 4224 178
+ 4218 1
+ 4058 5
= 4247 4248
+ 1212 5
+ 4250 1
+ 1213 5
= 4251 4252
all 4253
spec 29 59 506
spec 4254 1 4255
spec 4249 5 4256
refl 4222
law 4258
subst 4246 4221 4226 4257 4259
subst 4225 4227 4185 4245 4260
addS 60 5
law 4262
subst 4220 4222 4185 4261 4263
= 4215 3155
refl 4213
law 4266
subst 4265 58 60 506 4267
subst 4216 4217 4185 4264 4268
mulS 6 1
law 4270
subst 4212 4213 4185 4269 4271
intro 4272
gen 4273
mp 4188 4210 4274
gen 4275
mp 63 4183 4276
intro 4277
* 51 178
= 4279 178
imp 56 4280
all 4281
* 51 0
= 4283 0
ind 56
mul0 51
law 4286
mp 4284 4285 4287
* 51 6
= 4289 1
+ 55 51
+ 613 51
= 4292 1
+ 55 0
s 4294
+ 613 0
s 4296
= 4297 1
subst 2044 55 1 506 2047
= 4297 178
add0 55
law 4301
refl 4295
law 4303
subst 4300 4294 55 4302 4304
subst 4298 2013 178 4299 4305
addS 55 0
law 4307
subst 4293 4295 178 4306 4308
mulS 51 1
law 4310
subst 4290 4291 178 4309 4311
intro 4312
gen 4313
mp 4282 4288 4314
mp 57 4278 4315
intro 4316
= 1807 1
+ 4148 1
+ 4049 5
= 4320 1
= 4320 13
refl 4319
law 4323
subst 4322 4148 0 4154 4324
subst 4321 2 1 3988 4325
mulS 1 0
law 4327
subst 4318 4319 1 4326 4328
gen 4329
mp 54 4317 4330
intro 4331
* 0 178
= 4333 0
imp 49 4334
all 4335
= 201 0
ind 49
mp 4337 4338 2886
* 0 6
= 4340 1
+ 48 0
+ 1857 0
= 4343 1
add0 48
law 4345
subst 4344 48 0 506 4346
mulS 0 1
law 4348
subst 4341 4342 0 4347 4349
intro 4350
gen 4351
mp 4336 4339 4352
mp 50 4332 4353
intro 4354
= 107 25
= 106 17
imp 4356 4357
= 122 8
= 121 5
imp 4359 4360
all 4361
spec 40 17 506
spec 4362 5 4363
spec 4358 1 4364
= 129 1
= 3263 1
spec 14 5 2024
subst 4367 13 8 4368 506
subst 4366 42 8 4369 3306
mp 36 4365 4370
intro 4371
gen 4372
gen 4373
gen 4374
mp 47 4355 4375
intro 4376
+ 17 178
= 4378 3149
imp 4379 37
imp 38 4380
all 4381
= 2030 658
imp 4383 98
ind 38
subst 3968 658 1 2034 506
subst 1157 2030 1 4386 3172
intro 4387
mp 4384 4385 4388
= 3258 9
inj 25 8
law 4391
+ 106 6
= 4393 1
subst 4394 3149 9 4131 506
= 1 4393
addS 17 1
law 4397
refl 4378
law 4399
subst 4396 4378 3258 4398 4400
subst 3261 4378 9 4395 4401
mp 4390 4392 4402
mp 36 506 4403
intro 4404
intro 4405
gen 4406
mp 4382 4389 4407
gen 4408
gen 4409
mp 41 4377 4410
intro 4411
+ 106 18
= 4413 1
+ 4001 5
= 4415 1
+ 3783 1
+ 17 106
+ 4418 1
+ 17 107
= 4419 4420
spec 3761 17 3762
spec 4421 1 4422
= 4415 13
spec 3274 5 3275
refl 19
law 4426
subst 4424 18 3783 4425 4427
subst 4416 4417 31 4423 4428
= 1 4415
+ 4001 1
+ 106 25
= 4431 4432
= 3891 3804
all 4434
spec 23 17 506
spec 4435 5 4436
spec 4433 1 4437
subst 4430 19 20 4438 4427
subst 4414 19 31 4429 4439
gen 4440
gen 4441
gen 4442
mp 35 4412 4443
intro 4444
+ 17 13
+ 129 17
= 1 4447
spec 4435 1 4436
spec 3760 5 4449
refl 26
law 4451
subst 4448 26 4446 4450 4452
= 4413 107
refl 20
law 4455
subst 4454 8 13 3183 4456
subst 4414 4446 26 4453 4457
subst 4416 20 26 4458 4438
gen 4459
gen 4460
gen 4461
mp 30 4445 4462
intro 4463
+ 18 178
+ 17 3149
= 4465 4466
imp 21 4467
all 4468
+ 8 0
+ 5 658
= 4470 4471
ind 21
+ 18 0
= 4474 1
= 18 25
= 1 2030
refl 658
law 4478
subst 4477 658 1 2034 4479
refl 8
law 4481
subst 4476 1 658 4480 4482
add0 8
law 4484
subst 4475 8 4471 4483 4485
mp 4472 4473 4486
+ 4001 6
= 4488 1
s 19
s 4415
= 4491 1
s 20
s 4413
= 4494 1
+ 17 9
+ 106 4083
= 4497 107
= 1 3163
subst 4499 3149 9 4131 3231
refl 4496
law 4501
subst 4498 9 3149 4500 4502
= 1 4497
addS 17 8
law 4505
subst 4504 4496 4493 4506 4502
subst 4495 4496 4466 4503 4507
= 4491 178
refl 4490
law 4510
subst 4509 19 20 506 4511
subst 4492 4493 4466 4508 4512
addS 18 1
law 4514
subst 4489 4490 4466 4513 4515
intro 4516
gen 4517
mp 4469 4487 4518
gen 4519
gen 4520
mp 24 4464 4521
intro 4522
+ 178 5
= 3149 4524
imp 14 4525
all 4526
= 658 2
ind 14
+ 0 5
= 1 4530
refl 2
law 4532
subst 4531 2 1 3988 4533
subst 3966 1 2 4534 2034
mp 4528 4529 4535
= 4083 1
s 13
+ 6 17
= 1 4539
spec 11 1 506
spec 10 5 4541
refl 4524
law 4543
subst 4540 4524 4538 4542 4544
= 4083 178
refl 9
law 4547
subst 4546 8 13 506 4548
subst 4537 4538 4524 4545 4549
subst 3164 9 4524 4550 4131
intro 4551
gen 4552
mp 4527 4536 4553
gen 4554
mp 16 4523 4555
intro 4556
+ 6 178
s 3149
= 4558 4559
imp 10 4560
all 4561
+ 178 0
= 4563 2029
ind 10
+ 6 0
= 4566 1
subst 3102 1 658 4480 3125
add0 178
law 4569
subst 4567 178 2029 4568 4570
mp 4564 4565 4571
+ 153 6
= 4573 1
s 7
s 3165
= 4576 1
s 9
s 4083
= 4579 178
refl 4578
law 4581
subst 4580 9 3149 4500 4582
= 4576 178
refl 4575
law 4585
subst 4584 7 9 506 4586
subst 4577 4578 4559 4583 4587
addS 6 1
law 4589
subst 4574 4575 4559 4588 4590
intro 4591
gen 4592
mp 4562 4572 4593
gen 4594
mp 12 4557 4595
intro 4596
+ 0 178
= 4598 178
imp 3 4599
all 4600
= 2881 0
ind 3
mp 4602 4603 2883
+ 0 6
= 4605 1
s 2
s 4530
= 4608 178
refl 4607
law 4610
subst 4609 2 1 506 4611
addS 0 1
law 4613
subst 4606 4607 178 4612 4614
intro 4615
gen 4616
mp 4601 4604 4617
mp 4 4597 4618"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 16
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3 bodyOk))))
theorem exportedNegative :
    ((((∀ n0 : Nat, ((((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → ((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 * n1) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ (Nat.succ 0))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∃ n0 : Nat, (((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ (Nat.succ 0))))) ∧ (∀ n0 : Nat, ((∃ n1 : Nat, ((n0 * n1) = (Nat.succ (Nat.succ (Nat.succ 0))))) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ (Nat.succ 0)))))))) :=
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
