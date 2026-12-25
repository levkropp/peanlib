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
v n1
= 3 4
bot
imp 5 6
all 7
imp 8 6
+ 4 2
v n3
= 10 11
imp 12 6
all 13
imp 14 6
v n2
* 16 4
+ 17 2
= 18 11
imp 19 6
imp 15 20
imp 21 6
imp 22 6
imp 9 23
imp 24 6
* 11 2
v n4
= 26 27
imp 28 6
all 29
imp 30 6
= 2 16
imp 31 32
imp 32 31
imp 34 6
imp 33 35
imp 36 6
imp 25 37
all 38
all 39
all 40
all 41"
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
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 56 0
bot
imp 79 80
all 81
imp 82 80
all 83
= 8 5
imp 85 80
all 86
imp 87 80
all 88
= 2 5
imp 90 80
all 91
imp 92 80
all 93
= 5 1
= 25 5
imp 96 80
all 97
imp 98 80
imp 95 99
all 100
all 101
v n3
+ 103 1
= 104 17
imp 105 80
all 106
imp 107 80
= 104 5
imp 109 80
all 110
imp 111 80
imp 99 112
imp 108 113
all 114
all 115
all 116
v n4
+ 118 1
= 119 103
imp 120 80
all 121
imp 122 80
* 118 17
+ 124 1
* 103 5
= 125 126
imp 127 80
all 128
imp 129 80
imp 99 130
imp 123 131
all 132
all 133
all 134
all 135
+ 103 5
+ 137 1
= 138 18
imp 139 80
all 140
imp 141 80
imp 142 108
all 143
all 144
all 145
s 17
+ 147 1
= 148 6
imp 149 80
all 150
imp 151 80
imp 99 152
all 153
all 154
= 7 5
imp 156 80
all 157
imp 158 80
imp 159 80
all 160
= 148 5
imp 162 80
all 163
imp 164 80
imp 95 80
imp 165 166
all 167
all 168
= 1 0
imp 170 80
s 1
= 5 172
imp 173 80
all 174
imp 175 80
imp 171 176
all 177
imp 99 80
= 8 17
imp 180 80
all 181
imp 182 80
imp 179 183
all 184
all 185
imp 166 165
imp 99 187
all 188
all 189
imp 183 95
imp 99 191
all 192
all 193
+ 51 1
= 195 5
imp 196 80
all 197
imp 198 80
= 25 66
imp 200 80
all 201
imp 202 80
imp 199 203
all 204
all 205
= 67 5
imp 207 80
all 208
imp 209 80
imp 171 99
imp 210 211
all 212
all 213
= 8 0
imp 215 80
all 216
imp 217 80
imp 218 170
all 219
* 103 1
= 221 17
imp 222 80
all 223
imp 224 80
= 221 18
imp 226 80
all 227
imp 228 80
= 221 5
imp 230 80
all 231
imp 232 80
imp 229 233
imp 225 234
all 235
all 236
all 237
= 1 17
= 221 118
imp 240 80
all 241
imp 242 80
imp 239 243
imp 243 239
hyp
= 8 103
imp 247 80
all 248
imp 249 80
spec 193 1 246
spec 192 17 251
+ 66 1
= 253 103
imp 254 80
imp 250 255
imp 256 80
imp 257 80
imp 199 258
mp 257 246 246
intro 260
intro 261
mp 259 246 262
intro 263
dne 264
mp 250 246 246
intro 266
intro 267
mp 256 265 268
intro 269
dne 270
mp 250 252 271
* 118 1
= 273 5
imp 274 80
all 275
imp 276 80
= 119 5
imp 278 80
all 279
imp 280 80
imp 171 281
imp 277 282
spec 213 17 246
spec 283 1 284
* 103 17
+ 286 5
= 221 287
imp 288 80
all 289
imp 290 80
= 221 286
imp 292 80
all 293
imp 294 80
* 118 103
= 273 296
imp 297 80
all 298
imp 299 80
+ 296 5
= 273 301
imp 302 80
all 303
imp 304 80
imp 305 277
imp 300 306
v n5
* 308 1
= 309 17
imp 310 80
all 311
imp 312 80
= 309 18
imp 314 80
all 315
imp 316 80
= 309 5
imp 318 80
all 319
imp 320 80
imp 317 321
imp 313 322
all 323
spec 237 17 246
spec 324 66 325
spec 307 1 326
= 66 66
spec 293 5 246
refl 66
law 330
mp 328 329 331
intro 332
mp 295 327 333
= 1 287
mp 254 246 246
intro 336
intro 337
mp 256 265 338
intro 339
dne 340
refl 253
law 342
subst 335 253 103 341 343
subst 277 103 253 344 246
mp 291 334 345
mp 233 285 346
= 0 1
imp 348 80
imp 199 349
spec 168 0 246
spec 350 1 351
mp 199 246 246
intro 353
intro 354
mp 259 246 355
intro 356
dne 357
mp 199 352 358
= 1 5
refl 1
law 361
subst 360 1 0 246 362
mp 348 359 363
intro 364
mp 171 347 365
mp 112 272 366
intro 367
mp 245 246 368
* 17 6
= 370 103
spec 241 6 246
* 103 147
= 373 1
+ 66 17
+ 286 103
= 376 1
+ 286 1
= 376 378
subst 360 1 17 246 362
refl 375
law 381
subst 379 17 1 380 382
subst 377 253 103 341 383
* 5 17
+ 385 17
= 1 376
+ 1 103
= 376 388
* 1 103
= 221 390
spec 63 17 246
spec 391 5 392
subst 389 66 385 393 382
subst 387 375 386 394 382
+ 51 5
* 17 396
+ 51 17
* 103 398
= 399 1
+ 17 385
= 104 388
spec 15 17 246
spec 402 385 403
* 17 51
+ 405 66
* 103 51
+ 407 286
= 408 1
+ 17 66
+ 103 286
= 411 104
refl 410
law 413
subst 412 66 385 393 414
+ 1 286
= 408 416
spec 53 17 246
refl 406
law 419
subst 417 405 17 418 420
subst 409 410 401 415 421
* 103 195
+ 407 221
= 423 424
* 118 8
* 118 5
+ 427 273
= 426 428
all 429
spec 71 17 246
spec 430 51 431
spec 425 5 432
subst 400 406 401 422 433
subst 400 401 386 404 434
= 373 221
= 147 1
+ 5 51
= 25 42
spec 15 5 246
spec 439 51 440
+ 17 51
= 1 442
= 442 1
+ 5 0
s 445
+ 17 0
s 447
= 448 172
add0 5
law 450
refl 446
law 452
subst 449 445 5 451 453
addS 5 0
law 455
subst 444 446 6 454 456
refl 438
law 458
subst 443 438 6 457 459
subst 437 438 396 441 460
refl 370
law 462
subst 436 6 396 461 463
subst 374 397 386 435 464
subst 374 386 375 395 465
subst 374 375 103 384 466
mp 371 372 467
intro 468
intro 469
mp 244 369 470
intro 471
intro 472
gen 473
gen 474
gen 475
gen 476
intro 477
= 273 17
imp 479 80
all 480
imp 481 80
+ 103 17
= 273 483
imp 484 80
all 485
= 309 103
imp 487 80
all 488
imp 489 80
+ 118 103
+ 491 1
= 492 118
imp 493 80
all 494
imp 495 80
= 17 0
v n6
* 498 1
= 499 5
imp 500 80
all 501
imp 502 80
= 1 103
refl 17
law 505
subst 504 17 0 246 506
spec 83 118 246
subst 503 0 17 507 508
intro 509
= 104 0
imp 511 80
all 512
imp 513 80
spec 219 17 246
+ 103 118
+ 516 1
+ 0 118
= 517 518
imp 519 80
all 520
imp 521 80
+ 118 5
+ 523 1
+ 0 5
= 524 525
imp 526 80
all 527
imp 528 80
= 119 0
imp 530 80
all 531
imp 532 80
imp 529 533
+ 308 5
+ 535 1
= 536 18
imp 537 80
all 538
imp 539 80
+ 308 1
= 541 17
imp 542 80
all 543
imp 544 80
imp 540 545
all 546
spec 145 17 246
spec 547 0 548
spec 534 103 549
= 492 518
imp 551 80
all 552
imp 553 80
= 517 491
imp 555 80
all 556
imp 557 80
+ 118 308
+ 559 1
+ 308 118
= 560 561
imp 562 80
all 563
imp 564 80
+ 561 1
= 566 5
imp 567 80
all 568
imp 569 80
= 560 5
imp 571 80
all 572
imp 573 80
imp 570 574
imp 565 575
+ 0 103
+ 308 498
+ 578 1
= 579 17
imp 580 80
all 581
imp 582 80
= 579 5
imp 584 80
all 585
imp 586 80
imp 99 587
imp 583 588
all 589
+ 17 103
spec 116 591 246
spec 590 483 592
spec 576 577 593
= 591 483
= 516 1
imp 596 574
spec 101 591 246
spec 597 483 598
= 1 491
+ 1 118
= 119 601
spec 15 103 246
spec 602 17 603
refl 483
law 605
subst 600 483 591 604 606
mp 595 599 607
mp 558 594 608
= 119 518
imp 610 80
all 611
imp 612 80
= 566 308
imp 614 80
all 615
imp 616 80
= 541 5
imp 618 80
all 619
imp 620 80
imp 621 570
imp 617 622
+ 498 308
+ 624 1
= 625 17
imp 626 80
all 627
imp 628 80
= 625 5
imp 630 80
all 631
imp 632 80
imp 99 633
imp 629 634
all 635
spec 116 483 246
spec 636 103 637
spec 623 577 638
mp 496 639 246
= 103 577
= 118 1
imp 642 621
spec 101 103 246
spec 643 577 644
= 1 518
spec 3 103 246
refl 577
law 648
subst 646 577 103 647 649
mp 641 645 650
mp 613 640 651
mp 554 609 652
mp 522 550 653
mp 514 515 654
mp 497 510 655
intro 656
* 308 5
+ 658 1
= 659 118
imp 660 80
all 661
imp 662 80
= 492 658
imp 664 80
all 665
imp 666 80
* 498 17
= 566 668
imp 669 80
all 670
imp 671 80
+ 668 1
= 673 5
imp 674 80
all 675
imp 676 80
imp 677 570
imp 672 678
spec 636 273 637
spec 679 103 680
= 483 273
= 491 1
imp 683 570
spec 101 483 246
spec 684 273 685
= 1 658
refl 273
law 688
subst 687 273 483 246 689
mp 682 686 690
mp 667 681 691
* 308 17
+ 693 1
= 694 118
imp 695 80
all 696
imp 697 80
= 659 693
imp 699 80
all 700
imp 701 80
* 498 103
= 673 703
imp 704 80
all 705
imp 706 80
+ 703 1
= 708 5
imp 709 80
all 710
imp 711 80
imp 712 677
imp 707 713
v n7
* 715 103
+ 716 1
= 717 17
imp 718 80
all 719
imp 720 80
= 717 5
imp 722 80
all 723
imp 724 80
imp 99 725
imp 721 726
all 727
spec 116 273 246
spec 728 427 729
spec 714 103 730
= 541 308
imp 732 80
all 733
imp 734 80
+ 498 1
= 736 498
imp 737 80
all 738
imp 739 80
* 498 5
= 673 741
imp 742 80
all 743
imp 744 80
imp 99 745
imp 740 746
+ 715 1
= 748 715
imp 749 80
all 750
imp 751 80
* 715 17
+ 753 1
* 715 5
= 754 755
imp 756 80
all 757
imp 758 80
imp 99 759
imp 752 760
all 761
v n8
+ 763 1
= 764 103
imp 765 80
all 766
imp 767 80
* 763 17
+ 769 1
= 770 126
imp 771 80
all 772
imp 773 80
imp 99 774
imp 768 775
all 776
all 777
spec 135 118 246
spec 778 118 779
spec 762 1 780
spec 747 5 781
spec 88 118 246
mp 735 782 783
imp 112 80
imp 785 250
spec 185 5 246
spec 786 1 787
mp 179 788 246
mp 183 784 789
mp 702 731 790
= 427 103
= 693 1
imp 793 712
spec 101 427 246
spec 794 103 795
mp 792 796 246
mp 698 791 797
mp 663 692 798
mp 496 657 799
mp 490 246 800
intro 801
= 499 118
imp 803 80
all 804
imp 805 80
spec 804 1 246
+ 118 309
= 808 491
+ 1 741
= 810 601
= 741 118
imp 811 812
+ 1 753
= 814 13
= 753 5
imp 815 816
all 817
spec 46 309 246
spec 818 103 819
spec 813 118 820
+ 308 741
= 822 1
+ 693 309
+ 703 741
= 825 1
* 308 25
* 498 137
= 828 1
= 828 499
refl 827
law 831
subst 830 25 5 246 832
subst 829 658 491 246 833
= 1 828
* 498 104
+ 703 499
= 836 837
* 715 8
* 715 1
+ 755 840
= 839 841
all 842
spec 71 308 246
spec 843 17 844
spec 838 1 845
subst 835 827 824 846 832
subst 826 827 491 834 847
= 822 810
= 1 703
refl 693
law 851
subst 850 693 118 246 852
refl 808
law 854
subst 849 118 693 853 855
subst 823 824 491 848 856
mp 809 821 857
mp 487 807 858
intro 859
mp 806 246 860
intro 861
gen 862
mp 98 246 863
intro 864
dne 865
mp 490 246 866
intro 867
mp 179 802 868
intro 869
dne 870
mp 490 246 871
intro 872
gen 873
mp 486 246 874
intro 875
dne 876
mp 482 246 877
intro 878
gen 879
mp 224 246 880
intro 881
dne 882
intro 883
intro 884
gen 885
gen 886
gen 887
mp 238 478 888
intro 889
spec 192 0 251
mp 218 891 246
spec 93 1 246
mp 93 892 893
intro 894
gen 895
mp 220 890 896
intro 897
+ 126 1
= 899 17
imp 900 80
all 901
imp 902 80
= 104 126
imp 904 80
all 905
imp 906 80
= 119 124
imp 908 80
all 909
imp 910 80
= 125 5
imp 912 80
all 913
imp 914 80
imp 915 281
imp 911 916
imp 99 621
imp 545 918
all 919
spec 116 17 246
spec 920 67 921
spec 917 5 922
= 119 427
imp 924 80
all 925
imp 926 80
imp 199 927
spec 205 17 246
spec 928 1 929
imp 349 199
imp 93 931
spec 189 0 246
spec 932 1 933
mp 93 934 893
refl 0
law 936
subst 170 0 1 246 937
mp 170 246 938
intro 939
mp 349 935 940
mp 199 930 941
mp 907 923 942
= 126 1
imp 944 915
spec 101 67 246
spec 945 5 946
mp 207 947 246
mp 903 943 948
intro 949
= 5 0
= 17 1
* 17 0
mul0 17
law 954
= 126 221
refl 67
law 957
subst 956 1 0 246 958
subst 944 953 0 955 959
= 1 126
subst 961 67 5 246 958
subst 952 67 0 960 962
mp 951 246 963
intro 964
mp 171 950 965
mp 108 246 966
intro 967
gen 968
mp 209 246 969
intro 970
dne 971
intro 972
intro 973
gen 974
gen 975
mp 214 898 976
intro 977
+ 405 1
= 979 66
imp 980 80
all 981
imp 982 80
= 25 405
imp 984 80
all 985
imp 986 80
= 104 407
imp 988 80
all 989
imp 990 80
+ 407 1
= 992 5
imp 993 80
all 994
imp 995 80
imp 996 112
imp 991 997
= 119 17
imp 999 80
all 1000
imp 1001 80
imp 99 281
imp 1002 1003
all 1004
* 5 51
spec 116 5 246
spec 1005 1006 1007
spec 998 56 1008
= 5 1006
imp 952 112
spec 101 5 246
spec 1011 1006 1012
= 1 405
spec 53 5 246
refl 1006
law 1016
subst 1014 1006 5 1015 1017
mp 1010 1013 1018
mp 987 1009 1019
= 25 17
imp 1021 80
all 1022
imp 1023 80
= 104 103
imp 1025 80
all 1026
imp 1027 80
= 992 126
imp 1029 80
all 1030
imp 1031 80
imp 199 1032
imp 1028 1033
= 119 118
imp 1035 80
all 1036
imp 1037 80
= 125 427
imp 1039 80
all 1040
imp 1041 80
imp 99 1042
imp 1038 1043
all 1044
= 541 103
imp 1046 80
all 1047
imp 1048 80
= 694 126
imp 1050 80
all 1051
imp 1052 80
imp 99 1053
imp 1049 1054
all 1055
all 1056
spec 135 5 246
spec 1057 5 1058
spec 1045 51 1059
spec 1034 1 1060
spec 88 5 246
mp 1024 1061 1062
mp 199 1063 246
mp 983 1020 1064
intro 1065
gen 1066
gen 1067
mp 206 978 1068
intro 1069
= 148 17
imp 1071 80
all 1072
imp 1073 80
spec 160 5 246
s 103
+ 1076 1
= 1077 17
imp 1078 80
all 1079
imp 1080 80
= 1077 5
imp 1082 80
all 1083
imp 1084 80
imp 99 1085
imp 1081 1086
s 118
+ 1088 1
= 1089 17
imp 1090 80
all 1091
imp 1092 80
= 1089 5
imp 1094 80
all 1095
imp 1096 80
imp 99 1097
imp 1093 1098
all 1099
spec 116 6 246
spec 1100 1 1101
spec 1087 5 1102
imp 952 80
imp 1104 1085
imp 112 1105
spec 189 5 246
spec 1106 1 1107
mp 99 1108 246
mp 166 1109 246
mp 165 1103 1110
mp 183 1111 246
mp 1074 1075 1112
intro 1113
dne 1114
intro 1115
intro 1116
gen 1117
gen 1118
mp 194 1070 1119
intro 1120
spec 177 1 246
mp 171 1122 246
= 1089 103
imp 1124 80
all 1125
imp 1126 80
spec 1125 1 246
+ 1088 5
= 1129 1
+ 118 17
= 1 1131
refl 137
law 1133
subst 1132 137 17 246 1134
subst 504 17 137 1135 506
= 1129 119
refl 5
law 1138
subst 239 5 172 246 1139
+ 51 388
+ 103 172
+ 118 6
= 1 1143
= 1143 1
+ 103 195
+ 118 396
= 1147 1
+ 51 104
+ 51 523
= 1150 195
spec 602 1 603
refl 1149
law 1153
subst 1151 104 388 1152 1154
+ 118 195
+ 51 119
= 1156 1157
+ 308 8
+ 5 541
= 1159 1160
all 1161
spec 34 103 246
spec 1162 51 1163
spec 1158 1 1164
subst 1148 1149 1141 1155 1165
= 1143 119
= 6 1
+ 1 51
spec 15 1 246
spec 14 51 1170
= 1 438
= 438 1
+ 1 0
s 1174
= 446 172
add0 1
law 1177
refl 1175
law 1179
subst 1176 1174 1 1178 1180
addS 1 0
law 1182
subst 1173 1175 172 1181 1183
refl 1169
law 1185
subst 1172 1169 172 1184 1186
subst 1168 1169 195 1171 1187
refl 1142
law 1189
subst 1167 172 195 1188 1190
subst 1145 1146 1141 1166 1191
subst 1144 1142 1141 1192 1190
+ 51 103
+ 1194 1
+ 51 118
+ 1196 5
= 1197 1
+ 1196 1
= 1199 1157
+ 396 1
+ 51 8
= 1201 1202
all 1203
spec 23 51 246
spec 1204 103 1205
spec 1200 1 1206
subst 1198 1149 1141 1155 1207
= 1129 13
= 1088 1
+ 103 51
spec 602 51 603
+ 118 51
= 1 1213
= 1213 1
+ 103 0
s 1216
+ 118 0
s 1218
= 1219 172
add0 103
law 1221
refl 1217
law 1223
subst 1220 1216 103 1222 1224
addS 103 0
law 1226
subst 1215 1217 1076 1225 1227
refl 1211
law 1229
subst 1214 1211 1076 1228 1230
subst 1210 1211 1194 1212 1231
refl 1077
law 1233
subst 1209 1076 1194 1232 1234
subst 1130 1195 1141 1208 1235
subst 1130 1141 1142 1193 1236
subst 1137 172 5 1140 1237
subst 1130 137 17 1136 1238
mp 1078 1128 1239
intro 1240
mp 1127 246 1241
intro 1242
gen 1243
mp 175 1123 1244
intro 1245
dne 1246
mp 1081 246 1247
intro 1248
= 103 1
= 103 104
= 1 1216
add0 17
law 1253
refl 447
law 1255
subst 1252 447 17 1254 1256
subst 1251 0 1 363 1257
subst 1250 25 5 246 1258
mp 37 246 1259
intro 1260
dne 1261
mp 1081 246 1262
intro 1263
mp 171 1249 1264
intro 1265
dne 1266
mp 1081 246 1267
intro 1268
gen 1269
mp 98 246 1270
intro 1271
dne 1272
intro 1273
intro 1274
gen 1275
gen 1276
mp 190 1121 1277
intro 1278
imp 165 80
= 8 147
imp 1281 80
all 1282
imp 1283 80
imp 1280 1284
all 1285
imp 185 1286
all 1287
imp 93 80
imp 1289 218
all 1290
ind 185
mp 93 246 893
intro 1293
dne 1294
intro 1295
gen 1296
mp 1291 1292 1297
= 25 1076
imp 1299 80
all 1300
imp 1301 80
= 8 1088
imp 1303 80
all 1304
imp 1305 80
spec 154 1 246
spec 153 17 1307
imp 281 80
= 8 118
imp 1310 80
all 1311
imp 1312 80
imp 1309 1313
spec 1314 1 246
= 1089 6
imp 1316 80
all 1317
imp 1318 80
imp 281 1319
spec 154 17 246
spec 1320 1 1321
mp 112 1322 246
subst 1097 172 5 1140 1323
mp 1081 246 1324
intro 1325
mp 785 1315 1326
mp 250 1308 1327
subst 1306 172 5 1140 1328
mp 1302 246 1329
intro 1330
gen 1331
mp 175 1123 1332
intro 1333
dne 1334
mp 1284 246 1335
intro 1336
= 8 1076
imp 1338 80
all 1339
imp 1340 80
spec 93 6 246
subst 1341 0 1 363 1342
mp 1284 246 1343
intro 1344
mp 171 1337 1345
intro 1346
dne 1347
intro 1348
gen 1349
intro 1350
gen 1351
mp 1288 1298 1352
mp 186 1279 1353
intro 1354
= 172 0
imp 1356 80
= 6 172
imp 1358 80
all 1359
imp 1360 80
imp 1357 1361
imp 177 1362
all 1363
= 0 0
imp 1365 80
= 0 172
imp 1367 80
all 1368
imp 1369 80
imp 1366 1370
ind 177
mp 1365 246 937
intro 1373
dne 1374
intro 1375
mp 1371 1372 1376
= 172 172
spec 1359 1 246
refl 172
law 1380
mp 1378 1379 1381
intro 1382
intro 1383
intro 1384
gen 1385
mp 1364 1377 1386
mp 178 1355 1387
intro 1388
mp 165 1103 246
spec 101 1 246
spec 100 5 1391
subst 239 5 1 246 1139
mp 360 1392 1393
mp 183 1390 1394
mp 1074 1075 1395
intro 1396
intro 1397
gen 1398
gen 1399
mp 169 1389 1400
intro 1401
nz 1
law 1403
+ 5 172
= 1405 445
+ 1 6
= 1407 1174
= 6 0
imp 1408 1409
+ 1 147
= 1411 13
= 147 5
imp 1412 1413
all 1414
spec 46 172 246
spec 1415 0 1416
spec 1410 5 1417
+ 17 6
= 1419 1
+ 147 5
= 1421 1
= 1 447
refl 445
law 1424
subst 1423 445 5 451 1425
subst 1422 5 445 1426 246
+ 51 13
= 1 1421
+ 398 5
= 1430 1
+ 51 18
= 1432 195
spec 439 1 440
refl 1202
law 1435
subst 1433 8 13 1434 1436
+ 398 1
+ 51 25
= 1438 1439
spec 1204 5 1205
spec 1440 1 1441
subst 1431 1202 1428 1437 1442
= 1421 13
refl 7
law 1445
subst 1444 6 396 461 1446
subst 1422 1201 1428 1443 1447
subst 1429 7 1428 1448 1446
+ 5 195
+ 17 396
= 1451 1
+ 17 195
= 1453 1439
+ 103 8
+ 5 104
= 1455 1456
all 1457
spec 34 5 246
spec 1458 51 1459
spec 1454 1 1460
subst 1452 1202 1428 1437 1461
= 1419 25
refl 1405
law 1464
subst 1463 172 195 1188 1465
subst 1420 1450 1428 1462 1466
subst 1420 1428 7 1449 1467
subst 1420 7 445 1427 1468
mp 1406 1418 1469
mp 1356 1404 1470
mp 80 246 1471
intro 1472
gen 1473
mp 158 246 1474
intro 1475
dne 1476
intro 1477
gen 1478
mp 161 1402 1479
intro 1480
= 1077 147
imp 1482 80
all 1483
imp 1484 80
spec 1483 1 246
+ 1076 5
= 1487 172
= 1 137
refl 25
law 1490
subst 1489 25 5 246 1491
subst 239 5 25 1492 1139
= 1487 1
+ 51 42
s 25
s 137
= 1 1497
= 1497 1
+ 42 51
+ 5 103
+ 1501 51
= 1502 1
+ 1 398
= 1450 1202
spec 34 1 246
spec 33 51 1506
spec 1505 17 1507
+ 1 442
+ 5 1211
= 1510 8
spec 402 51 403
refl 1509
law 1513
subst 1511 442 398 1512 1514
+ 1501 1
= 1516 1456
spec 23 1 246
spec 22 17 1518
spec 1517 51 1519
subst 1503 1509 1504 1515 1520
subst 1503 1504 1495 1508 1521
s 42
= 1 1502
+ 42 0
s 1525
+ 1501 0
s 1527
= 1528 172
add0 42
law 1530
refl 1526
law 1532
subst 1529 1525 42 1531 1533
addS 42 0
law 1535
subst 1503 1526 1523 1534 1536
refl 1500
law 1538
subst 1524 1500 1523 1537 1539
= 1497 172
spec 402 1 403
refl 1496
law 1543
subst 1541 25 42 1542 1544
subst 1499 1523 1500 1540 1545
subst 1499 1500 1495 1522 1546
subst 1498 1496 1495 1547 1544
+ 1194 5
= 1549 1
+ 51 137
= 1551 195
refl 1439
law 1553
subst 1552 25 42 1542 1554
= 1195 1149
spec 1204 17 1205
spec 1556 1 1557
subst 1550 1439 1495 1555 1558
= 1487 13
= 1076 1
= 1 1211
= 1211 1
= 1217 172
refl 448
law 1565
subst 1564 447 17 1254 1566
addS 17 0
law 1568
subst 1563 448 147 1567 1569
refl 442
law 1571
subst 1562 442 147 1570 1572
subst 1561 442 398 1512 1573
refl 148
law 1575
subst 1560 147 398 1574 1576
subst 1494 1438 1495 1559 1577
subst 1494 1495 1496 1548 1578
subst 1488 25 5 1493 1579
mp 149 1486 1580
intro 1581
mp 1485 246 1582
intro 1583
gen 1584
mp 98 246 1585
intro 1586
dne 1587
intro 1588
gen 1589
gen 1590
mp 155 1481 1591
intro 1592
spec 121 1 246
+ 104 5
= 1595 18
= 524 104
= 523 103
imp 1597 1598
+ 308 17
+ 1600 1
= 1601 8
= 1600 5
imp 1602 1603
all 1604
spec 40 104 246
spec 1605 17 1606
spec 1599 5 1607
+ 523 17
= 1609 1
+ 1 1501
+ 1131 5
= 1 1612
= 1612 1
+ 17 118
+ 1615 5
= 1616 1
+ 5 388
spec 1458 1 1459
spec 32 103 1619
+ 17 523
= 1621 25
refl 1456
law 1623
subst 1622 104 388 1152 1624
+ 1615 1
+ 17 119
= 1626 1627
= 138 1455
all 1629
spec 23 5 246
spec 1630 103 1631
spec 1628 1 1632
subst 1617 1456 1618 1625 1633
subst 1617 1618 1611 1620 1634
= 1612 13
spec 602 5 603
refl 138
law 1638
subst 1636 137 1501 1637 1639
subst 1614 1516 1611 1635 1640
subst 1613 138 1611 1641 1639
+ 388 5
+ 5 118
+ 1644 17
= 1645 1
+ 1 137
+ 5 1131
= 1648 8
refl 1647
law 1650
subst 1649 137 1501 1637 1651
+ 1644 1
+ 5 119
= 1653 1654
spec 22 103 1518
spec 1655 5 1656
subst 1646 1647 1611 1652 1657
= 1609 42
refl 1595
law 1660
subst 1659 104 388 1152 1661
subst 1610 1643 1611 1658 1662
subst 1610 1611 138 1642 1663
subst 1610 138 18 246 1664
mp 1596 1608 1665
mp 105 1594 1666
intro 1667
mp 123 246 1668
intro 1669
gen 1670
mp 141 246 1671
intro 1672
dne 1673
intro 1674
gen 1675
gen 1676
gen 1677
mp 146 1593 1678
intro 1679
* 308 103
+ 1681 1
= 1682 124
imp 1683 80
all 1684
imp 1685 80
* 498 118
+ 1687 1
= 1688 1681
imp 1689 80
all 1690
imp 1691 80
* 5 103
+ 1693 273
+ 1681 1694
= 1695 124
spec 1690 1694 246
* 17 118
+ 1698 61
+ 1687 1699
= 1700 390
= 1 308
+ 498 17
= 1 1703
refl 535
law 1705
subst 1704 535 118 246 1706
refl 118
law 1708
subst 1702 118 535 1707 1709
* 1703 5
+ 1698 1711
+ 1687 1712
* 1703 1
= 1713 1714
= 1 523
refl 104
law 1717
subst 1716 104 17 246 1718
subst 504 17 104 1719 506
= 1713 1
* 1 308
* 103 308
+ 1693 1723
+ 1722 1724
+ 61 1725
* 535 104
* 1703 523
= 1 1728
= 1728 1
+ 5 308
* 1731 388
+ 17 498
* 1733 1644
= 1734 1
+ 61 1693
+ 1722 1723
+ 1736 1737
+ 385 1698
* 5 498
* 118 498
+ 1740 1741
+ 1739 1742
= 1743 1
+ 1693 1737
+ 61 1745
+ 1698 1742
+ 385 1747
+ 385 1
= 1748 1749
+ 1740 1
+ 1698 1751
+ 1698 1
+ 1740 1753
= 1752 1754
+ 1723 8
+ 1723 1
+ 5 1757
= 1756 1758
all 1759
spec 34 1693 246
spec 1760 1722 1761
spec 1755 1723 1762
refl 1746
law 1764
subst 1750 1745 1725 1763 1765
+ 1739 1
+ 385 1753
= 1767 1768
* 17 103
+ 1770 5
+ 1771 1
+ 1770 8
= 1772 1773
all 1774
spec 23 61 246
spec 1775 1693 1776
spec 1769 1737 1777
subst 1744 1746 1726 1766 1778
* 5 388
* 308 388
+ 1780 1781
* 17 1644
* 498 1644
+ 1783 1784
= 1785 1
+ 1736 1781
+ 1739 1784
= 1788 1767
= 1784 1
+ 309 1681
+ 741 1687
= 1792 1
+ 1722 1681
+ 1740 1687
= 1795 1751
* 1 498
= 499 1797
spec 63 308 246
spec 1798 103 1799
refl 1794
law 1801
subst 1796 1681 1723 1800 1802
+ 1 1687
= 1792 1804
spec 1798 1 1799
refl 1791
law 1807
subst 1805 309 1722 1806 1808
subst 1793 1794 1737 1803 1809
* 498 8
+ 741 499
= 1811 1812
spec 843 1 844
spec 1813 103 1814
subst 1790 1791 1737 1810 1815
refl 1787
law 1817
subst 1789 1781 1737 1816 1818
+ 1 1784
= 1785 1820
= 1783 1
+ 56 1693
+ 66 1698
+ 1 1698
= 1824 1825
* 1 17
= 67 1827
spec 63 5 246
spec 1828 1 1829
refl 1823
law 1831
subst 1826 56 61 1830 1832
* 103 8
+ 126 221
= 1834 1835
all 1836
spec 71 5 246
spec 1837 1 1838
spec 69 103 1839
subst 1822 1823 1736 1833 1840
refl 1782
law 1842
subst 1821 1780 1736 1841 1843
subst 1786 1787 1738 1819 1844
* 1733 1
+ 67 499
= 1846 1847
* 137 1
+ 221 56
= 1849 1850
all 1851
spec 77 5 246
spec 1852 308 1853
spec 1848 388 1854
subst 1735 1782 1738 1845 1855
subst 1735 1738 1726 1779 1856
* 1731 104
* 1733 523
= 1859 1846
refl 1858
law 1861
subst 1860 104 388 1152 1862
* 1 523
= 1728 1864
+ 1 498
= 736 1866
spec 15 308 246
spec 1867 5 1868
refl 1727
law 1870
subst 1865 535 1731 1869 1871
subst 1730 1858 1732 1863 1872
subst 1730 1732 1726 1857 1873
subst 1729 1727 1726 1874 1871
+ 1722 1693
+ 61 1876
+ 1723 1877
+ 1740 1698
+ 385 1879
+ 1741 1880
= 1881 1
+ 1723 1876
+ 61 1883
+ 1741 1879
+ 385 1885
= 1886 1749
= 1885 1
+ 1723 1693
+ 1722 1889
+ 1741 1698
+ 1740 1891
= 1892 1751
+ 1741 1
+ 1 1741
= 1894 1895
spec 15 1723 246
spec 1896 1693 1897
refl 1890
law 1899
subst 1893 1889 1724 1898 1900
+ 1741 1751
+ 1740 1894
= 1902 1903
* 308 715
+ 1905 8
+ 1905 1
+ 5 1907
= 1906 1908
all 1909
spec 34 1723 246
spec 1910 1722 1911
spec 1904 1693 1912
subst 1888 1890 1725 1901 1913
refl 1884
law 1915
subst 1887 1883 1725 1914 1916
+ 1741 1749
+ 385 1894
= 1918 1919
spec 1910 61 1911
spec 1920 1876 1921
subst 1882 1884 1726 1917 1922
* 535 1
+ 1693 1924
+ 1723 1925
+ 1741 1712
= 1927 1894
= 1712 1
+ 61 1722
+ 1693 1930
+ 385 1740
+ 1698 1932
= 1933 1
+ 1693 1722
+ 61 1935
+ 1698 1740
+ 385 1937
= 1938 1749
= 1753 1825
spec 15 1693 246
spec 1940 1722 1941
refl 1936
law 1943
subst 1939 1935 1876 1942 1944
+ 1698 1749
= 1946 1768
spec 1760 61 1761
spec 1947 1722 1948
subst 1934 1936 1877 1945 1949
= 1712 1753
= 1711 1
* 1731 1
* 1733 5
= 1954 1
+ 56 309
+ 66 741
= 1957 1
+ 61 309
+ 385 741
= 1960 1749
refl 1959
law 1962
subst 1961 309 1722 1806 1963
= 1957 810
refl 1956
law 1966
subst 1965 56 61 1830 1967
subst 1958 1959 1930 1964 1968
spec 1848 1 1854
subst 1955 1956 1930 1969 1970
= 1711 61
refl 1924
law 1973
subst 1972 535 1731 1869 1974
subst 1952 1953 1930 1971 1975
refl 1925
law 1977
subst 1951 1924 1930 1976 1978
subst 1929 1931 1877 1950 1979
refl 1926
law 1981
subst 1928 1925 1877 1980 1982
+ 1 1712
= 1713 1984
+ 1681 1925
refl 1986
law 1987
subst 1985 1681 1723 1800 1988
subst 1721 1926 1878 1983 1989
subst 1721 1878 1726 1923 1990
subst 1721 1726 1727 1875 1991
subst 1715 104 17 1720 1992
subst 1701 535 118 1710 1993
mp 1696 1697 1994
intro 1995
mp 1692 246 1996
intro 1997
gen 1998
mp 107 246 1999
intro 2000
dne 2001
mp 1686 246 2002
intro 2003
gen 2004
mp 122 246 2005
intro 2006
dne 2007
intro 2008
intro 2009
gen 2010
gen 2011
gen 2012
gen 2013
mp 136 1680 2014
intro 2015
+ 118 8
= 2017 17
spec 1047 8 246
+ 308 18
= 2020 1
= 2020 13
= 1 118
= 1 1600
refl 523
law 2025
subst 2024 523 103 246 2026
refl 103
law 2028
subst 2023 103 523 2027 2029
+ 1 1644
+ 1600 5
= 1 2032
= 2032 1
+ 17 308
+ 2035 5
= 2036 1
+ 5 601
spec 32 118 1619
+ 17 535
= 2040 25
+ 1 308
= 541 2042
spec 15 118 246
spec 2043 1 2044
refl 1654
law 2046
subst 2041 119 601 2045 2047
+ 2035 1
+ 17 541
= 2049 2050
spec 1630 118 1631
spec 2051 1 2052
subst 2037 1654 2038 2048 2053
subst 2037 2038 2031 2039 2054
= 2032 13
spec 2043 5 2044
refl 524
law 2058
subst 2056 523 1644 2057 2059
subst 2034 1653 2031 2055 2060
subst 2033 524 2031 2061 2059
+ 118 13
+ 5 17
+ 308 2064
= 2065 1
+ 1 523
+ 5 1600
= 2068 8
refl 2067
law 2070
subst 2069 523 1644 2057 2071
+ 498 8
+ 5 736
= 2073 2074
all 2075
spec 34 118 246
spec 2076 1 2077
spec 1161 5 2078
subst 2066 2067 2031 2072 2079
= 2020 541
refl 2017
law 2082
subst 2081 8 13 1434 2083
subst 2021 2063 2031 2080 2084
subst 2021 2031 524 2062 2085
subst 2022 523 103 2030 2086
subst 2021 104 17 1720 2087
mp 2018 2019 2088
intro 2089
mp 1049 246 2090
intro 2091
gen 2092
mp 107 246 2093
intro 2094
dne 2095
mp 1002 246 2096
intro 2097
gen 2098
mp 107 246 2099
intro 2100
dne 2101
intro 2102
intro 2103
gen 2104
gen 2105
gen 2106
mp 117 2016 2107
intro 2108
= 445 1
spec 97 0 246
= 447 1
subst 2112 5 1 246 451
mp 2110 2111 2113
intro 2114
intro 2115
gen 2116
gen 2117
mp 102 2109 2118
intro 2119
spec 91 1 246
spec 3 1 246
mp 3 2121 2122
intro 2123
gen 2124
mp 94 2120 2125
intro 2126
= 1174 1
spec 86 0 246
mp 2128 2129 1178
intro 2130
gen 2131
mp 89 2127 2132
intro 2133
* 1 0
= 2135 0
spec 81 0 246
mul0 1
law 2138
mp 2136 2137 2139
intro 2140
gen 2141
mp 84 2134 2142
intro 2143
* 483 5
= 2145 1
* 1 18
* 5 483
= 2148 1
+ 1827 61
+ 1693 385
= 2151 1
+ 67 61
+ 126 385
= 2154 899
spec 63 1 246
spec 62 5 2156
refl 2153
law 2158
subst 2155 61 56 2157 2159
+ 1 385
= 2151 2161
spec 62 17 2156
refl 2150
law 2164
subst 2162 1827 67 2163 2165
subst 2152 2153 74 2160 2166
* 5 104
+ 1693 56
= 2168 2169
spec 71 1 246
spec 70 17 2171
spec 2170 5 2172
subst 2149 2150 74 2167 2173
* 483 1
* 1 483
= 2175 2176
spec 63 18 246
spec 2177 1 2178
subst 2146 2147 74 2174 2179
gen 2180
gen 2181
gen 2182
mp 78 2144 2183
intro 2184
* 17 1405
* 17 172
+ 66 2187
= 2186 2188
imp 69 2189
all 2190
* 5 1174
* 5 0
+ 56 2193
= 2192 2194
ind 69
* 17 445
= 2197 1
= 66 1
+ 56 0
+ 66 0
= 2201 253
= 1 953
mul0 5
law 2204
refl 2193
law 2206
subst 2203 2193 0 2205 2207
refl 2200
law 2209
subst 2202 0 2193 2208 2210
= 1 2201
add0 56
law 2213
subst 2212 2200 56 2214 2210
subst 2199 2200 2194 2211 2215
= 2197 67
refl 2192
law 2218
subst 2217 1174 1 1178 2219
subst 2198 56 2194 2216 2220
mp 2195 2196 2221
* 103 1419
= 2223 1
* 17 9
s 18
* 103 2226
= 2227 1
+ 65 17
* 103 18
+ 2230 103
= 2231 1
+ 68 17
+ 286 126
+ 2234 103
= 2235 1
+ 67 17
+ 66 2237
+ 126 103
+ 286 2239
= 2240 378
* 103 6
= 1 2242
mulS 17 1
law 2244
refl 2187
law 2246
subst 2243 2187 2237 2245 2247
refl 2238
law 2249
subst 2241 2237 2187 2248 2250
+ 2234 1
+ 286 899
= 2252 2253
+ 301 1
+ 296 8
= 2255 2256
all 2257
spec 23 66 246
spec 2258 67 2259
spec 2254 17 2260
subst 2236 2238 2188 2251 2261
= 2231 388
refl 2229
law 2264
subst 2263 65 68 246 2265
subst 2232 2233 2188 2262 2266
mulS 17 8
law 2268
subst 2228 2229 2188 2267 2269
= 2223 221
addS 5 1
law 2272
refl 2186
law 2274
subst 2271 1405 9 2273 2275
subst 2224 2225 2188 2270 2276
intro 2277
gen 2278
mp 2191 2222 2279
gen 2280
gen 2281
mp 72 2185 2282
intro 2283
* 5 172
* 172 5
= 2285 2286
imp 62 2287
all 2288
= 2135 48
ind 62
= 2193 1
* 0 5
= 1 2293
spec 49 1 246
refl 48
law 2296
subst 2294 48 0 2295 2297
subst 2292 0 48 2298 2139
mp 2290 2291 2299
= 370 1
+ 56 5
= 375 1
+ 61 5
* 6 17
= 1 2305
spec 59 1 246
spec 58 5 2307
refl 2286
law 2309
subst 2306 2286 2304 2308 2310
= 375 42
refl 2302
law 2313
subst 2312 56 61 246 2314
subst 2303 2304 2286 2311 2315
mulS 5 1
law 2317
subst 2301 2302 2286 2316 2318
intro 2319
gen 2320
mp 2289 2300 2321
gen 2322
mp 64 2284 2323
intro 2324
* 6 172
+ 2285 172
= 2326 2327
imp 58 2328
all 2329
* 172 0
+ 2135 0
= 2331 2332
ind 58
* 6 0
= 2335 1
+ 2193 0
= 1 2337
add0 2135
law 2339
refl 2332
law 2341
subst 2338 2332 2135 2340 2342
= 1 2193
refl 2135
law 2345
subst 2344 2135 0 2139 2346
subst 348 2135 2332 2343 2347
mul0 172
law 2349
subst 2336 0 2332 2348 2350
mp 2333 2334 2351
* 147 6
= 2353 1
+ 55 6
* 147 5
+ 2356 147
= 2357 1
+ 57 6
+ 66 5
+ 2360 147
= 2361 1
+ 57 5
s 2363
+ 2360 17
s 2365
= 2366 1
+ 2302 1
s 2368
+ 375 5
s 2370
= 2371 1
+ 2302 172
+ 375 6
= 2374 1407
= 1 370
refl 2285
law 2377
subst 2376 2285 2302 2318 2378
refl 2373
law 2380
subst 2375 2302 2285 2379 2381
= 1 2374
addS 2302 1
law 2384
subst 2383 2373 2369 2385 2381
subst 2372 2373 2327 2382 2386
= 2366 172
+ 2360 1
+ 253 5
= 2389 2390
+ 287 1
+ 378 5
= 2392 2393
all 2394
spec 29 56 246
spec 2395 1 2396
spec 2391 5 2397
refl 2364
law 2399
subst 2388 2363 2368 2398 2400
subst 2367 2369 2327 2387 2401
addS 57 5
law 2403
subst 2362 2364 2327 2402 2404
= 2357 1411
refl 2355
law 2407
subst 2406 55 57 246 2408
subst 2358 2359 2327 2405 2409
mulS 6 1
law 2411
subst 2354 2355 2327 2410 2412
intro 2413
gen 2414
mp 2330 2352 2415
gen 2416
mp 60 2325 2417
intro 2418
= 1006 1
+ 2135 1
+ 2193 5
= 2422 1
= 2422 13
refl 2421
law 2425
subst 2424 2135 0 2139 2426
subst 2423 2 1 2122 2427
mulS 1 0
law 2429
subst 2420 2421 1 2428 2430
gen 2431
mp 54 2419 2432
intro 2433
* 0 172
= 2435 0
imp 49 2436
all 2437
* 0 0
= 2439 0
ind 49
mul0 0
law 2442
mp 2440 2441 2443
* 0 6
= 2445 1
+ 48 0
+ 2293 0
= 2448 1
add0 48
law 2450
subst 2449 48 0 246 2451
mulS 0 1
law 2453
subst 2446 2447 0 2452 2454
intro 2455
gen 2456
mp 2438 2444 2457
mp 50 2434 2458
intro 2459
= 104 25
= 103 17
imp 2461 2462
= 119 8
= 118 5
imp 2464 2465
all 2466
spec 40 17 246
spec 2467 5 2468
spec 2463 1 2469
= 137 1
= 1501 1
spec 14 5 1170
subst 2472 13 8 2473 246
subst 2471 42 8 2474 1542
mp 36 2470 2475
intro 2476
gen 2477
gen 2478
gen 2479
mp 47 2460 2480
intro 2481
+ 17 172
= 2483 1405
imp 2484 37
imp 38 2485
all 2486
= 445 1174
imp 2488 95
ind 38
subst 2112 1174 1 1178 246
subst 952 445 1 2491 1426
intro 2492
mp 2489 2490 2493
= 1496 9
inj 25 8
law 2496
+ 103 6
= 2498 1
subst 2499 1405 9 2273 246
= 1 2498
addS 17 1
law 2502
refl 2483
law 2504
subst 2501 2483 1496 2503 2505
subst 1499 2483 9 2500 2506
mp 2495 2497 2507
mp 36 246 2508
intro 2509
intro 2510
gen 2511
mp 2487 2494 2512
gen 2513
gen 2514
mp 41 2482 2515
intro 2516
+ 103 18
= 2518 1
+ 483 5
= 2520 1
+ 2064 1
+ 591 1
+ 17 104
= 2523 2524
spec 1630 17 1631
spec 2525 1 2526
= 2520 13
spec 402 5 403
refl 19
law 2530
subst 2528 18 2064 2529 2531
subst 2521 2522 31 2527 2532
= 1 2520
+ 483 1
+ 103 25
= 2535 2536
= 524 2017
all 2538
spec 23 17 246
spec 2539 5 2540
spec 2537 1 2541
subst 2534 19 20 2542 2531
subst 2519 19 31 2533 2543
gen 2544
gen 2545
gen 2546
mp 35 2517 2547
intro 2548
+ 17 13
+ 137 17
= 1 2551
spec 2539 1 2540
spec 1629 5 2553
refl 26
law 2555
subst 2552 26 2550 2554 2556
= 2518 104
refl 20
law 2559
subst 2558 8 13 1434 2560
subst 2519 2550 26 2557 2561
subst 2521 20 26 2562 2542
gen 2563
gen 2564
gen 2565
mp 30 2549 2566
intro 2567
+ 18 172
+ 17 1405
= 2569 2570
imp 21 2571
all 2572
+ 8 0
+ 5 1174
= 2574 2575
ind 21
+ 18 0
= 2578 1
= 18 25
= 1 445
refl 1174
law 2582
subst 2581 1174 1 1178 2583
refl 8
law 2585
subst 2580 1 1174 2584 2586
add0 8
law 2588
subst 2579 8 2575 2587 2589
mp 2576 2577 2590
+ 483 6
= 2592 1
s 19
s 2520
= 2595 1
s 20
s 2518
= 2598 1
+ 17 9
+ 103 2226
= 2601 104
= 1 1419
subst 2603 1405 9 2273 1465
refl 2600
law 2605
subst 2602 9 1405 2604 2606
= 1 2601
addS 17 8
law 2609
subst 2608 2600 2597 2610 2606
subst 2599 2600 2570 2607 2611
= 2595 172
refl 2594
law 2614
subst 2613 19 20 246 2615
subst 2596 2597 2570 2612 2616
addS 18 1
law 2618
subst 2593 2594 2570 2617 2619
intro 2620
gen 2621
mp 2573 2591 2622
gen 2623
gen 2624
mp 24 2568 2625
intro 2626
+ 172 5
= 1405 2628
imp 14 2629
all 2630
= 1174 2
ind 14
= 1 525
refl 2
law 2635
subst 2634 2 1 2122 2636
subst 2110 1 2 2637 1178
mp 2632 2633 2638
= 2226 1
s 13
+ 6 17
= 1 2642
spec 11 1 246
spec 10 5 2644
refl 2628
law 2646
subst 2643 2628 2641 2645 2647
= 2226 172
refl 9
law 2650
subst 2649 8 13 246 2651
subst 2640 2641 2628 2648 2652
subst 1420 9 2628 2653 2273
intro 2654
gen 2655
mp 2631 2639 2656
gen 2657
mp 16 2627 2658
intro 2659
+ 6 172
s 1405
= 2661 2662
imp 10 2663
all 2664
+ 172 0
= 2666 1175
ind 10
+ 6 0
= 2669 1
subst 1358 1 1174 2584 1381
add0 172
law 2672
subst 2670 172 1175 2671 2673
mp 2667 2668 2674
+ 147 6
= 2676 1
s 7
s 1421
= 2679 1
s 9
s 2226
= 2682 172
refl 2681
law 2684
subst 2683 9 1405 2604 2685
= 2679 172
refl 2678
law 2688
subst 2687 7 9 246 2689
subst 2680 2681 2662 2686 2690
addS 6 1
law 2692
subst 2677 2678 2662 2691 2693
intro 2694
gen 2695
mp 2665 2675 2696
gen 2697
mp 12 2660 2698
intro 2699
+ 0 172
= 2701 172
imp 3 2702
all 2703
+ 0 0
= 2705 0
ind 3
add0 0
law 2708
mp 2706 2707 2709
+ 0 6
= 2711 1
s 2
s 525
= 2714 172
refl 2713
law 2716
subst 2715 2 1 246 2717
addS 0 1
law 2719
subst 2712 2713 172 2718 2720
intro 2721
gen 2722
mp 2704 2710 2723
mp 4 2700 2724"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 9
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 9 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → (((((∀ n4 : Nat, (((n3 + n4) = n1) → False)) → False) → ((((n1 * n2) + n3) = n0) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((n1 * n4) = n0) → False)) → False) → (n3 = n1)) → (((n3 = n1) → ((∀ n4 : Nat, (((n1 * n4) = n0) → False)) → False)) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) ∧ ((∃ n4 : Nat, ((n3 + n4) = n1)) ∧ (((n1 * n2) + n3) = n0))) → (((∃ n4 : Nat, ((n1 * n4) = n0)) → (n3 = n1)) ∧ ((n3 = n1) → (∃ n4 : Nat, ((n1 * n4) = n0))))))))) :=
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
