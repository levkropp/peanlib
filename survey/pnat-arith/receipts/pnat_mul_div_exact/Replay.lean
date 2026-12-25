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
s 4
* 16 32
= 33 11
imp 31 34
imp 25 35
all 36
all 37
all 38
all 39"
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
= 8 103
imp 239 80
all 240
imp 241 80
+ 66 1
= 243 103
imp 244 80
imp 242 245
imp 246 80
imp 247 80
imp 199 248
imp 249 80
= 221 118
imp 251 80
all 252
imp 253 80
= 1 17
imp 254 255
imp 255 254
imp 257 80
imp 256 258
imp 259 80
imp 250 260
all 261
all 262
all 263
all 264
* 103 147
= 266 1
+ 66 17
* 103 17
+ 269 103
= 270 1
hyp
mp 247 272 272
intro 273
intro 274
mp 249 272 275
intro 276
dne 277
mp 244 272 272
intro 279
intro 280
mp 246 278 281
intro 282
dne 283
+ 269 1
= 270 285
= 1 5
= 8 118
imp 288 80
all 289
imp 290 80
= 285 118
imp 292 80
imp 291 293
imp 294 80
imp 295 80
imp 199 296
imp 297 80
* 118 1
v n5
= 299 300
imp 301 80
all 302
imp 303 80
= 1 103
imp 304 305
imp 305 304
imp 307 80
imp 306 308
imp 309 80
imp 298 310
= 8 300
imp 312 80
all 313
imp 314 80
* 118 5
+ 316 1
= 317 300
imp 318 80
imp 315 319
imp 320 80
imp 321 80
imp 199 322
imp 323 80
* 300 1
v n6
= 325 326
imp 327 80
all 328
imp 329 80
= 1 118
imp 330 331
imp 331 330
imp 333 80
imp 332 334
imp 335 80
imp 324 336
all 337
= 243 326
imp 339 80
imp 242 340
imp 341 80
imp 342 80
imp 199 343
imp 344 80
v n7
= 221 346
imp 347 80
all 348
imp 349 80
imp 350 255
imp 255 350
imp 352 80
imp 351 353
imp 354 80
imp 345 355
all 356
all 357
spec 264 103 272
spec 358 17 359
spec 338 5 360
spec 311 1 361
mp 250 362 272
mp 256 272 272
intro 364
intro 365
mp 259 363 366
intro 367
dne 368
mp 254 369 272
refl 1
law 371
subst 287 1 17 370 372
refl 268
law 374
subst 286 17 1 373 375
subst 271 243 103 284 376
* 5 17
+ 378 17
= 1 270
+ 1 103
= 270 381
* 1 103
= 221 383
spec 63 17 272
spec 384 5 385
subst 382 66 378 386 375
subst 380 268 379 387 375
+ 51 5
* 17 389
+ 51 17
* 103 391
= 392 1
+ 17 378
= 104 381
spec 15 17 272
spec 395 378 396
* 17 51
+ 398 66
* 103 51
+ 400 269
= 401 1
+ 17 66
+ 103 269
= 404 104
refl 403
law 406
subst 405 66 378 386 407
+ 1 269
= 401 409
spec 53 17 272
refl 399
law 412
subst 410 398 17 411 413
subst 402 403 394 408 414
* 103 195
+ 400 221
= 416 417
* 118 8
+ 316 299
= 419 420
all 421
spec 71 17 272
spec 422 51 423
spec 418 5 424
subst 393 399 394 415 425
subst 393 394 379 397 426
= 266 221
= 147 1
+ 5 51
= 25 42
spec 15 5 272
spec 431 51 432
+ 17 51
= 1 434
= 434 1
+ 5 0
s 437
+ 17 0
s 439
= 440 172
add0 5
law 442
refl 438
law 444
subst 441 437 5 443 445
addS 5 0
law 447
subst 436 438 6 446 448
refl 430
law 450
subst 435 430 6 449 451
subst 429 430 389 433 452
* 17 6
refl 454
law 455
subst 428 6 389 453 456
subst 267 390 379 427 457
subst 267 379 268 388 458
subst 267 268 103 377 459
intro 460
intro 461
gen 462
gen 463
gen 464
gen 465
intro 466
spec 193 1 272
spec 192 17 468
mp 242 272 272
intro 470
intro 471
mp 246 278 472
intro 473
dne 474
mp 242 469 475
= 299 5
imp 477 80
all 478
imp 479 80
= 119 5
imp 481 80
all 482
imp 483 80
imp 171 484
imp 480 485
spec 213 17 272
spec 486 1 487
+ 269 5
= 221 489
imp 490 80
all 491
imp 492 80
= 221 269
imp 494 80
all 495
imp 496 80
* 118 103
= 299 498
imp 499 80
all 500
imp 501 80
+ 498 5
= 299 503
imp 504 80
all 505
imp 506 80
imp 507 480
imp 502 508
= 325 17
imp 510 80
all 511
imp 512 80
= 325 18
imp 514 80
all 515
imp 516 80
= 325 5
imp 518 80
all 519
imp 520 80
imp 517 521
imp 513 522
all 523
spec 237 17 272
spec 524 66 525
spec 509 1 526
= 66 66
spec 495 5 272
refl 66
law 530
mp 528 529 531
intro 532
mp 497 527 533
= 1 489
refl 243
law 536
subst 535 243 103 284 537
subst 480 103 243 538 272
mp 493 534 539
mp 233 488 540
= 0 1
imp 542 80
imp 199 543
spec 168 0 272
spec 544 1 545
mp 199 272 272
intro 547
intro 548
mp 249 272 549
intro 550
dne 551
mp 199 546 552
subst 287 1 0 272 372
mp 542 553 554
intro 555
mp 171 541 556
mp 112 476 557
intro 558
mp 256 272 559
= 454 103
spec 252 6 272
subst 287 1 17 272 372
subst 286 17 1 563 375
subst 271 243 103 284 564
subst 267 268 103 565 459
mp 561 562 566
intro 567
intro 568
mp 257 560 569
intro 570
intro 571
gen 572
gen 573
gen 574
gen 575
mp 265 467 576
intro 577
= 299 17
imp 579 80
all 580
imp 581 80
+ 103 17
= 299 583
imp 584 80
all 585
= 325 103
imp 587 80
all 588
imp 589 80
+ 118 103
+ 591 1
= 592 118
imp 593 80
all 594
imp 595 80
= 17 0
* 326 1
= 598 5
imp 599 80
all 600
imp 601 80
refl 17
law 603
subst 305 17 0 272 604
spec 83 118 272
subst 602 0 17 605 606
intro 607
= 104 0
imp 609 80
all 610
imp 611 80
spec 219 17 272
+ 103 118
+ 614 1
+ 0 118
= 615 616
imp 617 80
all 618
imp 619 80
+ 118 5
+ 621 1
+ 0 5
= 622 623
imp 624 80
all 625
imp 626 80
= 119 0
imp 628 80
all 629
imp 630 80
imp 627 631
+ 300 5
+ 633 1
= 634 18
imp 635 80
all 636
imp 637 80
+ 300 1
= 639 17
imp 640 80
all 641
imp 642 80
imp 638 643
all 644
spec 145 17 272
spec 645 0 646
spec 632 103 647
= 592 616
imp 649 80
all 650
imp 651 80
= 615 591
imp 653 80
all 654
imp 655 80
+ 118 300
+ 657 1
+ 300 118
= 658 659
imp 660 80
all 661
imp 662 80
+ 659 1
= 664 5
imp 665 80
all 666
imp 667 80
= 658 5
imp 669 80
all 670
imp 671 80
imp 668 672
imp 663 673
+ 0 103
+ 300 326
+ 676 1
= 677 17
imp 678 80
all 679
imp 680 80
= 677 5
imp 682 80
all 683
imp 684 80
imp 99 685
imp 681 686
all 687
+ 17 103
spec 116 689 272
spec 688 583 690
spec 674 675 691
= 689 583
= 614 1
imp 694 672
spec 101 689 272
spec 695 583 696
= 1 591
+ 1 118
= 119 699
spec 15 103 272
spec 700 17 701
refl 583
law 703
subst 698 583 689 702 704
mp 693 697 705
mp 656 692 706
= 119 616
imp 708 80
all 709
imp 710 80
= 664 300
imp 712 80
all 713
imp 714 80
= 639 5
imp 716 80
all 717
imp 718 80
imp 719 668
imp 715 720
+ 326 300
+ 722 1
= 723 17
imp 724 80
all 725
imp 726 80
= 723 5
imp 728 80
all 729
imp 730 80
imp 99 731
imp 727 732
all 733
spec 116 583 272
spec 734 103 735
spec 721 675 736
mp 596 737 272
= 103 675
= 118 1
imp 740 719
spec 101 103 272
spec 741 675 742
= 1 616
spec 3 103 272
refl 675
law 746
subst 744 675 103 745 747
mp 739 743 748
mp 711 738 749
mp 652 707 750
mp 620 648 751
mp 612 613 752
mp 597 608 753
intro 754
* 300 5
+ 756 1
= 757 118
imp 758 80
all 759
imp 760 80
= 592 756
imp 762 80
all 763
imp 764 80
* 326 17
= 664 766
imp 767 80
all 768
imp 769 80
+ 766 1
= 771 5
imp 772 80
all 773
imp 774 80
imp 775 668
imp 770 776
spec 734 299 735
spec 777 103 778
= 583 299
= 591 1
imp 781 668
spec 101 583 272
spec 782 299 783
= 1 756
refl 299
law 786
subst 785 299 583 272 787
mp 780 784 788
mp 765 779 789
* 300 17
+ 791 1
= 792 118
imp 793 80
all 794
imp 795 80
= 757 791
imp 797 80
all 798
imp 799 80
* 326 103
= 771 801
imp 802 80
all 803
imp 804 80
+ 801 1
= 806 5
imp 807 80
all 808
imp 809 80
imp 810 775
imp 805 811
* 346 103
+ 813 1
= 814 17
imp 815 80
all 816
imp 817 80
= 814 5
imp 819 80
all 820
imp 821 80
imp 99 822
imp 818 823
all 824
spec 116 299 272
spec 825 316 826
spec 812 103 827
= 639 300
imp 829 80
all 830
imp 831 80
+ 326 1
= 833 326
imp 834 80
all 835
imp 836 80
* 326 5
= 771 838
imp 839 80
all 840
imp 841 80
imp 99 842
imp 837 843
+ 346 1
= 845 346
imp 846 80
all 847
imp 848 80
* 346 17
+ 850 1
* 346 5
= 851 852
imp 853 80
all 854
imp 855 80
imp 99 856
imp 849 857
all 858
v n8
+ 860 1
= 861 103
imp 862 80
all 863
imp 864 80
* 860 17
+ 866 1
= 867 126
imp 868 80
all 869
imp 870 80
imp 99 871
imp 865 872
all 873
all 874
spec 135 118 272
spec 875 118 876
spec 859 1 877
spec 844 5 878
spec 88 118 272
mp 832 879 880
imp 112 80
imp 882 242
spec 185 5 272
spec 883 1 884
mp 179 885 272
mp 183 881 886
mp 800 828 887
= 316 103
= 791 1
imp 890 810
spec 101 316 272
spec 891 103 892
mp 889 893 272
mp 796 888 894
mp 761 790 895
mp 596 755 896
mp 590 272 897
intro 898
= 598 118
imp 900 80
all 901
imp 902 80
spec 901 1 272
+ 118 325
= 905 591
+ 1 838
= 907 699
= 838 118
imp 908 909
+ 1 850
= 911 13
= 850 5
imp 912 913
all 914
spec 46 325 272
spec 915 103 916
spec 910 118 917
+ 300 838
= 919 1
+ 791 325
+ 801 838
= 922 1
* 300 25
* 326 137
= 925 1
= 925 598
refl 924
law 928
subst 927 25 5 272 929
subst 926 756 591 272 930
= 1 925
* 326 104
+ 801 598
= 933 934
* 346 8
* 346 1
+ 852 937
= 936 938
all 939
spec 71 300 272
spec 940 17 941
spec 935 1 942
subst 932 924 921 943 929
subst 923 924 591 931 944
= 919 907
= 1 801
refl 791
law 948
subst 947 791 118 272 949
refl 905
law 951
subst 946 118 791 950 952
subst 920 921 591 945 953
mp 906 918 954
mp 587 904 955
intro 956
mp 903 272 957
intro 958
gen 959
mp 98 272 960
intro 961
dne 962
mp 590 272 963
intro 964
mp 179 899 965
intro 966
dne 967
mp 590 272 968
intro 969
gen 970
mp 586 272 971
intro 972
dne 973
mp 582 272 974
intro 975
gen 976
mp 224 272 977
intro 978
dne 979
intro 980
intro 981
gen 982
gen 983
gen 984
mp 238 578 985
intro 986
spec 192 0 468
mp 218 988 272
spec 93 1 272
mp 93 989 990
intro 991
gen 992
mp 220 987 993
intro 994
+ 126 1
= 996 17
imp 997 80
all 998
imp 999 80
= 104 126
imp 1001 80
all 1002
imp 1003 80
= 119 124
imp 1005 80
all 1006
imp 1007 80
= 125 5
imp 1009 80
all 1010
imp 1011 80
imp 1012 484
imp 1008 1013
imp 99 719
imp 643 1015
all 1016
spec 116 17 272
spec 1017 67 1018
spec 1014 5 1019
= 119 316
imp 1021 80
all 1022
imp 1023 80
imp 199 1024
spec 205 17 272
spec 1025 1 1026
imp 543 199
imp 93 1028
spec 189 0 272
spec 1029 1 1030
mp 93 1031 990
refl 0
law 1033
subst 170 0 1 272 1034
mp 170 272 1035
intro 1036
mp 543 1032 1037
mp 199 1027 1038
mp 1004 1020 1039
= 126 1
imp 1041 1012
spec 101 67 272
spec 1042 5 1043
mp 207 1044 272
mp 1000 1040 1045
intro 1046
= 5 0
= 17 1
* 17 0
mul0 17
law 1051
= 126 221
refl 67
law 1054
subst 1053 1 0 272 1055
subst 1041 1050 0 1052 1056
= 1 126
subst 1058 67 5 272 1055
subst 1049 67 0 1057 1059
mp 1048 272 1060
intro 1061
mp 171 1047 1062
mp 108 272 1063
intro 1064
gen 1065
mp 209 272 1066
intro 1067
dne 1068
intro 1069
intro 1070
gen 1071
gen 1072
mp 214 995 1073
intro 1074
+ 398 1
= 1076 66
imp 1077 80
all 1078
imp 1079 80
= 25 398
imp 1081 80
all 1082
imp 1083 80
= 104 400
imp 1085 80
all 1086
imp 1087 80
+ 400 1
= 1089 5
imp 1090 80
all 1091
imp 1092 80
imp 1093 112
imp 1088 1094
= 119 17
imp 1096 80
all 1097
imp 1098 80
imp 99 484
imp 1099 1100
all 1101
* 5 51
spec 116 5 272
spec 1102 1103 1104
spec 1095 56 1105
= 5 1103
imp 1049 112
spec 101 5 272
spec 1108 1103 1109
= 1 398
spec 53 5 272
refl 1103
law 1113
subst 1111 1103 5 1112 1114
mp 1107 1110 1115
mp 1084 1106 1116
= 25 17
imp 1118 80
all 1119
imp 1120 80
= 104 103
imp 1122 80
all 1123
imp 1124 80
= 1089 126
imp 1126 80
all 1127
imp 1128 80
imp 199 1129
imp 1125 1130
= 119 118
imp 1132 80
all 1133
imp 1134 80
= 125 316
imp 1136 80
all 1137
imp 1138 80
imp 99 1139
imp 1135 1140
all 1141
= 639 103
imp 1143 80
all 1144
imp 1145 80
= 792 126
imp 1147 80
all 1148
imp 1149 80
imp 99 1150
imp 1146 1151
all 1152
all 1153
spec 135 5 272
spec 1154 5 1155
spec 1142 51 1156
spec 1131 1 1157
spec 88 5 272
mp 1121 1158 1159
mp 199 1160 272
mp 1080 1117 1161
intro 1162
gen 1163
gen 1164
mp 206 1075 1165
intro 1166
= 148 17
imp 1168 80
all 1169
imp 1170 80
spec 160 5 272
s 103
+ 1173 1
= 1174 17
imp 1175 80
all 1176
imp 1177 80
= 1174 5
imp 1179 80
all 1180
imp 1181 80
imp 99 1182
imp 1178 1183
s 118
+ 1185 1
= 1186 17
imp 1187 80
all 1188
imp 1189 80
= 1186 5
imp 1191 80
all 1192
imp 1193 80
imp 99 1194
imp 1190 1195
all 1196
spec 116 6 272
spec 1197 1 1198
spec 1184 5 1199
imp 1049 80
imp 1201 1182
imp 112 1202
spec 189 5 272
spec 1203 1 1204
mp 99 1205 272
mp 166 1206 272
mp 165 1200 1207
mp 183 1208 272
mp 1171 1172 1209
intro 1210
dne 1211
intro 1212
intro 1213
gen 1214
gen 1215
mp 194 1167 1216
intro 1217
spec 177 1 272
mp 171 1219 272
= 1186 103
imp 1221 80
all 1222
imp 1223 80
spec 1222 1 272
+ 1185 5
= 1226 1
+ 118 17
= 1 1228
refl 137
law 1230
subst 1229 137 17 272 1231
subst 305 17 137 1232 604
= 1226 119
refl 5
law 1235
subst 255 5 172 272 1236
+ 51 381
+ 103 172
+ 118 6
= 1 1240
= 1240 1
+ 103 195
+ 118 389
= 1244 1
+ 51 104
+ 51 621
= 1247 195
spec 700 1 701
refl 1246
law 1250
subst 1248 104 381 1249 1251
+ 118 195
+ 51 119
= 1253 1254
+ 300 8
+ 5 639
= 1256 1257
all 1258
spec 34 103 272
spec 1259 51 1260
spec 1255 1 1261
subst 1245 1246 1238 1252 1262
= 1240 119
= 6 1
+ 1 51
spec 15 1 272
spec 14 51 1267
= 1 430
= 430 1
+ 1 0
s 1271
= 438 172
add0 1
law 1274
refl 1272
law 1276
subst 1273 1271 1 1275 1277
addS 1 0
law 1279
subst 1270 1272 172 1278 1280
refl 1266
law 1282
subst 1269 1266 172 1281 1283
subst 1265 1266 195 1268 1284
refl 1239
law 1286
subst 1264 172 195 1285 1287
subst 1242 1243 1238 1263 1288
subst 1241 1239 1238 1289 1287
+ 51 103
+ 1291 1
+ 51 118
+ 1293 5
= 1294 1
+ 1293 1
= 1296 1254
+ 389 1
+ 51 8
= 1298 1299
all 1300
spec 23 51 272
spec 1301 103 1302
spec 1297 1 1303
subst 1295 1246 1238 1252 1304
= 1226 13
= 1185 1
+ 103 51
spec 700 51 701
+ 118 51
= 1 1310
= 1310 1
+ 103 0
s 1313
+ 118 0
s 1315
= 1316 172
add0 103
law 1318
refl 1314
law 1320
subst 1317 1313 103 1319 1321
addS 103 0
law 1323
subst 1312 1314 1173 1322 1324
refl 1308
law 1326
subst 1311 1308 1173 1325 1327
subst 1307 1308 1291 1309 1328
refl 1174
law 1330
subst 1306 1173 1291 1329 1331
subst 1227 1292 1238 1305 1332
subst 1227 1238 1239 1290 1333
subst 1234 172 5 1237 1334
subst 1227 137 17 1233 1335
mp 1175 1225 1336
intro 1337
mp 1224 272 1338
intro 1339
gen 1340
mp 175 1220 1341
intro 1342
dne 1343
mp 1178 272 1344
intro 1345
= 103 1
= 103 104
= 1 1313
add0 17
law 1350
refl 439
law 1352
subst 1349 439 17 1351 1353
subst 1348 0 1 554 1354
subst 1347 25 5 272 1355
mp 37 272 1356
intro 1357
dne 1358
mp 1178 272 1359
intro 1360
mp 171 1346 1361
intro 1362
dne 1363
mp 1178 272 1364
intro 1365
gen 1366
mp 98 272 1367
intro 1368
dne 1369
intro 1370
intro 1371
gen 1372
gen 1373
mp 190 1218 1374
intro 1375
imp 165 80
= 8 147
imp 1378 80
all 1379
imp 1380 80
imp 1377 1381
all 1382
imp 185 1383
all 1384
imp 93 80
imp 1386 218
all 1387
ind 185
mp 93 272 990
intro 1390
dne 1391
intro 1392
gen 1393
mp 1388 1389 1394
= 25 1173
imp 1396 80
all 1397
imp 1398 80
= 8 1185
imp 1400 80
all 1401
imp 1402 80
spec 154 1 272
spec 153 17 1404
imp 484 80
imp 1406 291
spec 1407 1 272
= 1186 6
imp 1409 80
all 1410
imp 1411 80
imp 484 1412
spec 154 17 272
spec 1413 1 1414
mp 112 1415 272
subst 1194 172 5 1237 1416
mp 1178 272 1417
intro 1418
mp 882 1408 1419
mp 242 1405 1420
subst 1403 172 5 1237 1421
mp 1399 272 1422
intro 1423
gen 1424
mp 175 1220 1425
intro 1426
dne 1427
mp 1381 272 1428
intro 1429
= 8 1173
imp 1431 80
all 1432
imp 1433 80
spec 93 6 272
subst 1434 0 1 554 1435
mp 1381 272 1436
intro 1437
mp 171 1430 1438
intro 1439
dne 1440
intro 1441
gen 1442
intro 1443
gen 1444
mp 1385 1395 1445
mp 186 1376 1446
intro 1447
= 172 0
imp 1449 80
= 6 172
imp 1451 80
all 1452
imp 1453 80
imp 1450 1454
imp 177 1455
all 1456
= 0 0
imp 1458 80
= 0 172
imp 1460 80
all 1461
imp 1462 80
imp 1459 1463
ind 177
mp 1458 272 1034
intro 1466
dne 1467
intro 1468
mp 1464 1465 1469
= 172 172
spec 1452 1 272
refl 172
law 1473
mp 1471 1472 1474
intro 1475
intro 1476
intro 1477
gen 1478
mp 1457 1470 1479
mp 178 1448 1480
intro 1481
mp 165 1200 272
spec 101 1 272
spec 100 5 1484
subst 255 5 1 272 1236
mp 287 1485 1486
mp 183 1483 1487
mp 1171 1172 1488
intro 1489
intro 1490
gen 1491
gen 1492
mp 169 1482 1493
intro 1494
nz 1
law 1496
+ 5 172
= 1498 437
+ 1 6
= 1500 1271
= 6 0
imp 1501 1502
+ 1 147
= 1504 13
= 147 5
imp 1505 1506
all 1507
spec 46 172 272
spec 1508 0 1509
spec 1503 5 1510
+ 17 6
= 1512 1
+ 147 5
= 1514 1
= 1 439
refl 437
law 1517
subst 1516 437 5 443 1518
subst 1515 5 437 1519 272
+ 51 13
= 1 1514
+ 391 5
= 1523 1
+ 51 18
= 1525 195
spec 431 1 432
refl 1299
law 1528
subst 1526 8 13 1527 1529
+ 391 1
+ 51 25
= 1531 1532
spec 1301 5 1302
spec 1533 1 1534
subst 1524 1299 1521 1530 1535
= 1514 13
refl 7
law 1538
subst 1537 6 389 453 1539
subst 1515 1298 1521 1536 1540
subst 1522 7 1521 1541 1539
+ 5 195
+ 17 389
= 1544 1
+ 17 195
= 1546 1532
+ 103 8
+ 5 104
= 1548 1549
all 1550
spec 34 5 272
spec 1551 51 1552
spec 1547 1 1553
subst 1545 1299 1521 1530 1554
= 1512 25
refl 1498
law 1557
subst 1556 172 195 1285 1558
subst 1513 1543 1521 1555 1559
subst 1513 1521 7 1542 1560
subst 1513 7 437 1520 1561
mp 1499 1511 1562
mp 1449 1497 1563
mp 80 272 1564
intro 1565
gen 1566
mp 158 272 1567
intro 1568
dne 1569
intro 1570
gen 1571
mp 161 1495 1572
intro 1573
= 1174 147
imp 1575 80
all 1576
imp 1577 80
spec 1576 1 272
+ 1173 5
= 1580 172
= 1 137
refl 25
law 1583
subst 1582 25 5 272 1584
subst 255 5 25 1585 1236
= 1580 1
+ 51 42
s 25
s 137
= 1 1590
= 1590 1
+ 42 51
+ 5 103
+ 1594 51
= 1595 1
+ 1 391
= 1543 1299
spec 34 1 272
spec 33 51 1599
spec 1598 17 1600
+ 1 434
+ 5 1308
= 1603 8
spec 395 51 396
refl 1602
law 1606
subst 1604 434 391 1605 1607
+ 1594 1
= 1609 1549
spec 23 1 272
spec 22 17 1611
spec 1610 51 1612
subst 1596 1602 1597 1608 1613
subst 1596 1597 1588 1601 1614
s 42
= 1 1595
+ 42 0
s 1618
+ 1594 0
s 1620
= 1621 172
add0 42
law 1623
refl 1619
law 1625
subst 1622 1618 42 1624 1626
addS 42 0
law 1628
subst 1596 1619 1616 1627 1629
refl 1593
law 1631
subst 1617 1593 1616 1630 1632
= 1590 172
spec 395 1 396
refl 1589
law 1636
subst 1634 25 42 1635 1637
subst 1592 1616 1593 1633 1638
subst 1592 1593 1588 1615 1639
subst 1591 1589 1588 1640 1637
+ 1291 5
= 1642 1
+ 51 137
= 1644 195
refl 1532
law 1646
subst 1645 25 42 1635 1647
= 1292 1246
spec 1301 17 1302
spec 1649 1 1650
subst 1643 1532 1588 1648 1651
= 1580 13
= 1173 1
= 1 1308
= 1308 1
= 1314 172
refl 440
law 1658
subst 1657 439 17 1351 1659
addS 17 0
law 1661
subst 1656 440 147 1660 1662
refl 434
law 1664
subst 1655 434 147 1663 1665
subst 1654 434 391 1605 1666
refl 148
law 1668
subst 1653 147 391 1667 1669
subst 1587 1531 1588 1652 1670
subst 1587 1588 1589 1641 1671
subst 1581 25 5 1586 1672
mp 149 1579 1673
intro 1674
mp 1578 272 1675
intro 1676
gen 1677
mp 98 272 1678
intro 1679
dne 1680
intro 1681
gen 1682
gen 1683
mp 155 1574 1684
intro 1685
spec 121 1 272
+ 104 5
= 1688 18
= 622 104
= 621 103
imp 1690 1691
+ 300 17
+ 1693 1
= 1694 8
= 1693 5
imp 1695 1696
all 1697
spec 40 104 272
spec 1698 17 1699
spec 1692 5 1700
+ 621 17
= 1702 1
+ 1 1594
+ 1228 5
= 1 1705
= 1705 1
+ 17 118
+ 1708 5
= 1709 1
+ 5 381
spec 1551 1 1552
spec 32 103 1712
+ 17 621
= 1714 25
refl 1549
law 1716
subst 1715 104 381 1249 1717
+ 1708 1
+ 17 119
= 1719 1720
= 138 1548
all 1722
spec 23 5 272
spec 1723 103 1724
spec 1721 1 1725
subst 1710 1549 1711 1718 1726
subst 1710 1711 1704 1713 1727
= 1705 13
spec 700 5 701
refl 138
law 1731
subst 1729 137 1594 1730 1732
subst 1707 1609 1704 1728 1733
subst 1706 138 1704 1734 1732
+ 381 5
+ 5 118
+ 1737 17
= 1738 1
+ 1 137
+ 5 1228
= 1741 8
refl 1740
law 1743
subst 1742 137 1594 1730 1744
+ 1737 1
+ 5 119
= 1746 1747
spec 22 103 1611
spec 1748 5 1749
subst 1739 1740 1704 1745 1750
= 1702 42
refl 1688
law 1753
subst 1752 104 381 1249 1754
subst 1703 1736 1704 1751 1755
subst 1703 1704 138 1735 1756
subst 1703 138 18 272 1757
mp 1689 1701 1758
mp 105 1687 1759
intro 1760
mp 123 272 1761
intro 1762
gen 1763
mp 141 272 1764
intro 1765
dne 1766
intro 1767
gen 1768
gen 1769
gen 1770
mp 146 1686 1771
intro 1772
* 300 103
+ 1774 1
= 1775 124
imp 1776 80
all 1777
imp 1778 80
* 326 118
+ 1780 1
= 1781 1774
imp 1782 80
all 1783
imp 1784 80
* 5 103
+ 1786 299
+ 1774 1787
= 1788 124
spec 1783 1787 272
* 17 118
+ 1791 61
+ 1780 1792
= 1793 383
= 1 300
+ 326 17
= 1 1796
refl 633
law 1798
subst 1797 633 118 272 1799
refl 118
law 1801
subst 1795 118 633 1800 1802
* 1796 5
+ 1791 1804
+ 1780 1805
* 1796 1
= 1806 1807
= 1 621
refl 104
law 1810
subst 1809 104 17 272 1811
subst 305 17 104 1812 604
= 1806 1
* 1 300
* 103 300
+ 1786 1816
+ 1815 1817
+ 61 1818
* 633 104
* 1796 621
= 1 1821
= 1821 1
+ 5 300
* 1824 381
+ 17 326
* 1826 1737
= 1827 1
+ 61 1786
+ 1815 1816
+ 1829 1830
+ 378 1791
* 5 326
* 118 326
+ 1833 1834
+ 1832 1835
= 1836 1
+ 1786 1830
+ 61 1838
+ 1791 1835
+ 378 1840
+ 378 1
= 1841 1842
+ 1833 1
+ 1791 1844
+ 1791 1
+ 1833 1846
= 1845 1847
+ 1816 8
+ 1816 1
+ 5 1850
= 1849 1851
all 1852
spec 34 1786 272
spec 1853 1815 1854
spec 1848 1816 1855
refl 1839
law 1857
subst 1843 1838 1818 1856 1858
+ 1832 1
+ 378 1846
= 1860 1861
* 17 103
+ 1863 5
+ 1864 1
+ 1863 8
= 1865 1866
all 1867
spec 23 61 272
spec 1868 1786 1869
spec 1862 1830 1870
subst 1837 1839 1819 1859 1871
* 5 381
* 300 381
+ 1873 1874
* 17 1737
* 326 1737
+ 1876 1877
= 1878 1
+ 1829 1874
+ 1832 1877
= 1881 1860
= 1877 1
+ 325 1774
+ 838 1780
= 1885 1
+ 1815 1774
+ 1833 1780
= 1888 1844
* 1 326
= 598 1890
spec 63 300 272
spec 1891 103 1892
refl 1887
law 1894
subst 1889 1774 1816 1893 1895
+ 1 1780
= 1885 1897
spec 1891 1 1892
refl 1884
law 1900
subst 1898 325 1815 1899 1901
subst 1886 1887 1830 1896 1902
* 326 8
+ 838 598
= 1904 1905
spec 940 1 941
spec 1906 103 1907
subst 1883 1884 1830 1903 1908
refl 1880
law 1910
subst 1882 1874 1830 1909 1911
+ 1 1877
= 1878 1913
= 1876 1
+ 56 1786
+ 66 1791
+ 1 1791
= 1917 1918
* 1 17
= 67 1920
spec 63 5 272
spec 1921 1 1922
refl 1916
law 1924
subst 1919 56 61 1923 1925
* 103 8
+ 126 221
= 1927 1928
all 1929
spec 71 5 272
spec 1930 1 1931
spec 69 103 1932
subst 1915 1916 1829 1926 1933
refl 1875
law 1935
subst 1914 1873 1829 1934 1936
subst 1879 1880 1831 1912 1937
* 1826 1
+ 67 598
= 1939 1940
* 137 1
+ 221 56
= 1942 1943
all 1944
spec 77 5 272
spec 1945 300 1946
spec 1941 381 1947
subst 1828 1875 1831 1938 1948
subst 1828 1831 1819 1872 1949
* 1824 104
* 1826 621
= 1952 1939
refl 1951
law 1954
subst 1953 104 381 1249 1955
* 1 621
= 1821 1957
+ 1 326
= 833 1959
spec 15 300 272
spec 1960 5 1961
refl 1820
law 1963
subst 1958 633 1824 1962 1964
subst 1823 1951 1825 1956 1965
subst 1823 1825 1819 1950 1966
subst 1822 1820 1819 1967 1964
+ 1815 1786
+ 61 1969
+ 1816 1970
+ 1833 1791
+ 378 1972
+ 1834 1973
= 1974 1
+ 1816 1969
+ 61 1976
+ 1834 1972
+ 378 1978
= 1979 1842
= 1978 1
+ 1816 1786
+ 1815 1982
+ 1834 1791
+ 1833 1984
= 1985 1844
+ 1834 1
+ 1 1834
= 1987 1988
spec 15 1816 272
spec 1989 1786 1990
refl 1983
law 1992
subst 1986 1982 1817 1991 1993
+ 1834 1844
+ 1833 1987
= 1995 1996
* 300 346
+ 1998 8
+ 1998 1
+ 5 2000
= 1999 2001
all 2002
spec 34 1816 272
spec 2003 1815 2004
spec 1997 1786 2005
subst 1981 1983 1818 1994 2006
refl 1977
law 2008
subst 1980 1976 1818 2007 2009
+ 1834 1842
+ 378 1987
= 2011 2012
spec 2003 61 2004
spec 2013 1969 2014
subst 1975 1977 1819 2010 2015
* 633 1
+ 1786 2017
+ 1816 2018
+ 1834 1805
= 2020 1987
= 1805 1
+ 61 1815
+ 1786 2023
+ 378 1833
+ 1791 2025
= 2026 1
+ 1786 1815
+ 61 2028
+ 1791 1833
+ 378 2030
= 2031 1842
= 1846 1918
spec 15 1786 272
spec 2033 1815 2034
refl 2029
law 2036
subst 2032 2028 1969 2035 2037
+ 1791 1842
= 2039 1861
spec 1853 61 1854
spec 2040 1815 2041
subst 2027 2029 1970 2038 2042
= 1805 1846
= 1804 1
* 1824 1
* 1826 5
= 2047 1
+ 56 325
+ 66 838
= 2050 1
+ 61 325
+ 378 838
= 2053 1842
refl 2052
law 2055
subst 2054 325 1815 1899 2056
= 2050 907
refl 2049
law 2059
subst 2058 56 61 1923 2060
subst 2051 2052 2023 2057 2061
spec 1941 1 1947
subst 2048 2049 2023 2062 2063
= 1804 61
refl 2017
law 2066
subst 2065 633 1824 1962 2067
subst 2045 2046 2023 2064 2068
refl 2018
law 2070
subst 2044 2017 2023 2069 2071
subst 2022 2024 1970 2043 2072
refl 2019
law 2074
subst 2021 2018 1970 2073 2075
+ 1 1805
= 1806 2077
+ 1774 2018
refl 2079
law 2080
subst 2078 1774 1816 1893 2081
subst 1814 2019 1971 2076 2082
subst 1814 1971 1819 2016 2083
subst 1814 1819 1820 1968 2084
subst 1808 104 17 1813 2085
subst 1794 633 118 1803 2086
mp 1789 1790 2087
intro 2088
mp 1785 272 2089
intro 2090
gen 2091
mp 107 272 2092
intro 2093
dne 2094
mp 1779 272 2095
intro 2096
gen 2097
mp 122 272 2098
intro 2099
dne 2100
intro 2101
intro 2102
gen 2103
gen 2104
gen 2105
gen 2106
mp 136 1773 2107
intro 2108
+ 118 8
= 2110 17
spec 1144 8 272
+ 300 18
= 2113 1
= 2113 13
= 1 1693
refl 621
law 2117
subst 2116 621 103 272 2118
refl 103
law 2120
subst 331 103 621 2119 2121
+ 1 1737
+ 1693 5
= 1 2124
= 2124 1
+ 17 300
+ 2127 5
= 2128 1
+ 5 699
spec 32 118 1712
+ 17 633
= 2132 25
+ 1 300
= 639 2134
spec 15 118 272
spec 2135 1 2136
refl 1747
law 2138
subst 2133 119 699 2137 2139
+ 2127 1
+ 17 639
= 2141 2142
spec 1723 118 1724
spec 2143 1 2144
subst 2129 1747 2130 2140 2145
subst 2129 2130 2123 2131 2146
= 2124 13
spec 2135 5 2136
refl 622
law 2150
subst 2148 621 1737 2149 2151
subst 2126 1746 2123 2147 2152
subst 2125 622 2123 2153 2151
+ 118 13
+ 5 17
+ 300 2156
= 2157 1
+ 1 621
+ 5 1693
= 2160 8
refl 2159
law 2162
subst 2161 621 1737 2149 2163
+ 326 8
+ 5 833
= 2165 2166
all 2167
spec 34 118 272
spec 2168 1 2169
spec 1258 5 2170
subst 2158 2159 2123 2164 2171
= 2113 639
refl 2110
law 2174
subst 2173 8 13 1527 2175
subst 2114 2155 2123 2172 2176
subst 2114 2123 622 2154 2177
subst 2115 621 103 2122 2178
subst 2114 104 17 1813 2179
mp 2111 2112 2180
intro 2181
mp 1146 272 2182
intro 2183
gen 2184
mp 107 272 2185
intro 2186
dne 2187
mp 1099 272 2188
intro 2189
gen 2190
mp 107 272 2191
intro 2192
dne 2193
intro 2194
intro 2195
gen 2196
gen 2197
gen 2198
mp 117 2109 2199
intro 2200
= 437 1
spec 97 0 272
= 439 1
subst 2204 5 1 272 443
mp 2202 2203 2205
intro 2206
intro 2207
gen 2208
gen 2209
mp 102 2201 2210
intro 2211
spec 91 1 272
spec 3 1 272
mp 3 2213 2214
intro 2215
gen 2216
mp 94 2212 2217
intro 2218
= 1271 1
spec 86 0 272
mp 2220 2221 1275
intro 2222
gen 2223
mp 89 2219 2224
intro 2225
* 1 0
= 2227 0
spec 81 0 272
mul0 1
law 2230
mp 2228 2229 2231
intro 2232
gen 2233
mp 84 2226 2234
intro 2235
* 583 5
= 2237 1
* 1 18
* 5 583
= 2240 1
+ 1920 61
+ 1786 378
= 2243 1
+ 67 61
+ 126 378
= 2246 996
spec 63 1 272
spec 62 5 2248
refl 2245
law 2250
subst 2247 61 56 2249 2251
+ 1 378
= 2243 2253
spec 62 17 2248
refl 2242
law 2256
subst 2254 1920 67 2255 2257
subst 2244 2245 74 2252 2258
* 5 104
+ 1786 56
= 2260 2261
spec 71 1 272
spec 70 17 2263
spec 2262 5 2264
subst 2241 2242 74 2259 2265
* 583 1
* 1 583
= 2267 2268
spec 63 18 272
spec 2269 1 2270
subst 2238 2239 74 2266 2271
gen 2272
gen 2273
gen 2274
mp 78 2236 2275
intro 2276
* 17 1498
* 17 172
+ 66 2279
= 2278 2280
imp 69 2281
all 2282
* 5 1271
* 5 0
+ 56 2285
= 2284 2286
ind 69
* 17 437
= 2289 1
= 66 1
+ 56 0
+ 66 0
= 2293 243
= 1 1050
mul0 5
law 2296
refl 2285
law 2298
subst 2295 2285 0 2297 2299
refl 2292
law 2301
subst 2294 0 2285 2300 2302
= 1 2293
add0 56
law 2305
subst 2304 2292 56 2306 2302
subst 2291 2292 2286 2303 2307
= 2289 67
refl 2284
law 2310
subst 2309 1271 1 1275 2311
subst 2290 56 2286 2308 2312
mp 2287 2288 2313
* 103 1512
= 2315 1
* 17 9
s 18
* 103 2318
= 2319 1
+ 65 17
* 103 18
+ 2322 103
= 2323 1
+ 68 17
+ 269 126
+ 2326 103
= 2327 1
+ 67 17
+ 66 2329
+ 126 103
+ 269 2331
= 2332 285
* 103 6
= 1 2334
mulS 17 1
law 2336
refl 2279
law 2338
subst 2335 2279 2329 2337 2339
refl 2330
law 2341
subst 2333 2329 2279 2340 2342
+ 2326 1
+ 269 996
= 2344 2345
+ 503 1
+ 498 8
= 2347 2348
all 2349
spec 23 66 272
spec 2350 67 2351
spec 2346 17 2352
subst 2328 2330 2280 2343 2353
= 2323 381
refl 2321
law 2356
subst 2355 65 68 272 2357
subst 2324 2325 2280 2354 2358
mulS 17 8
law 2360
subst 2320 2321 2280 2359 2361
= 2315 221
addS 5 1
law 2364
refl 2278
law 2366
subst 2363 1498 9 2365 2367
subst 2316 2317 2280 2362 2368
intro 2369
gen 2370
mp 2283 2314 2371
gen 2372
gen 2373
mp 72 2277 2374
intro 2375
* 5 172
* 172 5
= 2377 2378
imp 62 2379
all 2380
= 2227 48
ind 62
= 2285 1
* 0 5
= 1 2385
spec 49 1 272
refl 48
law 2388
subst 2386 48 0 2387 2389
subst 2384 0 48 2390 2231
mp 2382 2383 2391
= 454 1
+ 56 5
= 268 1
+ 61 5
* 6 17
= 1 2397
spec 59 1 272
spec 58 5 2399
refl 2378
law 2401
subst 2398 2378 2396 2400 2402
= 268 42
refl 2394
law 2405
subst 2404 56 61 272 2406
subst 2395 2396 2378 2403 2407
mulS 5 1
law 2409
subst 2393 2394 2378 2408 2410
intro 2411
gen 2412
mp 2381 2392 2413
gen 2414
mp 64 2376 2415
intro 2416
* 6 172
+ 2377 172
= 2418 2419
imp 58 2420
all 2421
* 172 0
+ 2227 0
= 2423 2424
ind 58
* 6 0
= 2427 1
+ 2285 0
= 1 2429
add0 2227
law 2431
refl 2424
law 2433
subst 2430 2424 2227 2432 2434
= 1 2285
refl 2227
law 2437
subst 2436 2227 0 2231 2438
subst 542 2227 2424 2435 2439
mul0 172
law 2441
subst 2428 0 2424 2440 2442
mp 2425 2426 2443
* 147 6
= 2445 1
+ 55 6
* 147 5
+ 2448 147
= 2449 1
+ 57 6
+ 66 5
+ 2452 147
= 2453 1
+ 57 5
s 2455
+ 2452 17
s 2457
= 2458 1
+ 2394 1
s 2460
+ 268 5
s 2462
= 2463 1
+ 2394 172
+ 268 6
= 2466 1500
= 1 454
refl 2377
law 2469
subst 2468 2377 2394 2410 2470
refl 2465
law 2472
subst 2467 2394 2377 2471 2473
= 1 2466
addS 2394 1
law 2476
subst 2475 2465 2461 2477 2473
subst 2464 2465 2419 2474 2478
= 2458 172
+ 2452 1
+ 243 5
= 2481 2482
+ 489 1
+ 285 5
= 2484 2485
all 2486
spec 29 56 272
spec 2487 1 2488
spec 2483 5 2489
refl 2456
law 2491
subst 2480 2455 2460 2490 2492
subst 2459 2461 2419 2479 2493
addS 57 5
law 2495
subst 2454 2456 2419 2494 2496
= 2449 1504
refl 2447
law 2499
subst 2498 55 57 272 2500
subst 2450 2451 2419 2497 2501
mulS 6 1
law 2503
subst 2446 2447 2419 2502 2504
intro 2505
gen 2506
mp 2422 2444 2507
gen 2508
mp 60 2417 2509
intro 2510
= 1103 1
+ 2227 1
+ 2285 5
= 2514 1
= 2514 13
refl 2513
law 2517
subst 2516 2227 0 2231 2518
subst 2515 2 1 2214 2519
mulS 1 0
law 2521
subst 2512 2513 1 2520 2522
gen 2523
mp 54 2511 2524
intro 2525
* 0 172
= 2527 0
imp 49 2528
all 2529
* 0 0
= 2531 0
ind 49
mul0 0
law 2534
mp 2532 2533 2535
* 0 6
= 2537 1
+ 48 0
+ 2385 0
= 2540 1
add0 48
law 2542
subst 2541 48 0 272 2543
mulS 0 1
law 2545
subst 2538 2539 0 2544 2546
intro 2547
gen 2548
mp 2530 2536 2549
mp 50 2526 2550
intro 2551
= 104 25
= 103 17
imp 2553 2554
= 119 8
= 118 5
imp 2556 2557
all 2558
spec 40 17 272
spec 2559 5 2560
spec 2555 1 2561
= 137 1
= 1594 1
spec 14 5 1267
subst 2564 13 8 2565 272
subst 2563 42 8 2566 1635
mp 36 2562 2567
intro 2568
gen 2569
gen 2570
gen 2571
mp 47 2552 2572
intro 2573
+ 17 172
= 2575 1498
imp 2576 37
imp 38 2577
all 2578
= 437 1271
imp 2580 95
ind 38
subst 2204 1271 1 1275 272
subst 1049 437 1 2583 1519
intro 2584
mp 2581 2582 2585
= 1589 9
inj 25 8
law 2588
+ 103 6
= 2590 1
subst 2591 1498 9 2365 272
= 1 2590
addS 17 1
law 2594
refl 2575
law 2596
subst 2593 2575 1589 2595 2597
subst 1592 2575 9 2592 2598
mp 2587 2589 2599
mp 36 272 2600
intro 2601
intro 2602
gen 2603
mp 2579 2586 2604
gen 2605
gen 2606
mp 41 2574 2607
intro 2608
+ 103 18
= 2610 1
+ 583 5
= 2612 1
+ 2156 1
+ 689 1
+ 17 104
= 2615 2616
spec 1723 17 1724
spec 2617 1 2618
= 2612 13
spec 395 5 396
refl 19
law 2622
subst 2620 18 2156 2621 2623
subst 2613 2614 31 2619 2624
= 1 2612
+ 583 1
+ 103 25
= 2627 2628
= 622 2110
all 2630
spec 23 17 272
spec 2631 5 2632
spec 2629 1 2633
subst 2626 19 20 2634 2623
subst 2611 19 31 2625 2635
gen 2636
gen 2637
gen 2638
mp 35 2609 2639
intro 2640
+ 17 13
+ 137 17
= 1 2643
spec 2631 1 2632
spec 1722 5 2645
refl 26
law 2647
subst 2644 26 2642 2646 2648
= 2610 104
refl 20
law 2651
subst 2650 8 13 1527 2652
subst 2611 2642 26 2649 2653
subst 2613 20 26 2654 2634
gen 2655
gen 2656
gen 2657
mp 30 2641 2658
intro 2659
+ 18 172
+ 17 1498
= 2661 2662
imp 21 2663
all 2664
+ 8 0
+ 5 1271
= 2666 2667
ind 21
+ 18 0
= 2670 1
= 18 25
= 1 437
refl 1271
law 2674
subst 2673 1271 1 1275 2675
refl 8
law 2677
subst 2672 1 1271 2676 2678
add0 8
law 2680
subst 2671 8 2667 2679 2681
mp 2668 2669 2682
+ 583 6
= 2684 1
s 19
s 2612
= 2687 1
s 20
s 2610
= 2690 1
+ 17 9
+ 103 2318
= 2693 104
= 1 1512
subst 2695 1498 9 2365 1558
refl 2692
law 2697
subst 2694 9 1498 2696 2698
= 1 2693
addS 17 8
law 2701
subst 2700 2692 2689 2702 2698
subst 2691 2692 2662 2699 2703
= 2687 172
refl 2686
law 2706
subst 2705 19 20 272 2707
subst 2688 2689 2662 2704 2708
addS 18 1
law 2710
subst 2685 2686 2662 2709 2711
intro 2712
gen 2713
mp 2665 2683 2714
gen 2715
gen 2716
mp 24 2660 2717
intro 2718
+ 172 5
= 1498 2720
imp 14 2721
all 2722
= 1271 2
ind 14
= 1 623
refl 2
law 2727
subst 2726 2 1 2214 2728
subst 2202 1 2 2729 1275
mp 2724 2725 2730
= 2318 1
s 13
+ 6 17
= 1 2734
spec 11 1 272
spec 10 5 2736
refl 2720
law 2738
subst 2735 2720 2733 2737 2739
= 2318 172
refl 9
law 2742
subst 2741 8 13 272 2743
subst 2732 2733 2720 2740 2744
subst 1513 9 2720 2745 2365
intro 2746
gen 2747
mp 2723 2731 2748
gen 2749
mp 16 2719 2750
intro 2751
+ 6 172
s 1498
= 2753 2754
imp 10 2755
all 2756
+ 172 0
= 2758 1272
ind 10
+ 6 0
= 2761 1
subst 1451 1 1271 2676 1474
add0 172
law 2764
subst 2762 172 1272 2763 2765
mp 2759 2760 2766
+ 147 6
= 2768 1
s 7
s 1514
= 2771 1
s 9
s 2318
= 2774 172
refl 2773
law 2776
subst 2775 9 1498 2696 2777
= 2771 172
refl 2770
law 2780
subst 2779 7 9 272 2781
subst 2772 2773 2754 2778 2782
addS 6 1
law 2784
subst 2769 2770 2754 2783 2785
intro 2786
gen 2787
mp 2757 2767 2788
gen 2789
mp 12 2752 2790
intro 2791
+ 0 172
= 2793 172
imp 3 2794
all 2795
+ 0 0
= 2797 0
ind 3
add0 0
law 2800
mp 2798 2799 2801
+ 0 6
= 2803 1
s 2
s 623
= 2806 172
refl 2805
law 2808
subst 2807 2 1 272 2809
addS 0 1
law 2811
subst 2804 2805 172 2810 2812
intro 2813
gen 2814
mp 2796 2802 2815
mp 4 2792 2816"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 10 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → (((((∀ n4 : Nat, (((n3 + n4) = n1) → False)) → False) → ((((n1 * n2) + n3) = n0) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((n1 * n4) = n0) → False)) → False) → ((n1 * (Nat.succ n2)) = n0))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) ∧ ((∃ n4 : Nat, ((n3 + n4) = n1)) ∧ (((n1 * n2) + n3) = n0))) → ((∃ n4 : Nat, ((n1 * n4) = n0)) → ((n1 * (Nat.succ n2)) = n0))))))) :=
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
