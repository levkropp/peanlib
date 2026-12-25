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
imp 9 9
all 10"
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
= 5 8
bot
imp 82 83
all 84
imp 85 83
all 86
= 8 0
= 28 8
imp 89 83
all 90
imp 91 83
imp 88 92
all 93
all 94
v n3
+ 96 0
= 97 20
imp 98 83
all 99
imp 100 83
= 97 8
imp 102 83
all 103
imp 104 83
imp 92 105
imp 101 106
all 107
all 108
all 109
v n4
+ 111 0
= 112 96
imp 113 83
all 114
imp 115 83
+ 111 20
+ 117 0
+ 96 8
= 118 119
imp 120 83
all 121
imp 122 83
imp 92 123
imp 116 124
all 125
all 126
all 127
all 128
s 20
+ 130 0
= 131 9
imp 132 83
all 133
imp 134 83
imp 92 135
all 136
all 137
= 10 8
imp 139 83
all 140
imp 141 83
imp 142 83
all 143
= 0 1
imp 145 83
s 0
= 8 147
imp 148 83
all 149
imp 150 83
imp 146 151
all 152
imp 92 83
= 11 20
imp 155 83
all 156
imp 157 83
imp 154 158
all 159
all 160
imp 88 83
= 131 8
imp 163 83
all 164
imp 165 83
imp 162 166
imp 92 167
all 168
all 169
= 10 20
imp 171 83
all 172
imp 173 83
imp 154 174
all 175
all 176
imp 166 83
imp 178 158
all 179
all 180
= 96 8
= 20 0
+ 96 20
= 184 11
imp 183 185
imp 182 186
all 187
all 188
all 189
all 190
+ 54 0
= 147 192
all 193
* 1 20
+ 195 0
= 8 196
imp 88 197
all 198
all 199
all 200
v n6
v n5
+ 202 203
= 204 20
+ 111 96
= 206 8
* 202 0
+ 208 111
* 203 0
+ 210 96
+ 209 211
+ 70 8
= 212 213
imp 207 214
imp 205 215
all 216
all 217
all 218
all 219
all 220
all 221
all 222
= 10 54
imp 224 83
all 225
imp 226 83
imp 227 83
hyp
spec 180 0 229
spec 179 54 230
+ 8 54
s 232
+ 233 0
= 234 232
imp 235 83
all 236
imp 237 83
+ 0 54
spec 143 239 229
+ 54 9
+ 241 0
= 242 232
imp 243 83
all 244
imp 245 83
= 234 241
imp 247 83
all 248
imp 249 83
+ 20 54
s 251
+ 252 0
+ 54 130
= 253 254
imp 255 83
all 256
imp 257 83
+ 254 0
= 259 8
imp 260 83
all 261
imp 262 83
= 253 8
imp 264 83
all 265
imp 266 83
imp 263 267
imp 258 268
+ 96 54
s 270
+ 271 0
= 272 20
imp 273 83
all 274
imp 275 83
= 272 8
imp 277 83
all 278
imp 279 83
imp 92 280
imp 276 281
all 282
+ 54 147
s 239
spec 109 285 229
spec 283 284 286
spec 269 239 287
+ 285 1
= 289 284
spec 248 1 229
+ 233 1
= 292 0
s 54
+ 55 294
= 0 241
= 241 0
+ 51 54
+ 55 54
+ 298 299
+ 54 54
= 301 294
+ 1 54
= 303 54
= 300 295
imp 302 305
imp 304 306
= 301 8
+ 55 8
= 300 309
imp 308 310
imp 304 311
all 312
= 303 20
= 300 213
imp 308 315
imp 314 316
all 317
all 318
+ 54 96
= 320 8
+ 55 96
+ 298 322
= 323 213
imp 321 324
imp 314 325
all 326
all 327
all 328
+ 51 111
+ 330 322
= 331 213
imp 207 332
imp 314 333
all 334
all 335
all 336
all 337
+ 1 203
= 339 20
+ 330 211
= 341 213
imp 207 342
imp 340 343
all 344
all 345
all 346
all 347
all 348
spec 222 1 229
spec 349 54 350
spec 338 54 351
spec 329 54 352
spec 319 54 353
spec 313 294 354
spec 307 0 355
spec 6 54 229
mp 304 356 357
= 301 0
+ 54 1
s 360
= 361 147
spec 3 54 229
refl 361
law 364
subst 362 360 54 363 365
addS 54 1
law 367
subst 359 361 294 366 368
mp 302 358 369
= 147 299
= 54 298
* 1 8
+ 373 54
= 54 374
= 9 0
+ 374 0
= 241 377
imp 376 378
imp 375 379
= 54 8
= 130 0
= 254 11
imp 382 383
imp 381 384
all 385
+ 54 20
= 387 11
imp 183 388
imp 381 389
all 390
all 391
spec 190 54 229
spec 392 147 393
spec 386 298 394
spec 380 299 395
= 54 0
= 360 0
+ 51 1
+ 298 399
= 360 54
+ 1 1
= 402 1
= 400 298
imp 401 404
imp 403 405
= 360 8
+ 51 8
= 400 408
imp 407 409
imp 403 410
all 411
= 402 20
= 400 213
imp 407 414
imp 413 415
all 416
all 417
+ 51 96
+ 298 419
= 420 213
imp 321 421
imp 413 422
all 423
all 424
all 425
+ 330 419
= 427 213
imp 207 428
imp 413 429
all 430
all 431
all 432
all 433
spec 349 1 350
spec 434 54 435
spec 426 1 436
spec 418 1 437
spec 412 54 438
spec 406 0 439
spec 3 1 229
mp 403 440 441
mp 401 442 363
= 1 399
= 1 0
= 360 377
imp 445 446
imp 375 447
= 360 11
imp 445 449
imp 381 450
all 451
spec 392 1 393
spec 452 298 453
spec 448 399 454
= 54 54
+ 373 0
= 54 457
imp 397 458
spec 200 0 229
spec 199 54 460
spec 459 54 461
refl 54
law 463
mp 456 462 464
mp 372 455 465
= 1 1
= 1 457
imp 445 468
spec 199 1 460
spec 469 1 470
refl 1
law 472
mp 467 471 473
mp 444 466 474
subst 398 400 298 443 475
spec 193 1 229
subst 397 360 298 476 477
mp 372 396 478
+ 54 8
= 480 0
+ 55 1
+ 298 482
= 483 299
imp 401 484
imp 304 485
= 483 309
imp 407 487
imp 304 488
all 489
= 483 213
imp 407 491
imp 314 492
all 493
all 494
spec 329 1 352
spec 495 54 496
spec 490 54 497
spec 486 0 498
mp 304 499 357
mp 401 500 363
= 0 482
= 480 377
imp 88 503
imp 375 504
spec 392 0 393
spec 391 298 506
spec 505 482 507
mp 372 508 465
* 54 8
+ 510 1
= 0 511
= 511 0
add0 0
law 514
= 511 2
spec 56 0 229
refl 482
law 518
subst 516 55 0 517 519
subst 513 2 0 515 520
subst 512 482 0 521 519
mp 502 509 522
subst 481 483 299 501 523
spec 193 0 229
subst 376 192 299 524 525
mp 371 479 526
subst 297 300 295 370 527
refl 284
law 529
subst 296 284 295 528 530
+ 295 399
+ 294 1
= 533 294
= 532 295
imp 534 535
imp 401 536
= 533 8
= 532 309
imp 538 539
imp 401 540
all 541
= 360 20
= 532 213
imp 538 544
imp 543 545
all 546
all 547
+ 294 96
= 549 8
+ 295 419
= 551 213
imp 550 552
imp 543 553
all 554
all 555
all 556
+ 55 111
+ 558 419
= 559 213
imp 207 560
imp 543 561
all 562
all 563
all 564
all 565
+ 54 203
= 567 20
+ 558 211
= 569 213
imp 207 570
imp 568 571
all 572
all 573
all 574
all 575
all 576
spec 222 54 229
spec 577 1 578
spec 566 294 579
spec 557 1 580
spec 548 54 581
spec 542 294 582
spec 537 0 583
mp 401 584 363
spec 3 294 229
mp 534 585 586
= 285 295
+ 510 294
= 233 589
+ 589 0
= 292 591
imp 445 592
imp 590 593
= 252 8
+ 252 1
= 596 11
imp 445 597
imp 595 598
all 599
= 271 8
+ 271 20
= 602 11
imp 183 603
imp 601 604
all 605
all 606
spec 190 285 229
spec 607 1 608
spec 600 295 609
spec 594 399 610
= 233 0
+ 54 239
+ 54 232
= 614 0
= 239 299
= 232 0
= 614 377
imp 617 618
imp 375 619
= 251 0
+ 54 251
= 622 11
imp 621 623
imp 381 624
all 625
spec 392 239 393
spec 626 298 627
spec 620 299 628
mp 372 629 465
+ 482 298
= 631 299
imp 304 632
imp 401 633
= 303 8
= 631 309
imp 635 636
imp 401 637
all 638
= 631 213
imp 635 640
imp 543 641
all 642
all 643
+ 1 96
= 645 8
+ 482 419
= 647 213
imp 646 648
imp 543 649
all 650
all 651
all 652
spec 566 1 579
spec 653 54 654
spec 644 54 655
spec 639 54 656
spec 634 0 657
mp 401 658 363
mp 304 659 357
= 8 511
+ 511 0
= 232 662
imp 397 663
imp 661 664
= 251 11
imp 397 666
imp 40 667
all 668
spec 190 0 229
spec 189 54 670
spec 669 482 671
spec 665 298 672
mp 502 673 522
mp 372 674 465
subst 617 631 299 660 675
mp 616 630 676
subst 615 300 295 370 677
spec 193 239 229
subst 612 613 295 678 679
mp 588 611 680
mp 444 681 474
subst 293 532 295 587 682
subst 293 295 284 531 683
mp 290 291 684
intro 685
mp 250 288 686
= 192 8
imp 688 83
all 689
imp 690 83
= 192 20
imp 692 83
all 693
imp 694 83
= 259 21
imp 696 83
all 697
imp 698 83
imp 166 699
imp 695 700
= 192 96
imp 702 83
all 703
imp 704 83
+ 387 0
= 706 119
imp 707 83
all 708
imp 709 83
imp 92 710
imp 705 711
all 712
all 713
spec 128 54 229
spec 714 0 715
spec 713 147 716
spec 701 54 717
mp 691 718 229
mp 227 719 229
mp 246 687 720
mp 238 240 721
intro 722
mp 228 231 723
intro 724
gen 725
intro 726
v n7
* 728 8
+ 729 203
* 202 8
+ 731 111
+ 730 732
= 733 0
* 204 0
+ 735 206
+ 728 202
* 737 8
+ 203 111
+ 738 739
= 740 0
+ 70 206
* 96 8
+ 743 739
+ 743 0
= 744 745
refl 742
law 747
subst 746 206 8 229 748
+ 64 739
= 740 750
refl 736
law 752
subst 751 204 20 229 753
subst 741 742 213 749 754
* 0 203
* 0 202
+ 96 111
+ 757 758
+ 756 759
= 0 740
+ 756 757
+ 762 758
* 8 202
* 8 728
+ 764 765
+ 766 0
+ 765 0
+ 764 768
= 767 769
* 20 728
+ 771 8
+ 772 0
+ 771 11
= 773 774
all 775
spec 26 756 229
spec 776 757 777
spec 770 758 778
+ 762 206
+ 766 739
= 781 767
+ 203 0
+ 0 203
= 783 784
spec 18 111 229
spec 785 96 786
refl 780
law 788
subst 782 206 758 787 789
+ 0 739
= 740 791
= 738 0
+ 203 202
* 794 0
+ 202 728
* 796 8
= 797 0
+ 210 208
+ 731 729
= 800 0
+ 756 208
+ 764 729
+ 764 0
= 803 804
* 728 0
* 0 728
= 806 807
spec 66 202 229
spec 808 0 809
refl 802
law 811
subst 805 208 757 810 812
+ 0 729
= 800 814
= 208 757
spec 66 203 229
spec 816 0 817
refl 799
law 819
subst 815 210 756 818 820
subst 801 802 762 813 821
* 796 0
+ 208 806
= 823 824
+ 728 8
* 826 0
+ 806 59
= 827 828
all 829
spec 80 203 229
spec 830 202 831
spec 825 0 832
subst 798 799 762 822 833
= 738 64
+ 728 0
+ 0 728
= 836 837
spec 18 202 229
spec 838 203 839
refl 735
law 841
subst 835 204 794 840 842
subst 793 795 762 834 843
subst 792 735 762 844 753
subst 741 780 763 790 845
subst 741 763 760 779 846
subst 761 736 760 847 753
+ 757 111
+ 756 96
+ 849 850
+ 765 203
+ 764 111
+ 852 853
= 854 0
+ 756 758
+ 757 856
+ 765 804
= 858 769
v n8
* 20 860
+ 861 11
+ 861 0
+ 8 863
= 862 864
all 865
spec 37 757 229
spec 866 756 867
spec 859 758 868
+ 111 850
+ 757 870
+ 203 853
+ 765 872
= 873 768
= 872 0
+ 756 206
+ 764 739
= 877 804
refl 876
law 879
subst 878 206 758 787 880
+ 203 804
+ 764 783
= 882 883
+ 202 11
+ 202 0
+ 8 886
= 885 887
all 888
spec 37 111 229
spec 889 756 890
spec 884 96 891
subst 875 876 856 881 892
refl 871
law 894
subst 874 870 856 893 895
+ 852 0
+ 765 783
= 897 898
+ 861 8
+ 900 0
= 901 862
all 902
spec 26 757 229
spec 903 111 904
spec 899 850 905
subst 855 871 857 896 906
subst 855 857 760 869 907
+ 849 211
+ 852 732
= 910 897
+ 0 111
= 732 912
refl 211
law 914
subst 913 210 756 818 915
refl 909
law 917
subst 911 211 850 916 918
+ 0 732
= 733 920
= 730 784
refl 209
law 923
subst 922 208 757 810 924
refl 212
law 926
subst 921 209 849 925 927
subst 734 909 851 919 928
subst 734 851 760 908 929
subst 734 760 736 848 930
subst 734 736 213 755 931
intro 932
intro 933
gen 934
gen 935
gen 936
gen 937
gen 938
gen 939
gen 940
mp 223 727 941
intro 942
* 1 96
+ 944 8
= 0 945
= 945 0
spec 6 0 229
= 945 16
spec 52 20 229
refl 196
law 951
subst 949 195 1 950 952
subst 947 5 0 948 953
subst 946 196 0 954 952
subst 183 0 196 955 229
intro 956
gen 957
gen 958
gen 959
mp 201 943 960
intro 961
spec 18 0 229
spec 17 54 963
= 0 232
s 2
+ 8 1
s 967
= 968 147
refl 966
law 970
subst 969 2 0 515 971
addS 0 1
law 973
subst 617 966 147 972 974
refl 239
law 976
subst 965 239 147 975 977
subst 376 239 192 964 978
gen 979
mp 194 962 980
intro 981
= 206 0
+ 8 20
+ 20 96
= 985 28
refl 984
law 987
subst 986 20 0 229 988
+ 0 96
= 206 990
refl 184
law 992
subst 991 96 8 229 993
subst 983 984 11 989 994
intro 995
intro 996
gen 997
gen 998
gen 999
gen 1000
mp 191 982 1001
intro 1002
imp 158 83
spec 176 0 229
spec 175 8 1005
mp 1004 1006 229
mp 166 229 1007
intro 1008
dne 1009
intro 1010
gen 1011
gen 1012
mp 181 1003 1013
intro 1014
= 0 8
imp 1016 83
spec 169 0 229
spec 168 8 1018
imp 105 83
= 11 96
imp 1021 83
all 1022
imp 1023 83
imp 1020 1024
spec 160 8 229
spec 1025 0 1026
mp 154 1027 229
mp 158 1019 1028
imp 183 105
spec 94 8 229
spec 1030 0 1031
refl 0
law 1033
subst 1016 0 8 229 1034
mp 88 1032 1035
mp 92 229 1036
intro 1037
mp 1017 1029 1038
intro 1039
gen 1040
gen 1041
mp 177 1015 1042
intro 1043
s 96
+ 1045 0
= 1046 20
imp 1047 83
all 1048
imp 1049 83
spec 152 0 229
mp 146 1051 229
s 111
+ 1053 0
= 1054 96
imp 1055 83
all 1056
imp 1057 83
spec 1056 0 229
+ 1053 8
= 1060 0
= 0 96
= 0 117
refl 119
law 1064
subst 1063 119 20 229 1065
refl 20
law 1067
subst 1062 20 119 1066 1068
= 1060 112
= 0 20
refl 8
law 1072
subst 1071 8 147 229 1073
+ 54 990
+ 96 147
+ 111 9
= 0 1077
= 1077 0
+ 96 192
+ 111 480
= 1081 0
+ 54 97
+ 111 8
+ 54 1084
= 1085 192
= 112 912
spec 18 96 229
spec 1087 0 1088
refl 1083
law 1090
subst 1086 97 990 1089 1091
+ 111 192
+ 54 112
= 1093 1094
+ 203 11
+ 8 783
= 1096 1097
all 1098
spec 37 96 229
spec 1099 54 1100
spec 1095 0 1101
subst 1082 1083 1075 1092 1102
= 1077 112
refl 1076
law 1105
subst 1104 147 192 979 1106
subst 1079 1080 1075 1103 1107
subst 1078 1076 1075 1108 1106
+ 320 0
+ 54 111
+ 1111 8
= 1112 0
+ 1111 0
= 1114 1094
+ 480 0
+ 54 11
= 1116 1117
all 1118
spec 26 54 229
spec 1119 96 1120
spec 1115 0 1121
subst 1113 1083 1075 1092 1122
= 1060 16
= 1053 0
spec 1087 54 1088
+ 111 54
= 0 1127
= 1127 0
+ 96 1
s 1130
+ 111 1
s 1132
= 1133 147
add0 96
law 1135
refl 1131
law 1137
subst 1134 1130 96 1136 1138
addS 96 1
law 1140
subst 1129 1131 1045 1139 1141
refl 270
law 1143
subst 1128 270 1045 1142 1144
subst 1125 270 320 1126 1145
refl 1046
law 1147
subst 1124 1045 320 1146 1148
subst 1061 1110 1075 1123 1149
subst 1061 1075 1076 1109 1150
subst 1070 147 8 1074 1151
subst 1061 119 20 1069 1152
mp 1047 1059 1153
intro 1154
mp 1058 229 1155
intro 1156
gen 1157
mp 150 1052 1158
intro 1159
dne 1160
mp 1050 229 1161
intro 1162
= 96 0
= 96 97
subst 1016 0 1 229 1034
= 0 1130
+ 20 1
add0 20
law 1169
refl 1168
law 1171
subst 1167 1168 20 1170 1172
subst 1165 1 0 1166 1173
subst 1164 28 8 229 1174
mp 40 229 1175
intro 1176
dne 1177
mp 1050 229 1178
intro 1179
mp 146 1163 1180
intro 1181
dne 1182
mp 1050 229 1183
intro 1184
gen 1185
mp 91 229 1186
intro 1187
dne 1188
intro 1189
intro 1190
gen 1191
gen 1192
mp 170 1044 1193
intro 1194
= 11 130
imp 1196 83
all 1197
imp 1198 83
imp 178 1199
all 1200
imp 160 1201
all 1202
imp 86 83
= 11 1
imp 1205 83
all 1206
imp 1207 83
imp 1204 1208
all 1209
ind 160
spec 86 0 229
mp 86 229 1212
intro 1213
dne 1214
intro 1215
gen 1216
mp 1210 1211 1217
= 28 1045
imp 1219 83
all 1220
imp 1221 83
= 11 1053
imp 1223 83
all 1224
imp 1225 83
spec 137 0 229
spec 136 20 1227
= 112 8
imp 1229 83
all 1230
imp 1231 83
imp 1232 83
= 11 111
imp 1234 83
all 1235
imp 1236 83
imp 1233 1237
spec 1238 0 229
= 1054 8
imp 1240 83
all 1241
imp 1242 83
= 1054 9
imp 1244 83
all 1245
imp 1246 83
imp 1232 1247
spec 137 20 229
spec 1248 0 1249
mp 105 1250 229
subst 1243 147 8 1074 1251
mp 1050 229 1252
intro 1253
mp 1020 1239 1254
mp 1024 1228 1255
subst 1226 147 8 1074 1256
mp 1222 229 1257
intro 1258
gen 1259
mp 150 1052 1260
intro 1261
dne 1262
mp 1199 229 1263
intro 1264
= 11 1045
imp 1266 83
all 1267
imp 1268 83
spec 86 9 229
subst 1269 1 0 1166 1270
mp 1199 229 1271
intro 1272
mp 146 1265 1273
intro 1274
dne 1275
intro 1276
gen 1277
intro 1278
gen 1279
mp 1203 1218 1280
mp 161 1195 1281
intro 1282
= 147 1
imp 1284 83
= 9 147
imp 1286 83
all 1287
imp 1288 83
imp 1285 1289
imp 152 1290
all 1291
imp 467 83
= 1 147
imp 1294 83
all 1295
imp 1296 83
imp 1293 1297
ind 152
mp 467 229 473
intro 1300
dne 1301
intro 1302
mp 1298 1299 1303
= 147 147
spec 1287 0 229
refl 147
law 1307
mp 1305 1306 1308
intro 1309
intro 1310
intro 1311
gen 1312
mp 1292 1304 1313
mp 153 1283 1314
intro 1315
nz 0
law 1317
+ 8 147
= 1319 967
+ 0 9
= 1321 2
= 9 1
imp 1322 1323
+ 0 130
= 1325 16
= 130 8
imp 1326 1327
all 1328
spec 49 147 229
spec 1329 1 1330
spec 1324 8 1331
+ 20 9
= 1333 0
+ 130 8
= 1335 0
= 0 1168
add0 8
law 1338
refl 967
law 1340
subst 1337 967 8 1339 1341
subst 1336 8 967 1342 229
+ 54 16
= 0 1335
+ 387 8
= 1346 0
+ 54 21
= 1348 192
= 28 45
spec 18 8 229
spec 1350 0 1351
refl 1117
law 1353
subst 1349 11 16 1352 1354
+ 54 28
= 706 1356
spec 1119 8 1120
spec 1357 0 1358
subst 1347 1117 1344 1355 1359
= 1335 16
spec 1350 54 1351
= 0 251
s 1168
= 1364 147
refl 968
law 1366
subst 1365 967 8 1339 1367
addS 8 1
law 1369
subst 621 968 9 1368 1370
refl 232
law 1372
subst 1363 232 9 1371 1373
subst 382 232 480 1362 1374
refl 10
law 1376
subst 1361 9 480 1375 1377
subst 1336 1116 1344 1360 1378
subst 1345 10 1344 1379 1377
+ 8 192
+ 20 480
= 1382 0
+ 20 192
= 1384 1356
+ 96 11
+ 8 97
= 1386 1387
all 1388
spec 37 8 229
spec 1389 54 1390
spec 1385 0 1391
subst 1383 1117 1344 1355 1392
= 1333 28
refl 1319
law 1395
subst 1394 147 192 979 1396
subst 1334 1381 1344 1393 1397
subst 1334 1344 10 1380 1398
subst 1334 10 967 1343 1399
mp 1320 1332 1400
mp 1284 1318 1401
mp 83 229 1402
intro 1403
gen 1404
mp 141 229 1405
intro 1406
dne 1407
intro 1408
gen 1409
mp 144 1316 1410
intro 1411
= 1046 130
imp 1413 83
all 1414
imp 1415 83
spec 1414 0 229
+ 1045 8
= 1418 147
= 0 119
refl 28
law 1421
subst 1420 28 8 229 1422
subst 1071 8 28 1423 1073
= 1418 0
+ 54 45
s 28
s 119
= 0 1428
= 1428 0
+ 45 54
+ 8 96
+ 1432 54
= 1433 0
+ 0 387
= 1381 1117
spec 37 0 229
spec 36 54 1437
spec 1436 20 1438
+ 0 251
+ 8 270
= 1441 11
= 97 990
spec 18 20 229
spec 1443 54 1444
refl 1440
law 1446
subst 1442 251 387 1445 1447
+ 1432 0
= 1449 1387
spec 26 0 229
spec 25 20 1451
spec 1450 54 1452
subst 1434 1440 1435 1448 1453
subst 1434 1435 1426 1439 1454
s 45
= 0 1433
+ 45 1
s 1458
+ 1432 1
s 1460
= 1461 147
add0 45
law 1463
refl 1459
law 1465
subst 1462 1458 45 1464 1466
addS 45 1
law 1468
subst 1434 1459 1456 1467 1469
refl 1431
law 1471
subst 1457 1431 1456 1470 1472
= 1428 147
spec 1443 0 1444
refl 1427
law 1476
subst 1474 28 45 1475 1477
subst 1430 1456 1431 1473 1478
subst 1430 1431 1426 1455 1479
subst 1429 1427 1426 1480 1477
+ 320 8
= 1482 0
+ 54 119
= 1484 192
refl 1356
law 1486
subst 1485 28 45 1475 1487
= 1110 1083
spec 1119 20 1120
spec 1489 0 1490
subst 1483 1356 1426 1488 1491
= 1418 16
= 1045 0
= 0 270
= 270 0
= 1131 147
refl 1364
law 1498
subst 1497 1168 20 1170 1499
addS 20 1
law 1501
subst 1496 1364 130 1500 1502
refl 251
law 1504
subst 1495 251 130 1503 1505
subst 1494 251 387 1445 1506
refl 131
law 1508
subst 1493 130 387 1507 1509
subst 1425 706 1426 1492 1510
subst 1425 1426 1427 1481 1511
subst 1419 28 8 1424 1512
mp 132 1417 1513
intro 1514
mp 1416 229 1515
intro 1516
gen 1517
mp 91 229 1518
intro 1519
dne 1520
intro 1521
gen 1522
gen 1523
mp 138 1412 1524
intro 1525
+ 203 96
+ 1527 0
= 1528 117
imp 1529 83
all 1530
imp 1531 83
+ 202 111
+ 1533 0
= 1534 1527
imp 1535 83
all 1536
imp 1537 83
+ 1527 11
= 1539 117
spec 1536 11 229
+ 1533 21
= 1542 990
+ 203 8
= 0 203
+ 202 20
= 0 1546
refl 1544
law 1548
subst 1547 1544 111 229 1549
refl 111
law 1551
subst 1545 111 1544 1550 1552
+ 1546 0
= 1542 1554
= 0 1084
refl 97
law 1557
subst 1556 97 20 229 1558
subst 1062 20 97 1559 1068
= 1542 0
+ 96 203
+ 8 1562
+ 0 1563
+ 1544 97
+ 1546 1084
= 0 1566
= 1566 0
+ 8 203
+ 1569 990
+ 20 202
+ 8 111
+ 1571 1572
= 1573 0
+ 0 1562
+ 8 1575
spec 1389 0 1390
spec 35 1562 1577
+ 203 990
+ 8 1579
+ 202 1572
+ 20 1581
= 1582 28
= 1581 0
+ 0 1527
+ 8 1533
= 1586 11
+ 0 202
= 886 1588
spec 18 203 229
spec 1589 96 1590
refl 1585
law 1592
subst 1587 1527 1562 1591 1593
+ 728 11
+ 8 836
= 1595 1596
all 1597
spec 37 203 229
spec 1598 0 1599
spec 888 96 1600
subst 1584 1585 1575 1594 1601
refl 1580
law 1603
subst 1583 1579 1575 1602 1604
+ 1571 0
+ 20 886
= 1606 1607
+ 119 0
= 1609 1386
all 1610
spec 26 8 229
spec 1611 203 1612
spec 1608 990 1613
subst 1574 1580 1576 1605 1614
subst 1574 1576 1564 1578 1615
+ 1569 97
+ 1571 1084
= 1618 1606
refl 1617
law 1620
subst 1619 97 990 1089 1621
+ 0 1084
= 1566 1623
spec 1589 8 1590
refl 1565
law 1626
subst 1624 1544 1569 1625 1627
subst 1568 1617 1570 1622 1628
subst 1568 1570 1564 1616 1629
subst 1567 1565 1564 1630 1627
+ 1562 16
+ 111 202
+ 1633 984
= 1634 0
+ 0 1569
+ 96 1636
+ 8 1571
+ 111 1638
= 1639 0
+ 96 1569
+ 0 1641
+ 111 1571
+ 8 1643
= 1644 11
+ 111 28
+ 20 112
= 1646 1647
spec 1099 8 1100
spec 1648 203 1649
refl 1642
law 1651
subst 1645 1641 1563 1650 1652
+ 111 11
+ 8 112
= 1654 1655
spec 1099 0 1100
spec 1656 1569 1657
subst 1640 1642 1564 1653 1658
+ 203 16
+ 96 1660
+ 202 984
+ 111 1662
= 1663 112
= 1662 0
+ 0 1544
+ 8 1546
= 1667 11
refl 1666
law 1669
subst 1668 1544 1569 1625 1670
spec 888 8 1600
subst 1665 1666 1636 1671 1672
refl 1661
law 1674
subst 1664 1660 1636 1673 1675
+ 1633 0
+ 111 886
= 1677 1678
+ 1544 0
= 1680 1096
all 1681
spec 26 96 229
spec 1682 203 1683
spec 1679 16 1684
subst 1635 1661 1637 1676 1685
subst 1635 1637 1564 1659 1686
+ 1562 11
+ 1633 21
= 1689 1677
refl 1688
law 1691
subst 1690 11 16 1352 1692
+ 0 21
= 1542 1694
refl 1539
law 1696
subst 1695 1527 1562 1591 1697
subst 1561 1688 1632 1693 1698
subst 1561 1632 1564 1687 1699
subst 1561 1564 1565 1631 1700
subst 1555 97 20 1560 1701
subst 1543 1544 111 1553 1702
mp 1540 1541 1703
intro 1704
mp 1538 229 1705
intro 1706
gen 1707
mp 100 229 1708
intro 1709
dne 1710
mp 1532 229 1711
intro 1712
gen 1713
mp 115 229 1714
intro 1715
dne 1716
intro 1717
intro 1718
gen 1719
gen 1720
gen 1721
gen 1722
mp 129 1526 1723
intro 1724
= 112 20
imp 1726 83
all 1727
imp 1728 83
= 783 96
imp 1730 83
all 1731
imp 1732 83
= 1654 20
spec 1731 11 229
+ 203 21
= 1736 0
= 1736 16
= 0 111
+ 203 20
= 0 1740
refl 1084
law 1742
subst 1741 1084 96 229 1743
refl 96
law 1745
subst 1739 96 1084 1744 1746
+ 0 1572
+ 1084 0
+ 1740 8
= 0 1750
= 1750 0
+ 1572 0
+ 20 203
+ 1754 8
= 1755 0
+ 8 912
spec 35 111 1577
+ 20 1544
= 1759 28
spec 785 0 786
refl 1655
law 1762
subst 1760 112 912 1761 1763
+ 1754 0
+ 20 783
= 1765 1766
spec 1611 111 1612
spec 1767 0 1768
subst 1756 1655 1757 1764 1769
subst 1756 1757 1748 1758 1770
= 1750 16
spec 785 8 786
refl 1749
law 1774
subst 1772 1084 1572 1773 1775
subst 1752 1753 1748 1771 1776
subst 1751 1749 1748 1777 1775
+ 111 16
+ 203 984
= 1780 0
+ 8 1740
= 1782 11
refl 1623
law 1784
subst 1783 1084 1572 1773 1785
spec 889 0 890
spec 1098 8 1787
subst 1781 1623 1748 1786 1788
= 1736 783
refl 1654
law 1791
subst 1790 11 16 1352 1792
subst 1737 1779 1748 1789 1793
subst 1737 1748 1749 1778 1794
subst 1738 1084 96 1747 1795
subst 1737 97 20 1560 1796
mp 1734 1735 1797
intro 1798
mp 1733 229 1799
intro 1800
gen 1801
mp 100 229 1802
intro 1803
dne 1804
mp 1729 229 1805
intro 1806
gen 1807
mp 100 229 1808
intro 1809
dne 1810
intro 1811
intro 1812
gen 1813
gen 1814
gen 1815
mp 110 1725 1816
intro 1817
= 967 0
spec 90 1 229
= 1168 0
subst 1821 8 0 229 1339
mp 1819 1820 1822
intro 1823
intro 1824
gen 1825
gen 1826
mp 95 1818 1827
intro 1828
spec 84 0 229
mp 6 1830 948
intro 1831
gen 1832
mp 87 1829 1833
intro 1834
* 184 8
= 1836 0
* 0 21
* 8 184
= 1839 0
* 0 20
+ 1841 64
* 8 96
* 8 20
+ 1843 1844
= 1845 0
+ 70 64
+ 743 1844
= 1848 745
spec 66 0 229
spec 65 8 1850
refl 1847
law 1852
subst 1849 64 59 1851 1853
+ 0 1844
= 1845 1855
spec 65 20 1850
refl 1842
law 1858
subst 1856 1841 70 1857 1859
subst 1846 1847 77 1854 1860
* 8 97
+ 1843 59
= 1862 1863
spec 74 0 229
spec 73 20 1865
spec 1864 8 1866
subst 1840 1842 77 1861 1867
* 184 0
* 0 184
= 1869 1870
spec 66 21 229
spec 1871 0 1872
subst 1837 1838 77 1868 1873
gen 1874
gen 1875
gen 1876
mp 81 1835 1877
intro 1878
* 20 1319
* 20 147
+ 69 1881
= 1880 1882
imp 72 1883
all 1884
* 8 2
* 8 1
+ 59 1887
= 1886 1888
ind 72
* 20 967
= 1891 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 1895 1896
* 20 1
= 0 1898
mul0 8
law 1900
refl 1887
law 1902
subst 1899 1887 1 1901 1903
refl 1894
law 1905
subst 1897 1 1887 1904 1906
= 0 1895
add0 59
law 1909
subst 1908 1894 59 1910 1906
subst 1893 1894 1888 1907 1911
= 1891 70
refl 1886
law 1914
subst 1913 2 0 515 1915
subst 1892 59 1888 1912 1916
mp 1889 1890 1917
* 96 1333
= 1919 0
* 20 12
s 21
* 96 1922
= 1923 0
+ 68 20
* 96 21
+ 1926 96
= 1927 0
+ 71 20
* 96 20
+ 1930 743
+ 1931 96
= 1932 0
+ 70 20
+ 69 1934
+ 743 96
+ 1930 1936
+ 1930 0
= 1937 1938
* 96 9
= 0 1940
mulS 20 0
law 1942
refl 1881
law 1944
subst 1941 1881 1934 1943 1945
refl 1935
law 1947
subst 1939 1934 1881 1946 1948
+ 1931 0
+ 1930 745
= 1950 1951
* 111 96
+ 1953 8
+ 1954 0
+ 1953 11
= 1955 1956
all 1957
spec 26 69 229
spec 1958 70 1959
spec 1952 20 1960
subst 1933 1935 1882 1949 1961
= 1927 990
refl 1925
law 1964
subst 1963 68 71 229 1965
subst 1928 1929 1882 1962 1966
mulS 20 11
law 1968
subst 1924 1925 1882 1967 1969
* 96 0
= 1919 1971
addS 8 0
law 1973
refl 1880
law 1975
subst 1972 1319 12 1974 1976
subst 1920 1921 1882 1970 1977
intro 1978
gen 1979
mp 1885 1918 1980
gen 1981
gen 1982
mp 75 1879 1983
intro 1984
* 8 147
* 147 8
= 1986 1987
imp 65 1988
all 1989
* 0 1
= 1991 51
ind 65
= 1887 0
= 0 373
spec 52 0 229
refl 51
law 1997
subst 1995 51 1 1996 1998
mul0 0
law 2000
subst 1994 1 51 1999 2001
mp 1992 1993 2002
* 20 9
= 2004 0
+ 59 8
+ 69 20
= 2007 0
+ 64 8
* 9 20
= 0 2010
spec 62 0 229
spec 61 8 2012
refl 1987
law 2014
subst 2011 1987 2009 2013 2015
= 2007 45
refl 2006
law 2018
subst 2017 59 64 229 2019
subst 2008 2009 1987 2016 2020
mulS 8 0
law 2022
subst 2005 2006 1987 2021 2023
intro 2024
gen 2025
mp 1990 2003 2026
gen 2027
mp 67 1985 2028
intro 2029
* 9 147
+ 1986 147
= 2031 2032
imp 61 2033
all 2034
* 147 1
+ 1991 1
= 2036 2037
ind 61
* 9 1
= 2040 0
+ 1887 1
= 0 2042
add0 1991
law 2044
refl 2037
law 2046
subst 2043 2037 1991 2045 2047
= 0 1887
refl 1991
law 2050
subst 2049 1991 1 2001 2051
subst 445 1991 2037 2048 2052
mul0 147
law 2054
subst 2041 1 2037 2053 2055
mp 2038 2039 2056
* 130 9
= 2058 0
+ 58 9
* 130 8
+ 2061 130
= 2062 0
+ 60 9
+ 69 8
+ 2065 130
= 2066 0
+ 60 8
s 2068
+ 2065 20
s 2070
= 2071 0
+ 2006 0
s 2073
+ 2007 8
s 2075
= 2076 0
+ 2006 147
+ 2007 9
= 2079 1321
= 0 2004
refl 1986
law 2082
subst 2081 1986 2006 2023 2083
refl 2078
law 2085
subst 2080 2006 1986 2084 2086
= 0 2079
addS 2006 0
law 2089
subst 2088 2078 2074 2090 2086
subst 2077 2078 2032 2087 2091
= 2071 147
+ 2065 0
+ 1896 8
= 2094 2095
+ 1930 8
+ 2097 0
+ 1938 8
= 2098 2099
all 2100
spec 32 59 229
spec 2101 0 2102
spec 2096 8 2103
refl 2069
law 2105
subst 2093 2068 2073 2104 2106
subst 2072 2074 2032 2092 2107
addS 60 8
law 2109
subst 2067 2069 2032 2108 2110
= 2062 1325
refl 2060
law 2113
subst 2112 58 60 229 2114
subst 2063 2064 2032 2111 2115
mulS 9 0
law 2117
subst 2059 2060 2032 2116 2118
intro 2119
gen 2120
mp 2035 2057 2121
gen 2122
mp 63 2030 2123
intro 2124
* 54 147
= 2126 147
imp 56 2127
all 2128
* 54 1
= 2130 1
ind 56
mul0 54
law 2133
mp 2131 2132 2134
* 54 9
= 2136 0
+ 510 54
= 2138 0
s 482
s 511
= 2141 0
s 55
s 510
= 2144 147
refl 2143
law 2146
subst 2145 55 0 229 2147
= 2141 147
add0 55
law 2150
refl 2140
law 2152
subst 2149 482 55 2151 2153
subst 2142 2143 147 2148 2154
addS 55 1
law 2156
subst 2139 2140 147 2155 2157
mulS 54 0
law 2159
subst 2137 299 147 2158 2160
intro 2161
gen 2162
mp 2129 2135 2163
mp 57 2125 2164
intro 2165
* 1 147
= 2167 1
imp 52 2168
all 2169
* 1 1
= 2171 1
ind 52
mul0 1
law 2174
mp 2172 2173 2175
* 1 9
= 2177 0
+ 373 1
= 2179 0
add0 51
law 2181
subst 2180 51 1 229 2182
mulS 1 0
law 2184
subst 2178 399 1 2183 2185
intro 2186
gen 2187
mp 2170 2176 2188
mp 53 2166 2189
intro 2190
= 97 28
= 96 20
imp 2192 2193
= 112 11
= 111 8
imp 2195 2196
all 2197
spec 43 20 229
spec 2198 8 2199
spec 2194 0 2200
= 119 0
= 1432 0
spec 17 8 963
subst 2203 16 11 2204 229
subst 2202 45 11 2205 1475
mp 39 2201 2206
intro 2207
gen 2208
gen 2209
gen 2210
mp 50 2191 2211
intro 2212
+ 20 147
= 2214 1319
imp 2215 40
imp 41 2216
all 2217
= 967 2
imp 2219 88
ind 41
subst 1821 2 0 515 229
subst 183 967 0 2222 1342
intro 2223
mp 2220 2221 2224
= 1427 12
inj 28 11
law 2227
+ 96 9
= 2229 0
subst 2230 1319 12 1974 229
= 0 2229
addS 20 0
law 2233
refl 2214
law 2235
subst 2232 2214 1427 2234 2236
subst 1430 2214 12 2231 2237
mp 2226 2228 2238
mp 39 229 2239
intro 2240
intro 2241
gen 2242
mp 2218 2225 2243
gen 2244
gen 2245
mp 44 2213 2246
intro 2247
+ 96 21
= 2249 0
+ 184 8
= 2251 0
+ 984 0
+ 985 0
+ 20 97
= 2254 2255
spec 1611 20 1612
spec 2256 0 2257
= 2251 16
spec 1443 8 1444
refl 22
law 2261
subst 2259 21 984 2260 2262
subst 2252 2253 34 2258 2263
= 0 2251
+ 184 0
+ 96 28
= 2266 2267
= 1749 1654
all 2269
spec 26 20 229
spec 2270 8 2271
spec 2268 0 2272
subst 2265 22 23 2273 2262
subst 2250 22 34 2264 2274
gen 2275
gen 2276
gen 2277
mp 38 2248 2278
intro 2279
+ 20 16
+ 119 20
= 0 2282
spec 2270 0 2271
spec 1610 8 2284
refl 29
law 2286
subst 2283 29 2281 2285 2287
= 2249 97
refl 23
law 2290
subst 2289 11 16 1352 2291
subst 2250 2281 29 2288 2292
subst 2252 23 29 2293 2273
gen 2294
gen 2295
gen 2296
mp 33 2280 2297
intro 2298
+ 21 147
+ 20 1319
= 2300 2301
imp 24 2302
all 2303
+ 11 1
+ 8 2
= 2305 2306
ind 24
+ 21 1
= 2309 0
= 21 28
= 0 967
refl 2
law 2313
subst 2312 2 0 515 2314
refl 11
law 2316
subst 2311 0 2 2315 2317
add0 11
law 2319
subst 2310 11 2306 2318 2320
mp 2307 2308 2321
+ 184 9
= 2323 0
s 22
s 2251
= 2326 0
s 23
s 2249
= 2329 0
+ 20 12
+ 96 1922
= 2332 97
= 0 1333
subst 2334 1319 12 1974 1396
refl 2331
law 2336
subst 2333 12 1319 2335 2337
= 0 2332
addS 20 11
law 2340
subst 2339 2331 2328 2341 2337
subst 2330 2331 2301 2338 2342
= 2326 147
refl 2325
law 2345
subst 2344 22 23 229 2346
subst 2327 2328 2301 2343 2347
addS 21 0
law 2349
subst 2324 2325 2301 2348 2350
intro 2351
gen 2352
mp 2304 2322 2353
gen 2354
gen 2355
mp 27 2299 2356
intro 2357
+ 147 8
= 1319 2359
imp 17 2360
all 2361
= 2 5
ind 17
+ 1 8
= 0 2365
refl 5
law 2367
subst 2366 5 0 948 2368
subst 1819 0 5 2369 515
mp 2363 2364 2370
= 1922 0
s 16
+ 9 20
= 0 2374
spec 14 0 229
spec 13 8 2376
refl 2359
law 2378
subst 2375 2359 2373 2377 2379
= 1922 147
refl 12
law 2382
subst 2381 11 16 229 2383
subst 2372 2373 2359 2380 2384
subst 1334 12 2359 2385 1974
intro 2386
gen 2387
mp 2362 2371 2388
gen 2389
mp 19 2358 2390
intro 2391
+ 9 147
s 1319
= 2393 2394
imp 13 2395
all 2396
+ 147 1
= 2398 966
ind 13
+ 9 1
= 2401 0
subst 1286 0 2 2315 1308
add0 147
law 2404
subst 2402 147 966 2403 2405
mp 2399 2400 2406
+ 130 9
= 2408 0
s 10
s 1335
= 2411 0
s 12
s 1922
= 2414 147
refl 2413
law 2416
subst 2415 12 1319 2335 2417
= 2411 147
refl 2410
law 2420
subst 2419 10 12 229 2421
subst 2412 2413 2394 2418 2422
addS 9 0
law 2424
subst 2409 2410 2394 2423 2425
intro 2426
gen 2427
mp 2397 2407 2428
gen 2429
mp 15 2392 2430
intro 2431
+ 1 147
= 2433 147
imp 6 2434
all 2435
ind 6
add0 1
law 2438
mp 403 2437 2439
+ 1 9
= 2441 0
s 5
s 2365
= 2444 147
refl 2443
law 2446
subst 2445 5 0 229 2447
addS 1 0
law 2449
subst 2442 2443 147 2448 2450
intro 2451
gen 2452
mp 2436 2440 2453
mp 7 2432 2454
intro 2455
gen 515
mp 4 2456 2457"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 7
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 7 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) → (∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)))) :=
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
