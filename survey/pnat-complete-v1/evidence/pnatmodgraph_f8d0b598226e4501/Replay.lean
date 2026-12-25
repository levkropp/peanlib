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
  peanis_table% "v n4
z
= 0 1
v n1
v n5
= 3 4
v n0
v n2
= 6 7
bot
imp 8 9
imp 5 10
imp 11 9
imp 2 12
s 1
+ 14 6
= 15 4
imp 16 9
all 17
imp 18 9
= 3 0
v n3
= 6 21
imp 22 9
imp 20 23
imp 24 9
imp 19 25
imp 26 9
imp 13 27
imp 28 9
imp 2 9
imp 30 25
imp 31 9
imp 13 32
imp 33 9
imp 29 34
all 35
all 36
all 37
all 38
all 39
all 40"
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
imp 158 88
imp 92 171
all 172
all 173
= 10 20
imp 175 83
all 176
imp 177 83
imp 154 178
all 179
all 180
imp 166 83
imp 182 158
all 183
all 184
= 96 8
= 20 0
+ 96 20
= 188 11
imp 187 189
imp 186 190
all 191
all 192
all 193
all 194
+ 54 0
= 147 196
all 197
* 1 20
+ 199 0
= 8 200
imp 88 201
all 202
all 203
all 204
v n6
v n5
+ 206 207
= 208 20
+ 111 96
= 210 8
* 206 0
+ 212 111
* 207 0
+ 214 96
+ 213 215
+ 70 8
= 216 217
imp 211 218
imp 209 219
all 220
all 221
all 222
all 223
all 224
all 225
all 226
= 111 1
imp 228 83
= 8 111
= 0 96
imp 231 83
imp 230 232
imp 233 83
imp 229 234
= 8 207
= 0 20
imp 237 83
imp 236 238
imp 239 83
imp 228 240
hyp
= 196 207
imp 243 83
all 244
imp 245 83
imp 246 234
imp 247 83
imp 241 248
mp 241 242 242
intro 250
intro 251
mp 249 242 252
intro 253
dne 254
mp 241 242 255
mp 247 242 242
intro 257
intro 258
mp 249 242 259
intro 260
dne 261
mp 246 262 242
intro 263
+ 207 0
= 265 1
imp 266 83
all 267
imp 268 83
imp 269 83
+ 206 0
= 271 8
imp 272 83
all 273
imp 274 83
imp 275 83
= 10 206
imp 277 83
all 278
imp 279 83
imp 276 280
spec 180 111 242
spec 281 1 282
= 11 1
imp 284 83
all 285
imp 286 83
imp 287 145
spec 173 0 242
spec 172 1 289
= 196 8
imp 291 83
all 292
imp 293 83
imp 294 83
imp 295 287
spec 184 1 242
spec 296 0 297
+ 1 8
s 299
+ 300 0
= 301 299
imp 302 83
all 303
imp 304 83
spec 143 5 242
+ 8 54
+ 307 0
= 308 299
imp 309 83
all 310
imp 311 83
= 301 307
imp 313 83
all 314
imp 315 83
+ 1 20
s 317
+ 318 0
+ 20 54
= 319 320
imp 321 83
all 322
imp 323 83
+ 320 0
= 325 8
imp 326 83
all 327
imp 328 83
= 319 8
imp 330 83
all 331
imp 332 83
imp 329 333
imp 324 334
+ 1 96
s 336
+ 337 0
= 338 20
imp 339 83
all 340
imp 341 83
= 338 8
imp 343 83
all 344
imp 345 83
imp 92 346
imp 342 347
all 348
+ 0 54
s 5
spec 109 351 242
spec 349 350 352
spec 335 5 353
+ 351 1
= 355 350
spec 314 1 242
+ 300 1
= 358 0
+ 55 54
= 0 307
= 307 0
+ 55 1
+ 51 54
+ 363 364
+ 1 54
= 366 54
+ 54 1
= 368 54
= 365 360
imp 367 370
imp 369 371
= 366 8
+ 55 8
= 365 374
imp 373 375
imp 369 376
all 377
= 368 20
= 365 217
imp 373 380
imp 379 381
all 382
all 383
= 336 8
+ 51 96
+ 363 386
= 387 217
imp 385 388
imp 379 389
all 390
all 391
all 392
+ 55 111
+ 394 386
= 395 217
imp 211 396
imp 379 397
all 398
all 399
all 400
all 401
+ 54 207
= 403 20
+ 394 215
= 405 217
imp 211 406
imp 404 407
all 408
all 409
all 410
all 411
all 412
spec 226 54 242
spec 413 1 414
spec 402 1 415
spec 393 54 416
spec 384 54 417
spec 378 54 418
spec 372 0 419
spec 3 54 242
mp 369 420 421
spec 6 54 242
mp 367 422 423
= 54 364
= 0 363
* 54 8
+ 427 1
= 8 428
= 54 0
+ 428 0
= 307 431
imp 430 432
imp 429 433
= 320 11
imp 430 435
imp 40 436
all 437
spec 194 0 242
spec 193 54 439
spec 438 363 440
spec 434 364 441
= 0 428
= 428 0
add0 0
law 445
= 428 2
spec 56 0 242
refl 363
law 449
subst 447 55 0 448 450
subst 444 2 0 446 451
subst 443 363 0 452 450
mp 426 442 453
= 368 0
+ 51 1
+ 364 456
+ 1 1
= 458 1
= 457 364
imp 369 460
imp 459 461
= 368 8
+ 51 8
= 457 464
imp 463 465
imp 459 466
all 467
= 458 20
= 457 217
imp 463 470
imp 469 471
all 472
all 473
+ 54 96
= 475 8
+ 364 386
= 477 217
imp 476 478
imp 469 479
all 480
all 481
all 482
+ 51 111
+ 484 386
= 485 217
imp 211 486
imp 469 487
all 488
all 489
all 490
all 491
+ 1 207
= 493 20
+ 484 215
= 495 217
imp 211 496
imp 494 497
all 498
all 499
all 500
all 501
all 502
spec 226 1 242
spec 503 1 504
spec 492 54 505
spec 483 1 506
spec 474 1 507
spec 468 54 508
spec 462 0 509
spec 3 1 242
mp 459 510 511
mp 369 512 421
= 1 456
* 1 8
+ 515 54
= 54 516
= 1 0
+ 516 0
= 368 519
imp 518 520
imp 517 521
= 54 8
= 368 11
imp 518 524
imp 523 525
all 526
+ 54 20
= 528 11
imp 187 529
imp 523 530
all 531
all 532
spec 194 54 242
spec 533 1 534
spec 527 364 535
spec 522 456 536
= 54 54
+ 515 0
= 54 539
imp 430 540
spec 204 0 242
spec 203 54 542
spec 541 54 543
refl 54
law 545
mp 538 544 546
mp 425 537 547
= 1 1
= 1 539
imp 518 550
spec 203 1 542
spec 551 1 552
refl 1
law 554
mp 549 553 555
mp 514 548 556
subst 455 457 364 513 557
spec 197 1 242
subst 430 368 364 558 559
mp 425 454 560
subst 362 365 360 424 561
refl 350
law 563
subst 361 350 360 562 564
+ 360 456
= 566 360
imp 369 567
imp 369 568
= 566 374
imp 463 570
imp 369 571
all 572
= 566 217
imp 463 574
imp 379 575
all 576
all 577
+ 360 386
= 579 217
imp 476 580
imp 379 581
all 582
all 583
all 584
spec 402 54 415
spec 585 1 586
spec 578 54 587
spec 573 54 588
spec 569 0 589
mp 369 590 421
mp 369 591 421
= 351 360
+ 427 54
= 300 594
+ 594 0
= 358 596
imp 518 597
imp 595 598
= 318 8
+ 318 1
= 601 11
imp 518 602
imp 600 603
all 604
= 337 8
+ 337 20
= 607 11
imp 187 608
imp 606 609
all 610
all 611
spec 194 351 242
spec 612 1 613
spec 605 360 614
spec 599 456 615
= 300 0
+ 54 5
+ 54 299
= 619 0
+ 364 363
= 621 360
imp 369 622
imp 367 623
= 621 374
imp 463 625
imp 367 626
all 627
= 366 20
= 621 217
imp 463 630
imp 629 631
all 632
all 633
+ 55 96
+ 364 635
= 636 217
imp 476 637
imp 629 638
all 639
all 640
all 641
+ 484 635
= 643 217
imp 211 644
imp 629 645
all 646
all 647
all 648
all 649
spec 503 54 504
spec 650 54 651
spec 642 1 652
spec 634 54 653
spec 628 54 654
spec 624 0 655
mp 367 656 423
mp 369 657 421
= 5 363
= 299 0
= 619 519
imp 660 661
imp 517 662
= 317 0
+ 54 317
= 665 11
imp 664 666
imp 523 667
all 668
spec 533 5 534
spec 669 364 670
spec 663 363 671
mp 425 672 547
+ 456 363
= 674 363
imp 459 675
imp 367 676
= 458 8
= 674 374
imp 678 679
imp 367 680
all 681
= 674 217
imp 678 683
imp 629 684
all 685
all 686
+ 456 635
= 688 217
imp 385 689
imp 629 690
all 691
all 692
all 693
spec 650 1 651
spec 694 1 695
spec 687 54 696
spec 682 1 697
spec 677 0 698
mp 367 699 423
mp 459 700 511
+ 515 1
= 1 702
+ 702 0
= 299 704
imp 88 705
imp 703 706
= 1 8
= 317 11
imp 187 709
imp 708 710
all 711
all 712
spec 194 1 242
spec 713 0 714
spec 712 456 715
spec 707 363 716
mp 514 717 556
mp 426 718 453
subst 660 674 363 701 719
mp 659 673 720
subst 620 621 360 658 721
spec 197 5 242
subst 617 618 360 722 723
mp 593 616 724
mp 514 725 556
subst 359 566 360 592 726
subst 359 360 350 565 727
mp 356 357 728
intro 729
mp 316 354 730
= 28 1
imp 732 83
all 733
imp 734 83
= 325 299
imp 736 83
all 737
imp 738 83
imp 294 739
imp 735 740
= 97 1
imp 742 83
all 743
imp 744 83
+ 188 0
= 746 299
imp 747 83
all 748
imp 749 83
imp 92 750
imp 745 751
all 752
spec 128 0 242
spec 127 1 754
spec 753 54 755
spec 741 0 756
mp 287 757 242
mp 294 758 242
mp 312 731 759
mp 305 306 760
intro 761
mp 295 298 762
mp 287 290 763
= 10 1
imp 765 83
all 766
imp 767 83
imp 768 83
spec 184 0 242
spec 183 1 770
= 196 1
imp 772 83
all 773
imp 774 83
spec 143 1 242
= 196 9
imp 777 83
all 778
imp 779 83
= 196 130
imp 781 83
all 782
imp 783 83
imp 166 294
imp 784 785
= 196 20
imp 787 83
all 788
imp 789 83
imp 92 294
imp 790 791
all 792
spec 109 54 242
spec 793 147 794
spec 786 1 795
= 196 147
spec 778 0 242
+ 54 8
= 799 0
= 0 9
= 9 0
= 799 519
imp 88 803
imp 517 804
spec 533 0 534
spec 532 364 806
spec 805 363 807
mp 425 808 547
mp 426 809 453
subst 800 621 360 658 810
spec 197 0 242
subst 802 196 360 811 812
refl 147
law 814
subst 801 147 360 813 815
mp 425 808 560
mp 426 817 453
subst 800 621 360 658 818
subst 800 360 147 816 819
mp 797 798 820
intro 821
mp 780 796 822
mp 768 823 242
mp 775 776 824
intro 825
mp 769 771 826
mp 86 764 827
intro 828
gen 829
spec 288 111 830
mp 269 831 242
mp 228 242 832
intro 833
mp 270 283 834
mp 246 264 835
intro 836
mp 235 256 837
intro 838
intro 839
gen 840
gen 841
gen 842
gen 843
gen 844
gen 845
intro 846
v n7
* 848 8
+ 849 207
* 206 8
+ 851 111
+ 850 852
= 853 0
* 208 0
+ 855 210
+ 848 206
* 857 8
+ 207 111
+ 858 859
= 860 0
+ 70 210
* 96 8
+ 863 859
+ 863 0
= 864 865
refl 862
law 867
subst 866 210 8 242 868
+ 64 859
= 860 870
refl 856
law 872
subst 871 208 20 242 873
subst 861 862 217 869 874
* 0 207
* 0 206
+ 96 111
+ 877 878
+ 876 879
= 0 860
+ 876 877
+ 882 878
* 8 206
* 8 848
+ 884 885
+ 886 0
+ 885 0
+ 884 888
= 887 889
* 20 848
+ 891 8
+ 892 0
+ 891 11
= 893 894
all 895
spec 26 876 242
spec 896 877 897
spec 890 878 898
+ 882 210
+ 886 859
= 901 887
+ 0 207
= 265 903
spec 18 111 242
spec 904 96 905
refl 900
law 907
subst 902 210 878 906 908
+ 0 859
= 860 910
= 858 0
+ 207 206
* 913 0
+ 206 848
* 915 8
= 916 0
+ 214 212
+ 851 849
= 919 0
+ 876 212
+ 884 849
+ 884 0
= 922 923
* 848 0
* 0 848
= 925 926
spec 66 206 242
spec 927 0 928
refl 921
law 930
subst 924 212 877 929 931
+ 0 849
= 919 933
= 212 877
spec 66 207 242
spec 935 0 936
refl 918
law 938
subst 934 214 876 937 939
subst 920 921 882 932 940
* 915 0
+ 212 925
= 942 943
+ 848 8
* 945 0
+ 925 59
= 946 947
all 948
spec 80 207 242
spec 949 206 950
spec 944 0 951
subst 917 918 882 941 952
= 858 64
+ 848 0
+ 0 848
= 955 956
spec 18 206 242
spec 957 207 958
refl 855
law 960
subst 954 208 913 959 961
subst 912 914 882 953 962
subst 911 855 882 963 873
subst 861 900 883 909 964
subst 861 883 880 899 965
subst 881 856 880 966 873
+ 877 111
+ 876 96
+ 968 969
+ 885 207
+ 884 111
+ 971 972
= 973 0
+ 876 878
+ 877 975
+ 885 923
= 977 889
v n8
* 20 979
+ 980 11
+ 980 0
+ 8 982
= 981 983
all 984
spec 37 877 242
spec 985 876 986
spec 978 878 987
+ 111 969
+ 877 989
+ 207 972
+ 885 991
= 992 888
= 991 0
+ 876 210
+ 884 859
= 996 923
refl 995
law 998
subst 997 210 878 906 999
+ 207 923
+ 884 265
= 1001 1002
+ 206 11
+ 8 271
= 1004 1005
all 1006
spec 37 111 242
spec 1007 876 1008
spec 1003 96 1009
subst 994 995 975 1000 1010
refl 990
law 1012
subst 993 989 975 1011 1013
+ 971 0
+ 885 265
= 1015 1016
+ 980 8
+ 1018 0
= 1019 981
all 1020
spec 26 877 242
spec 1021 111 1022
spec 1017 969 1023
subst 974 990 976 1014 1024
subst 974 976 880 988 1025
+ 968 215
+ 971 852
= 1028 1015
+ 0 111
= 852 1030
refl 215
law 1032
subst 1031 214 876 937 1033
refl 1027
law 1035
subst 1029 215 969 1034 1036
+ 0 852
= 853 1038
= 850 903
refl 213
law 1041
subst 1040 212 877 929 1042
refl 216
law 1044
subst 1039 213 968 1043 1045
subst 854 1027 970 1037 1046
subst 854 970 880 1026 1047
subst 854 880 856 967 1048
subst 854 856 217 875 1049
intro 1050
intro 1051
gen 1052
gen 1053
gen 1054
gen 1055
gen 1056
gen 1057
gen 1058
mp 227 847 1059
intro 1060
* 1 96
+ 1062 8
= 0 1063
= 1063 0
spec 6 0 242
= 1063 16
spec 52 20 242
refl 200
law 1069
subst 1067 199 1 1068 1070
subst 1065 5 0 1066 1071
subst 1064 200 0 1072 1070
subst 187 0 200 1073 242
intro 1074
gen 1075
gen 1076
gen 1077
mp 205 1061 1078
intro 1079
spec 18 0 242
spec 17 54 1081
s 2
+ 8 1
s 1084
= 1085 147
refl 1083
law 1087
subst 1086 2 0 446 1088
addS 0 1
law 1090
subst 362 1083 147 1089 1091
subst 361 350 147 1092 564
subst 802 350 196 1082 1093
gen 1094
mp 198 1080 1095
intro 1096
= 210 0
+ 8 20
+ 20 96
= 1100 28
refl 1099
law 1102
subst 1101 20 0 242 1103
+ 0 96
= 210 1105
refl 188
law 1107
subst 1106 96 8 242 1108
subst 1098 1099 11 1104 1109
intro 1110
intro 1111
gen 1112
gen 1113
gen 1114
gen 1115
mp 195 1097 1116
intro 1117
imp 158 83
spec 180 0 242
spec 179 8 1120
mp 1119 1121 242
mp 166 242 1122
intro 1123
dne 1124
intro 1125
gen 1126
gen 1127
mp 185 1118 1128
intro 1129
= 0 8
imp 1131 83
spec 169 0 242
spec 168 8 1133
imp 105 83
= 11 96
imp 1136 83
all 1137
imp 1138 83
imp 1135 1139
spec 160 8 242
spec 1140 0 1141
mp 154 1142 242
mp 158 1134 1143
imp 187 105
spec 94 8 242
spec 1145 0 1146
refl 0
law 1148
subst 1131 0 8 242 1149
mp 88 1147 1150
mp 92 242 1151
intro 1152
mp 1132 1144 1153
intro 1154
gen 1155
gen 1156
mp 181 1130 1157
intro 1158
= 131 20
imp 1160 83
all 1161
imp 1162 83
spec 143 8 242
s 96
+ 1165 0
= 1166 20
imp 1167 83
all 1168
imp 1169 83
= 1166 8
imp 1171 83
all 1172
imp 1173 83
imp 92 1174
imp 1170 1175
s 111
+ 1177 0
= 1178 20
imp 1179 83
all 1180
imp 1181 83
= 1178 8
imp 1183 83
all 1184
imp 1185 83
imp 92 1186
imp 1182 1187
all 1188
spec 109 9 242
spec 1189 0 1190
spec 1176 8 1191
imp 187 83
imp 1193 1174
imp 105 1194
spec 169 8 242
spec 1195 0 1196
mp 92 1197 242
mp 162 1198 242
mp 166 1192 1199
mp 158 1200 242
mp 1163 1164 1201
intro 1202
dne 1203
intro 1204
intro 1205
gen 1206
gen 1207
mp 174 1159 1208
intro 1209
spec 152 0 242
mp 146 1211 242
= 1178 96
imp 1213 83
all 1214
imp 1215 83
spec 1214 0 242
+ 1177 8
= 1218 0
= 0 117
refl 119
law 1221
subst 1220 119 20 242 1222
refl 20
law 1224
subst 231 20 119 1223 1225
= 1218 112
refl 8
law 1228
subst 237 8 147 242 1229
+ 54 1105
+ 96 147
+ 111 9
= 0 1233
= 1233 0
+ 96 196
+ 111 799
= 1237 0
+ 54 97
+ 111 8
+ 54 1240
= 1241 196
= 112 1030
spec 18 96 242
spec 1243 0 1244
refl 1239
law 1246
subst 1242 97 1105 1245 1247
+ 111 196
+ 54 112
= 1249 1250
+ 207 11
+ 8 265
= 1252 1253
all 1254
spec 37 96 242
spec 1255 54 1256
spec 1251 0 1257
subst 1238 1239 1231 1248 1258
= 1233 112
refl 1232
law 1261
subst 1260 147 196 1094 1262
subst 1235 1236 1231 1259 1263
subst 1234 1232 1231 1264 1262
+ 475 0
+ 54 111
+ 1267 8
= 1268 0
+ 1267 0
= 1270 1250
+ 799 0
+ 54 11
= 1272 1273
all 1274
spec 26 54 242
spec 1275 96 1276
spec 1271 0 1277
subst 1269 1239 1231 1248 1278
= 1218 16
= 1177 0
+ 96 54
spec 1243 54 1244
+ 111 54
= 0 1284
= 1284 0
+ 96 1
s 1287
+ 111 1
s 1289
= 1290 147
add0 96
law 1292
refl 1288
law 1294
subst 1291 1287 96 1293 1295
addS 96 1
law 1297
subst 1286 1288 1165 1296 1298
refl 1282
law 1300
subst 1285 1282 1165 1299 1301
subst 1281 1282 475 1283 1302
refl 1166
law 1304
subst 1280 1165 475 1303 1305
subst 1219 1266 1231 1279 1306
subst 1219 1231 1232 1265 1307
subst 1227 147 8 1230 1308
subst 1219 119 20 1226 1309
mp 1167 1217 1310
intro 1311
mp 1216 242 1312
intro 1313
gen 1314
mp 150 1212 1315
intro 1316
dne 1317
mp 1170 242 1318
intro 1319
= 96 0
= 96 97
subst 1131 0 1 242 1149
= 0 1287
+ 20 1
add0 20
law 1326
refl 1325
law 1328
subst 1324 1325 20 1327 1329
subst 1322 1 0 1323 1330
subst 1321 28 8 242 1331
mp 40 242 1332
intro 1333
dne 1334
mp 1170 242 1335
intro 1336
mp 146 1320 1337
intro 1338
dne 1339
mp 1170 242 1340
intro 1341
gen 1342
mp 91 242 1343
intro 1344
dne 1345
intro 1346
intro 1347
gen 1348
gen 1349
mp 170 1210 1350
intro 1351
= 11 130
imp 1353 83
all 1354
imp 1355 83
imp 182 1356
all 1357
imp 160 1358
all 1359
imp 86 83
imp 1361 287
all 1362
ind 160
spec 86 0 242
mp 86 242 1365
intro 1366
dne 1367
intro 1368
gen 1369
mp 1363 1364 1370
= 28 1165
imp 1372 83
all 1373
imp 1374 83
= 11 1177
imp 1376 83
all 1377
imp 1378 83
spec 137 0 242
spec 136 20 1380
= 112 8
imp 1382 83
all 1383
imp 1384 83
imp 1385 83
= 11 111
imp 1387 83
all 1388
imp 1389 83
imp 1386 1390
spec 1391 0 242
= 1178 9
imp 1393 83
all 1394
imp 1395 83
imp 1385 1396
spec 137 20 242
spec 1397 0 1398
mp 105 1399 242
subst 1186 147 8 1230 1400
mp 1170 242 1401
intro 1402
mp 1135 1392 1403
mp 1139 1381 1404
subst 1379 147 8 1230 1405
mp 1375 242 1406
intro 1407
gen 1408
mp 150 1212 1409
intro 1410
dne 1411
mp 1356 242 1412
intro 1413
= 11 1165
imp 1415 83
all 1416
imp 1417 83
spec 86 9 242
subst 1418 1 0 1323 1419
mp 1356 242 1420
intro 1421
mp 146 1414 1422
intro 1423
dne 1424
intro 1425
gen 1426
intro 1427
gen 1428
mp 1360 1371 1429
mp 161 1352 1430
intro 1431
= 147 1
imp 1433 83
= 9 147
imp 1435 83
all 1436
imp 1437 83
imp 1434 1438
imp 152 1439
all 1440
imp 549 83
= 1 147
imp 1443 83
all 1444
imp 1445 83
imp 1442 1446
ind 152
mp 549 242 555
intro 1449
dne 1450
intro 1451
mp 1447 1448 1452
= 147 147
spec 1436 0 242
mp 1454 1455 815
intro 1456
intro 1457
intro 1458
gen 1459
mp 1441 1453 1460
mp 153 1432 1461
intro 1462
nz 0
law 1464
+ 8 147
= 1466 1084
+ 0 9
= 1468 2
= 9 1
imp 1469 1470
+ 0 130
= 1472 16
= 130 8
imp 1473 1474
all 1475
spec 49 147 242
spec 1476 1 1477
spec 1471 8 1478
+ 20 9
= 1480 0
+ 130 8
= 1482 0
= 0 1325
add0 8
law 1485
refl 1084
law 1487
subst 1484 1084 8 1486 1488
subst 1483 8 1084 1489 242
+ 54 16
= 0 1482
+ 528 8
= 1493 0
+ 54 21
= 1495 196
= 28 45
spec 18 8 242
spec 1497 0 1498
refl 1273
law 1500
subst 1496 11 16 1499 1501
+ 528 0
+ 54 28
= 1503 1504
spec 1275 8 1276
spec 1505 0 1506
subst 1494 1273 1491 1502 1507
= 1482 16
= 130 0
spec 1497 54 1498
= 0 320
= 320 0
s 1325
= 1514 147
refl 1085
law 1516
subst 1515 1084 8 1486 1517
addS 8 1
law 1519
subst 1513 1085 9 1518 1520
refl 307
law 1522
subst 1512 307 9 1521 1523
subst 1510 307 799 1511 1524
refl 10
law 1526
subst 1509 9 799 1525 1527
subst 1483 1272 1491 1508 1528
subst 1492 10 1491 1529 1527
+ 8 196
+ 20 799
= 1532 0
+ 20 196
= 1534 1504
+ 96 11
+ 8 97
= 1536 1537
all 1538
spec 37 8 242
spec 1539 54 1540
spec 1535 0 1541
subst 1533 1273 1491 1502 1542
= 1480 28
refl 1466
law 1545
subst 1544 147 196 1094 1546
subst 1481 1531 1491 1543 1547
subst 1481 1491 10 1530 1548
subst 1481 10 1084 1490 1549
mp 1467 1479 1550
mp 1433 1465 1551
mp 83 242 1552
intro 1553
gen 1554
mp 141 242 1555
intro 1556
dne 1557
intro 1558
gen 1559
mp 144 1463 1560
intro 1561
= 1166 130
imp 1563 83
all 1564
imp 1565 83
spec 1564 0 242
+ 1165 8
= 1568 147
= 0 119
refl 28
law 1571
subst 1570 28 8 242 1572
subst 237 8 28 1573 1229
= 1568 0
+ 54 45
s 28
s 119
= 0 1578
= 1578 0
+ 45 54
+ 8 96
+ 1582 54
= 1583 0
+ 0 528
= 1531 1273
spec 37 0 242
spec 36 54 1587
spec 1586 20 1588
+ 0 320
+ 8 1282
= 1591 11
= 97 1105
spec 18 20 242
spec 1593 54 1594
refl 1590
law 1596
subst 1592 320 528 1595 1597
+ 1582 0
= 1599 1537
spec 26 0 242
spec 25 20 1601
spec 1600 54 1602
subst 1584 1590 1585 1598 1603
subst 1584 1585 1576 1589 1604
s 45
= 0 1583
+ 45 1
s 1608
+ 1582 1
s 1610
= 1611 147
add0 45
law 1613
refl 1609
law 1615
subst 1612 1608 45 1614 1616
addS 45 1
law 1618
subst 1584 1609 1606 1617 1619
refl 1581
law 1621
subst 1607 1581 1606 1620 1622
= 1578 147
spec 1593 0 1594
refl 1577
law 1626
subst 1624 28 45 1625 1627
subst 1580 1606 1581 1623 1628
subst 1580 1581 1576 1605 1629
subst 1579 1577 1576 1630 1627
+ 475 8
= 1632 0
+ 54 119
= 1634 196
refl 1504
law 1636
subst 1635 28 45 1625 1637
= 1266 1239
spec 1275 20 1276
spec 1639 0 1640
subst 1633 1504 1576 1638 1641
= 1568 16
= 1165 0
= 0 1282
= 1282 0
= 1288 147
refl 1514
law 1648
subst 1647 1325 20 1327 1649
addS 20 1
law 1651
subst 1646 1514 130 1650 1652
refl 320
law 1654
subst 1645 320 130 1653 1655
subst 1644 320 528 1595 1656
refl 131
law 1658
subst 1643 130 528 1657 1659
subst 1575 1503 1576 1642 1660
subst 1575 1576 1577 1631 1661
subst 1569 28 8 1574 1662
mp 132 1567 1663
intro 1664
mp 1566 242 1665
intro 1666
gen 1667
mp 91 242 1668
intro 1669
dne 1670
intro 1671
gen 1672
gen 1673
mp 138 1562 1674
intro 1675
+ 207 96
+ 1677 0
= 1678 117
imp 1679 83
all 1680
imp 1681 83
+ 206 111
+ 1683 0
= 1684 1677
imp 1685 83
all 1686
imp 1687 83
+ 1677 11
= 1689 117
spec 1686 11 242
+ 1683 21
= 1692 1105
+ 207 8
= 0 207
+ 206 20
= 0 1696
refl 1694
law 1698
subst 1697 1694 111 242 1699
refl 111
law 1701
subst 1695 111 1694 1700 1702
+ 1696 0
= 1692 1704
= 0 1240
refl 97
law 1707
subst 1706 97 20 242 1708
subst 231 20 97 1709 1225
= 1692 0
+ 96 207
+ 8 1712
+ 0 1713
+ 1694 97
+ 1696 1240
= 0 1716
= 1716 0
+ 8 207
+ 1719 1105
+ 20 206
+ 8 111
+ 1721 1722
= 1723 0
+ 0 1712
+ 8 1725
spec 1539 0 1540
spec 35 1712 1727
+ 207 1105
+ 8 1729
+ 206 1722
+ 20 1731
= 1732 28
= 1731 0
+ 0 1677
+ 8 1683
= 1736 11
+ 0 206
= 271 1738
spec 18 207 242
spec 1739 96 1740
refl 1735
law 1742
subst 1737 1677 1712 1741 1743
+ 848 11
+ 8 955
= 1745 1746
all 1747
spec 37 207 242
spec 1748 0 1749
spec 1006 96 1750
subst 1734 1735 1725 1744 1751
refl 1730
law 1753
subst 1733 1729 1725 1752 1754
+ 1721 0
+ 20 271
= 1756 1757
+ 119 0
= 1759 1536
all 1760
spec 26 8 242
spec 1761 207 1762
spec 1758 1105 1763
subst 1724 1730 1726 1755 1764
subst 1724 1726 1714 1728 1765
+ 1719 97
+ 1721 1240
= 1768 1756
refl 1767
law 1770
subst 1769 97 1105 1245 1771
+ 0 1240
= 1716 1773
spec 1739 8 1740
refl 1715
law 1776
subst 1774 1694 1719 1775 1777
subst 1718 1767 1720 1772 1778
subst 1718 1720 1714 1766 1779
subst 1717 1715 1714 1780 1777
+ 1712 16
+ 111 206
+ 1783 1099
= 1784 0
+ 0 1719
+ 96 1786
+ 8 1721
+ 111 1788
= 1789 0
+ 96 1719
+ 0 1791
+ 111 1721
+ 8 1793
= 1794 11
+ 111 28
+ 20 112
= 1796 1797
spec 1255 8 1256
spec 1798 207 1799
refl 1792
law 1801
subst 1795 1791 1713 1800 1802
+ 111 11
+ 8 112
= 1804 1805
spec 1255 0 1256
spec 1806 1719 1807
subst 1790 1792 1714 1803 1808
+ 207 16
+ 96 1810
+ 206 1099
+ 111 1812
= 1813 112
= 1812 0
+ 0 1694
+ 8 1696
= 1817 11
refl 1816
law 1819
subst 1818 1694 1719 1775 1820
spec 1006 8 1750
subst 1815 1816 1786 1821 1822
refl 1811
law 1824
subst 1814 1810 1786 1823 1825
+ 1783 0
+ 111 271
= 1827 1828
+ 1694 0
= 1830 1252
all 1831
spec 26 96 242
spec 1832 207 1833
spec 1829 16 1834
subst 1785 1811 1787 1826 1835
subst 1785 1787 1714 1809 1836
+ 1712 11
+ 1783 21
= 1839 1827
refl 1838
law 1841
subst 1840 11 16 1499 1842
+ 0 21
= 1692 1844
refl 1689
law 1846
subst 1845 1677 1712 1741 1847
subst 1711 1838 1782 1843 1848
subst 1711 1782 1714 1837 1849
subst 1711 1714 1715 1781 1850
subst 1705 97 20 1710 1851
subst 1693 1694 111 1703 1852
mp 1690 1691 1853
intro 1854
mp 1688 242 1855
intro 1856
gen 1857
mp 100 242 1858
intro 1859
dne 1860
mp 1682 242 1861
intro 1862
gen 1863
mp 115 242 1864
intro 1865
dne 1866
intro 1867
intro 1868
gen 1869
gen 1870
gen 1871
gen 1872
mp 129 1676 1873
intro 1874
= 112 20
imp 1876 83
all 1877
imp 1878 83
= 265 96
imp 1880 83
all 1881
imp 1882 83
= 1804 20
spec 1881 11 242
+ 207 21
= 1886 0
= 1886 16
= 0 111
+ 207 20
= 0 1890
refl 1240
law 1892
subst 1891 1240 96 242 1893
refl 96
law 1895
subst 1889 96 1240 1894 1896
+ 0 1722
+ 1240 0
+ 1890 8
= 0 1900
= 1900 0
+ 1722 0
+ 20 207
+ 1904 8
= 1905 0
+ 8 1030
spec 35 111 1727
+ 20 1694
= 1909 28
spec 904 0 905
refl 1805
law 1912
subst 1910 112 1030 1911 1913
+ 1904 0
+ 20 265
= 1915 1916
spec 1761 111 1762
spec 1917 0 1918
subst 1906 1805 1907 1914 1919
subst 1906 1907 1898 1908 1920
= 1900 16
spec 904 8 905
refl 1899
law 1924
subst 1922 1240 1722 1923 1925
subst 1902 1903 1898 1921 1926
subst 1901 1899 1898 1927 1925
+ 111 16
+ 207 1099
= 1930 0
+ 8 1890
= 1932 11
refl 1773
law 1934
subst 1933 1240 1722 1923 1935
spec 1007 0 1008
spec 1254 8 1937
subst 1931 1773 1898 1936 1938
= 1886 265
refl 1804
law 1941
subst 1940 11 16 1499 1942
subst 1887 1929 1898 1939 1943
subst 1887 1898 1899 1928 1944
subst 1888 1240 96 1897 1945
subst 1887 97 20 1710 1946
mp 1884 1885 1947
intro 1948
mp 1883 242 1949
intro 1950
gen 1951
mp 100 242 1952
intro 1953
dne 1954
mp 1879 242 1955
intro 1956
gen 1957
mp 100 242 1958
intro 1959
dne 1960
intro 1961
intro 1962
gen 1963
gen 1964
gen 1965
mp 110 1875 1966
intro 1967
= 1084 0
spec 90 1 242
= 1325 0
subst 1971 8 0 242 1486
mp 1969 1970 1972
intro 1973
intro 1974
gen 1975
gen 1976
mp 95 1968 1977
intro 1978
spec 84 0 242
mp 6 1980 1066
intro 1981
gen 1982
mp 87 1979 1983
intro 1984
* 188 8
= 1986 0
* 0 21
* 8 188
= 1989 0
* 0 20
+ 1991 64
* 8 96
* 8 20
+ 1993 1994
= 1995 0
+ 70 64
+ 863 1994
= 1998 865
spec 66 0 242
spec 65 8 2000
refl 1997
law 2002
subst 1999 64 59 2001 2003
+ 0 1994
= 1995 2005
spec 65 20 2000
refl 1992
law 2008
subst 2006 1991 70 2007 2009
subst 1996 1997 77 2004 2010
* 8 97
+ 1993 59
= 2012 2013
spec 74 0 242
spec 73 20 2015
spec 2014 8 2016
subst 1990 1992 77 2011 2017
* 188 0
* 0 188
= 2019 2020
spec 66 21 242
spec 2021 0 2022
subst 1987 1988 77 2018 2023
gen 2024
gen 2025
gen 2026
mp 81 1985 2027
intro 2028
* 20 1466
* 20 147
+ 69 2031
= 2030 2032
imp 72 2033
all 2034
* 8 2
* 8 1
+ 59 2037
= 2036 2038
ind 72
* 20 1084
= 2041 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 2045 2046
* 20 1
= 0 2048
mul0 8
law 2050
refl 2037
law 2052
subst 2049 2037 1 2051 2053
refl 2044
law 2055
subst 2047 1 2037 2054 2056
= 0 2045
add0 59
law 2059
subst 2058 2044 59 2060 2056
subst 2043 2044 2038 2057 2061
= 2041 70
refl 2036
law 2064
subst 2063 2 0 446 2065
subst 2042 59 2038 2062 2066
mp 2039 2040 2067
* 96 1480
= 2069 0
* 20 12
s 21
* 96 2072
= 2073 0
+ 68 20
* 96 21
+ 2076 96
= 2077 0
+ 71 20
* 96 20
+ 2080 863
+ 2081 96
= 2082 0
+ 70 20
+ 69 2084
+ 863 96
+ 2080 2086
+ 2080 0
= 2087 2088
* 96 9
= 0 2090
mulS 20 0
law 2092
refl 2031
law 2094
subst 2091 2031 2084 2093 2095
refl 2085
law 2097
subst 2089 2084 2031 2096 2098
+ 2081 0
+ 2080 865
= 2100 2101
* 111 96
+ 2103 8
+ 2104 0
+ 2103 11
= 2105 2106
all 2107
spec 26 69 242
spec 2108 70 2109
spec 2102 20 2110
subst 2083 2085 2032 2099 2111
= 2077 1105
refl 2075
law 2114
subst 2113 68 71 242 2115
subst 2078 2079 2032 2112 2116
mulS 20 11
law 2118
subst 2074 2075 2032 2117 2119
* 96 0
= 2069 2121
addS 8 0
law 2123
refl 2030
law 2125
subst 2122 1466 12 2124 2126
subst 2070 2071 2032 2120 2127
intro 2128
gen 2129
mp 2035 2068 2130
gen 2131
gen 2132
mp 75 2029 2133
intro 2134
* 8 147
* 147 8
= 2136 2137
imp 65 2138
all 2139
* 0 1
= 2141 51
ind 65
= 2037 0
= 0 515
spec 52 0 242
refl 51
law 2147
subst 2145 51 1 2146 2148
mul0 0
law 2150
subst 2144 1 51 2149 2151
mp 2142 2143 2152
* 20 9
= 2154 0
+ 59 8
+ 69 20
= 2157 0
+ 64 8
* 9 20
= 0 2160
spec 62 0 242
spec 61 8 2162
refl 2137
law 2164
subst 2161 2137 2159 2163 2165
= 2157 45
refl 2156
law 2168
subst 2167 59 64 242 2169
subst 2158 2159 2137 2166 2170
mulS 8 0
law 2172
subst 2155 2156 2137 2171 2173
intro 2174
gen 2175
mp 2140 2153 2176
gen 2177
mp 67 2135 2178
intro 2179
* 9 147
+ 2136 147
= 2181 2182
imp 61 2183
all 2184
* 147 1
+ 2141 1
= 2186 2187
ind 61
* 9 1
= 2190 0
+ 2037 1
= 0 2192
add0 2141
law 2194
refl 2187
law 2196
subst 2193 2187 2141 2195 2197
= 0 2037
refl 2141
law 2200
subst 2199 2141 1 2151 2201
subst 518 2141 2187 2198 2202
mul0 147
law 2204
subst 2191 1 2187 2203 2205
mp 2188 2189 2206
* 130 9
= 2208 0
+ 58 9
* 130 8
+ 2211 130
= 2212 0
+ 60 9
+ 69 8
+ 2215 130
= 2216 0
+ 60 8
s 2218
+ 2215 20
s 2220
= 2221 0
+ 2156 0
s 2223
+ 2157 8
s 2225
= 2226 0
+ 2156 147
+ 2157 9
= 2229 1468
= 0 2154
refl 2136
law 2232
subst 2231 2136 2156 2173 2233
refl 2228
law 2235
subst 2230 2156 2136 2234 2236
= 0 2229
addS 2156 0
law 2239
subst 2238 2228 2224 2240 2236
subst 2227 2228 2182 2237 2241
= 2221 147
+ 2215 0
+ 2046 8
= 2244 2245
+ 2080 8
+ 2247 0
+ 2088 8
= 2248 2249
all 2250
spec 32 59 242
spec 2251 0 2252
spec 2246 8 2253
refl 2219
law 2255
subst 2243 2218 2223 2254 2256
subst 2222 2224 2182 2242 2257
addS 60 8
law 2259
subst 2217 2219 2182 2258 2260
= 2212 1472
refl 2210
law 2263
subst 2262 58 60 242 2264
subst 2213 2214 2182 2261 2265
mulS 9 0
law 2267
subst 2209 2210 2182 2266 2268
intro 2269
gen 2270
mp 2185 2207 2271
gen 2272
mp 63 2180 2273
intro 2274
* 54 147
= 2276 147
imp 56 2277
all 2278
* 54 1
= 2280 1
ind 56
mul0 54
law 2283
mp 2281 2282 2284
* 54 9
= 2286 0
= 594 0
s 363
s 428
= 2290 0
s 55
s 427
= 2293 147
refl 2292
law 2295
subst 2294 55 0 242 2296
= 2290 147
add0 55
law 2299
refl 2289
law 2301
subst 2298 363 55 2300 2302
subst 2291 2292 147 2297 2303
addS 55 1
law 2305
subst 2288 2289 147 2304 2306
mulS 54 0
law 2308
subst 2287 360 147 2307 2309
intro 2310
gen 2311
mp 2279 2285 2312
mp 57 2275 2313
intro 2314
* 1 147
= 2316 1
imp 52 2317
all 2318
* 1 1
= 2320 1
ind 52
mul0 1
law 2323
mp 2321 2322 2324
* 1 9
= 2326 0
= 702 0
add0 51
law 2329
subst 2328 51 1 242 2330
mulS 1 0
law 2332
subst 2327 456 1 2331 2333
intro 2334
gen 2335
mp 2319 2325 2336
mp 53 2315 2337
intro 2338
= 97 28
= 96 20
imp 2340 2341
= 112 11
= 111 8
imp 2343 2344
all 2345
spec 43 20 242
spec 2346 8 2347
spec 2342 0 2348
= 119 0
= 1582 0
spec 17 8 1081
subst 2351 16 11 2352 242
subst 2350 45 11 2353 1625
mp 39 2349 2354
intro 2355
gen 2356
gen 2357
gen 2358
mp 50 2339 2359
intro 2360
+ 20 147
= 2362 1466
imp 2363 40
imp 41 2364
all 2365
= 1084 2
imp 2367 88
ind 41
subst 1971 2 0 446 242
subst 187 1084 0 2370 1489
intro 2371
mp 2368 2369 2372
= 1577 12
inj 28 11
law 2375
+ 96 9
= 2377 0
subst 2378 1466 12 2124 242
= 0 2377
addS 20 0
law 2381
refl 2362
law 2383
subst 2380 2362 1577 2382 2384
subst 1580 2362 12 2379 2385
mp 2374 2376 2386
mp 39 242 2387
intro 2388
intro 2389
gen 2390
mp 2366 2373 2391
gen 2392
gen 2393
mp 44 2361 2394
intro 2395
+ 96 21
= 2397 0
+ 188 8
= 2399 0
+ 1099 0
+ 1100 0
+ 20 97
= 2402 2403
spec 1761 20 1762
spec 2404 0 2405
= 2399 16
spec 1593 8 1594
refl 22
law 2409
subst 2407 21 1099 2408 2410
subst 2400 2401 34 2406 2411
= 0 2399
+ 96 28
= 746 2414
= 1899 1804
all 2416
spec 26 20 242
spec 2417 8 2418
spec 2415 0 2419
subst 2413 22 23 2420 2410
subst 2398 22 34 2412 2421
gen 2422
gen 2423
gen 2424
mp 38 2396 2425
intro 2426
+ 20 16
+ 119 20
= 0 2429
spec 2417 0 2418
spec 1760 8 2431
refl 29
law 2433
subst 2430 29 2428 2432 2434
= 2397 97
refl 23
law 2437
subst 2436 11 16 1499 2438
subst 2398 2428 29 2435 2439
subst 2400 23 29 2440 2420
gen 2441
gen 2442
gen 2443
mp 33 2427 2444
intro 2445
+ 21 147
+ 20 1466
= 2447 2448
imp 24 2449
all 2450
+ 11 1
+ 8 2
= 2452 2453
ind 24
+ 21 1
= 2456 0
= 21 28
= 0 1084
refl 2
law 2460
subst 2459 2 0 446 2461
refl 11
law 2463
subst 2458 0 2 2462 2464
add0 11
law 2466
subst 2457 11 2453 2465 2467
mp 2454 2455 2468
+ 188 9
= 2470 0
s 22
s 2399
= 2473 0
s 23
s 2397
= 2476 0
+ 20 12
+ 96 2072
= 2479 97
= 0 1480
subst 2481 1466 12 2124 1546
refl 2478
law 2483
subst 2480 12 1466 2482 2484
= 0 2479
addS 20 11
law 2487
subst 2486 2478 2475 2488 2484
subst 2477 2478 2448 2485 2489
= 2473 147
refl 2472
law 2492
subst 2491 22 23 242 2493
subst 2474 2475 2448 2490 2494
addS 21 0
law 2496
subst 2471 2472 2448 2495 2497
intro 2498
gen 2499
mp 2451 2469 2500
gen 2501
gen 2502
mp 27 2446 2503
intro 2504
+ 147 8
= 1466 2506
imp 17 2507
all 2508
= 2 5
ind 17
= 0 299
refl 5
law 2513
subst 2512 5 0 1066 2514
subst 1969 0 5 2515 446
mp 2510 2511 2516
= 2072 0
s 16
+ 9 20
= 0 2520
spec 14 0 242
spec 13 8 2522
refl 2506
law 2524
subst 2521 2506 2519 2523 2525
= 2072 147
refl 12
law 2528
subst 2527 11 16 242 2529
subst 2518 2519 2506 2526 2530
subst 1481 12 2506 2531 2124
intro 2532
gen 2533
mp 2509 2517 2534
gen 2535
mp 19 2505 2536
intro 2537
+ 9 147
s 1466
= 2539 2540
imp 13 2541
all 2542
+ 147 1
= 2544 1083
ind 13
+ 9 1
= 2547 0
subst 1435 0 2 2462 815
add0 147
law 2550
subst 2548 147 1083 2549 2551
mp 2545 2546 2552
+ 130 9
= 2554 0
s 10
s 1482
= 2557 0
s 12
s 2072
= 2560 147
refl 2559
law 2562
subst 2561 12 1466 2482 2563
= 2557 147
refl 2556
law 2566
subst 2565 10 12 242 2567
subst 2558 2559 2540 2564 2568
addS 9 0
law 2570
subst 2555 2556 2540 2569 2571
intro 2572
gen 2573
mp 2543 2553 2574
gen 2575
mp 15 2538 2576
intro 2577
+ 1 147
= 2579 147
imp 6 2580
all 2581
ind 6
add0 1
law 2584
mp 459 2583 2585
+ 1 9
= 2587 0
= 300 147
refl 351
law 2590
subst 2589 5 0 242 2591
addS 1 0
law 2593
subst 2588 351 147 2592 2594
intro 2595
gen 2596
mp 2582 2586 2597
mp 7 2578 2598
intro 2599
gen 446
mp 4 2600 2601"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 8
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 8 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n1 = 0) → (((n4 = n0) → ((n5 = n3) → False)) → False)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n1) → False)) → False) → (((n4 = n1) → ((n5 = n2) → False)) → False)) → False)) → False) → ((((n1 = 0) → (((n4 = n0) → ((n5 = n3) → False)) → False)) → ((((n1 = 0) → False) → (((n4 = n1) → ((n5 = n2) → False)) → False)) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((n1 = 0) → ((n4 = n0) ∧ (n5 = n3))) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n1)) → ((n4 = n1) ∧ (n5 = n2)))) → (((n1 = 0) → ((n4 = n0) ∧ (n5 = n3))) ∧ (((n1 = 0) → False) → ((n4 = n1) ∧ (n5 = n2))))))))))) :=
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
