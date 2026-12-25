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
s 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n1
* 13 3
= 14 7
imp 15 9
all 16
imp 17 9
= 3 1
imp 19 9
= 3 7
imp 20 21
imp 18 22
all 23
imp 24 9
imp 12 25
imp 26 9"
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
* 286 1
* 286 5
+ 466 51
= 465 467
imp 468 83
all 469
all 470
imp 470 83
imp 472 83
all 473
s 286
s 475
s 476
= 287 477
imp 478 83
all 479
imp 480 83
= 59 477
imp 482 83
all 483
imp 484 83
= 1 477
imp 297 486
imp 485 487
all 488
imp 489 83
imp 481 490
imp 491 83
hyp
intro 493
= 8 286
imp 495 83
all 496
imp 497 83
imp 485 83
imp 498 499
imp 291 500
all 501
s 477
+ 503 1
* 475 475
= 504 505
imp 506 83
all 507
imp 508 83
= 504 230
imp 510 83
all 511
imp 512 83
imp 189 499
imp 291 514
all 515
imp 516 492
imp 513 517
imp 481 518
spec 463 477 493
spec 519 286 520
+ 286 475
= 522 477
spec 479 475 493
= 522 1
+ 51 51
+ 51 526
+ 51 527
+ 51 528
= 477 1
+ 528 51
= 531 1
+ 527 51
+ 51 533
= 534 207
= 533 1
+ 526 51
+ 51 537
= 538 207
+ 526 1
+ 51 207
= 540 541
+ 51 5
+ 543 1
+ 51 8
= 544 545
all 546
spec 23 51 493
spec 547 51 548
spec 542 51 549
refl 538
law 551
subst 539 537 527 550 552
+ 527 1
+ 51 540
= 554 555
spec 547 526 548
spec 556 51 557
subst 536 538 528 553 558
refl 534
law 560
subst 535 533 528 559 561
+ 528 1
+ 51 554
= 563 564
spec 547 527 548
spec 565 51 566
subst 532 534 529 562 567
s 528
= 1 531
+ 528 0
s 571
= 572 178
add0 528
law 574
refl 572
law 576
subst 573 571 528 575 577
addS 528 0
law 579
subst 532 572 569 578 580
refl 531
law 582
subst 570 531 569 581 583
= 477 178
= 476 1
s 527
= 1 533
+ 527 0
s 589
= 590 178
add0 527
law 592
refl 590
law 594
subst 591 589 527 593 595
addS 527 0
law 597
subst 536 590 587 596 598
refl 533
law 600
subst 588 533 587 599 601
= 476 178
= 475 1
s 526
= 1 537
= 537 1
+ 526 0
s 608
= 609 178
add0 526
law 611
refl 609
law 613
subst 610 608 526 612 614
addS 526 0
law 616
subst 607 609 605 615 617
refl 537
law 619
subst 606 537 605 618 620
= 475 178
= 1 526
= 526 1
+ 51 0
s 625
= 626 178
add0 51
law 628
refl 626
law 630
subst 627 625 51 629 631
addS 51 0
law 633
subst 624 626 286 632 634
refl 526
law 636
subst 623 526 286 635 637
refl 475
law 639
subst 622 286 526 638 640
subst 604 605 537 621 641
subst 604 537 527 550 642
refl 476
law 644
subst 603 475 527 643 645
subst 586 587 533 602 646
subst 586 533 528 559 647
refl 477
law 649
subst 585 476 528 648 650
subst 530 569 531 584 651
subst 530 531 529 568 652
subst 486 477 529 653 650
+ 526 527
spec 542 527 549
+ 526 475
= 657 540
refl 657
law 659
subst 658 475 527 643 660
+ 1 475
= 522 662
refl 522
law 664
subst 663 286 526 638 665
subst 525 657 655 661 666
subst 525 655 529 656 667
subst 525 529 477 654 668
mp 523 524 669
intro 670
mp 481 521 671
+ 503 475
= 673 505
spec 507 475 493
= 673 1
+ 51 529
+ 51 677
+ 51 678
+ 51 679
= 1 505
= 505 1
* 527 527
= 683 1
+ 527 677
= 685 1
+ 526 677
+ 51 687
= 688 207
spec 542 677 549
refl 688
law 691
subst 689 687 679 690 692
spec 556 677 557
subst 686 688 680 693 694
* 51 527
* 526 527
+ 696 697
= 698 1
+ 527 697
= 700 554
= 697 1
+ 527 527
= 703 1
+ 51 655
= 705 207
refl 705
law 707
subst 706 655 529 656 708
spec 556 527 557
subst 704 705 677 709 710
+ 696 696
= 712 1
+ 527 696
= 714 554
= 696 1
* 51 526
+ 208 717
= 718 1
+ 51 717
= 720 207
= 717 1
+ 208 208
= 723 1
+ 51 208
= 725 207
spec 56 51 493
refl 725
law 728
subst 726 208 51 727 729
+ 1 208
= 723 731
refl 723
law 733
subst 732 208 51 727 734
subst 724 725 526 730 735
* 51 207
+ 208 55
= 737 738
* 51 8
* 51 5
+ 741 55
= 740 742
all 743
spec 74 51 493
spec 744 51 745
spec 739 51 746
subst 722 723 526 736 747
refl 720
law 749
subst 721 717 526 748 750
+ 1 717
= 718 752
refl 718
law 754
subst 753 208 51 727 755
subst 719 720 527 751 756
spec 739 526 746
subst 716 718 527 757 758
refl 714
law 760
subst 715 696 527 759 761
+ 1 696
= 712 763
refl 712
law 765
subst 764 696 527 759 766
subst 713 714 703 762 767
* 526 1
+ 55 55
= 769 770
* 543 1
+ 55 59
= 772 773
all 774
spec 80 51 493
spec 775 51 776
spec 771 527 777
subst 702 712 703 768 778
subst 702 703 677 711 779
refl 700
law 781
subst 701 697 677 780 782
+ 1 697
= 698 784
refl 698
law 786
subst 785 696 527 759 787
subst 699 700 685 783 788
* 527 1
+ 55 769
= 790 791
spec 775 526 776
spec 792 527 793
subst 684 698 685 789 794
subst 684 685 680 695 795
* 527 475
= 797 790
refl 797
law 799
subst 798 475 527 643 800
* 1 475
= 505 802
refl 505
law 804
subst 803 475 527 643 805
subst 682 797 683 801 806
subst 682 683 680 796 807
subst 681 505 680 808 805
+ 677 527
= 810 1
+ 529 527
+ 51 812
= 813 207
= 812 1
+ 528 527
+ 51 816
= 817 207
= 816 1
+ 51 703
= 820 207
refl 820
law 822
subst 821 703 677 711 823
spec 565 527 566
subst 819 820 678 824 825
refl 817
law 827
subst 818 816 678 826 828
+ 529 1
+ 51 563
= 830 831
spec 547 528 548
spec 832 527 833
subst 815 817 679 829 834
refl 813
law 836
subst 814 812 679 835 837
+ 677 1
+ 51 830
= 839 840
spec 547 529 548
spec 841 527 842
subst 811 813 680 838 843
+ 677 475
= 845 839
refl 845
law 847
subst 846 475 527 643 848
= 673 662
= 503 1
+ 529 51
= 852 1
+ 51 531
= 854 207
refl 854
law 856
subst 855 531 529 568 857
spec 832 51 833
subst 853 854 677 858 859
s 529
= 1 852
+ 529 0
s 863
= 864 178
add0 529
law 866
refl 864
law 868
subst 865 863 529 867 869
addS 529 0
law 871
subst 853 864 861 870 872
refl 852
law 874
subst 862 852 861 873 875
= 503 178
refl 503
law 878
subst 877 477 529 653 879
subst 851 861 852 876 880
subst 851 852 677 860 881
refl 673
law 883
subst 850 503 677 882 884
subst 676 845 810 849 885
subst 676 810 680 844 886
subst 676 680 505 809 887
mp 674 675 888
intro 889
mp 509 672 890
= 1 286
= 465 477
imp 893 83
all 894
imp 895 83
= 465 5
imp 897 83
all 898
imp 899 83
imp 900 83
* 286 286
+ 902 51
= 903 1
+ 1 51
= 903 905
= 902 1
* 526 526
= 908 1
+ 526 526
spec 542 526 549
+ 717 717
= 912 1
+ 526 717
= 914 540
refl 914
law 916
subst 915 717 526 748 917
= 912 752
refl 912
law 920
subst 919 717 526 748 921
subst 913 914 910 918 922
spec 771 526 777
subst 909 912 910 923 924
subst 909 910 528 911 925
* 526 286
= 927 769
refl 927
law 929
subst 928 286 526 638 930
* 1 286
= 902 932
refl 902
law 934
subst 933 286 526 638 935
subst 907 927 908 931 936
subst 907 908 528 926 937
refl 903
law 939
subst 906 902 528 938 940
subst 904 531 529 568 941
subst 904 529 477 654 942
spec 473 286 493
subst 901 903 477 943 944
subst 485 1 286 493 493
mp 896 945 946
intro 947
spec 199 1 493
spec 198 286 949
mp 498 950 493
mp 291 951 493
mp 892 948 952
intro 953
intro 954
intro 955
gen 956
mp 502 891 957
mp 492 494 958
intro 959
* 286 17
+ 961 51
= 465 962
imp 963 83
spec 470 5 493
spec 964 1 965
mp 468 966 493
mp 83 493 967
intro 968
gen 969
mp 470 493 970
intro 971
dne 972
intro 973
gen 974
mp 474 960 975
intro 976
imp 189 83
s 962
+ 979 1
= 980 962
imp 981 83
all 982
imp 983 83
spec 166 467 493
+ 962 1
= 986 962
imp 987 83
all 988
imp 989 83
* 286 106
+ 991 51
s 992
+ 993 1
= 994 992
imp 995 83
all 996
imp 997 83
+ 992 1
= 999 5
imp 1000 83
all 1001
imp 1002 83
= 994 5
imp 1004 83
all 1005
imp 1006 83
imp 1003 1007
imp 998 1008
* 286 121
+ 1010 51
s 1011
+ 1012 1
= 1013 17
imp 1014 83
all 1015
imp 1016 83
= 1013 5
imp 1018 83
all 1019
imp 1020 83
imp 102 1021
imp 1017 1022
all 1023
s 467
spec 119 1025 493
spec 1024 467 1026
spec 1009 467 1027
* 286 153
+ 1029 1
= 1030 962
imp 1031 83
all 1032
imp 1033 83
= 980 1029
imp 1035 83
all 1036
imp 1037 83
* 286 256
= 994 1039
imp 1040 83
all 1041
imp 1042 83
+ 1039 1
= 1044 5
imp 1045 83
all 1046
imp 1047 83
imp 1048 1007
imp 1043 1049
* 286 6
spec 1024 1051 1026
spec 1050 467 1052
= 1025 1051
= 979 1
imp 1055 1007
spec 104 1025 493
spec 1056 1051 1057
+ 5 5
+ 51 1059
+ 51 1060
= 1 1029
= 1029 1
* 526 543
+ 51 17
* 526 1065
= 1066 1
+ 543 543
+ 1065 1065
= 1069 1
+ 5 543
+ 51 1071
+ 17 1065
+ 51 1073
= 1074 207
+ 17 207
+ 51 25
= 1076 1077
+ 106 8
+ 5 107
= 1079 1080
all 1081
spec 34 5 493
spec 1082 51 1083
spec 1078 5 1084
refl 1072
law 1086
subst 1075 1071 1060 1085 1087
+ 1065 1
= 1089 1077
spec 547 5 548
spec 1090 543 1091
subst 1070 1072 1061 1088 1092
* 51 543
+ 1094 1094
* 51 1065
+ 1096 1096
= 1097 1
+ 543 1094
+ 1065 1096
= 1100 1089
= 1096 1
+ 208 741
* 51 17
+ 208 1104
= 1105 1
+ 51 741
+ 51 1104
= 1108 207
spec 56 5 493
refl 1107
law 1111
subst 1109 741 5 1110 1112
+ 1 1104
= 1105 1114
refl 1103
law 1116
subst 1115 208 51 727 1117
subst 1106 1107 543 1113 1118
spec 739 5 746
subst 1102 1103 543 1119 1120
refl 1099
law 1122
subst 1101 1094 543 1121 1123
+ 1 1096
= 1097 1125
refl 1095
law 1127
subst 1126 1094 543 1121 1128
subst 1098 1099 1068 1124 1129
spec 771 543 777
subst 1067 1095 1068 1130 1131
subst 1067 1068 1061 1093 1132
* 526 6
* 526 153
= 1135 769
= 153 1
+ 5 51
= 25 42
spec 15 5 493
spec 1139 51 1140
+ 17 51
= 1 1142
= 1142 1
+ 5 0
s 1145
+ 17 0
s 1147
= 1148 178
add0 5
law 1150
refl 1146
law 1152
subst 1149 1145 5 1151 1153
addS 5 0
law 1155
subst 1144 1146 6 1154 1156
refl 1138
law 1158
subst 1143 1138 6 1157 1159
subst 1137 1138 543 1141 1160
refl 1134
law 1162
subst 1136 6 543 1161 1163
* 1 153
= 1029 1165
refl 1051
law 1167
subst 1166 286 526 638 1168
subst 1063 1134 1064 1164 1169
subst 1063 1064 1061 1133 1170
subst 1062 1051 1061 1171 1168
+ 1060 51
+ 17 17
+ 51 1174
+ 1175 51
= 1176 1
+ 1059 51
+ 51 1178
+ 1174 51
+ 51 1180
= 1181 207
= 1180 1
+ 5 1138
+ 17 1142
= 1185 25
refl 1184
law 1187
subst 1186 1138 543 1141 1188
+ 1174 1
+ 17 25
= 1190 1191
+ 129 1
= 1193 1079
all 1194
spec 23 5 493
spec 1195 5 1196
spec 1192 51 1197
subst 1183 1184 1071 1189 1198
subst 1183 1071 1060 1085 1199
refl 1179
law 1201
subst 1182 1178 1060 1200 1202
+ 1175 1
+ 51 1190
= 1204 1205
spec 547 1059 548
spec 1206 51 1207
subst 1177 1179 1061 1203 1208
s 1060
= 1 1176
+ 1060 0
s 1212
+ 1175 0
s 1214
= 1215 178
add0 1060
law 1217
refl 1213
law 1219
subst 1216 1212 1060 1218 1220
addS 1060 0
law 1222
subst 1177 1213 1210 1221 1223
refl 1173
law 1225
subst 1211 1173 1210 1224 1226
= 979 178
= 962 1
= 962 905
= 961 1
* 526 5
* 526 17
= 1233 1
+ 741 741
+ 1104 1104
= 1236 1
+ 5 741
+ 17 1104
= 1239 25
refl 1238
law 1241
subst 1240 741 5 1110 1242
= 1236 1114
refl 1235
law 1245
subst 1244 741 5 1110 1246
subst 1237 1238 1059 1243 1247
spec 771 5 777
subst 1234 1235 1059 1248 1249
* 1 17
= 961 1251
refl 466
law 1253
subst 1252 286 526 638 1254
subst 1231 1232 1059 1250 1255
refl 467
law 1257
subst 1230 466 1059 1256 1258
subst 1229 1178 1060 1200 1259
refl 1025
law 1261
subst 1228 467 1060 1260 1262
subst 1055 1210 1173 1227 1263
subst 1055 1173 1061 1209 1264
subst 1055 1061 1051 1172 1265
mp 1054 1058 1266
mp 1038 1053 1267
+ 466 1
= 1269 962
imp 1270 83
all 1271
imp 1272 83
= 1030 466
imp 1274 83
all 1275
imp 1276 83
= 1044 961
imp 1278 83
all 1279
imp 1280 83
+ 961 1
= 1282 5
imp 1283 83
all 1284
imp 1285 83
imp 1286 1048
imp 1281 1287
* 286 320
+ 1289 1
= 1290 17
imp 1291 83
all 1292
imp 1293 83
= 1290 5
imp 1295 83
all 1296
imp 1297 83
imp 102 1298
imp 1294 1299
all 1300
spec 119 1051 493
spec 1301 465 1302
spec 1288 467 1303
= 287 286
imp 1305 83
all 1306
imp 1307 83
= 418 5
imp 1309 83
all 1310
imp 1311 83
= 1044 466
imp 1313 83
all 1314
imp 1315 83
imp 1312 1316
imp 1308 1317
= 1282 466
imp 1319 83
all 1320
imp 1321 83
imp 102 1322
imp 1308 1323
all 1324
= 287 106
imp 1326 83
all 1327
imp 1328 83
= 1282 142
imp 1330 83
all 1331
imp 1332 83
imp 102 1333
imp 1329 1334
all 1335
all 1336
spec 151 286 493
spec 1337 286 1338
spec 1325 6 1339
spec 1318 1 1340
spec 86 286 493
mp 1308 1341 1342
spec 221 1 493
spec 220 5 1344
mp 978 1345 493
mp 171 1343 1346
mp 1277 1304 1347
= 466 1
imp 1349 1286
spec 104 465 493
spec 1350 467 1351
mp 468 1352 493
mp 1273 1348 1353
mp 1034 1268 1354
mp 984 1028 1355
spec 86 467 493
mp 990 1356 1357
mp 984 985 1358
mp 83 493 1359
intro 1360
s 961
+ 1362 1
= 1363 961
imp 1364 83
all 1365
imp 1366 83
spec 166 466 493
= 1282 961
imp 1369 83
all 1370
imp 1371 83
s 991
+ 1373 1
= 1374 991
imp 1375 83
all 1376
imp 1377 83
+ 991 1
= 1379 5
imp 1380 83
all 1381
imp 1382 83
= 1374 5
imp 1384 83
all 1385
imp 1386 83
imp 1383 1387
imp 1378 1388
s 1010
+ 1390 1
= 1391 17
imp 1392 83
all 1393
imp 1394 83
= 1391 5
imp 1396 83
all 1397
imp 1398 83
imp 102 1399
imp 1395 1400
all 1401
s 466
spec 119 1403 493
spec 1402 466 1404
spec 1389 466 1405
= 1269 961
imp 1407 83
all 1408
imp 1409 83
= 1363 466
imp 1411 83
all 1412
imp 1413 83
= 1374 961
imp 1415 83
all 1416
imp 1417 83
imp 1286 1387
imp 1418 1419
spec 1402 465 1404
spec 1420 466 1421
= 1403 465
= 1362 1
imp 1424 1387
spec 104 1403 493
spec 1425 465 1426
= 1 466
refl 465
law 1429
subst 1428 465 467 493 1430
= 1 962
subst 1432 467 1060 1260 1258
s 1059
= 1 1180
+ 1059 0
s 1436
+ 1174 0
s 1438
= 1439 178
add0 1059
law 1441
refl 1437
law 1443
subst 1440 1436 1059 1442 1444
addS 1059 0
law 1446
subst 1183 1437 1434 1445 1447
refl 1178
law 1449
subst 1435 1178 1434 1448 1450
= 1362 178
refl 1403
law 1453
subst 1452 466 1059 1256 1454
subst 1424 1434 1178 1451 1455
subst 1424 1178 1060 1200 1456
subst 1424 1060 467 1433 1457
subst 1424 467 465 1431 1458
mp 1423 1427 1459
mp 1414 1422 1460
spec 1325 1 1339
spec 1324 5 1462
mp 1308 1463 1342
mp 189 1464 493
mp 1410 1461 1465
mp 1367 1406 1466
spec 86 466 493
mp 1372 1467 1468
mp 1367 1368 1469
mp 83 493 1470
intro 1471
mp 978 1361 1472
intro 1473
dne 1474
intro 1475
gen 1476
gen 1477
mp 471 977 1478
intro 1479
= 236 121
imp 1481 83
all 1482
imp 1483 83
= 321 230
imp 1485 83
all 1486
imp 1487 83
imp 1488 83
imp 1484 1489
imp 1490 83
imp 1491 102
all 1492
imp 1493 449
imp 291 1494
all 1495
imp 1496 83
imp 314 1497
imp 1498 83
imp 459 1499
imp 1499 459
imp 1501 83
imp 1500 1502
spec 443 5 493
mp 1501 493 493
intro 1505
intro 1506
mp 1503 1504 1507
intro 1508
dne 1509
mp 314 493 493
= 8 106
imp 1512 83
all 1513
imp 1514 83
= 59 121
imp 1516 83
all 1517
imp 1518 83
imp 1519 83
imp 1515 1520
imp 291 1521
spec 1522 1 493
mp 291 1523 493
imp 1312 83
imp 1525 1515
spec 225 5 493
spec 1526 1 1527
imp 1491 83
all 1529
spec 278 17 493
= 321 121
imp 1532 83
all 1533
imp 1534 83
spec 166 106 493
* 256 256
+ 1537 1
= 1538 121
imp 1539 83
all 1540
imp 1541 83
= 321 1537
imp 1543 83
all 1544
imp 1545 83
v n5
s 1547
+ 1548 1
* 320 320
= 1549 1550
imp 1551 83
all 1552
imp 1553 83
+ 1550 1
= 1555 5
imp 1556 83
all 1557
imp 1558 83
= 1549 5
imp 1560 83
all 1561
imp 1562 83
imp 1559 1563
imp 1554 1564
v n6
s 1566
+ 1567 1
= 1568 17
imp 1569 83
all 1570
imp 1571 83
= 1568 5
imp 1573 83
all 1574
imp 1575 83
imp 102 1576
imp 1572 1577
all 1578
* 153 153
spec 119 256 493
spec 1579 1580 1581
spec 1565 106 1582
mp 1546 1583 493
= 1538 227
imp 1585 83
all 1586
imp 1587 83
= 1555 408
imp 1589 83
all 1590
imp 1591 83
= 409 5
imp 1593 83
all 1594
imp 1595 83
imp 1596 1559
imp 1592 1597
* 1548 1548
+ 1599 1
= 1600 17
imp 1601 83
all 1602
imp 1603 83
= 1600 5
imp 1605 83
all 1606
imp 1607 83
imp 102 1608
imp 1604 1609
all 1610
* 1 1
spec 119 1580 493
spec 1611 1612 1613
spec 1598 106 1614
= 321 17
imp 1616 83
all 1617
imp 1618 83
= 321 5
imp 1620 83
all 1621
imp 1622 83
= 1555 69
imp 1624 83
all 1625
imp 1626 83
imp 1623 1627
imp 1619 1628
= 1549 106
imp 1630 83
all 1631
imp 1632 83
* 1548 17
+ 1634 1
= 1635 142
imp 1636 83
all 1637
imp 1638 83
imp 102 1639
imp 1633 1640
all 1641
= 1568 106
imp 1643 83
all 1644
imp 1645 83
* 1567 17
+ 1647 1
= 1648 142
imp 1649 83
all 1650
imp 1651 83
imp 102 1652
imp 1646 1653
all 1654
all 1655
spec 151 153 493
spec 1656 1 1657
spec 1642 153 1658
spec 1629 1 1659
= 418 17
imp 1661 83
all 1662
imp 1663 83
imp 115 1623
imp 325 1665
= 1549 17
imp 1667 83
all 1668
imp 1669 83
imp 102 1563
imp 1670 1671
all 1672
spec 119 153 493
spec 1673 5 1674
spec 1666 1 1675
mp 1664 1676 493
= 236 1547
imp 1678 83
all 1679
imp 1680 83
= 1549 230
imp 1682 83
all 1683
imp 1684 83
imp 1685 83
imp 1681 1686
imp 1687 83
imp 1688 115
spec 1689 1 493
mp 1491 1690 493
mp 102 1677 1691
mp 1312 1660 1692
mp 1312 1693 1692
mp 1588 1615 1694
mp 1484 493 493
intro 1696
intro 1697
mp 1490 493 1698
intro 1699
dne 1700
mp 1484 1695 1701
mp 1542 1584 1702
mp 1535 1536 1703
mp 83 493 1704
intro 1705
gen 1706
mp 1530 1531 1707
intro 1708
dne 1709
intro 1710
mp 223 1528 1711
mp 189 1524 1712
mp 448 1713 493
intro 1714
intro 1715
intro 1716
gen 1717
mp 1496 1511 1718
intro 1719
mp 1499 1510 1720
intro 1721
intro 1722
intro 1723
gen 1724
gen 1725
mp 464 1480 1726
intro 1727
mp 291 493 493
intro 1729
intro 1730
mp 303 493 1731
intro 1732
dne 1733
mp 291 493 1734
imp 425 83
all 1736
spec 278 5 493
= 1 106
imp 297 1739
imp 1519 1740
all 1741
imp 1742 83
imp 1329 1743
imp 1744 83
= 154 106
imp 1746 83
all 1747
imp 1748 83
= 70 106
imp 1750 83
all 1751
imp 1752 83
* 106 1
= 1754 5
imp 1755 83
all 1756
imp 1757 83
imp 1312 305
imp 1329 1759
imp 1758 1760
spec 318 5 493
spec 1761 17 1762
mp 1753 1763 493
mp 314 1764 493
= 7 106
imp 1766 83
all 1767
imp 1768 83
= 418 153
imp 1770 83
all 1771
imp 1772 83
imp 171 1312
imp 1773 1774
imp 102 1623
imp 1619 1776
all 1777
spec 119 6 493
spec 1778 178 1779
spec 1775 17 1780
= 418 6
imp 1782 83
all 1783
imp 1784 83
imp 115 1785
spec 160 5 493
spec 1786 1 1787
imp 1491 115
spec 1789 1 493
mp 425 1790 493
mp 102 1788 1791
mp 158 1781 1792
= 7 121
imp 1794 83
all 1795
imp 1796 83
imp 1491 1797
spec 354 17 493
mp 1329 493 493
intro 1800
intro 1801
mp 1744 493 1802
intro 1803
dne 1804
mp 1329 1799 1805
spec 1798 1 1806
mp 425 1807 493
mp 1769 1793 1808
mp 1749 1765 1809
mp 1745 1810 493
mp 83 493 1811
intro 1812
gen 1813
mp 1737 1738 1814
intro 1815
dne 1816
intro 1817
intro 1818
intro 1819
gen 1820
mp 435 1735 1821
intro 1822
intro 1823
mp 439 493 1824
spec 406 1 493
mp 291 1826 493
mp 305 1827 493
imp 1688 102
all 1829
imp 1830 1520
imp 291 1831
spec 1832 1 493
= 51 1
imp 1834 83
imp 1835 291
imp 384 1836
spec 195 51 493
spec 1837 1 1838
= 0 1
imp 1840 83
imp 1841 384
imp 91 1842
spec 195 0 493
spec 1843 1 1844
spec 91 1 493
mp 91 1845 1846
= 17 0
imp 1848 83
spec 379 1 493
spec 378 17 1850
= 64 17
spec 446 5 493
* 5 17
= 1854 1
= 1 69
= 70 1251
spec 66 5 493
spec 1857 1 1858
refl 59
law 1860
subst 1856 59 64 1859 1861
subst 1855 59 17 493 1862
mp 1852 1853 1863
intro 1864
mp 448 1851 1865
= 0 17
= 207 106
imp 1868 83
all 1869
imp 1870 83
imp 384 1841
spec 174 0 493
spec 1872 17 1873
= 207 286
imp 1875 83
all 1876
imp 1877 83
imp 291 384
imp 1878 1879
imp 102 384
imp 329 1881
all 1882
spec 119 51 493
spec 1883 286 1884
spec 1880 17 1885
spec 96 51 493
mp 1878 1886 1887
mp 1329 1888 493
mp 1871 1874 1889
refl 17
law 1891
subst 1739 17 0 493 1892
mp 1867 1890 1893
intro 1894
mp 1849 1866 1895
refl 0
law 1897
subst 176 0 1 493 1898
mp 176 1896 1899
intro 1900
mp 1841 1847 1901
mp 384 1839 1902
= 5 17
= 17 1
imp 1905 83
imp 1312 1906
spec 174 5 493
spec 1907 17 1908
mp 1749 1909 493
= 70 17
refl 1
law 1912
subst 298 1 51 493 1913
spec 53 5 493
subst 1911 51 1 1914 1915
subst 1856 59 5 1916 1861
subst 1905 59 17 493 1917
mp 1904 1910 1918
intro 1919
refl 51
law 1921
subst 296 51 1 493 1922
mp 296 1920 1923
intro 1924
mp 1835 1903 1925
mp 291 1833 1926
= 409 121
imp 1928 83
all 1929
imp 1930 83
* 106 106
+ 1932 1
= 1933 1547
imp 1934 83
all 1935
imp 1936 83
imp 1937 1689
= 409 1566
imp 1939 83
all 1940
imp 1941 83
= 236 1566
imp 1943 83
all 1944
imp 1945 83
= 1568 230
imp 1947 83
all 1948
imp 1949 83
imp 1950 83
imp 1946 1951
imp 1952 83
imp 1953 102
imp 1942 1954
all 1955
spec 429 106 493
spec 1956 5 1957
spec 1938 1 1958
* 106 17
+ 1960 1
= 1961 121
imp 1962 83
all 1963
imp 1964 83
= 409 1960
imp 1966 83
all 1967
imp 1968 83
* 121 106
= 1933 1970
imp 1971 83
all 1972
imp 1973 83
+ 1970 1
= 1975 5
imp 1976 83
all 1977
imp 1978 83
= 1933 5
imp 1980 83
all 1981
imp 1982 83
imp 1979 1983
imp 1974 1984
* 121 121
+ 1986 1
= 1987 17
imp 1988 83
all 1989
imp 1990 83
= 1987 5
imp 1992 83
all 1993
imp 1994 83
imp 102 1995
imp 1991 1996
all 1997
spec 119 227 493
spec 1998 69 1999
spec 1985 106 2000
= 25 17
imp 2002 83
all 2003
imp 2004 83
= 25 106
imp 2006 83
all 2007
imp 2008 83
= 107 121
imp 2010 83
all 2011
imp 2012 83
* 121 5
= 1933 2014
imp 2015 83
all 2016
imp 2017 83
imp 115 2018
imp 2013 2019
= 122 1547
imp 2021 83
all 2022
imp 2023 83
* 1547 5
= 141 2025
imp 2026 83
all 2027
imp 2028 83
imp 102 2029
imp 2024 2030
all 2031
+ 1547 1
= 2033 106
imp 2034 83
all 2035
imp 2036 83
* 1547 17
+ 2038 1
= 2039 142
imp 2040 83
all 2041
imp 2042 83
imp 102 2043
imp 2037 2044
all 2045
all 2046
spec 151 5 493
spec 2047 17 2048
spec 2032 5 2049
spec 2020 5 2050
imp 111 83
= 122 5
imp 2053 83
all 2054
imp 2055 83
imp 2056 83
= 8 121
imp 2058 83
all 2059
imp 2060 83
imp 2057 2061
spec 191 17 493
spec 2062 5 2063
mp 2052 2064 493
mp 2009 2051 2065
spec 86 5 493
mp 2005 2066 2067
mp 1969 2001 2068
= 69 106
= 1960 1
imp 2071 1979
spec 104 69 493
spec 2072 106 2073
mp 2070 2074 493
mp 1965 2069 2075
mp 1931 1959 2076
mp 1491 2077 493
intro 2078
gen 2079
mp 1493 1927 2080
mp 448 2081 1865
mp 83 493 2082
intro 2083
all 1789
spec 1832 5 493
mp 314 2086 493
= 1933 121
imp 2088 83
all 2089
imp 2090 83
= 1987 1547
imp 2092 83
all 2093
imp 2094 83
imp 1688 2056
imp 2095 2096
spec 1956 17 1957
spec 2097 1 2098
= 1933 1960
imp 2100 83
all 2101
imp 2102 83
= 1987 1970
imp 2104 83
all 2105
imp 2106 83
imp 1979 1995
imp 2107 2108
* 1547 1547
+ 2110 1
= 2111 17
imp 2112 83
all 2113
imp 2114 83
= 2111 5
imp 2116 83
all 2117
imp 2118 83
imp 102 2119
imp 2115 2120
all 2121
spec 119 408 493
spec 2122 69 2123
spec 2109 106 2124
= 107 106
imp 2126 83
all 2127
imp 2128 83
= 122 121
imp 2130 83
all 2131
imp 2132 83
= 1987 2014
imp 2134 83
all 2135
imp 2136 83
imp 2056 2137
imp 2133 2138
= 2033 1547
imp 2140 83
all 2141
imp 2142 83
= 2039 2025
imp 2144 83
all 2145
imp 2146 83
imp 102 2147
imp 2143 2148
all 2149
+ 1566 1
= 2151 106
imp 2152 83
all 2153
imp 2154 83
* 1566 17
+ 2156 1
= 2157 142
imp 2158 83
all 2159
imp 2160 83
imp 102 2161
imp 2155 2162
all 2163
all 2164
spec 151 17 493
spec 2165 17 2166
spec 2150 17 2167
spec 2139 5 2168
spec 86 17 493
mp 2129 2169 2170
mp 111 2171 493
mp 2103 2125 2172
mp 1965 2173 2075
mp 2091 2099 2174
mp 1491 2175 493
intro 2176
gen 2177
mp 2085 2087 2178
mp 1753 2179 493
mp 83 493 2180
intro 2181
mp 185 2084 2182
intro 2183
dne 2184
mp 83 493 2185
intro 2186
gen 2187
mp 294 493 2188
intro 2189
dne 2190
intro 2191
mp 219 493 493
intro 2193
intro 2194
mp 397 493 2195
intro 2196
dne 2197
mp 219 2192 2198
intro 2199
mp 397 493 1731
intro 2201
dne 2202
mp 291 2200 2203
intro 2204
mp 398 493 493
intro 2206
intro 2207
mp 400 493 2208
intro 2209
dne 2210
mp 398 2205 2211
intro 2212
mp 295 493 493
intro 2214
intro 2215
mp 400 493 2216
intro 2217
dne 2218
mp 295 2213 2219
intro 2220
mp 401 2221 493
mp 83 493 2222
intro 2223
gen 2224
mp 403 1828 2225
intro 2226
dne 2227
intro 2228
dne 2229
intro 2230
mp 435 493 493
intro 2232
intro 2233
mp 437 493 2234
intro 2235
dne 2236
mp 435 2231 2237
intro 2238
mp 437 493 1731
intro 2240
dne 2241
mp 291 2239 2242
intro 2243
mp 438 2244 493
intro 2245
mp 440 1825 2246
intro 2247
gen 2248
mp 444 1728 2249
intro 2250
spec 225 1 493
spec 224 5 2252
= 418 106
imp 2254 83
all 2255
imp 2256 83
spec 166 17 493
+ 230 1
= 2259 106
imp 2260 83
all 2261
imp 2262 83
= 321 1580
imp 2264 83
all 2265
imp 2266 83
+ 1580 1
= 2268 5
imp 2269 83
all 2270
imp 2271 83
imp 2272 1623
imp 2267 2273
* 178 178
spec 1673 2275 1674
spec 2274 17 2276
mp 422 493 493
intro 2278
intro 2279
mp 424 493 2280
intro 2281
dne 2282
mp 422 2277 2283
= 2259 408
imp 2285 83
all 2286
imp 2287 83
= 2268 1932
imp 2289 83
all 2290
imp 2291 83
imp 1983 2272
imp 2292 2293
= 1538 17
imp 2295 83
all 2296
imp 2297 83
= 1538 5
imp 2299 83
all 2300
imp 2301 83
imp 102 2302
imp 2298 2303
all 2304
spec 119 2275 493
spec 2305 227 2306
spec 2294 17 2307
= 2268 142
imp 2309 83
all 2310
imp 2311 83
imp 171 2312
imp 1749 2313
= 418 121
imp 2315 83
all 2316
imp 2317 83
* 256 17
+ 2319 1
= 2320 2014
imp 2321 83
all 2322
imp 2323 83
imp 102 2324
imp 2318 2325
all 2326
* 320 17
+ 2328 1
= 2329 142
imp 2330 83
all 2331
imp 2332 83
imp 102 2333
imp 325 2334
all 2335
all 2336
spec 151 178 493
spec 2337 5 2338
spec 2327 178 2339
spec 2314 5 2340
mp 219 2341 493
mp 219 2342 493
mp 2288 2308 2343
mp 413 2344 493
mp 2263 2284 2345
mp 2257 2258 2346
intro 2347
mp 396 2253 2348
intro 2349
intro 2350
gen 2351
gen 2352
gen 2353
mp 430 2251 2354
intro 2355
spec 367 1 493
mp 291 2357 493
mp 305 2358 493
imp 1769 83
imp 291 2360
imp 2361 83
imp 2362 83
imp 448 2363
imp 2364 83
imp 2365 83
all 2366
imp 2367 83
spec 2366 1 493
spec 378 5 1850
mp 295 2370 493
= 0 5
spec 1872 5 1873
spec 1880 5 1885
mp 1878 2374 1887
mp 314 2375 493
mp 329 2373 2376
refl 5
law 2378
subst 453 5 0 493 2379
mp 2372 2377 2380
intro 2381
mp 376 2371 2382
mp 176 2383 1899
intro 2384
mp 1841 1847 2385
mp 384 1839 2386
mp 296 493 1923
intro 2388
mp 1835 2387 2389
mp 291 493 2390
spec 195 1 493
spec 194 5 2392
spec 394 1 493
spec 393 5 2394
mp 295 2395 493
mp 376 2396 2382
mp 189 2393 2397
mp 356 2398 493
mp 219 2391 2399
intro 2400
mp 398 2214 2401
intro 2402
mp 401 2369 2403
intro 2404
intro 2405
mp 356 493 493
intro 2407
intro 2408
mp 358 493 2409
intro 2410
dne 2411
mp 356 2406 2412
intro 2413
mp 297 493 493
intro 2415
intro 2416
mp 358 493 2417
intro 2418
dne 2419
mp 297 2414 2420
intro 2421
mp 359 493 493
intro 2423
intro 2424
mp 361 493 2425
intro 2426
dne 2427
mp 359 2422 2428
intro 2429
mp 361 493 2216
intro 2431
dne 2432
mp 295 2430 2433
intro 2434
mp 362 2435 493
mp 2368 493 2436
intro 2437
gen 2438
mp 364 2359 2439
intro 2440
dne 2441
intro 2442
intro 2443
gen 2444
mp 407 2356 2445
intro 2446
+ 142 1
= 2448 17
imp 2449 83
all 2450
imp 2451 83
= 107 142
imp 2453 83
all 2454
imp 2455 83
= 122 140
imp 2457 83
all 2458
imp 2459 83
= 141 5
imp 2461 83
all 2462
imp 2463 83
imp 2464 2056
imp 2460 2465
= 2033 17
imp 2467 83
all 2468
imp 2469 83
= 2033 5
imp 2471 83
all 2472
imp 2473 83
imp 102 2474
imp 2470 2475
all 2476
spec 119 17 493
spec 2477 70 2478
spec 2466 5 2479
= 122 2014
imp 2481 83
all 2482
imp 2483 83
imp 384 2484
spec 390 17 493
spec 2485 1 2486
mp 176 493 1899
intro 2488
mp 1841 1847 2489
mp 384 2487 2490
mp 2456 2480 2491
= 142 1
imp 2493 2464
spec 104 70 493
spec 2494 5 2495
mp 280 2496 493
mp 2452 2492 2497
intro 2498
* 17 0
mul0 17
law 2501
= 142 1754
refl 70
law 2504
subst 2503 1 0 493 2505
subst 2493 2500 0 2502 2506
= 1 142
subst 2508 70 5 493 2505
subst 1905 70 0 2507 2509
mp 375 493 2510
intro 2511
mp 177 2499 2512
mp 111 493 2513
intro 2514
gen 2515
mp 282 493 2516
intro 2517
dne 2518
intro 2519
intro 2520
gen 2521
gen 2522
mp 395 2447 2523
intro 2524
* 17 51
+ 2526 1
= 2527 69
imp 2528 83
all 2529
imp 2530 83
= 25 2526
imp 2532 83
all 2533
imp 2534 83
* 106 51
= 107 2536
imp 2537 83
all 2538
imp 2539 83
+ 2536 1
= 2541 5
imp 2542 83
all 2543
imp 2544 83
imp 2545 115
imp 2540 2546
= 122 17
imp 2548 83
all 2549
imp 2550 83
imp 102 2056
imp 2551 2552
all 2553
* 5 51
spec 119 5 493
spec 2554 2555 2556
spec 2547 59 2557
= 5 2555
imp 1905 115
spec 104 5 493
spec 2560 2555 2561
= 1 2526
refl 2555
law 2564
subst 2563 2555 5 1915 2565
mp 2559 2562 2566
mp 2535 2558 2567
= 2541 142
imp 2569 83
all 2570
imp 2571 83
imp 384 2572
imp 2129 2573
= 141 2014
imp 2575 83
all 2576
imp 2577 83
imp 102 2578
imp 2133 2579
all 2580
spec 2047 5 2048
spec 2581 51 2582
spec 2574 1 2583
mp 2005 2584 2067
mp 384 2585 493
mp 2531 2568 2586
intro 2587
gen 2588
gen 2589
mp 391 2525 2590
intro 2591
spec 373 1 493
subst 295 5 0 493 493
mp 372 2593 2594
mp 176 493 2595
intro 2596
intro 2597
intro 2598
gen 2599
gen 2600
mp 380 2592 2601
intro 2602
spec 49 1 493
* 0 5
= 1 2605
refl 48
law 2607
subst 2606 48 5 493 2608
subst 1905 48 0 2604 2609
mp 375 493 2610
intro 2611
gen 2612
mp 371 493 2613
intro 2614
dne 2615
intro 2616
gen 2617
mp 374 2603 2618
intro 2619
imp 453 83
imp 2621 83
imp 297 2622
imp 2623 83
imp 2624 83
imp 448 2625
imp 2626 83
imp 2627 83
all 2628
imp 2629 83
spec 2628 1 493
mp 356 2415 493
intro 2632
mp 359 2214 2633
intro 2634
mp 362 2631 2635
intro 2636
mp 2630 493 2637
intro 2638
dne 2639
intro 2640
intro 2641
gen 2642
mp 301 1729 2643
intro 2644
mp 304 493 2645
intro 2646
dne 2647
intro 2648
intro 2649
gen 2650
mp 368 2620 2651
intro 2652
imp 425 1769
imp 1329 2654
spec 351 5 493
spec 2655 1 2656
mp 314 2657 493
mp 255 2658 493
intro 2659
gen 2660
intro 2661
gen 2662
mp 355 2653 2663
intro 2664
imp 115 83
imp 2666 1769
spec 221 5 493
spec 2667 1 2668
= 154 17
imp 2670 83
all 2671
imp 2672 83
spec 166 5 493
= 409 17
imp 2675 83
all 2676
imp 2677 83
= 154 408
imp 2679 83
all 2680
imp 2681 83
= 418 1932
imp 2683 83
all 2684
imp 2685 83
imp 1983 1312
imp 2686 2687
spec 1778 227 1779
spec 2688 5 2689
spec 347 5 493
mp 314 2691 493
mp 2682 2690 2692
= 409 227
imp 2694 83
all 2695
imp 2696 83
= 1933 408
imp 2698 83
all 2699
imp 2700 83
imp 1596 1983
imp 2701 2702
spec 1998 1612 1999
spec 2703 5 2704
= 1933 69
imp 2706 83
all 2707
imp 2708 83
imp 115 2709
imp 111 2710
spec 2047 1 2048
spec 149 5 2712
spec 2711 1 2713
mp 102 2714 493
mp 102 2715 493
mp 2697 2705 2716
mp 248 493 493
intro 2718
intro 2719
mp 254 493 2720
intro 2721
dne 2722
mp 248 2717 2723
mp 2678 2693 2724
mp 2673 2674 2725
intro 2726
mp 185 2669 2727
intro 2728
intro 2729
gen 2730
gen 2731
mp 352 2665 2732
intro 2733
s 741
+ 2735 1
= 2736 227
imp 2737 83
all 2738
imp 2739 83
= 7 2735
imp 2741 83
all 2742
imp 2743 83
s 1104
= 154 2745
imp 2746 83
all 2747
imp 2748 83
+ 2745 1
= 2750 5
imp 2751 83
all 2752
imp 2753 83
imp 2754 171
imp 2749 2755
imp 102 1312
imp 1664 2757
all 2758
s 55
spec 119 178 493
spec 2759 2760 2761
spec 2756 1612 2762
= 178 2760
= 6 1
imp 2765 171
spec 104 178 493
spec 2766 2760 2767
= 1 2735
= 2735 1
spec 15 1 493
spec 14 51 2771
= 1 1138
= 1138 1
+ 1 0
s 2775
= 1146 178
add0 1
law 2778
refl 2776
law 2780
subst 2777 2775 1 2779 2781
addS 1 0
law 2783
subst 2774 2776 178 2782 2784
refl 905
law 2786
subst 2773 905 178 2785 2787
= 2735 178
spec 56 1 493
refl 2760
law 2791
subst 2789 55 1 2790 2792
subst 2770 178 905 2788 2793
subst 2770 905 207 2772 2794
subst 2769 2760 207 2795 2792
subst 2765 905 207 2772 2788
subst 2765 207 2760 2796 2797
mp 2764 2768 2798
mp 2744 2763 2799
= 2750 408
imp 2801 83
all 2802
imp 2803 83
imp 1596 2754
imp 2804 2805
* 51 106
s 2807
+ 2808 1
= 2809 17
imp 2810 83
all 2811
imp 2812 83
= 2809 5
imp 2814 83
all 2815
imp 2816 83
imp 102 2817
imp 2813 2818
all 2819
spec 119 2760 493
spec 2820 1612 2821
spec 2806 1612 2822
= 2750 69
imp 2824 83
all 2825
imp 2826 83
imp 102 2827
imp 329 2828
imp 314 2829
= 2750 142
imp 2831 83
all 2832
imp 2833 83
imp 102 2834
imp 329 2835
imp 1329 2836
all 2837
all 2838
spec 341 51 493
spec 2839 1 2840
spec 2838 1 2841
spec 2830 1 2842
mp 291 2843 493
spec 1880 1 1885
mp 1878 2845 1887
mp 291 2846 493
mp 384 2844 2847
spec 86 1 493
mp 86 2848 2849
mp 2740 2823 2850
= 1612 1612
= 227 1
imp 2853 1596
spec 104 1612 493
spec 2854 1612 2855
refl 1612
law 2857
mp 2852 2856 2858
mp 240 2851 2859
mp 2740 2800 2860
intro 2861
gen 2862
mp 348 2734 2863
intro 2864
= 331 2328
imp 2866 83
all 2867
imp 2868 83
* 1547 106
s 2870
+ 2871 1
* 1548 106
= 2872 2873
imp 2874 83
all 2875
imp 2876 83
+ 2873 1
= 2878 5
imp 2879 83
all 2880
imp 2881 83
= 2872 5
imp 2883 83
all 2884
imp 2885 83
imp 2882 2886
imp 2877 2887
* 1566 121
s 2889
+ 2890 1
= 2891 17
imp 2892 83
all 2893
imp 2894 83
= 2891 5
imp 2896 83
all 2897
imp 2898 83
imp 102 2899
imp 2895 2900
all 2901
* 256 5
s 142
spec 119 2904 493
spec 2902 2903 2905
spec 2888 70 2906
+ 140 51
+ 2908 1
= 2909 2328
imp 2910 83
all 2911
imp 2912 83
= 331 2908
imp 2914 83
all 2915
imp 2916 83
+ 2870 51
= 2872 2918
imp 2919 83
all 2920
imp 2921 83
+ 2918 1
= 2923 5
imp 2924 83
all 2925
imp 2926 83
imp 2927 2886
imp 2922 2928
+ 142 51
spec 2902 2930 2905
spec 2929 2903 2931
= 2904 2930
= 330 1
imp 2934 2886
spec 104 2904 493
spec 2935 2930 2936
* 5 106
+ 51 2938
= 1 2908
= 2908 1
+ 2938 51
* 17 121
+ 2943 1
+ 1 2943
= 2944 2945
spec 15 2938 493
spec 2946 51 2947
= 2908 905
* 121 1
* 1 121
= 2950 2951
spec 66 106 493
spec 2952 5 2953
refl 2930
law 2955
subst 2949 142 2938 2954 2956
subst 2941 2942 2939 2948 2957
subst 2940 2930 2939 2958 2956
s 2938
+ 2943 51
= 1 2961
= 2961 1
+ 2938 0
s 2964
+ 2943 0
s 2966
= 2967 178
add0 2938
law 2969
refl 2965
law 2971
subst 2968 2964 2938 2970 2972
addS 2938 0
law 2974
subst 2963 2965 2960 2973 2975
refl 2942
law 2977
subst 2962 2942 2960 2976 2978
= 330 178
refl 2904
law 2981
subst 2980 142 2938 2954 2982
subst 2934 2960 2942 2979 2983
subst 2934 2942 2939 2948 2984
subst 2934 2939 2930 2959 2985
mp 2933 2937 2986
mp 2917 2932 2987
+ 140 17
+ 2989 1
= 2990 2328
imp 2991 83
all 2992
imp 2993 83
= 2909 2989
imp 2995 83
all 2996
imp 2997 83
+ 2870 106
= 2923 2999
imp 3000 83
all 3001
imp 3002 83
+ 2999 1
= 3004 5
imp 3005 83
all 3006
imp 3007 83
imp 3008 2927
imp 3003 3009
+ 2889 51
+ 3011 1
= 3012 17
imp 3013 83
all 3014
imp 3015 83
= 3012 5
imp 3017 83
all 3018
imp 3019 83
imp 102 3020
imp 3016 3021
all 3022
+ 142 5
spec 119 2930 493
spec 3023 3024 3025
spec 3010 2903 3026
= 141 140
imp 3028 83
all 3029
imp 3030 83
+ 2870 1
= 3032 2870
imp 3033 83
all 3034
imp 3035 83
+ 2870 5
= 2923 3037
imp 3038 83
all 3039
imp 3040 83
imp 384 3041
imp 3036 3042
+ 2889 1
= 3044 2889
imp 3045 83
all 3046
imp 3047 83
+ 2889 17
+ 3049 1
+ 2889 5
= 3050 3051
imp 3052 83
all 3053
imp 3054 83
imp 102 3055
imp 3048 3056
all 3057
v n7
* 3059 1547
+ 3060 1
= 3061 106
imp 3062 83
all 3063
imp 3064 83
+ 3060 17
+ 3066 1
= 3067 129
imp 3068 83
all 3069
imp 3070 83
imp 102 3071
imp 3065 3072
all 3073
all 3074
spec 138 142 493
spec 3075 142 3076
spec 3058 51 3077
spec 3043 5 3078
spec 86 142 493
mp 3031 3079 3080
mp 329 3081 493
mp 2998 3027 3082
= 3024 2903
= 2989 1
imp 3085 3008
spec 104 3024 493
spec 3086 2903 3087
+ 5 2938
= 1 2328
= 2328 1
+ 51 106
* 3092 5
+ 51 121
* 3094 17
= 3095 1
+ 741 142
+ 1104 140
= 3098 1
+ 5 142
+ 17 140
= 3101 25
refl 3100
law 3103
subst 3102 142 2938 2954 3104
+ 1 140
= 3098 3106
refl 3097
law 3108
subst 3107 741 5 1110 3109
subst 3099 3100 3089 3105 3110
* 3094 1
+ 55 2950
= 3112 3113
spec 775 106 776
spec 3114 5 3115
subst 3096 3097 3089 3111 3116
= 2328 1251
= 320 1
+ 106 51
+ 1 121
= 122 3121
spec 15 106 493
spec 3122 51 3123
+ 121 51
= 1 3125
= 3125 1
+ 106 0
s 3128
+ 121 0
s 3130
= 3131 178
add0 106
law 3133
refl 3129
law 3135
subst 3132 3128 106 3134 3136
addS 106 0
law 3138
subst 3127 3129 256 3137 3139
refl 3120
law 3141
subst 3126 3120 256 3140 3142
subst 3119 3120 3092 3124 3143
refl 2903
law 3145
subst 3118 256 3092 3144 3146
subst 3091 3093 3089 3117 3147
subst 3090 2903 3089 3148 3146
+ 2938 5
spec 2946 5 2947
= 2989 42
refl 3024
law 3153
subst 3152 142 2938 2954 3154
subst 3085 3150 3089 3151 3155
subst 3085 3089 2903 3149 3156
mp 3084 3088 3157
mp 2994 3083 3158
mp 2913 2988 3159
mp 2869 2907 3160
= 1549 121
imp 3162 83
all 3163
imp 3164 83
= 2878 2014
imp 3166 83
all 3167
imp 3168 83
imp 115 3169
imp 3165 3170
= 1568 1547
imp 3172 83
all 3173
imp 3174 83
= 1648 2025
imp 3176 83
all 3177
imp 3178 83
imp 102 3179
imp 3175 3180
all 3181
s 3059
+ 3183 1
= 3184 106
imp 3185 83
all 3186
imp 3187 83
* 3183 17
+ 3189 1
= 3190 142
imp 3191 83
all 3192
imp 3193 83
imp 102 3194
imp 3188 3195
all 3196
all 3197
spec 151 256 493
spec 3198 17 3199
spec 3182 5 3200
spec 3171 1 3201
mp 325 3202 493
mp 102 3203 493
mp 2333 3161 3204
intro 3205
intro 3206
intro 3207
gen 3208
gen 3209
gen 3210
gen 3211
mp 342 2865 3212
intro 3213
= 17 51
imp 3215 83
imp 1906 305
imp 3216 3217
imp 1758 3218
spec 309 5 493
spec 3219 1 3220
mp 283 3221 493
= 51 5
imp 291 1835
spec 174 51 493
spec 3224 5 3225
mp 314 3226 493
subst 453 5 51 493 2379
mp 3223 3227 3228
intro 3229
mp 285 3222 3230
spec 1907 1 1908
mp 171 3232 493
mp 172 3231 3233
intro 3234
intro 3235
intro 3236
gen 3237
gen 3238
mp 319 3214 3239
intro 3240
mp 301 493 493
intro 3242
intro 3243
mp 303 493 3244
intro 3245
dne 3246
spec 300 5 3247
mp 283 3248 493
mp 285 3249 493
mp 98 493 3250
intro 3251
intro 3252
intro 3253
intro 3254
gen 3255
gen 3256
mp 310 3241 3257
intro 3258
= 236 153
imp 3260 83
all 3261
imp 3262 83
s 153
+ 3264 1
= 3265 230
imp 3266 83
all 3267
imp 3268 83
imp 3269 83
imp 3263 3270
imp 3271 83
imp 3272 83
all 3273
imp 3274 83
imp 278 3275
all 3276
= 236 0
imp 3278 83
all 3279
imp 3280 83
= 207 230
imp 3282 83
all 3283
imp 3284 83
imp 3285 83
imp 3281 3286
imp 3287 83
imp 3288 83
all 3289
imp 3290 83
ind 278
spec 3289 0 493
mp 215 3293 493
intro 3294
mp 3291 3292 3295
= 236 320
imp 3297 83
all 3298
imp 3299 83
s 320
+ 3301 1
= 3302 230
imp 3303 83
all 3304
imp 3305 83
imp 3306 83
imp 3300 3307
imp 3308 83
imp 3309 83
all 3310
imp 3311 83
imp 425 3312
spec 274 5 493
spec 3313 1 3314
mp 255 3315 493
mp 272 493 3316
intro 3317
gen 3318
mp 277 493 3319
intro 3320
dne 3321
intro 3322
gen 3323
mp 3277 3296 3324
mp 279 3259 3325
intro 3326
= 2259 153
imp 3328 83
all 3329
imp 3330 83
s 6
* 3332 3332
= 3265 3333
imp 3334 83
all 3335
imp 3336 83
imp 3337 83
imp 3331 3338
imp 3339 83
spec 270 178 493
* 3264 3264
= 7 3342
imp 3343 83
all 3344
imp 3345 83
imp 3346 83
imp 2272 3347
imp 3348 83
= 8 1580
imp 3350 83
all 3351
imp 3352 83
= 230 1
imp 3353 3354
imp 2272 3355
spec 199 2275 493
spec 3356 6 3357
= 262 5
imp 3359 83
all 3360
imp 3361 83
imp 3362 83
= 8 256
imp 3364 83
all 3365
imp 3366 83
imp 3363 3367
spec 225 6 493
spec 3368 2275 3369
mp 3270 3370 493
mp 3331 3358 3371
mp 252 493 493
intro 3373
intro 3374
mp 254 493 3375
intro 3376
dne 3377
mp 252 3372 3378
spec 243 178 493
subst 3349 2275 6 3379 3380
mp 3340 3341 3381
intro 3382
mp 272 493 3383
intro 3384
spec 270 1 493
= 25 153
imp 3387 83
all 3388
imp 3389 83
imp 115 1596
imp 413 3391
= 1933 17
imp 3393 83
all 3394
imp 3395 83
imp 102 1983
imp 3396 3397
all 3398
spec 119 1612 493
spec 3399 5 3400
spec 3392 6 3401
mp 248 3402 2723
spec 96 5 493
mp 3390 3403 3404
mp 3263 493 3405
mp 3269 3406 493
intro 3407
mp 3272 3386 3408
intro 3409
mp 272 493 3410
intro 3411
mp 3270 3385 3412
intro 3413
dne 3414
intro 3415
gen 3416
gen 3417
mp 275 3327 3418
intro 3419
spec 86 1612 493
mp 240 493 3421
spec 234 1 493
mp 234 3422 3423
intro 3424
gen 3425
mp 244 3420 3426
intro 3427
s 1612
+ 1 1
+ 3429 3430
= 3431 2275
spec 232 3430 493
+ 228 1059
= 3434 1
+ 1 1612
+ 1 3436
+ 51 3437
= 1 230
* 207 207
* 543 543
= 3441 1
+ 207 3436
spec 547 1 548
spec 546 3436 3444
* 1 207
+ 737 3446
* 5 543
+ 1094 3448
= 3449 1
+ 207 3446
+ 543 3448
= 3452 544
= 3448 1
+ 52 1612
+ 2555 227
+ 1 227
= 3456 3457
spec 53 1 493
refl 3455
law 3460
subst 3458 52 1 3459 3461
* 5 207
+ 2555 59
= 3463 3464
spec 74 1 493
spec 73 51 3466
spec 3465 1 3467
subst 3454 3455 3436 3462 3468
refl 3451
law 3470
subst 3453 3446 3436 3469 3471
+ 1 3448
= 3449 3473
= 1094 1
= 1103 1
+ 51 55
= 1107 207
refl 3477
law 3479
subst 3478 55 1 2790 3480
+ 1 741
= 1103 3482
refl 738
law 3484
subst 3483 208 51 727 3485
subst 3476 3477 207 3481 3486
spec 739 1 746
subst 3475 738 207 3487 3488
refl 3447
law 3490
subst 3474 737 207 3489 3491
subst 3450 3451 3443 3472 3492
spec 775 1 776
spec 774 207 3494
subst 3442 3447 3443 3493 3495
subst 3442 3443 3438 3445 3496
* 207 178
* 543 6
= 3499 772
refl 3498
law 3501
subst 3500 178 207 2797 3502
* 1 6
= 230 3504
refl 2275
law 3506
subst 3505 178 207 2797 3507
subst 3354 3498 3440 3503 3508
subst 3354 3440 3438 3497 3509
subst 3439 2275 3438 3510 3507
+ 51 1612
+ 3512 3430
+ 51 227
+ 3514 1059
= 3515 1
+ 1612 3430
+ 51 3517
+ 227 1059
+ 51 3519
= 3520 207
= 3519 1
+ 1612 1
+ 1 3523
+ 227 5
+ 5 3525
= 3526 8
= 236 3457
spec 15 1612 493
spec 3528 1 3529
refl 3524
law 3531
subst 3527 3523 3436 3530 3532
+ 227 8
+ 5 236
= 3534 3535
+ 408 8
+ 5 409
= 3537 3538
all 3539
spec 34 1612 493
spec 3540 1 3541
spec 3536 1 3542
subst 3522 3524 3437 3533 3543
refl 3518
law 3545
subst 3521 3517 3437 3544 3546
+ 3514 1
+ 51 236
= 3548 3549
spec 547 1612 548
spec 3550 3430 3551
subst 3516 3518 3438 3547 3552
+ 1 1059
= 3434 3554
= 228 1
+ 1612 51
spec 3528 51 3529
+ 227 51
= 1 3559
= 3559 1
+ 1612 0
s 3562
+ 227 0
s 3564
= 3565 178
add0 1612
law 3567
refl 3563
law 3569
subst 3566 3562 1612 3568 3570
addS 1612 0
law 3572
subst 3561 3563 3429 3571 3573
refl 3557
law 3575
subst 3560 3557 3429 3574 3576
subst 3556 3557 3512 3558 3577
refl 3431
law 3579
subst 3555 3429 3512 3578 3580
subst 3435 3513 3438 3553 3581
subst 3435 3438 2275 3511 3582
mp 3432 3433 3583
intro 3584
gen 3585
mp 235 3428 3586
intro 3587
mp 171 493 1346
intro 3589
dne 3590
intro 3591
gen 3592
gen 3593
mp 226 3588 3594
intro 3595
imp 2666 1515
spec 191 5 493
spec 3597 1 3598
mp 185 3599 493
mp 189 2393 3600
spec 2560 1 2561
subst 298 1 5 493 1913
mp 98 3602 3603
mp 102 493 3604
intro 3605
mp 356 3601 3606
intro 3607
gen 3608
gen 3609
mp 222 3596 3610
intro 3611
+ 201 0
= 3613 0
spec 204 0 493
= 3613 1
+ 0 0
add0 0
law 3618
= 3613 2775
mul0 0
law 3621
refl 3613
law 3623
subst 3620 201 0 3622 3624
subst 3616 3617 0 3619 3625
mp 3614 3615 3626
intro 3627
mp 206 493 3628
= 625 208
spec 210 0 493
= 625 1
= 1 208
refl 208
law 3634
subst 3633 208 51 727 3635
subst 3632 51 208 3636 629
mp 3630 3631 3637
intro 3638
mp 212 3629 3639
intro 3640
mp 215 3612 3641
intro 3642
spec 1778 1 1779
spec 2758 5 3644
imp 1906 1312
imp 115 3646
spec 195 5 493
spec 3647 1 3648
mp 102 3649 493
mp 172 3650 493
mp 171 3645 3651
mp 189 3652 493
mp 2673 2674 3653
intro 3654
dne 3655
intro 3656
intro 3657
gen 3658
gen 3659
mp 200 3643 3660
intro 3661
spec 183 1 493
mp 177 3663 493
spec 323 1 493
+ 320 5
= 3666 1
= 1 127
refl 129
law 3669
subst 3668 129 17 493 3670
subst 1739 17 129 3671 1892
= 3666 122
subst 453 5 178 493 2379
+ 1 106
+ 51 3675
+ 106 178
+ 121 6
= 1 3678
= 3678 1
+ 106 207
+ 121 543
= 3682 1
+ 51 107
+ 121 5
+ 51 3685
= 3686 207
spec 3122 1 3123
refl 3684
law 3689
subst 3687 107 3675 3688 3690
+ 121 207
+ 51 122
= 3692 3693
+ 1547 8
+ 5 2033
= 3695 3696
all 3697
spec 34 106 493
spec 3698 51 3699
spec 3694 1 3700
subst 3683 3684 3676 3691 3701
= 3678 122
refl 3677
law 3704
subst 3703 178 207 2797 3705
subst 3680 3681 3676 3702 3706
subst 3679 3677 3676 3707 3705
+ 3092 1
+ 3094 5
= 3710 1
+ 3094 1
= 3712 3693
spec 547 106 548
spec 3713 1 3714
subst 3711 3684 3676 3691 3715
= 3666 13
refl 418
law 3718
subst 3717 256 3092 3144 3719
subst 3667 3709 3676 3716 3720
subst 3667 3676 3677 3708 3721
subst 3673 178 5 3674 3722
subst 3667 129 17 3672 3723
mp 1661 3665 3724
intro 3725
mp 325 493 3726
intro 3727
gen 3728
mp 181 3664 3729
intro 3730
dne 3731
mp 1664 493 3732
intro 3733
= 106 1
= 106 107
subst 298 1 0 493 1913
= 1 3128
add0 17
law 3739
refl 1147
law 3741
subst 3738 1147 17 3740 3742
subst 3736 0 1 3737 3743
subst 3735 25 5 493 3744
mp 37 493 3745
intro 3746
dne 3747
mp 1664 493 3748
intro 3749
mp 177 3734 3750
intro 3751
dne 3752
mp 1664 493 3753
intro 3754
gen 3755
mp 101 493 3756
intro 3757
dne 3758
intro 3759
intro 3760
gen 3761
gen 3762
mp 196 3662 3763
intro 3764
= 8 153
imp 3766 83
all 3767
imp 3768 83
imp 223 3769
all 3770
imp 191 3771
all 3772
imp 91 83
= 8 0
imp 3775 83
all 3776
imp 3777 83
imp 3774 3778
all 3779
ind 191
mp 91 493 1846
intro 3782
dne 3783
intro 3784
gen 3785
mp 3780 3781 3786
= 25 256
imp 3788 83
all 3789
imp 3790 83
= 8 320
imp 3792 83
all 3793
imp 3794 83
spec 160 1 493
spec 159 17 3796
spec 2062 1 493
= 321 6
imp 3799 83
all 3800
imp 3801 83
imp 2056 3802
spec 160 17 493
spec 3803 1 3804
mp 115 3805 493
subst 1623 178 5 3674 3806
mp 1664 493 3807
intro 3808
mp 2666 3798 3809
mp 1515 3797 3810
subst 3795 178 5 3674 3811
mp 3791 493 3812
intro 3813
gen 3814
mp 181 3664 3815
intro 3816
dne 3817
mp 3769 493 3818
intro 3819
spec 91 6 493
subst 3367 0 1 3737 3821
mp 3769 493 3822
intro 3823
mp 177 3820 3824
intro 3825
dne 3826
intro 3827
gen 3828
intro 3829
gen 3830
mp 3773 3787 3831
mp 192 3765 3832
intro 3833
= 178 0
imp 3835 83
= 6 178
imp 3837 83
all 3838
imp 3839 83
imp 3836 3840
imp 183 3841
all 3842
= 0 0
imp 3844 83
= 0 178
imp 3846 83
all 3847
imp 3848 83
imp 3845 3849
ind 183
mp 3844 493 1898
intro 3852
dne 3853
intro 3854
mp 3850 3851 3855
= 178 178
spec 3838 1 493
refl 178
law 3859
mp 3857 3858 3860
intro 3861
intro 3862
intro 3863
gen 3864
mp 3843 3856 3865
mp 184 3834 3866
intro 3867
mp 171 3645 493
spec 104 1 493
spec 103 5 3870
subst 453 5 1 493 2379
mp 298 3871 3872
mp 189 3869 3873
mp 2673 2674 3874
intro 3875
intro 3876
gen 3877
gen 3878
mp 175 3868 3879
intro 3880
nz 1
law 3882
+ 5 178
= 3884 1145
+ 1 6
= 3886 2775
= 6 0
imp 3887 3888
+ 1 153
= 3890 13
= 153 5
imp 3891 3892
all 3893
spec 46 178 493
spec 3894 0 3895
spec 3889 5 3896
+ 17 6
= 3898 1
+ 153 5
= 3900 1
= 1 1147
refl 1145
law 3903
subst 3902 1145 5 1151 3904
subst 3901 5 1145 3905 493
+ 51 13
= 1 3900
+ 1065 5
= 3909 1
+ 51 18
= 3911 207
spec 1139 1 1140
refl 545
law 3914
subst 3912 8 13 3913 3915
spec 1090 1 1091
subst 3910 545 3907 3916 3917
= 3900 13
refl 7
law 3920
subst 3919 6 543 1161 3921
subst 3901 544 3907 3918 3922
subst 3908 7 3907 3923 3921
+ 5 207
+ 17 543
= 3926 1
spec 1078 1 1084
subst 3927 545 3907 3916 3928
= 3898 25
refl 3884
law 3931
subst 3930 178 207 2797 3932
subst 3899 3925 3907 3929 3933
subst 3899 3907 7 3924 3934
subst 3899 7 1145 3906 3935
mp 3885 3897 3936
mp 3835 3883 3937
mp 83 493 3938
intro 3939
gen 3940
mp 164 493 3941
intro 3942
dne 3943
intro 3944
gen 3945
mp 167 3881 3946
intro 3947
spec 1771 1 493
+ 256 5
= 3950 178
= 1 129
refl 25
law 3953
subst 3952 25 5 493 3954
subst 453 5 25 3955 2379
= 3950 1
+ 51 42
s 25
s 129
= 1 3960
= 3960 1
+ 42 51
+ 5 106
+ 3964 51
= 3965 1
+ 1 1065
= 3925 545
spec 34 1 493
spec 33 51 3969
spec 3968 17 3970
+ 1 1142
+ 5 3120
= 3973 8
= 107 3675
spec 15 17 493
spec 3975 51 3976
refl 3972
law 3978
subst 3974 1142 1065 3977 3979
+ 3964 1
= 3981 1080
spec 23 1 493
spec 22 17 3983
spec 3982 51 3984
subst 3966 3972 3967 3980 3985
subst 3966 3967 3958 3971 3986
s 42
= 1 3965
+ 42 0
s 3990
+ 3964 0
s 3992
= 3993 178
add0 42
law 3995
refl 3991
law 3997
subst 3994 3990 42 3996 3998
addS 42 0
law 4000
subst 3966 3991 3988 3999 4001
refl 3963
law 4003
subst 3989 3963 3988 4002 4004
= 3960 178
spec 3975 1 3976
refl 3959
law 4008
subst 4006 25 42 4007 4009
subst 3962 3988 3963 4005 4010
subst 3962 3963 3958 3987 4011
subst 3961 3959 3958 4012 4009
+ 3092 5
= 4014 1
+ 51 129
= 4016 207
refl 1077
law 4018
subst 4017 25 42 4007 4019
= 3709 3684
spec 547 17 548
spec 4021 1 4022
subst 4015 1077 3958 4020 4023
= 3950 13
= 256 1
= 1 3120
= 3120 1
= 3129 178
refl 1148
law 4030
subst 4029 1147 17 3740 4031
addS 17 0
law 4033
subst 4028 1148 153 4032 4034
refl 1142
law 4036
subst 4027 1142 153 4035 4037
subst 4026 1142 1065 3977 4038
refl 154
law 4040
subst 4025 153 1065 4039 4041
subst 3957 1089 3958 4024 4042
subst 3957 3958 3959 4013 4043
subst 3951 25 5 3956 4044
mp 155 3949 4045
intro 4046
mp 1773 493 4047
intro 4048
gen 4049
mp 101 493 4050
intro 4051
dne 4052
intro 4053
gen 4054
gen 4055
mp 161 3948 4056
intro 4057
= 3032 140
imp 4059 83
all 4060
imp 4061 83
= 3044 2870
imp 4063 83
all 4064
imp 4065 83
+ 2938 2950
+ 2870 4067
= 4068 140
spec 4064 4067 493
+ 2943 64
+ 2889 4071
* 1 106
= 4072 4073
+ 1547 5
= 1 1547
+ 1566 17
= 1 4077
refl 4075
law 4079
subst 4078 4075 121 493 4080
refl 121
law 4082
subst 4076 121 4075 4081 4083
* 4077 5
+ 2943 4085
+ 2889 4086
* 4077 1
= 4087 4088
= 1 3685
refl 107
law 4091
subst 4090 107 17 493 4092
subst 1739 17 107 4093 1892
= 4087 1
* 1 1547
* 106 1547
+ 2938 4097
+ 4096 4098
+ 64 4099
* 4075 107
* 4077 3685
= 1 4102
= 4102 1
+ 5 1547
* 4105 3675
+ 17 1566
+ 5 121
* 4107 4108
= 4109 1
+ 64 2938
+ 4096 4097
+ 4111 4112
+ 1854 2943
* 5 1566
* 121 1566
+ 4115 4116
+ 4114 4117
= 4118 1
+ 2938 4112
+ 64 4120
+ 2943 4117
+ 1854 4122
+ 1854 1
= 4123 4124
+ 4115 1
+ 2943 4126
+ 4115 2944
= 4127 4128
+ 4097 8
+ 4097 1
+ 5 4131
= 4130 4132
all 4133
spec 34 2938 493
spec 4134 4096 4135
spec 4129 4097 4136
refl 4121
law 4138
subst 4125 4120 4099 4137 4139
+ 4114 1
+ 1854 2944
= 4141 4142
* 17 106
+ 4144 5
+ 4145 1
+ 4144 8
= 4146 4147
all 4148
spec 23 64 493
spec 4149 2938 4150
spec 4143 4112 4151
subst 4119 4121 4100 4140 4152
* 5 3675
* 1547 3675
+ 4154 4155
* 17 4108
* 1566 4108
+ 4157 4158
= 4159 1
+ 4111 4155
+ 4114 4158
= 4162 4141
= 4158 1
* 1547 1
+ 4165 2870
* 1566 5
+ 4167 2889
= 4168 1
+ 4096 2870
+ 4115 2889
= 4171 4126
* 1566 1
* 1 1566
= 4173 4174
spec 66 1547 493
spec 4175 106 4176
refl 4170
law 4178
subst 4172 2870 4097 4177 4179
+ 1 2889
= 4168 4181
spec 4175 1 4176
refl 4166
law 4184
subst 4182 4165 4096 4183 4185
subst 4169 4170 4112 4180 4186
* 1566 8
+ 4167 4173
= 4188 4189
* 3059 8
* 3059 5
* 3059 1
+ 4192 4193
= 4191 4194
all 4195
spec 74 1547 493
spec 4196 1 4197
spec 4190 106 4198
subst 4164 4166 4112 4187 4199
refl 4161
law 4201
subst 4163 4155 4112 4200 4202
+ 1 4158
= 4159 4204
= 4157 1
+ 59 2938
+ 69 2943
= 4208 2945
refl 4207
law 4210
subst 4209 59 64 1859 4211
* 106 8
+ 142 1754
= 4213 4214
all 4215
spec 74 5 493
spec 4216 1 4217
spec 72 106 4218
subst 4206 4207 4111 4212 4219
refl 4156
law 4221
subst 4205 4154 4111 4220 4222
subst 4160 4161 4113 4203 4223
* 4107 1
+ 70 4173
= 4225 4226
* 129 1
+ 1754 59
= 4228 4229
all 4230
spec 80 5 493
spec 4231 1547 4232
spec 4227 3675 4233
subst 4110 4156 4113 4224 4234
subst 4110 4113 4100 4153 4235
* 4105 107
* 4107 3685
= 4238 4225
refl 4237
law 4240
subst 4239 107 3675 3688 4241
* 1 3685
= 4102 4243
+ 1 1566
= 2151 4245
spec 15 1547 493
spec 4246 5 4247
refl 4101
law 4249
subst 4244 4075 4105 4248 4250
subst 4104 4237 4106 4242 4251
subst 4104 4106 4100 4236 4252
subst 4103 4101 4100 4253 4250
+ 4096 2938
+ 64 4255
+ 4097 4256
+ 4115 2943
+ 1854 4258
+ 4116 4259
= 4260 1
+ 4097 4255
+ 64 4262
+ 4116 4258
+ 1854 4264
= 4265 4124
= 4264 1
+ 4097 2938
+ 4096 4268
+ 4116 2943
+ 4115 4270
= 4271 4126
+ 4116 1
+ 1 4116
= 4273 4274
spec 15 4097 493
spec 4275 2938 4276
refl 4269
law 4278
subst 4272 4268 4098 4277 4279
+ 4116 4126
+ 4115 4273
= 4281 4282
* 1547 3059
+ 4284 8
+ 4284 1
+ 5 4286
= 4285 4287
all 4288
spec 34 4097 493
spec 4289 4096 4290
spec 4283 2938 4291
subst 4267 4269 4099 4280 4292
refl 4263
law 4294
subst 4266 4262 4099 4293 4295
+ 4116 4124
+ 1854 4273
= 4297 4298
spec 4289 64 4290
spec 4299 4255 4300
subst 4261 4263 4100 4296 4301
* 4075 1
+ 2938 4303
+ 4097 4304
+ 4116 4086
= 4306 4273
= 4086 1
+ 64 4096
+ 2938 4309
+ 1854 4115
+ 2943 4311
= 4312 1
+ 2938 4096
+ 64 4314
+ 2943 4115
+ 1854 4316
= 4317 4124
spec 2946 4096 2947
refl 4315
law 4320
subst 4318 4314 4255 4319 4321
+ 2943 4124
= 4323 4142
spec 4134 64 4135
spec 4324 4096 4325
subst 4313 4315 4256 4322 4326
= 4086 2944
= 4085 1
* 4105 1
* 4107 5
= 4331 1
+ 59 4165
+ 69 4167
= 4334 1
+ 64 4165
+ 1854 4167
= 4337 4124
refl 4336
law 4339
subst 4338 4165 4096 4183 4340
+ 1 4167
= 4334 4342
refl 4333
law 4344
subst 4343 59 64 1859 4345
subst 4335 4336 4309 4341 4346
spec 4227 1 4233
subst 4332 4333 4309 4347 4348
= 4085 64
refl 4303
law 4351
subst 4350 4075 4105 4248 4352
subst 4329 4330 4309 4349 4353
refl 4304
law 4355
subst 4328 4303 4309 4354 4356
subst 4308 4310 4256 4327 4357
refl 4305
law 4359
subst 4307 4304 4256 4358 4360
+ 1 4086
= 4087 4362
+ 2870 4304
refl 4364
law 4365
subst 4363 2870 4097 4177 4366
subst 4095 4305 4257 4361 4367
subst 4095 4257 4100 4302 4368
subst 4095 4100 4101 4254 4369
subst 4089 107 17 4094 4370
subst 4074 4075 121 4084 4371
mp 4069 4070 4372
intro 4373
mp 4066 493 4374
intro 4375
gen 4376
mp 110 493 4377
intro 4378
dne 4379
mp 4062 493 4380
intro 4381
gen 4382
mp 125 493 4383
intro 4384
dne 4385
intro 4386
intro 4387
gen 4388
gen 4389
gen 4390
gen 4391
mp 152 4058 4392
intro 4393
+ 1547 106
+ 4395 1
= 4396 127
imp 4397 83
all 4398
imp 4399 83
+ 1566 121
+ 4401 1
= 4402 4395
imp 4403 83
all 4404
imp 4405 83
+ 4395 8
= 4407 127
spec 4404 8 493
+ 4401 18
= 4410 3675
+ 4077 1
= 4410 4412
= 4410 1
+ 106 1547
+ 5 4415
+ 1 4416
+ 4075 107
+ 4077 3685
= 1 4419
= 4419 1
+ 4105 3675
+ 4107 4108
= 4423 1
+ 1 4415
+ 5 4425
spec 1082 1 1083
spec 32 4415 4427
+ 1547 3675
+ 5 4429
+ 1566 4108
+ 17 4431
= 4432 25
= 4431 1
+ 1 4395
+ 5 4401
= 4436 8
spec 4246 106 4247
refl 4435
law 4439
subst 4437 4395 4415 4438 4440
+ 1566 8
+ 5 2151
= 4442 4443
+ 3059 8
+ 3059 1
+ 5 4446
= 4445 4447
all 4448
spec 34 1547 493
spec 4449 1 4450
spec 4444 106 4451
subst 4434 4435 4425 4441 4452
refl 4430
law 4454
subst 4433 4429 4425 4453 4455
+ 4107 1
+ 17 2151
= 4457 4458
spec 1195 1547 1196
spec 4459 3675 4460
subst 4424 4430 4426 4456 4461
subst 4424 4426 4417 4428 4462
+ 4105 107
+ 4107 3685
= 4465 4457
refl 4464
law 4467
subst 4466 107 3675 3688 4468
+ 1 3685
= 4419 4470
refl 4418
law 4472
subst 4471 4075 4105 4248 4473
subst 4421 4464 4422 4469 4474
subst 4421 4422 4417 4463 4475
subst 4420 4418 4417 4476 4473
+ 4415 13
+ 121 1566
+ 5 17
+ 4479 4480
= 4481 1
+ 1 4105
+ 106 4483
+ 5 4107
+ 121 4485
= 4486 1
+ 106 4105
+ 1 4488
+ 121 4107
+ 5 4490
= 4491 8
+ 121 25
+ 17 122
= 4493 4494
spec 3698 5 3699
spec 4495 1547 4496
refl 4489
law 4498
subst 4492 4488 4416 4497 4499
+ 121 8
+ 5 122
= 4501 4502
spec 3698 1 3699
spec 4503 4105 4504
subst 4487 4489 4417 4500 4505
+ 1547 13
+ 106 4507
+ 1566 4480
+ 121 4509
= 4510 122
= 4509 1
+ 1 4075
+ 5 4077
= 4514 8
refl 4513
law 4516
subst 4515 4075 4105 4248 4517
spec 4444 5 4451
subst 4512 4513 4483 4518 4519
refl 4508
law 4521
subst 4511 4507 4483 4520 4522
+ 4479 1
+ 121 2151
= 4524 4525
+ 4075 1
= 4527 3695
all 4528
spec 23 106 493
spec 4529 1547 4530
spec 4526 13 4531
subst 4482 4508 4484 4523 4532
subst 4482 4484 4417 4506 4533
+ 4415 8
+ 4479 18
= 4536 4524
refl 4535
law 4538
subst 4537 8 13 3913 4539
+ 1 18
= 4410 4541
refl 4407
law 4543
subst 4542 4395 4415 4438 4544
subst 4414 4535 4478 4540 4545
subst 4414 4478 4417 4534 4546
subst 4414 4417 4418 4477 4547
subst 4413 107 17 4094 4548
subst 4411 4075 121 4084 4549
mp 4408 4409 4550
intro 4551
mp 4406 493 4552
intro 4553
gen 4554
mp 110 493 4555
intro 4556
dne 4557
mp 4400 493 4558
intro 4559
gen 4560
mp 125 493 4561
intro 4562
dne 4563
intro 4564
intro 4565
gen 4566
gen 4567
gen 4568
gen 4569
mp 139 4394 4570
intro 4571
= 4501 17
spec 2035 8 493
+ 1547 18
= 4575 1
= 4575 13
= 1 121
+ 1547 17
= 1 4579
refl 3685
law 4581
subst 4580 3685 106 493 4582
refl 106
law 4584
subst 4578 106 3685 4583 4585
+ 1 4108
+ 3685 1
+ 4579 5
= 1 4589
= 4589 1
+ 4108 1
+ 17 1547
+ 4593 5
= 4594 1
+ 5 3121
spec 32 121 4427
+ 17 4075
= 4598 25
+ 1 1547
= 2033 4600
spec 15 121 493
spec 4601 1 4602
refl 4502
law 4604
subst 4599 122 3121 4603 4605
+ 4593 1
+ 17 2033
= 4607 4608
spec 1195 121 1196
spec 4609 1 4610
subst 4595 4502 4596 4606 4611
subst 4595 4596 4587 4597 4612
= 4589 13
spec 4601 5 4602
refl 4588
law 4616
subst 4614 3685 4108 4615 4617
subst 4591 4592 4587 4613 4618
subst 4590 4588 4587 4619 4617
+ 121 13
+ 1547 4480
= 4622 1
+ 5 4579
= 4624 8
refl 4470
law 4626
subst 4625 3685 4108 4615 4627
all 4444
spec 34 121 493
spec 4629 1 4630
spec 3697 5 4631
subst 4623 4470 4587 4628 4632
= 4575 2033
refl 4501
law 4635
subst 4634 8 13 3913 4636
subst 4576 4621 4587 4633 4637
subst 4576 4587 4588 4620 4638
subst 4577 3685 106 4586 4639
subst 4576 107 17 4094 4640
mp 4573 4574 4641
intro 4642
mp 2037 493 4643
intro 4644
gen 4645
mp 110 493 4646
intro 4647
dne 4648
mp 2551 493 4649
intro 4650
gen 4651
mp 110 493 4652
intro 4653
dne 4654
intro 4655
intro 4656
gen 4657
gen 4658
gen 4659
mp 120 4572 4660
intro 4661
= 1145 1
spec 100 0 493
= 1147 1
subst 4665 5 1 493 1151
mp 4663 4664 4666
intro 4667
intro 4668
gen 4669
gen 4670
mp 105 4662 4671
intro 4672
= 905 178
spec 94 51 493
= 1 6
subst 4676 178 207 2797 3860
subst 2774 207 178 4677 2772
mp 4674 4675 4678
intro 4679
gen 4680
mp 97 4673 4681
intro 4682
spec 89 1 493
spec 3 1 493
mp 3 4684 4685
intro 4686
gen 4687
mp 92 4683 4688
intro 4689
= 2775 1
spec 84 0 493
mp 4691 4692 2779
intro 4693
gen 4694
mp 87 4690 4695
intro 4696
+ 106 17
* 4698 5
= 4699 1
* 1 18
* 5 4698
= 4702 1
+ 1251 64
+ 2938 1854
= 4705 1
+ 70 64
+ 142 1854
= 4708 2448
spec 66 1 493
spec 65 5 4710
refl 4707
law 4712
subst 4709 64 59 4711 4713
+ 1 1854
= 4705 4715
spec 65 17 4710
refl 4704
law 4718
subst 4716 1251 70 4717 4719
subst 4706 4707 77 4714 4720
* 5 107
+ 2938 59
= 4722 4723
spec 73 17 3466
spec 4724 5 4725
subst 4703 4704 77 4721 4726
* 4698 1
* 1 4698
= 4728 4729
spec 66 18 493
spec 4730 1 4731
subst 4700 4701 77 4727 4732
gen 4733
gen 4734
gen 4735
mp 81 4697 4736
intro 4737
* 17 3884
* 17 178
+ 69 4740
= 4739 4741
imp 72 4742
all 4743
* 5 2775
* 5 0
+ 59 4746
= 4745 4747
ind 72
* 17 1145
= 4750 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 4754 4755
= 1 2500
mul0 5
law 4758
refl 4746
law 4760
subst 4757 4746 0 4759 4761
refl 4753
law 4763
subst 4756 0 4746 4762 4764
= 1 4754
add0 59
law 4767
subst 4766 4753 59 4768 4764
subst 4752 4753 4747 4765 4769
= 4750 70
refl 4745
law 4772
subst 4771 2775 1 2779 4773
subst 4751 59 4747 4770 4774
mp 4748 4749 4775
* 106 3898
= 4777 1
* 17 9
s 18
* 106 4780
= 4781 1
+ 68 17
* 106 18
+ 4784 106
= 4785 1
+ 71 17
+ 1960 142
+ 4788 106
= 4789 1
+ 70 17
+ 69 4791
+ 142 106
+ 1960 4793
= 4794 1961
* 106 6
= 1 4796
mulS 17 1
law 4798
refl 4740
law 4800
subst 4797 4740 4791 4799 4801
refl 4792
law 4803
subst 4795 4791 4740 4802 4804
+ 4788 1
+ 1960 2448
= 4806 4807
+ 1970 5
+ 4809 1
+ 1970 8
= 4810 4811
all 4812
spec 23 69 493
spec 4813 70 4814
spec 4808 17 4815
subst 4790 4792 4741 4805 4816
= 4785 3675
refl 4783
law 4819
subst 4818 68 71 493 4820
subst 4786 4787 4741 4817 4821
mulS 17 8
law 4823
subst 4782 4783 4741 4822 4824
= 4777 1754
addS 5 1
law 4827
refl 4739
law 4829
subst 4826 3884 9 4828 4830
subst 4778 4779 4741 4825 4831
intro 4832
gen 4833
mp 4744 4776 4834
gen 4835
gen 4836
mp 75 4738 4837
intro 4838
* 5 178
* 178 5
= 4840 4841
imp 65 4842
all 4843
* 1 0
= 4845 48
ind 65
= 4746 1
subst 2606 48 0 2604 2608
mul0 1
law 4850
subst 4848 0 48 4849 4851
mp 4846 4847 4852
* 17 6
= 4854 1
+ 59 5
+ 69 17
= 4857 1
+ 64 5
* 6 17
= 1 4860
spec 62 1 493
spec 61 5 4862
refl 4841
law 4864
subst 4861 4841 4859 4863 4865
= 4857 42
refl 4856
law 4868
subst 4867 59 64 493 4869
subst 4858 4859 4841 4866 4870
mulS 5 1
law 4872
subst 4855 4856 4841 4871 4873
intro 4874
gen 4875
mp 4844 4853 4876
gen 4877
mp 67 4839 4878
intro 4879
* 6 178
+ 4840 178
= 4881 4882
imp 61 4883
all 4884
* 178 0
+ 4845 0
= 4886 4887
ind 61
* 6 0
= 4890 1
+ 4746 0
= 1 4892
add0 4845
law 4894
refl 4887
law 4896
subst 4893 4887 4845 4895 4897
= 1 4746
refl 4845
law 4900
subst 4899 4845 0 4851 4901
subst 1840 4845 4887 4898 4902
mul0 178
law 4904
subst 4891 0 4887 4903 4905
mp 4888 4889 4906
* 153 6
= 4908 1
+ 58 6
* 153 5
+ 4911 153
= 4912 1
+ 60 6
+ 69 5
+ 4915 153
= 4916 1
+ 60 5
s 4918
+ 4915 17
s 4920
= 4921 1
+ 4856 1
s 4923
+ 4857 5
s 4925
= 4926 1
+ 4856 178
+ 4857 6
= 4929 3886
= 1 4854
refl 4840
law 4932
subst 4931 4840 4856 4873 4933
refl 4928
law 4935
subst 4930 4856 4840 4934 4936
= 1 4929
addS 4856 1
law 4939
subst 4938 4928 4924 4940 4936
subst 4927 4928 4882 4937 4941
= 4921 178
+ 4915 1
+ 4755 5
= 4944 4945
+ 1960 5
+ 4947 1
+ 1961 5
= 4948 4949
all 4950
spec 29 59 493
spec 4951 1 4952
spec 4946 5 4953
refl 4919
law 4955
subst 4943 4918 4923 4954 4956
subst 4922 4924 4882 4942 4957
addS 60 5
law 4959
subst 4917 4919 4882 4958 4960
= 4912 3890
refl 4910
law 4963
subst 4962 58 60 493 4964
subst 4913 4914 4882 4961 4965
mulS 6 1
law 4967
subst 4909 4910 4882 4966 4968
intro 4969
gen 4970
mp 4885 4907 4971
gen 4972
mp 63 4880 4973
intro 4974
* 51 178
= 4976 178
imp 56 4977
all 4978
* 51 0
= 4980 0
ind 56
mul0 51
law 4983
mp 4981 4982 4984
* 51 6
= 4986 1
+ 55 51
+ 741 51
= 4989 1
+ 55 0
s 4991
+ 741 0
s 4993
= 4994 1
subst 2789 55 1 493 2792
= 4994 178
add0 55
law 4998
refl 4992
law 5000
subst 4997 4991 55 4999 5001
subst 4995 2760 178 4996 5002
addS 55 0
law 5004
subst 4990 4992 178 5003 5005
mulS 51 1
law 5007
subst 4987 4988 178 5006 5008
intro 5009
gen 5010
mp 4979 4985 5011
mp 57 4975 5012
intro 5013
= 2555 1
+ 4845 1
+ 4746 5
= 5017 1
= 5017 13
refl 5016
law 5020
subst 5019 4845 0 4851 5021
subst 5018 2 1 4685 5022
mulS 1 0
law 5024
subst 5015 5016 1 5023 5025
gen 5026
mp 54 5014 5027
intro 5028
* 0 178
= 5030 0
imp 49 5031
all 5032
= 201 0
ind 49
mp 5034 5035 3622
* 0 6
= 5037 1
+ 48 0
+ 2605 0
= 5040 1
add0 48
law 5042
subst 5041 48 0 493 5043
mulS 0 1
law 5045
subst 5038 5039 0 5044 5046
intro 5047
gen 5048
mp 5033 5036 5049
mp 50 5029 5050
intro 5051
= 107 25
= 106 17
imp 5053 5054
= 122 8
= 121 5
imp 5056 5057
all 5058
spec 40 17 493
spec 5059 5 5060
spec 5055 1 5061
= 129 1
= 3964 1
spec 14 5 2771
subst 5064 13 8 5065 493
subst 5063 42 8 5066 4007
mp 36 5062 5067
intro 5068
gen 5069
gen 5070
gen 5071
mp 47 5052 5072
intro 5073
+ 17 178
= 5075 3884
imp 5076 37
imp 38 5077
all 5078
= 1145 2775
imp 5080 98
ind 38
subst 4665 2775 1 2779 493
subst 1905 1145 1 5083 3905
intro 5084
mp 5081 5082 5085
= 3959 9
inj 25 8
law 5088
+ 106 6
= 5090 1
subst 5091 3884 9 4828 493
= 1 5090
addS 17 1
law 5094
refl 5075
law 5096
subst 5093 5075 3959 5095 5097
subst 3962 5075 9 5092 5098
mp 5087 5089 5099
mp 36 493 5100
intro 5101
intro 5102
gen 5103
mp 5079 5086 5104
gen 5105
gen 5106
mp 41 5074 5107
intro 5108
+ 106 18
= 5110 1
+ 4698 5
= 5112 1
+ 4480 1
+ 17 106
+ 5115 1
+ 17 107
= 5116 5117
spec 1195 17 1196
spec 5118 1 5119
= 5112 13
spec 3975 5 3976
refl 19
law 5123
subst 5121 18 4480 5122 5124
subst 5113 5114 31 5120 5125
= 1 5112
+ 4698 1
+ 106 25
= 5128 5129
= 4588 4501
all 5131
spec 23 17 493
spec 5132 5 5133
spec 5130 1 5134
subst 5127 19 20 5135 5124
subst 5111 19 31 5126 5136
gen 5137
gen 5138
gen 5139
mp 35 5109 5140
intro 5141
+ 17 13
+ 129 17
= 1 5144
spec 5132 1 5133
spec 1194 5 5146
refl 26
law 5148
subst 5145 26 5143 5147 5149
= 5110 107
refl 20
law 5152
subst 5151 8 13 3913 5153
subst 5111 5143 26 5150 5154
subst 5113 20 26 5155 5135
gen 5156
gen 5157
gen 5158
mp 30 5142 5159
intro 5160
+ 18 178
+ 17 3884
= 5162 5163
imp 21 5164
all 5165
+ 8 0
+ 5 2775
= 5167 5168
ind 21
+ 18 0
= 5171 1
= 18 25
= 1 1145
refl 2775
law 5175
subst 5174 2775 1 2779 5176
refl 8
law 5178
subst 5173 1 2775 5177 5179
add0 8
law 5181
subst 5172 8 5168 5180 5182
mp 5169 5170 5183
+ 4698 6
= 5185 1
s 19
s 5112
= 5188 1
s 20
s 5110
= 5191 1
+ 17 9
+ 106 4780
= 5194 107
= 1 3898
subst 5196 3884 9 4828 3932
refl 5193
law 5198
subst 5195 9 3884 5197 5199
= 1 5194
addS 17 8
law 5202
subst 5201 5193 5190 5203 5199
subst 5192 5193 5163 5200 5204
= 5188 178
refl 5187
law 5207
subst 5206 19 20 493 5208
subst 5189 5190 5163 5205 5209
addS 18 1
law 5211
subst 5186 5187 5163 5210 5212
intro 5213
gen 5214
mp 5166 5184 5215
gen 5216
gen 5217
mp 24 5161 5218
intro 5219
+ 178 5
= 3884 5221
imp 14 5222
all 5223
= 2775 2
ind 14
+ 0 5
= 1 5227
refl 2
law 5229
subst 5228 2 1 4685 5230
subst 4663 1 2 5231 2779
mp 5225 5226 5232
= 4780 1
s 13
+ 6 17
= 1 5236
spec 11 1 493
spec 10 5 5238
refl 5221
law 5240
subst 5237 5221 5235 5239 5241
= 4780 178
refl 9
law 5244
subst 5243 8 13 493 5245
subst 5234 5235 5221 5242 5246
subst 3899 9 5221 5247 4828
intro 5248
gen 5249
mp 5224 5233 5250
gen 5251
mp 16 5220 5252
intro 5253
+ 6 178
s 3884
= 5255 5256
imp 10 5257
all 5258
+ 178 0
= 5260 2776
ind 10
+ 6 0
= 5263 1
subst 3837 1 2775 5177 3860
add0 178
law 5266
subst 5264 178 2776 5265 5267
mp 5261 5262 5268
+ 153 6
= 5270 1
s 7
s 3900
= 5273 1
s 9
s 4780
= 5276 178
refl 5275
law 5278
subst 5277 9 3884 5197 5279
= 5273 178
refl 5272
law 5282
subst 5281 7 9 493 5283
subst 5274 5275 5256 5280 5284
addS 6 1
law 5286
subst 5271 5272 5256 5285 5287
intro 5288
gen 5289
mp 5259 5269 5290
gen 5291
mp 12 5254 5292
intro 5293
+ 0 178
= 5295 178
imp 3 5296
all 5297
= 3617 0
ind 3
mp 5299 5300 3619
+ 0 6
= 5302 1
s 2
s 5227
= 5305 178
refl 5304
law 5307
subst 5306 2 1 493 5308
addS 0 1
law 5310
subst 5303 5304 178 5309 5311
intro 5312
gen 5313
mp 5298 5301 5314
mp 4 5294 5315"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 16
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 4
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 1
theorem result4 : part4.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part4.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 4 result3
    (link Peanis.Theory.pa target part3.rest 1 result4 bodyOk)))))
theorem exportedNegative :
    ((((∀ n0 : Nat, ((((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → ((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 * n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∃ n0 : Nat, (((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) ∧ (∀ n0 : Nat, ((∃ n1 : Nat, ((n0 * n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) :=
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
