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


namespace Replay
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n2
s 0
v n0
s 2
* 1 3
v n3
v n1
s 6
* 5 7
+ 4 8
+ 8 4
= 9 10
v n4
* 12 3
v n5
s 14
* 15 7
+ 13 16
+ 16 13
= 17 18
bot
imp 19 20
imp 11 21
imp 22 20
all 23
all 24
all 25
all 26
all 27
all 28"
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
* 0 1
= 36 0
all 37
s 0
* 1 39
= 40 1
all 41
* 39 1
= 43 1
all 44
* 6 1
* 5 1
+ 47 1
= 46 48
all 49
all 50
* 1 5
= 47 52
all 53
all 54
* 17 8
* 17 5
* 17 1
+ 57 58
= 56 59
all 60
all 61
all 62
* 18 1
+ 58 47
= 64 65
all 66
all 67
all 68
v n4
s 1
* 70 71
v n5
s 73
* 74 6
+ 72 75
+ 75 72
= 76 77
s 17
* 79 71
v n3
* 81 6
+ 80 82
+ 82 80
= 83 84
hyp
s 81
* 87 6
* 70 79
+ 88 89
= 90 1
* 1 17
* 5 81
+ 17 81
+ 93 94
+ 92 95
+ 1 96
+ 39 97
+ 89 88
= 1 99
= 99 1
+ 93 81
+ 92 17
+ 1 103
+ 39 104
+ 102 105
* 17 70
+ 107 70
+ 5 102
+ 39 109
+ 108 110
= 111 1
+ 92 94
+ 1 113
+ 39 114
+ 93 115
+ 81 70
+ 93 117
+ 5 118
+ 39 119
+ 107 120
= 121 1
+ 93 114
+ 39 123
+ 107 119
+ 39 125
+ 39 1
= 126 127
= 125 1
+ 93 113
+ 1 130
+ 107 118
+ 5 132
= 133 8
+ 93 1
+ 107 135
+ 107 1
+ 93 137
= 136 138
* 81 73
+ 140 8
+ 140 1
+ 5 142
= 141 143
all 144
spec 34 93 86
spec 145 92 146
spec 139 94 147
refl 131
law 149
subst 134 130 96 148 150
+ 107 8
+ 5 137
= 152 153
spec 145 1 146
spec 154 113 155
subst 129 131 97 151 156
refl 124
law 158
subst 128 123 97 157 159
+ 107 127
+ 39 137
= 161 162
spec 145 39 146
spec 163 114 164
subst 122 124 98 160 165
+ 81 105
+ 93 167
+ 70 110
+ 107 169
= 170 137
= 169 1
+ 81 104
+ 39 173
+ 70 109
+ 39 175
= 176 127
= 175 1
+ 81 103
+ 1 179
+ 70 102
+ 5 181
= 182 8
= 181 1
+ 81 17
+ 92 185
+ 70 81
+ 93 187
= 188 135
+ 70 1
+ 1 70
= 190 191
spec 15 81 86
spec 192 17 193
refl 186
law 195
subst 189 185 94 194 196
+ 70 135
+ 93 190
= 198 199
+ 73 8
+ 73 1
+ 5 202
= 201 203
all 204
spec 34 81 86
spec 205 92 206
spec 200 17 207
subst 184 186 113 197 208
refl 180
law 210
subst 183 179 113 209 211
+ 70 8
+ 5 190
= 213 214
spec 205 1 206
spec 215 103 216
subst 178 180 114 212 217
refl 174
law 219
subst 177 173 114 218 220
+ 70 127
+ 39 190
= 222 223
spec 205 39 206
spec 224 104 225
subst 172 174 115 221 226
refl 168
law 228
subst 171 167 115 227 229
+ 108 1
+ 107 190
= 231 232
+ 140 5
+ 234 1
= 235 141
all 236
spec 23 93 86
spec 237 81 238
spec 233 105 239
subst 112 168 116 230 240
subst 112 116 98 166 241
+ 102 80
+ 108 88
= 244 231
= 88 1
+ 39 17
* 247 127
+ 39 81
+ 39 5
* 249 250
= 251 1
+ 127 103
+ 250 1
+ 39 8
= 254 255
all 256
spec 23 39 86
spec 257 1 258
spec 256 103 259
* 39 127
* 17 127
+ 261 262
* 39 250
* 81 250
+ 264 265
= 266 1
+ 127 262
+ 250 265
= 269 254
= 265 1
+ 17 92
+ 81 1
+ 1 81
= 273 274
spec 15 17 86
spec 275 92 276
* 17 39
+ 278 58
* 81 39
* 81 5
+ 280 281
= 282 1
+ 17 58
+ 81 281
= 285 273
* 81 1
* 1 81
= 287 288
spec 54 17 86
spec 289 1 290
refl 284
law 292
subst 286 58 92 291 293
+ 1 281
= 282 295
spec 41 17 86
refl 279
law 298
subst 296 278 17 297 299
subst 283 284 272 294 300
* 81 127
+ 280 287
= 302 303
* 70 8
* 70 5
* 70 1
+ 306 307
= 305 308
all 309
spec 62 17 86
spec 310 39 311
spec 304 1 312
subst 271 279 272 301 313
subst 271 272 103 277 314
refl 268
law 316
subst 270 262 103 315 317
+ 1 265
= 266 319
= 264 1
* 39 39
+ 322 43
* 39 5
+ 322 324
= 325 1
+ 39 43
+ 39 324
= 328 127
spec 44 1 86
refl 327
law 331
subst 329 43 1 330 332
+ 1 324
= 325 334
spec 44 39 86
refl 323
law 337
subst 335 322 39 336 338
subst 326 327 127 333 339
= 261 323
* 39 8
+ 324 43
= 342 343
all 344
spec 62 39 86
spec 345 39 346
spec 341 1 347
subst 321 323 127 340 348
refl 263
law 350
subst 320 261 127 349 351
subst 267 268 253 318 352
* 249 1
+ 43 287
= 354 355
* 250 1
+ 43 47
= 357 358
all 359
spec 68 39 86
spec 360 17 361
spec 356 127 362
subst 252 263 253 353 363
subst 252 253 105 260 364
* 247 71
* 249 6
= 367 354
= 6 1
+ 1 39
spec 15 1 86
spec 14 39 371
+ 5 39
= 1 373
= 373 1
+ 1 0
s 376
+ 5 0
s 378
= 379 71
add0 1
law 381
refl 377
law 383
subst 380 376 1 382 384
addS 1 0
law 386
subst 375 377 71 385 387
refl 370
law 389
subst 374 370 71 388 390
subst 369 370 127 372 391
refl 366
law 393
subst 368 71 127 392 394
* 1 6
= 88 396
= 87 1
+ 17 39
spec 275 39 276
+ 81 39
= 1 401
= 401 1
+ 17 0
s 404
+ 81 0
s 406
= 407 71
add0 17
law 409
refl 405
law 411
subst 408 404 17 410 412
addS 17 0
law 414
subst 403 405 79 413 415
refl 399
law 417
subst 402 399 79 416 418
subst 398 399 247 400 419
refl 80
law 421
subst 397 79 247 420 422
subst 246 366 248 395 423
subst 246 248 105 365 424
refl 243
law 426
subst 245 80 105 425 427
+ 1 88
= 99 429
= 89 1
* 70 247
= 432 1
+ 81 93
spec 192 93 193
* 70 39
* 70 17
+ 436 437
= 438 1
+ 70 437
= 440 190
* 1 70
= 307 442
spec 54 81 86
spec 443 5 444
refl 285
law 446
subst 441 281 93 445 447
+ 1 437
= 438 449
spec 41 81 86
refl 282
law 452
subst 450 280 81 451 453
subst 439 285 434 448 454
* 70 127
+ 436 307
= 456 457
* 73 8
* 73 5
* 73 1
+ 460 461
= 459 462
all 463
spec 62 81 86
spec 464 39 465
spec 458 5 466
subst 433 282 434 455 467
subst 433 434 102 435 468
= 89 307
= 79 1
+ 1 17
= 25 472
spec 15 5 86
spec 473 39 474
= 1 399
= 399 1
= 405 71
add0 5
law 479
refl 379
law 481
subst 478 378 5 480 482
addS 5 0
law 484
subst 477 379 6 483 485
refl 373
law 487
subst 476 373 6 486 488
subst 471 373 250 475 489
refl 82
law 491
subst 470 6 250 490 492
subst 431 265 102 469 493
refl 84
law 495
subst 430 82 102 494 496
subst 101 243 106 428 497
subst 101 106 98 242 498
subst 100 84 98 499 496
+ 105 102
+ 110 108
= 502 1
+ 104 102
+ 39 504
+ 109 108
+ 39 506
= 507 127
= 506 1
+ 103 102
+ 1 510
+ 102 108
+ 5 512
= 513 8
= 512 1
+ 17 102
+ 92 516
+ 81 108
+ 93 518
= 519 135
+ 81 137
+ 107 273
= 521 522
all 215
spec 34 17 86
spec 524 93 525
spec 523 81 526
refl 517
law 528
subst 520 516 95 527 529
+ 102 1
+ 93 273
= 531 532
+ 107 5
+ 534 1
= 535 152
all 536
spec 23 92 86
spec 537 17 538
spec 533 102 539
subst 515 517 96 530 540
refl 511
law 542
subst 514 510 96 541 543
+ 109 1
+ 5 531
= 545 546
spec 23 1 86
spec 22 103 548
spec 547 102 549
subst 509 511 97 544 550
refl 505
law 552
subst 508 504 97 551 553
+ 110 1
+ 39 545
= 555 556
spec 257 104 258
spec 557 102 558
subst 503 505 98 554 559
+ 105 82
+ 110 89
= 562 555
refl 561
law 564
subst 563 82 102 494 565
+ 1 89
= 90 567
refl 83
law 569
subst 568 80 105 425 570
subst 91 561 501 566 571
subst 91 501 98 560 572
subst 91 98 84 500 573
mp 85 86 574
* 73 6
v n6
s 577
* 578 79
+ 576 579
= 580 1
* 5 73
+ 70 73
+ 582 583
+ 5 584
+ 442 585
+ 39 586
+ 579 576
= 1 588
= 588 1
+ 582 73
+ 5 591
+ 39 592
+ 442 70
+ 593 594
* 17 577
+ 596 577
+ 17 597
+ 39 598
+ 599 591
= 600 1
+ 592 594
+ 39 602
+ 598 591
+ 39 604
= 605 127
= 604 1
+ 442 584
+ 5 608
+ 582 1
+ 17 610
+ 582 25
= 611 612
+ 81 8
+ 5 273
= 614 615
all 616
spec 34 5 86
spec 617 442 618
spec 613 584 619
+ 591 594
+ 5 621
+ 597 591
+ 17 623
= 624 25
= 623 1
+ 442 583
+ 582 627
+ 596 610
+ 596 1
+ 582 630
= 629 631
v n7
* 81 633
+ 634 8
+ 634 1
+ 5 636
= 635 637
all 638
spec 34 582 86
spec 639 442 640
spec 632 583 641
+ 73 594
+ 582 643
+ 577 591
+ 596 645
= 646 630
= 645 1
+ 73 70
+ 442 649
+ 577 73
+ 582 651
= 652 610
+ 577 1
+ 1 577
= 654 655
spec 15 73 86
spec 656 70 657
refl 650
law 659
subst 653 649 583 658 660
+ 577 610
+ 582 654
= 662 663
+ 633 8
+ 633 1
+ 5 666
= 665 667
all 668
spec 34 73 86
spec 669 442 670
spec 664 70 671
subst 648 650 627 661 672
refl 644
law 674
subst 647 643 627 673 675
+ 597 1
+ 596 654
= 677 678
+ 634 5
+ 680 1
= 681 635
all 682
spec 23 582 86
spec 683 73 684
spec 679 594 685
subst 626 644 628 676 686
subst 626 628 608 642 687
refl 622
law 689
subst 625 621 608 688 690
+ 598 1
+ 17 677
= 692 693
+ 81 5
+ 695 1
= 696 614
all 697
spec 23 5 86
spec 698 591 699
spec 694 594 700
subst 607 622 609 691 701
subst 607 609 586 620 702
refl 603
law 704
subst 606 602 586 703 705
+ 599 1
+ 39 692
= 707 708
spec 257 592 258
spec 709 594 710
subst 601 603 587 706 711
+ 593 72
+ 599 576
= 714 707
= 576 1
* 73 250
= 717 1
+ 70 442
+ 1 73
= 202 720
spec 15 70 86
spec 721 442 722
* 73 39
+ 724 460
= 725 1
+ 70 307
+ 73 460
= 728 202
* 1 73
= 461 730
spec 54 70 86
spec 731 1 732
refl 727
law 734
subst 729 307 442 733 735
+ 1 460
= 725 737
spec 41 70 86
refl 457
law 740
subst 738 436 70 739 741
subst 726 727 719 736 742
* 73 127
+ 724 461
= 744 745
* 577 8
* 577 5
* 577 1
+ 748 749
= 747 750
all 751
spec 62 70 86
spec 752 39 753
spec 746 1 754
subst 718 457 719 743 755
subst 718 719 594 723 756
= 576 461
refl 72
law 759
subst 758 71 127 392 760
subst 716 456 594 757 761
refl 713
law 763
subst 715 72 594 762 764
+ 1 576
= 588 766
= 579 1
+ 39 73
* 769 250
+ 39 577
* 771 247
= 772 1
+ 250 591
+ 247 1
+ 39 25
= 775 776
spec 257 5 258
spec 777 591 778
+ 264 717
* 39 247
* 577 247
+ 781 782
= 783 1
+ 250 717
+ 247 782
= 786 775
= 782 1
+ 73 582
spec 656 582 657
* 577 39
* 577 17
+ 791 792
= 793 1
+ 577 792
= 795 654
* 1 577
= 749 797
spec 54 73 86
spec 798 5 799
refl 728
law 801
subst 796 460 582 800 802
+ 1 792
= 793 804
spec 41 73 86
refl 725
law 807
subst 805 724 73 806 808
subst 794 728 789 803 809
* 577 127
+ 791 749
= 811 812
* 633 8
* 633 5
* 633 1
+ 815 816
= 814 817
all 818
spec 62 73 86
spec 819 39 820
spec 813 5 821
subst 788 725 789 810 822
subst 788 789 591 790 823
refl 785
law 825
subst 787 717 591 824 826
+ 1 782
= 783 828
= 781 1
* 39 17
+ 322 831
= 832 1
+ 39 831
= 834 127
spec 44 5 86
refl 328
law 837
subst 835 324 5 836 838
+ 1 831
= 832 840
refl 325
law 842
subst 841 322 39 336 843
subst 833 328 250 839 844
spec 341 5 347
subst 830 325 250 845 846
refl 780
law 848
subst 829 264 250 847 849
subst 784 785 774 827 850
* 771 1
+ 43 749
= 852 853
spec 360 73 361
spec 854 250 855
subst 773 780 774 851 856
subst 773 774 593 779 857
* 769 6
* 771 79
= 860 852
refl 859
law 862
subst 861 6 250 490 863
* 1 79
= 579 865
= 578 1
+ 73 39
spec 656 39 657
+ 577 39
= 1 870
= 870 1
+ 73 0
s 873
+ 577 0
s 875
= 876 71
add0 73
law 878
refl 874
law 880
subst 877 873 73 879 881
addS 73 0
law 883
subst 872 874 74 882 884
refl 868
law 886
subst 871 868 74 885 887
subst 867 868 769 869 888
refl 75
law 890
subst 866 74 769 889 891
subst 768 859 770 864 892
subst 768 770 593 858 893
refl 77
law 895
subst 767 75 593 894 896
subst 590 713 595 765 897
subst 590 595 587 712 898
subst 589 77 587 899 896
+ 594 593
+ 591 599
= 902 1
+ 39 585
+ 442 904
+ 582 127
+ 39 610
= 906 907
+ 596 8
+ 5 630
= 909 910
all 911
spec 34 442 86
spec 912 39 913
spec 908 585 914
+ 70 593
+ 442 916
+ 73 599
+ 582 918
= 919 610
= 918 1
+ 70 592
+ 39 922
+ 73 598
+ 39 924
= 925 127
= 924 1
+ 70 591
+ 5 928
+ 73 597
+ 17 930
= 931 25
+ 73 630
+ 596 202
= 933 934
+ 577 8
+ 5 654
= 936 937
all 938
spec 34 70 86
spec 939 582 940
spec 935 73 941
refl 929
law 943
subst 932 928 584 942 944
+ 73 25
+ 17 202
= 946 947
spec 939 5 940
spec 948 591 949
subst 927 929 585 945 950
refl 923
law 952
subst 926 922 585 951 953
+ 73 127
+ 39 202
= 955 956
spec 939 39 940
spec 957 592 958
subst 921 923 904 954 959
refl 917
law 961
subst 920 916 904 960 962
+ 591 1
+ 582 202
= 964 965
+ 596 5
+ 967 1
= 968 909
all 969
spec 23 442 86
spec 970 70 971
spec 966 593 972
subst 903 917 905 963 973
subst 903 905 587 915 974
+ 594 75
+ 591 579
= 977 964
refl 976
law 979
subst 978 75 593 894 980
+ 1 579
= 580 982
refl 76
law 984
subst 983 72 594 762 985
subst 581 976 901 981 986
subst 581 901 587 975 987
subst 581 587 77 900 988
mp 78 575 989
intro 990
gen 991
gen 992
gen 993
gen 994
gen 995
gen 996
intro 997
* 185 5
= 999 1
* 1 18
* 5 185
= 1002 1
+ 92 52
* 5 17
+ 93 1005
= 1006 1
+ 58 52
+ 281 1005
+ 281 1
= 1009 1010
spec 54 1 86
spec 53 5 1012
refl 1008
law 1014
subst 1011 52 47 1013 1015
+ 1 1005
= 1006 1017
spec 53 17 1012
refl 1004
law 1020
subst 1018 92 58 1019 1021
subst 1007 1008 65 1016 1022
* 5 273
+ 93 47
= 1024 1025
spec 62 1 86
spec 61 17 1027
spec 1026 5 1028
subst 1003 1004 65 1023 1029
* 185 1
* 1 185
= 1031 1032
spec 54 18 86
spec 1033 1 1034
subst 1000 1001 65 1030 1035
gen 1036
gen 1037
gen 1038
mp 69 998 1039
intro 1040
+ 5 71
* 17 1042
* 17 71
+ 57 1044
= 1043 1045
imp 60 1046
all 1047
* 5 376
* 5 0
+ 47 1050
= 1049 1051
ind 60
* 17 378
= 1054 1
= 57 1
+ 47 0
+ 57 0
+ 57 1
= 1058 1059
* 17 0
= 1 1061
mul0 5
law 1063
refl 1050
law 1065
subst 1062 1050 0 1064 1066
refl 1057
law 1068
subst 1060 0 1050 1067 1069
= 1 1058
add0 47
law 1072
subst 1071 1057 47 1073 1069
subst 1056 1057 1051 1070 1074
= 1054 58
refl 1049
law 1077
subst 1076 376 1 382 1078
subst 1055 47 1051 1075 1079
mp 1052 1053 1080
+ 17 6
* 81 1082
= 1083 1
* 17 9
s 18
* 81 1086
= 1087 1
+ 56 17
* 81 18
+ 1090 81
= 1091 1
+ 59 17
* 81 17
+ 1094 281
+ 1095 81
= 1096 1
+ 58 17
+ 57 1098
+ 281 81
+ 1094 1100
+ 1094 1
= 1101 1102
= 1 82
mulS 17 1
law 1105
refl 1044
law 1107
subst 1104 1044 1098 1106 1108
refl 1099
law 1110
subst 1103 1098 1044 1109 1111
+ 1095 1
+ 1094 1010
= 1113 1114
* 70 81
+ 1116 5
+ 1117 1
+ 1116 8
= 1118 1119
all 1120
spec 23 57 86
spec 1121 58 1122
spec 1115 17 1123
subst 1097 1099 1045 1112 1124
= 1091 274
refl 1089
law 1127
subst 1126 56 59 86 1128
subst 1092 1093 1045 1125 1129
mulS 17 8
law 1131
subst 1088 1089 1045 1130 1132
= 1083 287
addS 5 1
law 1135
refl 1043
law 1137
subst 1134 1042 9 1136 1138
subst 1084 1085 1045 1133 1139
intro 1140
gen 1141
mp 1048 1081 1142
gen 1143
gen 1144
mp 63 1041 1145
intro 1146
* 5 71
* 71 5
= 1148 1149
imp 53 1150
all 1151
* 1 0
= 1153 36
ind 53
= 1050 1
* 0 5
= 1 1157
spec 37 1 86
refl 36
law 1160
subst 1158 36 0 1159 1161
mul0 1
law 1163
subst 1156 0 36 1162 1164
mp 1154 1155 1165
* 17 6
= 1167 1
+ 47 5
+ 57 17
= 1170 1
+ 52 5
* 6 17
= 1 1173
spec 50 1 86
spec 49 5 1175
refl 1149
law 1177
subst 1174 1149 1172 1176 1178
= 1170 472
refl 1169
law 1181
subst 1180 47 52 86 1182
subst 1171 1172 1149 1179 1183
mulS 5 1
law 1185
subst 1168 1169 1149 1184 1186
intro 1187
gen 1188
mp 1152 1166 1189
gen 1190
mp 55 1147 1191
intro 1192
* 6 71
+ 1148 71
= 1194 1195
imp 49 1196
all 1197
* 71 0
+ 1153 0
= 1199 1200
ind 49
* 6 0
= 1203 1
= 0 1
+ 1050 0
= 1 1206
add0 1153
law 1208
refl 1200
law 1210
subst 1207 1200 1153 1209 1211
= 1 1050
refl 1153
law 1214
subst 1213 1153 0 1164 1215
subst 1205 1153 1200 1212 1216
mul0 71
law 1218
subst 1204 0 1200 1217 1219
mp 1201 1202 1220
* 79 6
= 1222 1
+ 46 6
* 79 5
+ 1225 79
= 1226 1
+ 48 6
+ 57 5
+ 1229 79
= 1230 1
+ 48 5
s 1232
+ 1229 17
s 1234
= 1235 1
+ 1169 1
s 1237
+ 1170 5
s 1239
= 1240 1
+ 1169 71
+ 1170 6
+ 1 6
= 1243 1244
= 1 1167
refl 1148
law 1247
subst 1246 1148 1169 1186 1248
refl 1242
law 1250
subst 1245 1169 1148 1249 1251
= 1 1243
addS 1169 1
law 1254
subst 1253 1242 1238 1255 1251
subst 1241 1242 1195 1252 1256
= 1235 71
+ 1229 1
+ 1059 5
= 1259 1260
+ 1094 5
+ 1262 1
+ 1102 5
= 1263 1264
all 1265
spec 29 47 86
spec 1266 1 1267
spec 1261 5 1268
refl 1233
law 1270
subst 1258 1232 1237 1269 1271
subst 1236 1238 1195 1257 1272
addS 48 5
law 1274
subst 1231 1233 1195 1273 1275
+ 1 79
= 1226 1277
refl 1224
law 1279
subst 1278 46 48 86 1280
subst 1227 1228 1195 1276 1281
mulS 6 1
law 1283
subst 1223 1224 1195 1282 1284
intro 1285
gen 1286
mp 1198 1221 1287
gen 1288
mp 51 1193 1289
intro 1290
* 39 71
= 1292 71
imp 44 1293
all 1294
* 39 0
= 1296 0
ind 44
mul0 39
law 1299
mp 1297 1298 1300
* 39 6
= 1302 1
+ 43 39
+ 324 39
= 1305 1
+ 43 0
s 1307
+ 324 0
s 1309
= 1310 1
s 43
s 324
= 1313 71
refl 1312
law 1315
subst 1314 43 1 86 1316
= 1310 71
add0 43
law 1319
refl 1308
law 1321
subst 1318 1307 43 1320 1322
subst 1311 1312 71 1317 1323
addS 43 0
law 1325
subst 1306 1308 71 1324 1326
mulS 39 1
law 1328
subst 1303 1304 71 1327 1329
intro 1330
gen 1331
mp 1295 1301 1332
mp 45 1291 1333
intro 1334
* 5 39
= 1336 1
+ 1153 1
+ 1050 5
= 1339 1
spec 3 1 86
= 1339 13
refl 1338
law 1343
subst 1342 1153 0 1164 1344
subst 1340 2 1 1341 1345
mulS 1 0
law 1347
subst 1337 1338 1 1346 1348
gen 1349
mp 42 1335 1350
intro 1351
* 0 71
= 1353 0
imp 37 1354
all 1355
* 0 0
= 1357 0
ind 37
mul0 0
law 1360
mp 1358 1359 1361
* 0 6
= 1363 1
+ 36 0
+ 1157 0
= 1366 1
add0 36
law 1368
subst 1367 36 0 86 1369
mulS 0 1
law 1371
subst 1364 1365 0 1370 1372
intro 1373
gen 1374
mp 1356 1362 1375
mp 38 1352 1376
intro 1377
+ 81 18
= 1379 1
+ 185 5
= 1381 1
+ 5 17
+ 1383 1
+ 94 1
+ 17 273
= 1385 1386
spec 698 17 699
spec 1387 1 1388
= 1381 13
spec 275 5 276
refl 19
law 1392
subst 1390 18 1383 1391 1393
subst 1382 1384 31 1389 1394
= 1 1381
+ 185 1
+ 81 25
= 1397 1398
+ 70 5
+ 1400 1
= 1401 213
all 1402
spec 23 17 86
spec 1403 5 1404
spec 1399 1 1405
subst 1396 19 20 1406 1393
subst 1380 19 31 1395 1407
gen 1408
gen 1409
gen 1410
mp 35 1378 1411
intro 1412
+ 17 13
+ 695 17
= 1 1415
spec 1403 1 1404
spec 697 5 1417
refl 26
law 1419
subst 1416 26 1414 1418 1420
= 1379 273
spec 473 1 474
refl 20
law 1424
subst 1422 8 13 1423 1425
subst 1380 1414 26 1421 1426
subst 1382 20 26 1427 1406
gen 1428
gen 1429
gen 1430
mp 30 1413 1431
intro 1432
+ 18 71
+ 17 1042
= 1434 1435
imp 21 1436
all 1437
+ 8 0
+ 5 376
= 1439 1440
ind 21
+ 18 0
= 1443 1
= 18 25
= 1 378
refl 376
law 1447
subst 1446 376 1 382 1448
refl 8
law 1450
subst 1445 1 376 1449 1451
add0 8
law 1453
subst 1444 8 1440 1452 1454
mp 1441 1442 1455
+ 185 6
= 1457 1
s 19
s 1381
= 1460 1
s 20
s 1379
= 1463 1
+ 17 9
+ 81 1086
= 1466 273
= 1 1082
refl 1042
law 1469
subst 1468 1042 9 1136 1470
refl 1465
law 1472
subst 1467 9 1042 1471 1473
= 1 1466
addS 17 8
law 1476
subst 1475 1465 1462 1477 1473
subst 1464 1465 1435 1474 1478
= 1460 71
refl 1459
law 1481
subst 1480 19 20 86 1482
subst 1461 1462 1435 1479 1483
addS 18 1
law 1485
subst 1458 1459 1435 1484 1486
intro 1487
gen 1488
mp 1438 1456 1489
gen 1490
gen 1491
mp 24 1433 1492
intro 1493
+ 71 5
= 1042 1495
imp 14 1496
all 1497
= 376 2
ind 14
= 378 1
+ 0 5
= 1 1502
refl 2
law 1504
subst 1503 2 1 1341 1505
subst 1501 1 2 1506 382
mp 1499 1500 1507
= 1082 1
= 1086 1
s 13
+ 6 17
= 1 1512
spec 11 1 86
spec 10 5 1514
refl 1495
law 1516
subst 1513 1495 1511 1515 1517
= 1086 71
refl 9
law 1520
subst 1519 8 13 86 1521
subst 1510 1511 1495 1518 1522
subst 1509 9 1495 1523 1136
intro 1524
gen 1525
mp 1498 1508 1526
gen 1527
mp 16 1494 1528
intro 1529
+ 6 71
s 1042
= 1531 1532
imp 10 1533
all 1534
+ 71 0
= 1536 377
ind 10
+ 6 0
= 1539 1
= 6 71
refl 71
law 1542
subst 1541 1 376 1449 1543
add0 71
law 1545
subst 1540 71 377 1544 1546
mp 1537 1538 1547
+ 79 6
= 1549 1
s 7
+ 79 5
s 1552
= 1553 1
s 9
s 1086
= 1556 71
refl 1555
law 1558
subst 1557 9 1042 1471 1559
= 1553 71
refl 1551
law 1562
subst 1561 7 9 86 1563
subst 1554 1555 1532 1560 1564
addS 6 1
law 1566
subst 1550 1551 1532 1565 1567
intro 1568
gen 1569
mp 1535 1548 1570
gen 1571
mp 12 1530 1572
intro 1573
+ 0 71
= 1575 71
imp 3 1576
all 1577
+ 0 0
= 1579 0
ind 3
add0 0
law 1582
mp 1580 1581 1583
+ 0 6
= 1585 1
s 2
s 1502
= 1588 71
refl 1587
law 1590
subst 1589 2 1 86 1591
addS 0 1
law 1593
subst 1586 1587 71 1592 1594
intro 1595
gen 1596
mp 1578 1584 1597
mp 4 1574 1598"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((Nat.succ n3) * (Nat.succ n5)) + (n2 * (Nat.succ n4))) = ((n2 * (Nat.succ n4)) + ((Nat.succ n3) * (Nat.succ n5)))) → ((((n1 * (Nat.succ n5)) + ((Nat.succ n0) * (Nat.succ n4))) = (((Nat.succ n0) * (Nat.succ n4)) + (n1 * (Nat.succ n5)))) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((Nat.succ n3) * (Nat.succ n5)) + (n2 * (Nat.succ n4))) = ((n2 * (Nat.succ n4)) + ((Nat.succ n3) * (Nat.succ n5)))) ∧ (((n1 * (Nat.succ n5)) + ((Nat.succ n0) * (Nat.succ n4))) = (((Nat.succ n0) * (Nat.succ n4)) + (n1 * (Nat.succ n5))))))))))) :=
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
