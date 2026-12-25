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
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
= 3 10
imp 9 11
+ 4 2
= 13 1
imp 14 6
all 15
imp 16 6
= 2 0
imp 17 18
imp 19 6
imp 12 20
imp 21 6
= 10 0
imp 23 6
s 4
+ 25 2
v n3
s 27
= 26 28
imp 29 6
all 30
imp 31 6
s 10
+ 33 2
= 34 27
imp 35 6
all 36
imp 37 6
imp 32 38
imp 24 39
imp 22 40
all 41
all 42
all 43"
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
= 196 20
imp 228 83
all 229
imp 230 83
= 196 8
s 96
= 131 233
imp 234 83
all 235
imp 236 83
s 111
= 10 238
imp 239 83
all 240
imp 241 83
+ 54 8
= 243 0
= 131 111
imp 245 83
all 246
imp 247 83
imp 244 248
imp 242 249
= 10 130
imp 251 83
all 252
imp 253 83
+ 54 20
= 255 0
+ 233 0
= 257 20
imp 258 83
all 259
imp 260 83
imp 256 261
imp 254 262
all 263
all 264
= 28 96
imp 266 83
all 267
imp 268 83
imp 269 83
imp 105 83
= 10 96
imp 272 83
all 273
imp 274 83
imp 271 275
hyp
spec 180 8 277
spec 276 20 278
+ 130 8
+ 280 96
s 281
+ 282 0
= 283 281
imp 284 83
all 285
imp 286 83
+ 10 20
spec 143 288 277
+ 54 96
+ 9 290
+ 291 20
+ 292 0
= 293 281
imp 294 83
all 295
imp 296 83
= 283 292
imp 298 83
all 299
imp 300 83
+ 233 20
+ 302 111
s 303
+ 304 0
+ 54 111
+ 130 306
+ 307 96
= 305 308
imp 309 83
all 310
imp 311 83
+ 308 0
= 313 8
imp 314 83
all 315
imp 316 83
= 305 8
imp 318 83
all 319
imp 320 83
imp 317 321
imp 312 322
+ 238 96
+ 324 207
s 325
+ 326 0
= 327 20
imp 328 83
all 329
imp 330 83
= 327 8
imp 332 83
all 333
imp 334 83
imp 92 335
imp 331 336
all 337
+ 147 255
+ 339 8
s 288
spec 109 341 277
spec 338 340 342
spec 323 288 343
+ 341 1
= 345 340
spec 299 1 277
+ 282 1
= 348 0
* 54 8
* 54 20
s 54
+ 351 352
+ 350 353
+ 55 354
= 0 292
= 292 0
* 1 8
+ 358 353
+ 55 359
+ 199 1
+ 350 361
+ 51 362
+ 360 363
+ 359 362
= 365 354
+ 54 1
= 367 54
* 54 96
+ 369 352
+ 199 370
* 1 96
+ 372 1
+ 351 373
+ 371 374
+ 351 370
= 375 376
+ 55 371
+ 51 374
+ 378 379
+ 55 376
= 380 381
imp 377 382
imp 368 383
* 54 111
+ 385 352
+ 372 386
* 1 111
+ 388 1
+ 369 389
+ 387 390
= 391 8
+ 55 387
+ 51 390
+ 393 394
+ 55 8
= 395 396
imp 392 397
imp 368 398
all 399
= 367 20
* 54 207
+ 402 352
+ 388 403
* 1 207
+ 405 1
+ 385 406
+ 404 407
= 408 8
+ 55 404
+ 51 407
+ 410 411
= 412 217
imp 409 413
imp 401 414
all 415
all 416
* 54 206
+ 418 352
+ 405 419
+ 420 96
= 421 8
+ 55 420
+ 51 96
+ 423 424
= 425 217
imp 422 426
imp 401 427
all 428
all 429
all 430
+ 55 111
+ 432 424
= 433 217
imp 211 434
imp 401 435
all 436
all 437
all 438
all 439
+ 54 207
= 441 20
+ 432 215
= 443 217
imp 211 444
imp 442 445
all 446
all 447
all 448
all 449
all 450
spec 226 54 277
spec 451 1 452
spec 440 359 453
spec 431 362 454
spec 417 54 455
spec 400 354 456
spec 384 0 457
spec 3 54 277
mp 368 458 459
+ 353 361
= 461 353
+ 1 54
= 463 54
+ 370 373
= 465 370
+ 51 370
+ 55 373
+ 467 468
+ 55 370
= 469 470
imp 466 471
imp 464 472
+ 386 389
= 474 8
+ 51 386
+ 55 389
+ 476 477
= 478 396
imp 475 479
imp 464 480
all 481
= 463 20
+ 403 406
= 484 8
+ 51 403
+ 55 406
+ 486 487
= 488 217
imp 485 489
imp 483 490
all 491
all 492
+ 419 96
= 494 8
+ 51 419
+ 55 96
+ 496 497
= 498 217
imp 495 499
imp 483 500
all 501
all 502
all 503
+ 51 111
+ 505 497
= 506 217
imp 211 507
imp 483 508
all 509
all 510
all 511
all 512
+ 1 207
= 514 20
+ 505 215
= 516 217
imp 211 517
imp 515 518
all 519
all 520
all 521
all 522
all 523
spec 226 1 277
spec 524 54 525
spec 513 353 526
spec 504 361 527
spec 493 54 528
spec 482 353 529
spec 473 8 530
spec 6 54 277
mp 464 531 532
+ 352 1
= 534 352
+ 55 352
+ 51 1
+ 536 537
= 538 536
imp 535 539
imp 368 540
= 534 8
= 538 396
imp 542 543
imp 368 544
all 545
= 538 217
imp 542 547
imp 401 548
all 549
all 550
+ 352 96
= 552 8
+ 536 424
= 554 217
imp 553 555
imp 401 556
all 557
all 558
all 559
spec 440 352 453
spec 560 1 561
spec 551 54 562
spec 546 352 563
spec 541 20 564
mp 368 565 459
spec 3 352 277
mp 535 566 567
mp 462 533 568
mp 366 460 569
= 8 363
= 339 360
+ 350 371
= 291 573
+ 573 0
= 292 575
imp 187 576
imp 574 577
= 307 8
= 96 0
= 308 11
imp 580 581
imp 579 582
all 583
+ 233 441
= 585 8
+ 585 20
= 587 11
imp 187 588
imp 586 589
all 590
all 591
spec 194 339 277
spec 592 8 593
spec 584 360 594
spec 578 363 595
= 291 0
+ 199 54
+ 358 598
+ 55 599
+ 351 54
+ 358 601
+ 51 602
+ 600 603
+ 599 602
= 605 359
+ 372 54
+ 199 607
+ 369 54
+ 199 609
+ 608 610
= 611 371
+ 55 608
+ 51 610
+ 613 614
= 615 378
imp 612 616
imp 368 617
+ 388 54
+ 372 619
+ 385 54
+ 372 621
+ 620 622
= 623 8
+ 55 620
+ 51 622
+ 625 626
= 627 396
imp 624 628
imp 368 629
all 630
+ 405 54
+ 388 632
+ 402 54
+ 388 634
+ 633 635
= 636 8
+ 55 633
+ 51 635
+ 638 639
= 640 217
imp 637 641
imp 401 642
all 643
all 644
* 1 206
+ 646 54
+ 405 647
+ 648 96
= 649 8
+ 55 648
+ 651 424
= 652 217
imp 650 653
imp 401 654
all 655
all 656
all 657
spec 440 599 453
spec 658 602 659
spec 645 54 660
spec 631 359 661
spec 618 0 662
mp 368 663 459
+ 598 601
= 665 353
+ 1 1
= 667 1
+ 607 609
= 669 370
+ 51 607
+ 51 609
+ 671 672
= 673 467
imp 670 674
imp 668 675
+ 619 621
= 677 8
+ 51 619
+ 51 621
+ 679 680
+ 51 8
= 681 682
imp 678 683
imp 668 684
all 685
= 667 20
+ 632 634
= 688 8
+ 51 632
+ 51 634
+ 690 691
= 692 217
imp 689 693
imp 687 694
all 695
all 696
+ 647 96
= 698 8
+ 51 647
+ 700 424
= 701 217
imp 699 702
imp 687 703
all 704
all 705
all 706
+ 505 424
= 708 217
imp 211 709
imp 687 710
all 711
all 712
all 713
all 714
spec 524 1 525
spec 715 598 716
spec 707 601 717
spec 697 1 718
spec 686 353 719
spec 676 8 720
spec 3 1 277
mp 668 721 722
+ 54 54
= 724 352
+ 51 54
+ 55 54
+ 726 727
= 728 536
imp 725 729
imp 464 730
= 724 8
= 728 396
imp 732 733
imp 464 734
all 735
= 728 217
imp 732 737
imp 483 738
all 739
all 740
= 290 8
+ 726 497
= 743 217
imp 742 744
imp 483 745
all 746
all 747
all 748
spec 513 54 526
spec 749 54 750
spec 741 54 751
spec 736 352 752
spec 731 20 753
mp 464 754 532
= 724 0
s 367
= 757 147
refl 757
law 759
subst 758 367 54 459 760
addS 54 1
law 762
subst 756 757 352 761 763
mp 725 755 764
mp 666 723 765
mp 606 664 766
= 255 603
= 147 600
+ 350 608
= 9 770
= 290 0
+ 770 0
= 291 773
imp 772 774
imp 771 775
= 130 8
= 306 0
= 307 11
imp 778 779
imp 777 780
all 781
= 233 8
= 302 11
imp 187 784
imp 783 785
all 786
all 787
spec 194 147 277
spec 788 255 789
spec 782 600 790
spec 776 603 791
= 9 0
+ 51 599
+ 358 361
+ 55 795
+ 794 796
+ 599 795
= 798 599
+ 199 373
+ 608 800
= 801 608
+ 51 608
+ 55 800
+ 803 804
= 805 613
imp 802 806
imp 464 807
+ 372 389
+ 620 809
= 810 8
+ 51 620
+ 55 809
+ 812 813
= 814 396
imp 811 815
imp 464 816
all 817
+ 388 406
+ 633 819
= 820 8
+ 51 633
+ 55 819
+ 822 823
= 824 217
imp 821 825
imp 483 826
all 827
all 828
+ 51 648
+ 830 497
= 831 217
imp 650 832
imp 483 833
all 834
all 835
all 836
spec 513 599 526
spec 837 795 838
spec 829 54 839
spec 818 599 840
spec 808 0 841
mp 464 842 532
+ 598 361
= 844 598
+ 607 373
= 846 607
+ 51 373
+ 671 848
= 849 671
imp 847 850
imp 668 851
+ 619 389
= 853 8
+ 51 389
+ 679 855
= 856 682
imp 854 857
imp 668 858
all 859
+ 632 406
= 861 8
+ 51 406
+ 690 863
= 864 217
imp 862 865
imp 687 866
all 867
all 868
spec 707 361 717
spec 869 1 870
spec 860 598 871
spec 852 8 872
mp 668 873 722
+ 726 537
= 875 726
imp 368 876
imp 668 877
= 367 8
= 875 682
imp 879 880
imp 668 881
all 882
= 875 217
imp 879 884
imp 687 885
all 886
all 887
+ 726 424
= 889 217
imp 742 890
imp 687 891
all 892
all 893
all 894
spec 715 54 716
spec 895 1 896
spec 888 1 897
spec 883 54 898
spec 878 20 899
mp 668 900 722
mp 368 901 459
mp 845 874 902
mp 799 843 903
= 0 796
= 54 794
+ 358 608
= 54 907
+ 907 0
= 243 909
imp 88 910
imp 908 911
= 54 8
= 255 11
imp 187 914
imp 913 915
all 916
all 917
spec 194 54 277
spec 918 0 919
spec 917 794 920
spec 912 796 921
= 54 599
= 54 0
+ 358 0
= 54 925
imp 924 926
spec 204 0 277
spec 203 54 928
spec 927 599 929
= 54 598
= 54 200
imp 924 932
+ 372 0
= 8 934
imp 88 935
all 936
spec 204 8 277
spec 937 54 938
spec 933 598 939
= 54 54
= 54 934
imp 924 942
+ 388 0
= 8 944
imp 88 945
all 946
spec 204 20 277
spec 947 54 948
spec 943 54 949
refl 54
law 951
mp 941 950 952
mp 931 940 953
mp 923 930 954
mp 906 922 955
+ 350 800
= 0 957
= 957 0
add0 0
law 960
+ 0 795
+ 8 800
= 963 11
= 800 0
add0 1
law 966
+ 1 361
+ 1 373
= 969 5
= 373 0
= 373 2
spec 52 20 277
refl 361
law 974
subst 972 199 1 973 975
subst 971 667 1 967 976
refl 968
law 978
subst 970 361 1 977 979
+ 0 373
= 800 981
spec 52 8 277
refl 795
law 984
subst 982 358 1 983 985
subst 965 968 667 980 986
subst 965 667 1 967 987
refl 962
law 989
subst 964 795 1 988 990
+ 0 800
= 957 992
spec 56 0 277
refl 796
law 995
subst 993 55 0 994 996
subst 959 962 2 991 997
subst 959 2 0 961 998
subst 958 796 0 999 996
mp 905 956 1000
subst 244 797 600 904 1001
spec 197 0 277
subst 793 196 600 1002 1003
mp 769 792 1004
+ 351 1
+ 358 1006
+ 51 1007
+ 794 1008
+ 599 1007
= 1010 602
+ 369 1
+ 199 1012
+ 608 1013
= 1014 610
+ 51 1013
+ 803 1016
= 1017 614
imp 1015 1018
imp 668 1019
+ 385 1
+ 372 1021
+ 620 1022
= 1023 8
+ 51 1022
+ 812 1025
= 1026 682
imp 1024 1027
imp 668 1028
all 1029
+ 402 1
+ 388 1031
+ 633 1032
= 1033 8
+ 51 1032
+ 822 1035
= 1036 217
imp 1034 1037
imp 687 1038
all 1039
all 1040
+ 830 424
= 1042 217
imp 650 1043
imp 687 1044
all 1045
all 1046
all 1047
spec 715 599 716
spec 1048 1007 1049
spec 1041 1 1050
spec 1030 602 1051
spec 1020 0 1052
mp 668 1053 722
+ 598 1006
= 1055 601
+ 607 1012
= 1057 609
+ 51 1012
+ 671 1059
= 1060 672
imp 1058 1061
imp 668 1062
+ 619 1021
= 1064 8
+ 51 1021
+ 679 1066
= 1067 682
imp 1065 1068
imp 668 1069
all 1070
+ 632 1031
= 1072 8
+ 51 1031
+ 690 1074
= 1075 217
imp 1073 1076
imp 687 1077
all 1078
all 1079
spec 707 1006 717
spec 1080 1 1081
spec 1071 601 1082
spec 1063 8 1083
mp 668 1084 722
+ 55 1
+ 726 1086
= 1087 727
imp 368 1088
imp 464 1089
= 1087 396
imp 879 1091
imp 464 1092
all 1093
= 1087 217
imp 879 1095
imp 483 1096
all 1097
all 1098
spec 749 1 750
spec 1099 54 1100
spec 1094 54 1101
spec 1090 20 1102
mp 464 1103 532
mp 368 1104 459
mp 1056 1085 1105
mp 1011 1054 1106
= 20 1008
= 290 909
imp 580 1109
imp 908 1110
= 111 0
= 306 11
imp 1112 1113
imp 913 1114
all 1115
spec 918 20 919
spec 1116 794 1117
spec 1111 1008 1118
mp 906 1119 955
+ 358 1013
= 0 1121
= 1121 0
+ 1 20
spec 6 20 277
+ 1 1007
+ 1 1013
= 1127 5
= 1013 0
+ 1 1006
+ 1 1012
= 1131 5
= 1012 0
+ 20 1
add0 20
law 1135
= 1012 2
spec 56 20 277
refl 1006
law 1139
subst 1137 351 20 1138 1140
subst 1133 1134 20 1136 1141
refl 1130
law 1143
subst 1132 1006 20 1142 1144
+ 0 1012
= 1013 1146
refl 1007
law 1148
subst 1147 358 1 983 1149
subst 1129 1130 1124 1145 1150
subst 1129 1124 20 1125 1151
refl 1126
law 1153
subst 1128 1007 20 1152 1154
+ 0 1013
= 1121 1156
spec 52 0 277
refl 1008
law 1159
subst 1157 51 1 1158 1160
subst 1123 1126 1124 1155 1161
subst 1123 1124 20 1125 1162
subst 1122 1008 20 1163 1160
mp 1108 1120 1164
subst 772 1009 603 1107 1165
mp 768 1005 1166
subst 597 604 360 767 1167
mp 572 596 1168
+ 358 374
= 0 1170
= 1170 0
+ 1 8
spec 6 8 277
+ 1 362
+ 1 374
= 1176 5
= 374 0
+ 8 1
add0 8
law 1180
+ 8 361
+ 20 373
= 1183 28
refl 1182
law 1185
subst 1184 361 1 977 1186
= 374 981
spec 56 8 277
refl 362
law 1190
subst 1188 350 8 1189 1191
subst 1178 1182 1179 1187 1192
subst 1178 1179 8 1181 1193
refl 1175
law 1195
subst 1177 362 8 1194 1196
+ 0 374
= 1170 1198
refl 363
law 1200
subst 1199 51 1 1158 1201
subst 1172 1175 1173 1197 1202
subst 1172 1173 8 1174 1203
subst 1171 363 8 1204 1201
mp 571 1169 1205
subst 357 364 355 570 1206
refl 340
law 1208
subst 356 340 355 1207 1209
+ 51 795
+ 355 1211
+ 354 795
= 1213 354
+ 376 800
= 1215 376
+ 51 800
+ 381 1217
= 1218 381
imp 1216 1219
imp 368 1220
+ 369 386
+ 1222 809
= 1223 8
+ 55 1222
+ 51 809
+ 1225 1226
= 1227 396
imp 1224 1228
imp 368 1229
all 1230
+ 385 403
+ 1232 819
= 1233 8
+ 55 1232
+ 51 819
+ 1235 1236
= 1237 217
imp 1234 1238
imp 401 1239
all 1240
all 1241
+ 402 419
+ 1243 96
= 1244 8
+ 55 1243
+ 1246 424
= 1247 217
imp 1245 1248
imp 401 1249
all 1250
all 1251
all 1252
spec 440 354 453
spec 1253 795 1254
spec 1242 54 1255
spec 1231 354 1256
spec 1221 0 1257
mp 368 1258 459
+ 470 848
= 1260 470
imp 466 1261
imp 368 1262
+ 55 386
+ 1264 855
= 1265 396
imp 475 1266
imp 368 1267
all 1268
+ 55 403
+ 1270 863
= 1271 217
imp 485 1272
imp 401 1273
all 1274
all 1275
+ 55 419
+ 1277 424
= 1278 217
imp 495 1279
imp 401 1280
all 1281
all 1282
all 1283
spec 440 353 453
spec 1284 361 1285
spec 1276 54 1286
spec 1269 353 1287
spec 1263 8 1288
mp 368 1289 459
mp 462 1290 568
mp 1214 1259 1291
= 1 1211
= 341 355
+ 350 376
= 282 1295
= 1 0
+ 1295 0
= 348 1298
imp 1297 1299
imp 1296 1300
= 304 8
+ 304 1
= 1303 11
imp 1297 1304
imp 1302 1305
all 1306
= 326 8
+ 326 20
= 1309 11
imp 187 1310
imp 1308 1311
all 1312
all 1313
spec 194 341 277
spec 1314 1 1315
spec 1307 355 1316
spec 1301 1211 1317
= 282 0
+ 54 288
+ 54 281
= 1321 0
+ 350 601
+ 55 1323
+ 794 1324
+ 599 1323
= 1326 354
+ 351 609
+ 608 1328
= 1329 376
+ 55 1328
+ 803 1331
= 1332 381
imp 1330 1333
imp 464 1334
+ 369 621
+ 620 1336
= 1337 8
+ 55 1336
+ 812 1339
= 1340 396
imp 1338 1341
imp 464 1342
all 1343
+ 385 634
+ 633 1345
= 1346 8
+ 55 1345
+ 822 1348
= 1349 217
imp 1347 1350
imp 483 1351
all 1352
all 1353
spec 837 1323 838
spec 1354 54 1355
spec 1344 354 1356
spec 1335 0 1357
mp 464 1358 532
+ 55 609
+ 671 1360
= 1361 470
imp 670 1362
imp 464 1363
+ 55 621
+ 679 1365
= 1366 396
imp 678 1367
imp 464 1368
all 1369
+ 55 634
+ 690 1371
= 1372 217
imp 689 1373
imp 483 1374
all 1375
all 1376
+ 700 497
= 1378 217
imp 699 1379
imp 483 1380
all 1381
all 1382
all 1383
spec 513 598 526
spec 1384 601 1385
spec 1377 54 1386
spec 1370 353 1387
spec 1364 8 1388
mp 464 1389 532
mp 666 1390 765
mp 1327 1359 1391
= 288 1324
= 281 0
= 1321 909
imp 1394 1395
imp 908 1396
= 303 0
+ 54 303
= 1399 11
imp 1398 1400
imp 913 1401
all 1402
spec 918 288 919
spec 1403 794 1404
spec 1397 1324 1405
mp 906 1406 955
+ 350 598
+ 55 1408
+ 1409 1008
+ 1408 1007
= 1411 1323
+ 351 607
+ 1413 1013
= 1414 1328
+ 55 1413
+ 1416 1016
= 1417 1331
imp 1415 1418
imp 368 1419
+ 369 619
+ 1421 1022
= 1422 8
+ 55 1421
+ 1424 1025
= 1425 396
imp 1423 1426
imp 368 1427
all 1428
+ 385 632
+ 1430 1032
= 1431 8
+ 55 1430
+ 1433 1035
= 1434 217
imp 1432 1435
imp 401 1436
all 1437
all 1438
+ 402 647
+ 1440 96
= 1441 8
+ 55 1440
+ 1443 424
= 1444 217
imp 1442 1445
imp 401 1446
all 1447
all 1448
all 1449
spec 440 1408 453
spec 1450 1007 1451
spec 1439 54 1452
spec 1429 1323 1453
spec 1420 0 1454
mp 368 1455 459
+ 55 607
+ 1457 1059
= 1458 1360
imp 1058 1459
imp 368 1460
+ 55 619
+ 1462 1066
= 1463 396
imp 1065 1464
imp 368 1465
all 1466
+ 55 632
+ 1468 1074
= 1469 217
imp 1073 1470
imp 401 1471
all 1472
all 1473
+ 55 647
+ 1475 424
= 1476 217
imp 699 1477
imp 401 1478
all 1479
all 1480
all 1481
spec 440 598 453
spec 1482 1006 1483
spec 1474 54 1484
spec 1467 601 1485
spec 1461 8 1486
mp 368 1487 459
mp 1056 1488 1105
mp 1412 1456 1489
= 10 1409
+ 350 1413
= 280 1492
+ 1492 0
= 281 1494
imp 580 1495
imp 1493 1496
= 302 8
= 303 11
imp 1112 1499
imp 1498 1500
all 1501
= 324 8
+ 324 20
= 1504 11
imp 187 1505
imp 1503 1506
all 1507
all 1508
spec 194 10 277
spec 1509 20 1510
spec 1502 1409 1511
spec 1497 1008 1512
= 280 0
+ 51 1408
+ 1515 796
+ 1408 795
= 1517 1408
+ 1413 800
= 1519 1413
+ 51 1413
+ 1521 804
= 1522 1416
imp 1520 1523
imp 464 1524
+ 1421 809
= 1526 8
+ 51 1421
+ 1528 813
= 1529 396
imp 1527 1530
imp 464 1531
all 1532
+ 1430 819
= 1534 8
+ 51 1430
+ 1536 823
= 1537 217
imp 1535 1538
imp 483 1539
all 1540
all 1541
+ 51 1440
+ 1543 497
= 1544 217
imp 1442 1545
imp 483 1546
all 1547
all 1548
all 1549
spec 513 1408 526
spec 1550 795 1551
spec 1542 54 1552
spec 1533 1408 1553
spec 1525 0 1554
mp 464 1555 532
+ 1457 848
= 1557 1457
imp 847 1558
imp 368 1559
+ 1462 855
= 1561 396
imp 854 1562
imp 368 1563
all 1564
+ 1468 863
= 1566 217
imp 862 1567
imp 401 1568
all 1569
all 1570
spec 1482 361 1483
spec 1571 54 1572
spec 1565 598 1573
spec 1560 8 1574
mp 368 1575 459
mp 845 1576 902
mp 1518 1556 1577
= 9 1515
+ 358 1413
= 130 1580
+ 1580 0
= 280 1582
imp 88 1583
imp 1581 1584
= 238 8
+ 238 20
= 1587 11
imp 187 1588
imp 1586 1589
all 1590
all 1591
spec 194 9 277
spec 1592 0 1593
spec 787 1515 1594
spec 1585 796 1595
= 130 0
+ 794 363
+ 599 362
= 1599 1408
+ 608 374
= 1601 1413
+ 803 379
= 1603 1521
imp 1602 1604
imp 668 1605
+ 620 390
= 1607 8
+ 812 394
= 1609 682
imp 1608 1610
imp 668 1611
all 1612
+ 633 407
= 1614 8
+ 822 411
= 1616 217
imp 1615 1617
imp 687 1618
all 1619
all 1620
spec 1048 362 1049
spec 1621 1 1622
spec 1613 1408 1623
spec 1606 0 1624
mp 668 1625 722
+ 671 468
= 1627 1457
imp 847 1628
imp 464 1629
+ 679 477
= 1631 396
imp 854 1632
imp 464 1633
all 1634
+ 690 487
= 1636 217
imp 862 1637
imp 483 1638
all 1639
all 1640
spec 1384 361 1385
spec 1641 54 1642
spec 1635 598 1643
spec 1630 8 1644
mp 464 1645 532
mp 845 1646 902
mp 1600 1626 1647
= 255 909
imp 187 1649
imp 908 1650
= 290 11
imp 580 1652
imp 913 1653
all 1654
spec 918 8 919
spec 1655 794 1656
spec 1651 363 1657
mp 906 1658 955
mp 571 1659 1205
subst 256 1598 1515 1648 1660
spec 197 8 277
subst 1597 243 1515 1661 1662
mp 1579 1596 1663
mp 905 1664 1000
subst 1514 1516 1409 1578 1665
mp 1491 1513 1666
mp 1108 1667 1164
subst 1394 1410 1324 1490 1668
mp 1393 1407 1669
subst 1322 1325 355 1392 1670
spec 197 288 277
subst 1319 1320 355 1671 1672
mp 1294 1318 1673
= 1 795
= 1 925
imp 1297 1676
spec 203 1 928
spec 1677 795 1678
= 1 361
= 1 200
imp 1297 1681
spec 937 1 938
spec 1682 361 1683
= 1 1
= 1 934
imp 1297 1686
spec 947 1 948
spec 1687 1 1688
refl 1
law 1690
mp 1685 1689 1691
mp 1680 1684 1692
mp 1675 1679 1693
mp 1293 1674 1694
subst 349 1212 355 1292 1695
subst 349 355 340 1210 1696
mp 346 347 1697
intro 1698
mp 301 344 1699
+ 291 0
= 1701 280
imp 1702 83
all 1703
imp 1704 83
+ 307 0
= 1706 302
imp 1707 83
all 1708
imp 1709 83
+ 302 8
= 313 1711
imp 1712 83
all 1713
imp 1714 83
imp 105 1715
imp 1710 1716
+ 585 0
= 1718 324
imp 1719 83
all 1720
imp 1721 83
+ 587 0
+ 324 8
= 1723 1724
imp 1725 83
all 1726
imp 1727 83
imp 92 1728
imp 1722 1729
all 1730
+ 54 206
+ 238 1732
+ 1733 0
= 1734 96
imp 1735 83
all 1736
imp 1737 83
+ 1733 20
+ 1739 0
= 1740 119
imp 1741 83
all 1742
imp 1743 83
imp 92 1744
imp 1738 1745
all 1746
all 1747
spec 128 339 277
spec 1748 10 1749
spec 1731 8 1750
spec 1717 20 1751
+ 290 0
= 1753 8
imp 1754 83
all 1755
imp 1756 83
+ 306 0
= 1758 8
imp 1759 83
all 1760
imp 1761 83
+ 233 8
= 1706 1763
imp 1764 83
all 1765
imp 1766 83
imp 1762 1767
imp 237 1768
= 257 238
imp 1770 83
all 1771
imp 1772 83
+ 302 0
+ 238 8
= 1774 1775
imp 1776 83
all 1777
imp 1778 83
imp 92 1779
imp 1773 1780
all 1781
+ 238 0
= 1783 96
imp 1784 83
all 1785
imp 1786 83
+ 1587 0
= 1788 119
imp 1789 83
all 1790
imp 1791 83
imp 92 1792
imp 1787 1793
all 1794
all 1795
spec 128 147 277
spec 1796 9 1797
spec 1782 255 1798
spec 1769 0 1799
mp 254 1800 277
imp 772 1762
spec 94 255 277
spec 1802 0 1803
mp 256 1804 277
mp 1757 1801 1805
mp 1705 1752 1806
mp 269 1807 277
mp 297 1700 1808
mp 287 289 1809
intro 1810
mp 270 279 1811
intro 1812
intro 1813
gen 1814
gen 1815
gen 1816
spec 265 0 1817
spec 264 20 1818
spec 250 8 1819
mp 237 1820 277
mp 232 1821 277
intro 1822
imp 231 232
= 28 54
imp 1825 83
all 1826
imp 1827 83
imp 1828 145
imp 1829 83
imp 1824 1830
mp 1824 277 277
intro 1832
intro 1833
mp 1831 277 1834
intro 1835
dne 1836
mp 231 1837 277
mp 232 1823 1838
intro 1839
imp 232 83
all 1841
imp 1842 83
imp 1843 1843
= 10 54
imp 1845 83
all 1846
imp 1847 83
imp 1848 83
spec 184 0 277
spec 183 54 1850
+ 8 54
s 1852
+ 1853 0
= 1854 1852
imp 1855 83
all 1856
imp 1857 83
+ 0 54
spec 143 1859 277
+ 54 9
+ 1861 0
= 1862 1852
imp 1863 83
all 1864
imp 1865 83
= 1854 1861
imp 1867 83
all 1868
imp 1869 83
+ 20 54
s 1871
+ 1872 0
+ 54 130
= 1873 1874
imp 1875 83
all 1876
imp 1877 83
+ 1874 0
= 1879 8
imp 1880 83
all 1881
imp 1882 83
= 1873 8
imp 1884 83
all 1885
imp 1886 83
imp 1883 1887
imp 1878 1888
+ 96 54
s 1890
+ 1891 0
= 1892 20
imp 1893 83
all 1894
imp 1895 83
= 1892 8
imp 1897 83
all 1898
imp 1899 83
imp 92 1900
imp 1896 1901
all 1902
+ 54 147
s 1859
spec 109 1905 277
spec 1903 1904 1906
spec 1889 1859 1907
+ 1905 1
= 1909 1904
spec 1868 1 277
+ 1853 1
= 1912 0
= 0 1861
= 1861 0
spec 731 0 753
mp 464 1916 532
mp 725 1917 764
= 147 727
= 54 726
+ 358 54
= 54 1921
+ 1921 0
= 1861 1923
imp 793 1924
imp 1922 1925
= 1874 11
imp 1597 1927
imp 913 1928
all 1929
spec 918 147 919
spec 1930 726 1931
spec 1926 727 1932
= 367 0
spec 878 0 899
mp 668 1935 722
mp 368 1936 459
= 1 537
= 367 1923
imp 1297 1939
imp 1922 1940
= 367 11
imp 1297 1942
imp 913 1943
all 1944
spec 918 1 919
spec 1945 726 1946
spec 1941 537 1947
spec 927 54 929
mp 941 1949 952
mp 1920 1948 1950
spec 1677 1 1678
mp 1685 1952 1691
mp 1938 1951 1953
subst 1934 875 726 1937 1954
spec 197 1 277
subst 924 367 726 1955 1956
mp 1920 1933 1957
spec 1090 0 1102
mp 464 1959 532
mp 368 1960 459
= 0 1086
= 243 1923
imp 88 1963
imp 1922 1964
spec 917 726 920
spec 1965 1086 1966
mp 1920 1967 1950
+ 350 1
= 0 1969
= 1969 0
= 1969 2
refl 1086
law 1973
subst 1972 55 0 994 1974
subst 1971 2 0 961 1975
subst 1970 1086 0 1976 1974
mp 1962 1968 1977
subst 244 1087 727 1961 1978
subst 793 196 727 1979 1003
mp 1919 1958 1980
subst 1915 728 536 1918 1981
refl 1904
law 1983
subst 1914 1904 536 1982 1984
spec 541 0 564
mp 368 1986 459
mp 535 1987 567
= 1905 536
+ 350 352
= 1853 1990
+ 1990 0
= 1912 1992
imp 1297 1993
imp 1991 1994
= 1872 8
+ 1872 1
= 1997 11
imp 1297 1998
imp 1996 1999
all 2000
= 1891 8
+ 1891 20
= 2003 11
imp 187 2004
imp 2002 2005
all 2006
all 2007
spec 194 1905 277
spec 2008 1 2009
spec 2001 536 2010
spec 1995 537 2011
= 1853 0
+ 54 1859
+ 54 1852
= 2015 0
= 1859 727
= 1852 0
= 2015 1923
imp 2018 2019
imp 1922 2020
= 1871 0
+ 54 1871
= 2023 11
imp 2022 2024
imp 913 2025
all 2026
spec 918 1859 919
spec 2027 726 2028
spec 2021 727 2029
mp 1920 2030 1950
+ 1086 726
= 2032 727
imp 464 2033
imp 368 2034
= 463 8
= 2032 396
imp 2036 2037
imp 368 2038
all 2039
= 2032 217
imp 2036 2041
imp 401 2042
all 2043
all 2044
+ 1 96
= 2046 8
+ 1086 424
= 2048 217
imp 2047 2049
imp 401 2050
all 2051
all 2052
all 2053
spec 440 1 453
spec 2054 54 2055
spec 2045 54 2056
spec 2040 54 2057
spec 2035 0 2058
mp 368 2059 459
mp 464 2060 532
= 8 1969
+ 1969 0
= 1852 2063
imp 924 2064
imp 2062 2065
= 1871 11
imp 924 2067
imp 40 2068
all 2069
spec 194 0 277
spec 193 54 2071
spec 2070 1086 2072
spec 2066 726 2073
mp 1962 2074 1977
mp 1920 2075 1950
subst 2018 2032 727 2061 2076
mp 2017 2031 2077
subst 2016 728 536 1918 2078
spec 197 1859 277
subst 2013 2014 536 2079 2080
mp 1989 2012 2081
mp 1938 2082 1953
subst 1913 538 536 1988 2083
subst 1913 536 1904 1985 2084
mp 1910 1911 2085
intro 2086
mp 1870 1908 2087
= 1879 21
imp 2089 83
all 2090
imp 2091 83
imp 166 2092
imp 231 2093
= 196 96
imp 2095 83
all 2096
imp 2097 83
+ 255 0
= 2099 119
imp 2100 83
all 2101
imp 2102 83
imp 92 2103
imp 2098 2104
all 2105
all 2106
spec 128 54 277
spec 2107 0 2108
spec 2106 147 2109
spec 2094 54 2110
mp 1843 2111 277
mp 1848 2112 277
mp 1866 2088 2113
mp 1858 1860 2114
intro 2115
mp 1849 1851 2116
intro 2117
gen 2118
spec 1844 8 2119
mp 231 2120 277
mp 231 1840 2121
intro 2122
= 28 1
imp 2124 83
all 2125
imp 2126 83
imp 2127 83
spec 276 1 278
= 8 1
= 11 1
imp 2131 83
all 2132
imp 2133 83
imp 2134 145
spec 173 0 277
spec 172 1 2136
imp 1843 83
imp 2138 2134
spec 184 1 277
spec 2139 0 2140
s 1173
+ 2142 0
= 2143 1173
imp 2144 83
all 2145
imp 2146 83
spec 143 5 277
+ 1852 0
= 2149 1173
imp 2150 83
all 2151
imp 2152 83
= 2143 1852
imp 2154 83
all 2155
imp 2156 83
s 1124
+ 2158 0
= 2159 1871
imp 2160 83
all 2161
imp 2162 83
+ 1871 0
= 2164 8
imp 2165 83
all 2166
imp 2167 83
= 2159 8
imp 2169 83
all 2170
imp 2171 83
imp 2168 2172
imp 2163 2173
s 2046
+ 2175 0
= 2176 20
imp 2177 83
all 2178
imp 2179 83
= 2176 8
imp 2181 83
all 2182
imp 2183 83
imp 92 2184
imp 2180 2185
all 2186
s 5
spec 109 2188 277
spec 2187 1859 2189
spec 2174 5 2190
+ 2188 1
= 2192 1859
spec 2155 1 277
+ 2142 1
= 2195 0
= 0 1852
mp 1920 2075 1957
subst 2018 2032 727 2061 2198
refl 1859
law 2200
subst 2197 1859 727 2199 2201
+ 727 537
= 2203 727
imp 368 2204
imp 368 2205
= 2203 396
imp 879 2207
imp 368 2208
all 2209
= 2203 217
imp 879 2211
imp 401 2212
all 2213
all 2214
+ 727 424
= 2216 217
imp 742 2217
imp 401 2218
all 2219
all 2220
all 2221
spec 440 54 453
spec 2222 1 2223
spec 2215 54 2224
spec 2210 54 2225
spec 2206 0 2226
mp 368 2227 459
mp 368 2228 459
= 2188 727
+ 350 54
= 2142 2231
+ 2231 0
= 2195 2233
imp 1297 2234
imp 2232 2235
= 2158 8
+ 2158 1
= 2238 11
imp 1297 2239
imp 2237 2240
all 2241
= 2175 8
+ 2175 20
= 2244 11
imp 187 2245
imp 2243 2246
all 2247
all 2248
spec 194 2188 277
spec 2249 1 2250
spec 2242 727 2251
spec 2236 537 2252
= 2142 0
+ 54 5
+ 54 1173
= 2256 0
= 5 1086
= 1173 0
= 2256 1923
imp 2259 2260
imp 1922 2261
= 1124 0
+ 54 1124
= 2264 11
imp 2263 2265
imp 913 2266
all 2267
spec 918 5 919
spec 2268 726 2269
spec 2262 1086 2270
mp 1920 2271 1950
+ 537 1086
= 2273 1086
imp 668 2274
imp 464 2275
= 667 8
= 2273 396
imp 2277 2278
imp 464 2279
all 2280
= 2273 217
imp 2277 2282
imp 483 2283
all 2284
all 2285
+ 537 497
= 2287 217
imp 2047 2288
imp 483 2289
all 2290
all 2291
all 2292
spec 513 1 526
spec 2293 1 2294
spec 2286 54 2295
spec 2281 1 2296
spec 2276 0 2297
mp 464 2298 532
mp 668 2299 722
+ 358 1
= 1 2301
+ 2301 0
= 1173 2303
imp 88 2304
imp 2302 2305
= 1 8
= 1124 11
imp 187 2308
imp 2307 2309
all 2310
all 2311
spec 194 1 277
spec 2312 0 2313
spec 2311 537 2314
spec 2306 1086 2315
mp 1938 2316 1953
mp 1962 2317 1977
subst 2259 2273 1086 2300 2318
mp 2258 2272 2319
subst 2257 1087 727 1961 2320
spec 197 5 277
subst 2254 2255 727 2321 2322
mp 2230 2253 2323
mp 1938 2324 1953
subst 2196 2203 727 2229 2325
subst 2196 727 1859 2202 2326
mp 2193 2194 2327
intro 2328
mp 2157 2191 2329
= 2164 1173
imp 2331 83
all 2332
imp 2333 83
imp 1843 2334
imp 2127 2335
= 97 1
imp 2337 83
all 2338
imp 2339 83
+ 188 0
= 2341 1173
imp 2342 83
all 2343
imp 2344 83
imp 92 2345
imp 2340 2346
all 2347
spec 128 0 277
spec 127 1 2349
spec 2348 54 2350
spec 2336 0 2351
mp 2134 2352 277
mp 1843 2353 277
mp 2153 2330 2354
mp 2147 2148 2355
intro 2356
mp 2138 2141 2357
mp 2134 2137 2358
= 10 1
imp 2360 83
all 2361
imp 2362 83
imp 2363 83
spec 183 1 1850
= 196 1
imp 2366 83
all 2367
imp 2368 83
spec 143 1 277
= 196 9
imp 2371 83
all 2372
imp 2373 83
= 196 130
imp 2375 83
all 2376
imp 2377 83
imp 166 1843
imp 2378 2379
imp 92 1843
imp 231 2381
all 2382
spec 109 54 277
spec 2383 147 2384
spec 2380 1 2385
= 196 147
spec 2372 0 277
= 0 9
refl 147
law 2390
subst 2389 147 727 1980 2391
mp 1920 1967 1957
mp 1962 2393 1977
subst 244 1087 727 1961 2394
subst 244 727 147 2392 2395
mp 2387 2388 2396
intro 2397
mp 2374 2386 2398
mp 2363 2399 277
mp 2369 2370 2400
intro 2401
mp 2364 2365 2402
mp 86 2359 2403
intro 2404
gen 2405
spec 2135 8 2406
mp 2127 2407 277
mp 2130 277 2408
intro 2409
mp 2128 2129 2410
mp 231 2123 2411
intro 2412
intro 2413
intro 2414
gen 2415
gen 2416
gen 2417
intro 2418
v n7
* 2420 8
+ 2421 207
* 206 8
+ 2423 111
+ 2422 2424
= 2425 0
* 208 0
+ 2427 210
+ 2420 206
* 2429 8
+ 207 111
+ 2430 2431
= 2432 0
+ 70 210
* 96 8
+ 2435 2431
+ 2435 0
= 2436 2437
refl 2434
law 2439
subst 2438 210 8 277 2440
+ 64 2431
= 2432 2442
refl 2428
law 2444
subst 2443 208 20 277 2445
subst 2433 2434 217 2441 2446
* 0 207
* 0 206
+ 96 111
+ 2449 2450
+ 2448 2451
= 0 2432
+ 2448 2449
+ 2454 2450
* 8 206
* 8 2420
+ 2456 2457
+ 2458 0
+ 2457 0
+ 2456 2460
= 2459 2461
* 20 2420
+ 2463 8
+ 2464 0
+ 2463 11
= 2465 2466
all 2467
spec 26 2448 277
spec 2468 2449 2469
spec 2462 2450 2470
+ 2454 210
+ 2458 2431
= 2473 2459
+ 207 0
+ 0 207
= 2475 2476
spec 18 111 277
spec 2477 96 2478
refl 2472
law 2480
subst 2474 210 2450 2479 2481
+ 0 2431
= 2432 2483
= 2430 0
+ 207 206
* 2486 0
+ 206 2420
* 2488 8
= 2489 0
+ 214 212
+ 2423 2421
= 2492 0
+ 2448 212
+ 2456 2421
+ 2456 0
= 2495 2496
* 2420 0
* 0 2420
= 2498 2499
spec 66 206 277
spec 2500 0 2501
refl 2494
law 2503
subst 2497 212 2449 2502 2504
+ 0 2421
= 2492 2506
= 212 2449
spec 66 207 277
spec 2508 0 2509
refl 2491
law 2511
subst 2507 214 2448 2510 2512
subst 2493 2494 2454 2505 2513
* 2488 0
+ 212 2498
= 2515 2516
+ 2420 8
* 2518 0
+ 2498 59
= 2519 2520
all 2521
spec 80 207 277
spec 2522 206 2523
spec 2517 0 2524
subst 2490 2491 2454 2514 2525
= 2430 64
+ 2420 0
+ 0 2420
= 2528 2529
spec 18 206 277
spec 2530 207 2531
refl 2427
law 2533
subst 2527 208 2486 2532 2534
subst 2485 2487 2454 2526 2535
subst 2484 2427 2454 2536 2445
subst 2433 2472 2455 2482 2537
subst 2433 2455 2452 2471 2538
subst 2453 2428 2452 2539 2445
+ 2449 111
+ 2448 96
+ 2541 2542
+ 2457 207
+ 2456 111
+ 2544 2545
= 2546 0
+ 2448 2450
+ 2449 2548
+ 2457 2496
= 2550 2461
v n8
* 20 2552
+ 2553 11
+ 2553 0
+ 8 2555
= 2554 2556
all 2557
spec 37 2449 277
spec 2558 2448 2559
spec 2551 2450 2560
+ 111 2542
+ 2449 2562
+ 207 2545
+ 2457 2564
= 2565 2460
= 2564 0
+ 2448 210
+ 2456 2431
= 2569 2496
refl 2568
law 2571
subst 2570 210 2450 2479 2572
+ 207 2496
+ 2456 2475
= 2574 2575
+ 206 11
+ 206 0
+ 8 2578
= 2577 2579
all 2580
spec 37 111 277
spec 2581 2448 2582
spec 2576 96 2583
subst 2567 2568 2548 2573 2584
refl 2563
law 2586
subst 2566 2562 2548 2585 2587
+ 2544 0
+ 2457 2475
= 2589 2590
+ 2553 8
+ 2592 0
= 2593 2554
all 2594
spec 26 2449 277
spec 2595 111 2596
spec 2591 2542 2597
subst 2547 2563 2549 2588 2598
subst 2547 2549 2452 2561 2599
+ 2541 215
+ 2544 2424
= 2602 2589
+ 0 111
= 2424 2604
refl 215
law 2606
subst 2605 214 2448 2510 2607
refl 2601
law 2609
subst 2603 215 2542 2608 2610
+ 0 2424
= 2425 2612
= 2422 2476
refl 213
law 2615
subst 2614 212 2449 2502 2616
refl 216
law 2618
subst 2613 213 2541 2617 2619
subst 2426 2601 2543 2611 2620
subst 2426 2543 2452 2600 2621
subst 2426 2452 2428 2540 2622
subst 2426 2428 217 2447 2623
intro 2624
intro 2625
gen 2626
gen 2627
gen 2628
gen 2629
gen 2630
gen 2631
gen 2632
mp 227 2419 2633
intro 2634
+ 372 8
= 0 2636
= 2636 0
spec 6 0 277
= 2636 16
refl 200
law 2641
subst 2640 199 1 973 2642
subst 2638 5 0 2639 2643
subst 2637 200 0 2644 2642
subst 187 0 200 2645 277
intro 2646
gen 2647
gen 2648
gen 2649
mp 205 2635 2650
intro 2651
spec 18 0 277
spec 17 54 2653
s 2
s 1179
= 2656 147
refl 2655
law 2658
subst 2657 2 0 961 2659
addS 0 1
law 2661
subst 2018 2655 147 2660 2662
subst 2197 1859 147 2663 2201
subst 793 1859 196 2654 2664
gen 2665
mp 198 2652 2666
intro 2667
= 210 0
+ 8 20
+ 20 96
= 2671 28
refl 2670
law 2673
subst 2672 20 0 277 2674
+ 0 96
= 210 2676
refl 188
law 2678
subst 2677 96 8 277 2679
subst 2669 2670 11 2675 2680
intro 2681
intro 2682
gen 2683
gen 2684
gen 2685
gen 2686
mp 195 2668 2687
intro 2688
imp 158 83
spec 180 0 277
spec 179 8 2691
mp 2690 2692 277
mp 166 277 2693
intro 2694
dne 2695
intro 2696
gen 2697
gen 2698
mp 185 2689 2699
intro 2700
= 0 8
imp 2702 83
spec 169 0 277
spec 168 8 2704
= 11 96
imp 2706 83
all 2707
imp 2708 83
imp 271 2709
spec 160 8 277
spec 2710 0 2711
mp 154 2712 277
mp 158 2705 2713
imp 187 105
spec 94 8 277
spec 2715 0 2716
refl 0
law 2718
subst 2702 0 8 277 2719
mp 88 2717 2720
mp 92 277 2721
intro 2722
mp 2703 2714 2723
intro 2724
gen 2725
gen 2726
mp 181 2701 2727
intro 2728
= 131 20
imp 2730 83
all 2731
imp 2732 83
spec 143 8 277
= 257 8
imp 2735 83
all 2736
imp 2737 83
imp 92 2738
imp 261 2739
= 1783 20
imp 2741 83
all 2742
imp 2743 83
= 1783 8
imp 2745 83
all 2746
imp 2747 83
imp 92 2748
imp 2744 2749
all 2750
spec 109 9 277
spec 2751 0 2752
spec 2740 8 2753
imp 187 83
imp 2755 2738
imp 105 2756
spec 169 8 277
spec 2757 0 2758
mp 92 2759 277
mp 162 2760 277
mp 166 2754 2761
mp 158 2762 277
mp 2733 2734 2763
intro 2764
dne 2765
intro 2766
intro 2767
gen 2768
gen 2769
mp 174 2729 2770
intro 2771
spec 152 0 277
mp 146 2773 277
spec 1785 0 277
= 1775 0
= 0 96
= 0 117
refl 119
law 2779
subst 2778 119 20 277 2780
refl 20
law 2782
subst 2777 20 119 2781 2783
= 1775 112
= 0 20
refl 8
law 2787
subst 2786 8 147 277 2788
+ 54 2676
+ 96 147
+ 111 9
= 0 2792
= 2792 0
+ 96 196
+ 111 243
= 2796 0
+ 54 97
+ 111 8
+ 54 2799
= 2800 196
= 112 2604
spec 18 96 277
spec 2802 0 2803
refl 2798
law 2805
subst 2801 97 2676 2804 2806
+ 111 196
+ 54 112
= 2808 2809
+ 207 11
+ 8 2475
= 2811 2812
all 2813
spec 37 96 277
spec 2814 54 2815
spec 2810 0 2816
subst 2797 2798 2790 2807 2817
= 2792 112
refl 2791
law 2820
subst 2819 147 196 2665 2821
subst 2794 2795 2790 2818 2822
subst 2793 2791 2790 2823 2821
+ 306 8
= 2825 0
= 1758 2809
+ 243 0
+ 54 11
= 2828 2829
all 2830
spec 26 54 277
spec 2831 96 2832
spec 2827 0 2833
subst 2826 2798 2790 2807 2834
= 1775 16
= 238 0
spec 2802 54 2803
+ 111 54
= 0 2839
= 2839 0
+ 96 1
s 2842
+ 111 1
s 2844
= 2845 147
add0 96
law 2847
refl 2843
law 2849
subst 2846 2842 96 2848 2850
addS 96 1
law 2852
subst 2841 2843 233 2851 2853
refl 1890
law 2855
subst 2840 1890 233 2854 2856
subst 2837 1890 290 2838 2857
refl 257
law 2859
subst 2836 233 290 2858 2860
subst 2776 1753 2790 2835 2861
subst 2776 2790 2791 2824 2862
subst 2785 147 8 2789 2863
subst 2776 119 20 2784 2864
mp 258 2775 2865
intro 2866
mp 1787 277 2867
intro 2868
gen 2869
mp 150 2774 2870
intro 2871
dne 2872
mp 261 277 2873
intro 2874
= 96 97
subst 2702 0 1 277 2719
= 0 2842
refl 1134
law 2879
subst 2878 1134 20 1136 2880
subst 2876 1 0 2877 2881
subst 580 28 8 277 2882
mp 40 277 2883
intro 2884
dne 2885
mp 261 277 2886
intro 2887
mp 146 2875 2888
intro 2889
dne 2890
mp 261 277 2891
intro 2892
gen 2893
mp 91 277 2894
intro 2895
dne 2896
intro 2897
intro 2898
gen 2899
gen 2900
mp 170 2772 2901
intro 2902
= 11 130
imp 2904 83
all 2905
imp 2906 83
imp 182 2907
all 2908
imp 160 2909
all 2910
imp 86 83
imp 2912 2134
all 2913
ind 160
spec 86 0 277
mp 86 277 2916
intro 2917
dne 2918
intro 2919
gen 2920
mp 2914 2915 2921
= 28 233
imp 2923 83
all 2924
imp 2925 83
= 11 238
imp 2927 83
all 2928
imp 2929 83
spec 137 0 277
spec 136 20 2931
= 112 8
imp 2933 83
all 2934
imp 2935 83
imp 2936 83
= 11 111
imp 2938 83
all 2939
imp 2940 83
imp 2937 2941
spec 2942 0 277
= 1783 9
imp 2944 83
all 2945
imp 2946 83
imp 2936 2947
spec 137 20 277
spec 2948 0 2949
mp 105 2950 277
subst 2748 147 8 2789 2951
mp 261 277 2952
intro 2953
mp 271 2943 2954
mp 2709 2932 2955
subst 2930 147 8 2789 2956
mp 2926 277 2957
intro 2958
gen 2959
mp 150 2774 2960
intro 2961
dne 2962
mp 2907 277 2963
intro 2964
= 11 233
imp 2966 83
all 2967
imp 2968 83
spec 86 9 277
subst 2969 1 0 2877 2970
mp 2907 277 2971
intro 2972
mp 146 2965 2973
intro 2974
dne 2975
intro 2976
gen 2977
intro 2978
gen 2979
mp 2911 2922 2980
mp 161 2903 2981
intro 2982
= 147 1
imp 2984 83
= 9 147
imp 2986 83
all 2987
imp 2988 83
imp 2985 2989
imp 152 2990
all 2991
imp 1685 83
= 1 147
imp 2994 83
all 2995
imp 2996 83
imp 2993 2997
ind 152
mp 1685 277 1691
intro 3000
dne 3001
intro 3002
mp 2998 2999 3003
= 147 147
spec 2987 0 277
mp 3005 3006 2391
intro 3007
intro 3008
intro 3009
gen 3010
mp 2992 3004 3011
mp 153 2983 3012
intro 3013
nz 0
law 3015
+ 8 147
= 3017 1179
+ 0 9
= 3019 2
= 9 1
imp 3020 3021
+ 0 130
= 3023 16
imp 3024 777
all 3025
spec 49 147 277
spec 3026 1 3027
spec 3022 8 3028
+ 20 9
= 3030 0
= 0 1134
refl 1179
law 3033
subst 3032 1179 8 1181 3034
subst 1514 8 1179 3035 277
+ 54 16
= 0 280
+ 255 8
= 3039 0
+ 54 21
= 3041 196
= 28 45
spec 18 8 277
spec 3043 0 3044
refl 2829
law 3046
subst 3042 11 16 3045 3047
+ 54 28
= 2099 3049
spec 2831 8 2832
spec 3050 0 3051
subst 3040 2829 3037 3048 3052
= 280 16
spec 3043 54 3044
= 0 1871
s 1134
= 3057 147
refl 2656
law 3059
subst 3058 1179 8 1181 3060
addS 8 1
law 3062
subst 2022 2656 9 3061 3063
refl 1852
law 3065
subst 3056 1852 9 3064 3066
subst 1597 1852 243 3055 3067
refl 10
law 3069
subst 3054 9 243 3068 3070
subst 1514 2828 3037 3053 3071
subst 3038 10 3037 3072 3070
+ 8 196
+ 20 243
= 3075 0
+ 20 196
= 3077 3049
+ 96 11
+ 8 97
= 3079 3080
all 3081
spec 37 8 277
spec 3082 54 3083
spec 3078 0 3084
subst 3076 2829 3037 3048 3085
= 3030 28
refl 3017
law 3088
subst 3087 147 196 2665 3089
subst 3031 3074 3037 3086 3090
subst 3031 3037 10 3073 3091
subst 3031 10 1179 3036 3092
mp 3018 3029 3093
mp 2984 3016 3094
mp 83 277 3095
intro 3096
gen 3097
mp 141 277 3098
intro 3099
dne 3100
intro 3101
gen 3102
mp 144 3014 3103
intro 3104
= 257 130
imp 3106 83
all 3107
imp 3108 83
spec 3107 0 277
= 1763 147
= 0 119
refl 28
law 3113
subst 3112 28 8 277 3114
subst 2786 8 28 3115 2788
= 1763 0
+ 54 45
s 28
s 119
= 0 3120
= 3120 0
+ 45 54
+ 8 96
+ 3124 54
= 3125 0
+ 0 255
= 3074 2829
spec 37 0 277
spec 36 54 3129
spec 3128 20 3130
+ 0 1871
+ 8 1890
= 3133 11
= 97 2676
spec 18 20 277
spec 3135 54 3136
refl 3132
law 3138
subst 3134 1871 255 3137 3139
+ 3124 0
= 3141 3080
spec 26 0 277
spec 25 20 3143
spec 3142 54 3144
subst 3126 3132 3127 3140 3145
subst 3126 3127 3118 3131 3146
s 45
= 0 3125
+ 45 1
s 3150
+ 3124 1
s 3152
= 3153 147
add0 45
law 3155
refl 3151
law 3157
subst 3154 3150 45 3156 3158
addS 45 1
law 3160
subst 3126 3151 3148 3159 3161
refl 3123
law 3163
subst 3149 3123 3148 3162 3164
= 3120 147
spec 3135 0 3136
refl 3119
law 3168
subst 3166 28 45 3167 3169
subst 3122 3148 3123 3165 3170
subst 3122 3123 3118 3147 3171
subst 3121 3119 3118 3172 3169
+ 290 8
= 3174 0
+ 54 119
= 3176 196
refl 3049
law 3178
subst 3177 28 45 3167 3179
= 1753 2798
spec 2831 20 2832
spec 3181 0 3182
subst 3175 3049 3118 3180 3183
= 1763 16
= 233 0
= 0 1890
= 1890 0
= 2843 147
refl 3057
law 3190
subst 3189 1134 20 1136 3191
addS 20 1
law 3193
subst 3188 3057 130 3192 3194
refl 1871
law 3196
subst 3187 1871 130 3195 3197
subst 3186 1871 255 3137 3198
refl 131
law 3200
subst 3185 130 255 3199 3201
subst 3117 2099 3118 3184 3202
subst 3117 3118 3119 3173 3203
subst 3111 28 8 3116 3204
mp 132 3110 3205
intro 3206
mp 3109 277 3207
intro 3208
gen 3209
mp 91 277 3210
intro 3211
dne 3212
intro 3213
gen 3214
gen 3215
mp 138 3105 3216
intro 3217
+ 207 96
+ 3219 0
= 3220 117
imp 3221 83
all 3222
imp 3223 83
+ 206 111
+ 3225 0
= 3226 3219
imp 3227 83
all 3228
imp 3229 83
+ 3219 11
= 3231 117
spec 3228 11 277
+ 3225 21
= 3234 2676
+ 207 8
= 0 207
+ 206 20
= 0 3238
refl 3236
law 3240
subst 3239 3236 111 277 3241
refl 111
law 3243
subst 3237 111 3236 3242 3244
+ 3238 0
= 3234 3246
= 0 2799
refl 97
law 3249
subst 3248 97 20 277 3250
subst 2777 20 97 3251 2783
= 3234 0
+ 96 207
+ 8 3254
+ 0 3255
+ 3236 97
+ 3238 2799
= 0 3258
= 3258 0
+ 8 207
+ 3261 2676
+ 20 206
+ 8 111
+ 3263 3264
= 3265 0
+ 0 3254
+ 8 3267
spec 3082 0 3083
spec 35 3254 3269
+ 207 2676
+ 8 3271
+ 206 3264
+ 20 3273
= 3274 28
= 3273 0
+ 0 3219
+ 8 3225
= 3278 11
+ 0 206
= 2578 3280
spec 18 207 277
spec 3281 96 3282
refl 3277
law 3284
subst 3279 3219 3254 3283 3285
+ 2420 11
+ 8 2528
= 3287 3288
all 3289
spec 37 207 277
spec 3290 0 3291
spec 2580 96 3292
subst 3276 3277 3267 3286 3293
refl 3272
law 3295
subst 3275 3271 3267 3294 3296
+ 3263 0
+ 20 2578
= 3298 3299
+ 119 0
= 3301 3079
all 3302
spec 26 8 277
spec 3303 207 3304
spec 3300 2676 3305
subst 3266 3272 3268 3297 3306
subst 3266 3268 3256 3270 3307
+ 3261 97
+ 3263 2799
= 3310 3298
refl 3309
law 3312
subst 3311 97 2676 2804 3313
+ 0 2799
= 3258 3315
spec 3281 8 3282
refl 3257
law 3318
subst 3316 3236 3261 3317 3319
subst 3260 3309 3262 3314 3320
subst 3260 3262 3256 3308 3321
subst 3259 3257 3256 3322 3319
+ 3254 16
+ 111 206
+ 3325 2670
= 3326 0
+ 0 3261
+ 96 3328
+ 8 3263
+ 111 3330
= 3331 0
+ 96 3261
+ 0 3333
+ 111 3263
+ 8 3335
= 3336 11
+ 111 28
+ 20 112
= 3338 3339
spec 2814 8 2815
spec 3340 207 3341
refl 3334
law 3343
subst 3337 3333 3255 3342 3344
+ 111 11
+ 8 112
= 3346 3347
spec 2814 0 2815
spec 3348 3261 3349
subst 3332 3334 3256 3345 3350
+ 207 16
+ 96 3352
+ 206 2670
+ 111 3354
= 3355 112
= 3354 0
+ 0 3236
+ 8 3238
= 3359 11
refl 3358
law 3361
subst 3360 3236 3261 3317 3362
spec 2580 8 3292
subst 3357 3358 3328 3363 3364
refl 3353
law 3366
subst 3356 3352 3328 3365 3367
+ 3325 0
+ 111 2578
= 3369 3370
+ 3236 0
= 3372 2811
all 3373
spec 26 96 277
spec 3374 207 3375
spec 3371 16 3376
subst 3327 3353 3329 3368 3377
subst 3327 3329 3256 3351 3378
+ 3254 11
+ 3325 21
= 3381 3369
refl 3380
law 3383
subst 3382 11 16 3045 3384
+ 0 21
= 3234 3386
refl 3231
law 3388
subst 3387 3219 3254 3283 3389
subst 3253 3380 3324 3385 3390
subst 3253 3324 3256 3379 3391
subst 3253 3256 3257 3323 3392
subst 3247 97 20 3252 3393
subst 3235 3236 111 3245 3394
mp 3232 3233 3395
intro 3396
mp 3230 277 3397
intro 3398
gen 3399
mp 100 277 3400
intro 3401
dne 3402
mp 3224 277 3403
intro 3404
gen 3405
mp 115 277 3406
intro 3407
dne 3408
intro 3409
intro 3410
gen 3411
gen 3412
gen 3413
gen 3414
mp 129 3218 3415
intro 3416
= 112 20
imp 3418 83
all 3419
imp 3420 83
= 2475 96
imp 3422 83
all 3423
imp 3424 83
= 3346 20
spec 3423 11 277
+ 207 21
= 3428 0
= 3428 16
= 0 111
+ 207 20
= 0 3432
refl 2799
law 3434
subst 3433 2799 96 277 3435
refl 96
law 3437
subst 3431 96 2799 3436 3438
+ 0 3264
+ 2799 0
+ 3432 8
= 0 3442
= 3442 0
+ 3264 0
+ 20 207
+ 3446 8
= 3447 0
+ 8 2604
spec 35 111 3269
+ 20 3236
= 3451 28
spec 2477 0 2478
refl 3347
law 3454
subst 3452 112 2604 3453 3455
+ 3446 0
+ 20 2475
= 3457 3458
spec 3303 111 3304
spec 3459 0 3460
subst 3448 3347 3449 3456 3461
subst 3448 3449 3440 3450 3462
= 3442 16
spec 2477 8 2478
refl 3441
law 3466
subst 3464 2799 3264 3465 3467
subst 3444 3445 3440 3463 3468
subst 3443 3441 3440 3469 3467
+ 111 16
+ 207 2670
= 3472 0
+ 8 3432
= 3474 11
refl 3315
law 3476
subst 3475 2799 3264 3465 3477
spec 2581 0 2582
spec 2813 8 3479
subst 3473 3315 3440 3478 3480
= 3428 2475
refl 3346
law 3483
subst 3482 11 16 3045 3484
subst 3429 3471 3440 3481 3485
subst 3429 3440 3441 3470 3486
subst 3430 2799 96 3439 3487
subst 3429 97 20 3252 3488
mp 3426 3427 3489
intro 3490
mp 3425 277 3491
intro 3492
gen 3493
mp 100 277 3494
intro 3495
dne 3496
mp 3421 277 3497
intro 3498
gen 3499
mp 100 277 3500
intro 3501
dne 3502
intro 3503
intro 3504
gen 3505
gen 3506
gen 3507
mp 110 3417 3508
intro 3509
= 1179 0
spec 90 1 277
= 1134 0
subst 3513 8 0 277 1181
mp 3511 3512 3514
intro 3515
intro 3516
gen 3517
gen 3518
mp 95 3510 3519
intro 3520
spec 84 0 277
mp 6 3522 2639
intro 3523
gen 3524
mp 87 3521 3525
intro 3526
* 188 8
= 3528 0
* 0 21
* 8 188
= 3531 0
* 0 20
+ 3533 64
* 8 96
* 8 20
+ 3535 3536
= 3537 0
+ 70 64
+ 2435 3536
= 3540 2437
spec 66 0 277
spec 65 8 3542
refl 3539
law 3544
subst 3541 64 59 3543 3545
+ 0 3536
= 3537 3547
spec 65 20 3542
refl 3534
law 3550
subst 3548 3533 70 3549 3551
subst 3538 3539 77 3546 3552
* 8 97
+ 3535 59
= 3554 3555
spec 74 0 277
spec 73 20 3557
spec 3556 8 3558
subst 3532 3534 77 3553 3559
* 188 0
* 0 188
= 3561 3562
spec 66 21 277
spec 3563 0 3564
subst 3529 3530 77 3560 3565
gen 3566
gen 3567
gen 3568
mp 81 3527 3569
intro 3570
* 20 3017
* 20 147
+ 69 3573
= 3572 3574
imp 72 3575
all 3576
* 8 2
* 8 1
+ 59 3579
= 3578 3580
ind 72
* 20 1179
= 3583 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 3587 3588
* 20 1
= 0 3590
mul0 8
law 3592
refl 3579
law 3594
subst 3591 3579 1 3593 3595
refl 3586
law 3597
subst 3589 1 3579 3596 3598
= 0 3587
add0 59
law 3601
subst 3600 3586 59 3602 3598
subst 3585 3586 3580 3599 3603
= 3583 70
refl 3578
law 3606
subst 3605 2 0 961 3607
subst 3584 59 3580 3604 3608
mp 3581 3582 3609
* 96 3030
= 3611 0
* 20 12
s 21
* 96 3614
= 3615 0
+ 68 20
* 96 21
+ 3618 96
= 3619 0
+ 71 20
* 96 20
+ 3622 2435
+ 3623 96
= 3624 0
+ 70 20
+ 69 3626
+ 2435 96
+ 3622 3628
+ 3622 0
= 3629 3630
* 96 9
= 0 3632
mulS 20 0
law 3634
refl 3573
law 3636
subst 3633 3573 3626 3635 3637
refl 3627
law 3639
subst 3631 3626 3573 3638 3640
+ 3623 0
+ 3622 2437
= 3642 3643
* 111 96
+ 3645 8
+ 3646 0
+ 3645 11
= 3647 3648
all 3649
spec 26 69 277
spec 3650 70 3651
spec 3644 20 3652
subst 3625 3627 3574 3641 3653
= 3619 2676
refl 3617
law 3656
subst 3655 68 71 277 3657
subst 3620 3621 3574 3654 3658
mulS 20 11
law 3660
subst 3616 3617 3574 3659 3661
* 96 0
= 3611 3663
addS 8 0
law 3665
refl 3572
law 3667
subst 3664 3017 12 3666 3668
subst 3612 3613 3574 3662 3669
intro 3670
gen 3671
mp 3577 3610 3672
gen 3673
gen 3674
mp 75 3571 3675
intro 3676
* 8 147
* 147 8
= 3678 3679
imp 65 3680
all 3681
* 0 1
= 3683 51
ind 65
= 3579 0
= 0 358
refl 51
law 3688
subst 3687 51 1 1158 3689
mul0 0
law 3691
subst 3686 1 51 3690 3692
mp 3684 3685 3693
* 20 9
= 3695 0
+ 59 8
+ 69 20
= 3698 0
+ 64 8
* 9 20
= 0 3701
spec 62 0 277
spec 61 8 3703
refl 3679
law 3705
subst 3702 3679 3700 3704 3706
= 3698 45
refl 3697
law 3709
subst 3708 59 64 277 3710
subst 3699 3700 3679 3707 3711
mulS 8 0
law 3713
subst 3696 3697 3679 3712 3714
intro 3715
gen 3716
mp 3682 3694 3717
gen 3718
mp 67 3677 3719
intro 3720
* 9 147
+ 3678 147
= 3722 3723
imp 61 3724
all 3725
* 147 1
+ 3683 1
= 3727 3728
ind 61
* 9 1
= 3731 0
+ 3579 1
= 0 3733
add0 3683
law 3735
refl 3728
law 3737
subst 3734 3728 3683 3736 3738
= 0 3579
refl 3683
law 3741
subst 3740 3683 1 3692 3742
subst 1297 3683 3728 3739 3743
mul0 147
law 3745
subst 3732 1 3728 3744 3746
mp 3729 3730 3747
* 130 9
= 3749 0
+ 58 9
* 130 8
+ 3752 130
= 3753 0
+ 60 9
+ 69 8
+ 3756 130
= 3757 0
+ 60 8
s 3759
+ 3756 20
s 3761
= 3762 0
+ 3697 0
s 3764
+ 3698 8
s 3766
= 3767 0
+ 3697 147
+ 3698 9
= 3770 3019
= 0 3695
refl 3678
law 3773
subst 3772 3678 3697 3714 3774
refl 3769
law 3776
subst 3771 3697 3678 3775 3777
= 0 3770
addS 3697 0
law 3780
subst 3779 3769 3765 3781 3777
subst 3768 3769 3723 3778 3782
= 3762 147
+ 3756 0
+ 3588 8
= 3785 3786
+ 3622 8
+ 3788 0
+ 3630 8
= 3789 3790
all 3791
spec 32 59 277
spec 3792 0 3793
spec 3787 8 3794
refl 3760
law 3796
subst 3784 3759 3764 3795 3797
subst 3763 3765 3723 3783 3798
addS 60 8
law 3800
subst 3758 3760 3723 3799 3801
= 3753 3023
refl 3751
law 3804
subst 3803 58 60 277 3805
subst 3754 3755 3723 3802 3806
mulS 9 0
law 3808
subst 3750 3751 3723 3807 3809
intro 3810
gen 3811
mp 3726 3748 3812
gen 3813
mp 63 3721 3814
intro 3815
* 54 147
= 3817 147
imp 56 3818
all 3819
* 54 1
= 3821 1
ind 56
mul0 54
law 3824
mp 3822 3823 3825
* 54 9
= 3827 0
= 2231 0
s 1086
s 1969
= 3831 0
s 55
s 350
= 3834 147
refl 3833
law 3836
subst 3835 55 0 277 3837
= 3831 147
add0 55
law 3840
refl 3830
law 3842
subst 3839 1086 55 3841 3843
subst 3832 3833 147 3838 3844
addS 55 1
law 3846
subst 3829 3830 147 3845 3847
mulS 54 0
law 3849
subst 3828 727 147 3848 3850
intro 3851
gen 3852
mp 3820 3826 3853
mp 57 3816 3854
intro 3855
* 1 147
= 3857 1
imp 52 3858
all 3859
* 1 1
= 3861 1
ind 52
mul0 1
law 3864
mp 3862 3863 3865
* 1 9
= 3867 0
= 2301 0
add0 51
law 3870
subst 3869 51 1 277 3871
mulS 1 0
law 3873
subst 3868 537 1 3872 3874
intro 3875
gen 3876
mp 3860 3866 3877
mp 53 3856 3878
intro 3879
= 97 28
= 96 20
imp 3881 3882
= 112 11
= 111 8
imp 3884 3885
all 3886
spec 43 20 277
spec 3887 8 3888
spec 3883 0 3889
= 119 0
= 3124 0
spec 17 8 2653
subst 3892 16 11 3893 277
subst 3891 45 11 3894 3167
mp 39 3890 3895
intro 3896
gen 3897
gen 3898
gen 3899
mp 50 3880 3900
intro 3901
+ 20 147
= 3903 3017
imp 3904 40
imp 41 3905
all 3906
= 1179 2
imp 3908 88
ind 41
subst 3513 2 0 961 277
subst 187 1179 0 3911 3035
intro 3912
mp 3909 3910 3913
= 3119 12
inj 28 11
law 3916
+ 96 9
= 3918 0
subst 3919 3017 12 3666 277
= 0 3918
addS 20 0
law 3922
refl 3903
law 3924
subst 3921 3903 3119 3923 3925
subst 3122 3903 12 3920 3926
mp 3915 3917 3927
mp 39 277 3928
intro 3929
intro 3930
gen 3931
mp 3907 3914 3932
gen 3933
gen 3934
mp 44 3902 3935
intro 3936
+ 96 21
= 3938 0
+ 188 8
= 3940 0
+ 2670 0
+ 2671 0
+ 20 97
= 3943 3944
spec 3303 20 3304
spec 3945 0 3946
= 3940 16
spec 3135 8 3136
refl 22
law 3950
subst 3948 21 2670 3949 3951
subst 3941 3942 34 3947 3952
= 0 3940
+ 96 28
= 2341 3955
= 3441 3346
all 3957
spec 26 20 277
spec 3958 8 3959
spec 3956 0 3960
subst 3954 22 23 3961 3951
subst 3939 22 34 3953 3962
gen 3963
gen 3964
gen 3965
mp 38 3937 3966
intro 3967
+ 20 16
+ 119 20
= 0 3970
spec 3958 0 3959
spec 3302 8 3972
refl 29
law 3974
subst 3971 29 3969 3973 3975
= 3938 97
refl 23
law 3978
subst 3977 11 16 3045 3979
subst 3939 3969 29 3976 3980
subst 3941 23 29 3981 3961
gen 3982
gen 3983
gen 3984
mp 33 3968 3985
intro 3986
+ 21 147
+ 20 3017
= 3988 3989
imp 24 3990
all 3991
+ 11 1
+ 8 2
= 3993 3994
ind 24
+ 21 1
= 3997 0
= 21 28
= 0 1179
refl 2
law 4001
subst 4000 2 0 961 4002
refl 11
law 4004
subst 3999 0 2 4003 4005
add0 11
law 4007
subst 3998 11 3994 4006 4008
mp 3995 3996 4009
+ 188 9
= 4011 0
s 22
s 3940
= 4014 0
s 23
s 3938
= 4017 0
+ 20 12
+ 96 3614
= 4020 97
= 0 3030
subst 4022 3017 12 3666 3089
refl 4019
law 4024
subst 4021 12 3017 4023 4025
= 0 4020
addS 20 11
law 4028
subst 4027 4019 4016 4029 4025
subst 4018 4019 3989 4026 4030
= 4014 147
refl 4013
law 4033
subst 4032 22 23 277 4034
subst 4015 4016 3989 4031 4035
addS 21 0
law 4037
subst 4012 4013 3989 4036 4038
intro 4039
gen 4040
mp 3992 4010 4041
gen 4042
gen 4043
mp 27 3987 4044
intro 4045
+ 147 8
= 3017 4047
imp 17 4048
all 4049
= 2 5
ind 17
= 0 1173
refl 5
law 4054
subst 4053 5 0 2639 4055
subst 3511 0 5 4056 961
mp 4051 4052 4057
= 3614 0
s 16
+ 9 20
= 0 4061
spec 14 0 277
spec 13 8 4063
refl 4047
law 4065
subst 4062 4047 4060 4064 4066
= 3614 147
refl 12
law 4069
subst 4068 11 16 277 4070
subst 4059 4060 4047 4067 4071
subst 3031 12 4047 4072 3666
intro 4073
gen 4074
mp 4050 4058 4075
gen 4076
mp 19 4046 4077
intro 4078
+ 9 147
s 3017
= 4080 4081
imp 13 4082
all 4083
+ 147 1
= 4085 2655
ind 13
+ 9 1
= 4088 0
subst 2986 0 2 4003 2391
add0 147
law 4091
subst 4089 147 2655 4090 4092
mp 4086 4087 4093
+ 130 9
= 4095 0
s 10
s 280
= 4098 0
s 12
s 3614
= 4101 147
refl 4100
law 4103
subst 4102 12 3017 4023 4104
= 4098 147
refl 4097
law 4107
subst 4106 10 12 277 4108
subst 4099 4100 4081 4105 4109
addS 9 0
law 4111
subst 4096 4097 4081 4110 4112
intro 4113
gen 4114
mp 4084 4094 4115
gen 4116
mp 15 4079 4117
intro 4118
+ 1 147
= 4120 147
imp 6 4121
all 4122
ind 6
mp 668 4124 967
+ 1 9
= 4126 0
= 2142 147
refl 2188
law 4129
subst 4128 5 0 277 4130
addS 1 0
law 4132
subst 4127 2188 147 4131 4133
intro 4134
gen 4135
mp 4123 4125 4136
mp 7 4119 4137
intro 4138
gen 961
mp 4 4139 4140"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → (((Nat.succ 0) + n2) = n1)) → ((((∀ n3 : Nat, (((n1 + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → False)) → False) → (((n1 = 0) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (Nat.succ n0)) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n3 : Nat, ((n1 + n3) = (Nat.succ 0))) → (n2 = 0))) → (((n1 = 0) → False) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = (Nat.succ n0))) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)))))))) :=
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
