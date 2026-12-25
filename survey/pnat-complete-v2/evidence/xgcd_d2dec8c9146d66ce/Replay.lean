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
  peanis_table% "v n4
v n1
+ 0 1
* 0 1
+ 2 3
v n3
v n2
* 5 6
= 4 7
v n0
* 6 9
+ 10 1
+ 11 0
* 11 0
+ 12 13
s 0
* 15 9
+ 16 5
* 6 17
= 14 18
imp 8 19
all 20
all 21
all 22
all 23
all 24"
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
* 39 1
= 40 1
all 41
* 6 1
* 5 1
+ 44 1
= 43 45
all 46
all 47
* 1 5
= 44 49
all 50
all 51
* 17 8
* 17 5
* 17 1
+ 54 55
= 53 56
all 57
all 58
all 59
* 18 1
+ 55 44
= 61 62
all 63
all 64
all 65
* 54 1
* 17 44
= 67 68
all 69
all 70
all 71
v n3
* 73 5
+ 74 17
v n5
+ 75 76
* 75 76
+ 77 78
= 79 1
v n4
+ 81 5
* 81 5
+ 82 83
s 81
* 85 17
* 86 1
+ 84 87
* 85 1
+ 89 73
* 17 90
+ 76 17
* 76 17
+ 92 93
s 76
* 95 73
* 96 5
+ 94 97
= 98 1
* 73 17
+ 100 87
* 81 73
+ 102 97
= 103 1
* 1 17
* 17 81
* 1 106
* 17 73
+ 107 108
+ 105 109
* 95 5
+ 111 81
* 73 112
= 1 113
= 113 1
* 1 81
+ 116 73
+ 1 117
* 17 118
* 5 76
+ 120 81
+ 5 121
* 73 122
= 123 1
* 17 117
+ 55 125
* 73 121
+ 74 127
= 128 1
+ 105 125
* 5 73
+ 131 127
+ 131 1
= 132 133
= 127 1
* 17 116
+ 136 108
* 73 120
* 73 81
+ 138 139
+ 1 139
= 140 141
= 138 1
* 105 81
* 131 1
* 73 1
* 5 146
= 145 147
hyp
spec 71 1 149
spec 70 17 150
spec 148 81 151
* 55 81
* 74 76
* 1 76
= 154 155
* 1 73
= 146 157
spec 51 17 149
spec 158 1 159
refl 153
law 161
subst 156 55 105 160 162
= 1 154
* 74 1
* 73 44
= 165 166
* 83 1
* 81 44
= 168 169
all 170
spec 71 17 149
spec 171 1 172
spec 167 81 173
subst 164 153 136 174 162
subst 143 153 144 163 175
subst 143 144 107 152 176
refl 137
law 178
subst 142 136 107 177 179
+ 120 1
* 73 181
+ 138 146
= 182 183
* 81 8
* 81 1
+ 83 186
= 185 187
all 188
spec 59 17 149
spec 189 116 190
spec 184 73 191
subst 135 137 109 180 192
refl 130
law 194
subst 134 125 109 193 195
+ 1 127
= 128 197
refl 126
law 199
subst 198 55 105 160 200
subst 129 130 110 196 201
* 73 8
+ 74 146
= 203 204
spec 189 1 190
spec 205 117 206
subst 124 126 110 202 207
= 113 146
= 112 1
+ 1 116
+ 211 73
+ 5 120
+ 213 1
+ 5 181
= 214 215
spec 23 1 149
spec 22 116 217
spec 216 73 218
+ 1 81
= 112 220
= 111 1
+ 39 81
* 223 1
+ 39 76
* 225 5
= 226 1
+ 40 186
* 39 5
* 76 5
+ 229 230
= 231 1
+ 1 186
+ 5 230
= 234 8
* 76 1
= 236 155
spec 51 81 149
spec 237 1 238
refl 233
law 240
subst 235 186 116 239 241
+ 1 230
= 231 243
spec 41 1 149
refl 228
law 246
subst 244 40 1 245 247
subst 232 233 211 242 248
* 225 1
+ 40 236
= 250 251
+ 39 5
* 253 1
+ 40 44
= 254 255
all 256
spec 65 39 149
spec 257 81 258
spec 252 1 259
subst 227 228 211 249 260
= 111 49
= 95 1
+ 81 39
+ 76 1
+ 1 76
= 265 266
spec 15 81 149
spec 267 39 268
+ 76 39
= 1 270
= 270 1
+ 81 0
s 273
+ 76 0
s 275
s 1
= 276 277
add0 81
law 279
refl 274
law 281
subst 278 273 81 280 282
addS 81 0
law 284
subst 272 274 85 283 285
refl 264
law 287
subst 271 264 85 286 288
subst 263 264 223 269 289
refl 89
law 291
subst 262 85 223 290 292
subst 222 224 211 261 293
refl 90
law 295
subst 221 89 211 294 296
subst 210 212 118 219 297
refl 91
law 299
subst 209 90 118 298 300
subst 115 119 110 208 301
subst 114 91 110 302 300
+ 105 107
+ 108 304
* 73 76
* 5 306
+ 131 307
+ 139 308
= 309 1
+ 108 107
+ 105 311
+ 139 307
+ 131 313
= 314 133
+ 139 1
= 316 141
spec 15 108 149
spec 317 107 318
refl 312
law 320
subst 315 311 109 319 321
+ 139 133
+ 131 316
= 323 324
* 81 76
+ 326 8
+ 326 1
+ 5 328
= 327 329
all 330
spec 34 108 149
spec 331 105 332
spec 325 107 333
subst 310 312 110 322 334
+ 108 87
+ 139 97
= 337 316
= 97 1
+ 17 106
* 340 1
+ 73 306
* 342 5
= 343 1
* 106 1
+ 55 345
* 306 5
+ 74 347
= 348 1
+ 105 345
+ 131 347
= 351 133
= 347 1
* 17 186
* 73 230
= 355 146
refl 354
law 357
subst 356 186 116 239 358
* 306 1
* 73 236
= 360 361
spec 171 81 172
spec 362 1 363
subst 353 354 136 359 364
subst 353 136 107 177 365
refl 350
law 367
subst 352 345 107 366 368
+ 1 347
= 348 370
refl 346
law 372
subst 371 55 105 160 373
subst 349 350 304 369 374
* 342 1
+ 146 360
= 376 377
* 82 1
+ 186 44
= 379 380
all 381
spec 65 17 149
spec 382 106 383
spec 378 1 384
subst 344 346 304 375 385
= 97 49
= 96 1
* 223 17
* 225 73
= 390 1
* 39 17
* 81 17
+ 392 393
* 39 73
* 76 73
+ 395 396
= 397 1
+ 17 393
+ 73 396
+ 73 1
= 400 401
spec 237 17 238
refl 399
law 404
subst 402 393 106 403 405
+ 1 396
= 397 407
spec 41 17 149
refl 394
law 410
subst 408 392 17 409 411
subst 398 399 340 406 412
spec 252 17 259
subst 391 394 340 413 414
= 96 157
refl 86
law 417
subst 416 85 223 290 418
subst 388 389 340 415 419
refl 87
law 421
subst 387 86 340 420 422
subst 339 341 304 386 423
refl 336
law 425
subst 338 87 304 424 426
+ 1 97
= 103 428
= 186 116
spec 51 73 149
spec 430 17 431
refl 101
law 433
subst 429 100 108 432 434
subst 104 336 305 427 435
subst 104 305 110 335 436
subst 104 110 91 303 437
= 98 428
refl 88
law 440
subst 439 84 100 149 441
subst 99 101 91 438 442
* 5 81
+ 444 81
+ 5 445
+ 107 446
+ 105 447
= 1 98
+ 446 304
* 17 76
+ 451 76
+ 17 452
+ 453 308
= 454 1
+ 107 445
+ 105 456
+ 5 457
+ 307 452
+ 131 459
+ 17 460
= 461 1
+ 5 456
+ 105 463
+ 17 459
+ 131 465
= 466 133
+ 307 1
+ 17 468
+ 307 25
= 469 470
+ 73 8
+ 5 401
= 472 473
all 474
spec 34 5 149
spec 475 107 476
spec 471 445 477
refl 464
law 479
subst 467 463 447 478 480
+ 17 133
+ 131 25
= 482 483
spec 475 105 476
spec 484 456 485
subst 462 464 448 481 486
+ 445 304
+ 5 488
+ 452 308
+ 17 490
= 491 25
= 490 1
+ 107 81
+ 105 494
+ 444 495
+ 307 76
+ 131 497
+ 451 498
= 499 1
+ 444 494
+ 105 501
+ 451 497
+ 131 503
= 504 133
+ 451 468
+ 451 1
+ 307 507
= 506 508
v n6
* 73 510
+ 511 8
+ 511 1
+ 5 513
= 512 514
all 515
spec 34 444 149
spec 516 107 517
spec 509 81 518
refl 502
law 520
subst 505 501 456 519 521
+ 451 133
+ 131 507
= 523 524
spec 516 105 517
spec 525 494 526
subst 500 502 457 522 527
+ 81 304
+ 444 529
+ 76 308
+ 451 531
= 532 507
= 531 1
+ 81 107
+ 105 535
+ 76 307
+ 131 537
= 538 133
spec 267 107 268
refl 536
law 541
subst 539 535 494 540 542
+ 76 133
+ 131 265
= 544 545
+ 510 8
+ 510 1
+ 5 548
= 547 549
all 550
spec 34 81 149
spec 551 105 552
spec 546 107 553
subst 534 536 495 543 554
refl 530
law 556
subst 533 529 495 555 557
+ 452 1
+ 451 265
= 559 560
+ 511 5
+ 562 1
= 563 512
all 564
spec 23 444 149
spec 565 81 566
spec 561 304 567
subst 493 530 496 558 568
subst 493 496 457 528 569
refl 489
law 571
subst 492 488 457 570 572
+ 453 1
+ 17 559
= 574 575
+ 73 5
+ 577 1
= 578 472
all 579
spec 23 5 149
spec 580 445 581
spec 576 304 582
subst 455 489 458 573 583
subst 455 458 448 487 584
+ 446 87
+ 453 97
= 587 574
refl 586
law 589
subst 588 87 304 424 590
= 94 1
+ 5 81
+ 593 444
+ 17 76
+ 595 451
= 596 1
+ 81 444
+ 5 598
+ 76 451
+ 17 600
= 601 25
spec 267 444 268
refl 599
law 604
subst 602 598 445 603 605
+ 595 1
+ 17 265
= 607 608
spec 580 81 581
spec 609 444 610
subst 597 599 446 606 611
+ 593 83
+ 595 93
= 614 607
spec 237 5 238
refl 613
law 617
subst 615 83 444 616 618
+ 1 93
= 94 620
spec 267 5 268
refl 84
law 623
subst 621 82 593 622 624
subst 592 613 594 619 625
subst 592 594 446 612 626
subst 439 84 446 627 441
subst 99 586 450 591 628
subst 99 450 448 585 629
subst 449 88 448 630 441
+ 105 593
+ 107 444
+ 632 633
+ 131 595
+ 307 451
+ 635 636
= 637 1
+ 593 633
+ 105 639
+ 595 636
+ 131 641
= 642 133
= 641 1
+ 81 633
+ 5 645
+ 76 636
+ 17 647
= 648 25
= 647 1
+ 107 598
+ 307 600
= 652 468
refl 651
law 654
subst 653 598 445 603 655
+ 76 468
+ 307 265
= 657 658
spec 551 107 552
spec 659 444 660
subst 650 651 456 656 661
refl 646
law 663
subst 649 645 456 662 664
spec 609 633 610
subst 644 646 463 665 666
subst 644 463 447 478 667
refl 640
law 669
subst 643 639 447 668 670
+ 635 1
+ 131 607
= 672 673
+ 106 5
+ 675 1
+ 106 8
= 676 677
all 678
spec 23 105 149
spec 679 593 680
spec 674 633 681
subst 638 640 448 671 682
+ 55 5
* 684 81
+ 632 685
+ 635 78
= 687 672
= 78 1
+ 105 5
* 690 81
+ 131 17
* 692 76
= 693 1
+ 144 444
* 131 76
+ 696 451
+ 1 451
= 697 698
refl 695
law 700
subst 699 144 107 152 701
* 692 1
+ 145 55
= 703 704
* 675 1
+ 345 44
= 706 707
all 708
spec 65 105 149
spec 709 5 710
spec 705 81 711
subst 694 695 633 702 712
= 78 155
+ 1 17
= 75 715
refl 684
law 717
subst 716 55 105 160 718
refl 685
law 720
subst 714 684 690 719 721
subst 689 691 633 713 722
refl 686
law 724
subst 688 685 633 723 725
+ 1 78
= 79 727
+ 684 81
= 77 1
+ 690 81
+ 692 1
= 732 483
spec 679 5 680
spec 733 81 734
= 77 266
refl 729
law 737
subst 736 684 690 719 738
subst 730 731 632 735 739
+ 729 685
refl 741
law 742
subst 728 729 632 740 743
subst 80 686 634 726 744
subst 80 634 448 683 745
subst 80 448 88 631 746
subst 80 88 91 443 747
intro 748
gen 749
gen 750
gen 751
gen 752
gen 753
intro 754
* 54 277
* 5 277
* 17 757
= 756 758
imp 69 759
all 760
* 44 0
* 1 0
* 5 763
= 762 764
ind 69
* 54 0
= 767 1
= 0 1
* 5 0
* 17 0
= 771 55
= 1 770
mul0 1
law 774
refl 763
law 776
subst 773 763 0 775 777
refl 770
law 779
subst 772 0 763 778 780
= 1 771
mul0 5
law 783
subst 782 770 0 784 780
subst 769 770 764 781 785
mul0 44
law 787
subst 768 0 764 786 788
mp 765 766 789
* 100 6
= 791 1
+ 67 54
* 100 5
+ 794 100
= 795 1
+ 68 54
* 73 54
+ 798 100
= 799 1
+ 44 5
* 17 801
+ 54 17
* 73 803
= 804 146
* 17 6
= 1 806
mulS 5 1
law 808
refl 757
law 810
subst 807 757 801 809 811
refl 802
law 813
subst 805 801 757 812 814
= 1 804
+ 54 1
* 73 817
+ 798 146
= 818 819
spec 189 44 190
spec 820 5 821
subst 816 802 797 822 814
subst 800 802 758 815 823
+ 1 100
= 795 825
refl 793
law 827
subst 826 67 68 149 828
subst 796 797 758 824 829
mulS 54 1
law 831
subst 792 793 758 830 832
intro 833
gen 834
mp 761 790 835
gen 836
gen 837
mp 72 755 838
intro 839
+ 73 17
* 841 5
= 842 1
* 1 18
* 5 841
= 845 1
+ 105 49
* 5 17
+ 131 848
= 849 1
+ 55 49
+ 74 848
+ 74 1
= 852 853
spec 51 1 149
spec 50 5 855
refl 851
law 857
subst 854 49 44 856 858
+ 1 848
= 849 860
spec 50 17 855
refl 847
law 863
subst 861 105 55 862 864
subst 850 851 62 859 865
* 5 401
+ 131 44
= 867 868
spec 59 1 149
spec 58 17 870
spec 869 5 871
subst 846 847 62 866 872
* 841 1
* 1 841
= 874 875
spec 51 18 149
spec 876 1 877
subst 843 844 62 873 878
gen 879
gen 880
gen 881
mp 66 840 882
intro 883
+ 5 277
* 17 885
* 17 277
+ 54 887
= 886 888
imp 57 889
all 890
+ 1 0
* 5 892
+ 44 770
= 893 894
ind 57
+ 5 0
* 17 897
= 898 1
= 54 1
+ 44 0
+ 54 0
= 902 817
refl 901
law 904
subst 903 0 770 785 905
= 1 902
add0 44
law 908
subst 907 901 44 909 905
subst 900 901 894 906 910
= 898 55
add0 1
law 913
refl 893
law 915
subst 912 892 1 914 916
subst 899 44 894 911 917
mp 895 896 918
+ 17 6
* 73 920
= 921 1
* 17 9
s 18
* 73 924
= 925 1
+ 53 17
* 73 18
+ 928 73
= 929 1
+ 56 17
+ 100 74
+ 932 73
= 933 1
+ 55 17
+ 54 935
+ 74 73
+ 100 937
+ 100 1
= 938 939
* 73 6
= 1 941
mulS 17 1
law 943
refl 887
law 945
subst 942 887 935 944 946
refl 936
law 948
subst 940 935 887 947 949
+ 932 1
+ 100 853
= 951 952
+ 102 5
+ 954 1
+ 102 8
= 955 956
all 957
spec 23 54 149
spec 958 55 959
spec 953 17 960
subst 934 936 888 950 961
+ 1 73
= 929 963
refl 927
law 965
subst 964 53 56 149 966
subst 930 931 888 962 967
mulS 17 8
law 969
subst 926 927 888 968 970
= 921 146
addS 5 1
law 973
refl 886
law 975
subst 972 885 9 974 976
subst 922 923 888 971 977
intro 978
gen 979
mp 891 919 980
gen 981
gen 982
mp 60 884 983
intro 984
* 277 5
= 757 986
imp 50 987
all 988
= 763 36
ind 50
= 770 1
* 0 5
= 1 993
spec 37 1 149
refl 36
law 996
subst 994 36 0 995 997
subst 992 0 36 998 775
mp 990 991 999
= 806 1
= 803 1
+ 49 5
* 6 17
= 1 1004
spec 47 1 149
spec 46 5 1006
refl 986
law 1008
subst 1005 986 1003 1007 1009
= 803 715
refl 801
law 1012
subst 1011 44 49 149 1013
subst 1002 1003 986 1010 1014
subst 1001 801 986 1015 809
intro 1016
gen 1017
mp 989 1000 1018
gen 1019
mp 52 985 1020
intro 1021
* 6 277
+ 757 277
= 1023 1024
imp 46 1025
all 1026
* 277 0
+ 763 0
= 1028 1029
ind 46
* 6 0
= 1032 1
+ 770 0
= 1 1034
add0 763
law 1036
refl 1029
law 1038
subst 1035 1029 763 1037 1039
subst 769 763 1029 1040 778
mul0 277
law 1042
subst 1033 0 1029 1041 1043
mp 1030 1031 1044
s 17
* 1046 6
= 1047 1
+ 43 6
* 1046 5
+ 1050 1046
= 1051 1
+ 45 6
+ 54 5
+ 1054 1046
= 1055 1
+ 45 5
s 1057
+ 1054 17
s 1059
= 1060 1
+ 801 1
s 1062
+ 803 5
s 1064
= 1065 1
+ 801 277
+ 803 6
+ 1 6
= 1068 1069
refl 1067
law 1071
subst 1070 801 757 812 1072
= 1 1068
addS 801 1
law 1075
subst 1074 1067 1063 1076 1072
subst 1066 1067 1024 1073 1077
= 1060 277
+ 1054 1
+ 817 5
= 1080 1081
+ 100 5
+ 1083 1
+ 939 5
= 1084 1085
all 1086
spec 29 44 149
spec 1087 1 1088
spec 1082 5 1089
refl 1058
law 1091
subst 1079 1057 1062 1090 1092
subst 1061 1063 1024 1078 1093
addS 45 5
law 1095
subst 1056 1058 1024 1094 1096
+ 1 1046
= 1051 1098
refl 1049
law 1100
subst 1099 43 45 149 1101
subst 1052 1053 1024 1097 1102
mulS 6 1
law 1104
subst 1048 1049 1024 1103 1105
intro 1106
gen 1107
mp 1027 1045 1108
gen 1109
mp 48 1022 1110
intro 1111
* 39 277
= 1113 277
imp 41 1114
all 1115
* 39 0
= 1117 0
ind 41
mul0 39
law 1120
mp 1118 1119 1121
* 39 6
= 1123 1
+ 40 39
+ 229 39
= 1126 1
+ 40 0
s 1128
+ 229 0
s 1130
= 1131 1
s 40
s 229
= 1134 277
refl 1133
law 1136
subst 1135 40 1 149 1137
= 1131 277
add0 40
law 1140
refl 1129
law 1142
subst 1139 1128 40 1141 1143
subst 1132 1133 277 1138 1144
addS 40 0
law 1146
subst 1127 1129 277 1145 1147
mulS 39 1
law 1149
subst 1124 1125 277 1148 1150
intro 1151
gen 1152
mp 1116 1122 1153
mp 42 1112 1154
intro 1155
* 0 277
= 1157 0
imp 37 1158
all 1159
* 0 0
= 1161 0
ind 37
mul0 0
law 1164
mp 1162 1163 1165
* 0 6
= 1167 1
+ 36 0
+ 993 0
= 1170 1
add0 36
law 1172
subst 1171 36 0 149 1173
mulS 0 1
law 1175
subst 1168 1169 0 1174 1176
intro 1177
gen 1178
mp 1160 1166 1179
mp 38 1156 1180
intro 1181
+ 73 18
= 1183 1
+ 841 5
= 1185 1
+ 5 17
+ 1187 1
+ 17 73
+ 1189 1
+ 17 401
= 1190 1191
spec 580 17 581
spec 1192 1 1193
= 1185 13
= 401 963
spec 15 17 149
spec 1196 5 1197
refl 19
law 1199
subst 1195 18 1187 1198 1200
subst 1186 1188 31 1194 1201
= 1 1185
+ 841 1
+ 73 25
= 1204 1205
+ 82 1
+ 81 8
= 1207 1208
all 1209
spec 23 17 149
spec 1210 5 1211
spec 1206 1 1212
subst 1203 19 20 1213 1200
subst 1184 19 31 1202 1214
gen 1215
gen 1216
gen 1217
mp 35 1182 1218
intro 1219
+ 17 13
+ 577 17
= 1 1222
spec 1210 1 1211
spec 579 5 1224
refl 26
law 1226
subst 1223 26 1221 1225 1227
= 1183 401
= 25 715
spec 15 5 149
spec 1230 1 1231
refl 20
law 1233
subst 1229 8 13 1232 1234
subst 1184 1221 26 1228 1235
subst 1186 20 26 1236 1213
gen 1237
gen 1238
gen 1239
mp 30 1220 1240
intro 1241
+ 18 277
+ 17 885
= 1243 1244
imp 21 1245
all 1246
+ 8 0
+ 5 892
= 1248 1249
ind 21
+ 18 0
= 1252 1
= 18 25
= 1 897
refl 892
law 1256
subst 1255 892 1 914 1257
refl 8
law 1259
subst 1254 1 892 1258 1260
add0 8
law 1262
subst 1253 8 1249 1261 1263
mp 1250 1251 1264
+ 841 6
= 1266 1
s 19
s 1185
= 1269 1
s 20
s 1183
= 1272 1
+ 17 9
+ 73 924
= 1275 401
= 1 920
refl 885
law 1278
subst 1277 885 9 974 1279
refl 1274
law 1281
subst 1276 9 885 1280 1282
= 1 1275
addS 17 8
law 1285
subst 1284 1274 1271 1286 1282
subst 1273 1274 1244 1283 1287
= 1269 277
refl 1268
law 1290
subst 1289 19 20 149 1291
subst 1270 1271 1244 1288 1292
addS 18 1
law 1294
subst 1267 1268 1244 1293 1295
intro 1296
gen 1297
mp 1247 1265 1298
gen 1299
gen 1300
mp 24 1242 1301
intro 1302
+ 277 5
= 885 1304
imp 14 1305
all 1306
= 892 2
ind 14
= 897 1
+ 0 5
= 1 1311
spec 3 1 149
refl 2
law 1314
subst 1312 2 1 1313 1315
subst 1310 1 2 1316 914
mp 1308 1309 1317
= 920 1
= 924 1
s 13
+ 6 17
= 1 1322
spec 11 1 149
spec 10 5 1324
refl 1304
law 1326
subst 1323 1304 1321 1325 1327
= 924 277
refl 9
law 1330
subst 1329 8 13 149 1331
subst 1320 1321 1304 1328 1332
subst 1319 9 1304 1333 974
intro 1334
gen 1335
mp 1307 1318 1336
gen 1337
mp 16 1303 1338
intro 1339
+ 6 277
s 885
= 1341 1342
imp 10 1343
all 1344
+ 277 0
s 892
= 1346 1347
ind 10
+ 6 0
= 1350 1
= 6 277
refl 277
law 1353
subst 1352 1 892 1258 1354
add0 277
law 1356
subst 1351 277 1347 1355 1357
mp 1348 1349 1358
+ 1046 6
= 1360 1
s 7
+ 1046 5
s 1363
= 1364 1
s 9
s 924
= 1367 277
refl 1366
law 1369
subst 1368 9 885 1280 1370
= 1364 277
refl 1362
law 1373
subst 1372 7 9 149 1374
subst 1365 1366 1342 1371 1375
addS 6 1
law 1377
subst 1361 1362 1342 1376 1378
intro 1379
gen 1380
mp 1345 1359 1381
gen 1382
mp 12 1340 1383
intro 1384
+ 0 277
= 1386 277
imp 3 1387
all 1388
+ 0 0
= 1390 0
ind 3
add0 0
law 1393
mp 1391 1392 1394
+ 0 6
= 1396 1
s 2
s 1311
= 1399 277
refl 1398
law 1401
subst 1400 2 1 149 1402
addS 0 1
law 1404
subst 1397 1398 277 1403 1405
intro 1406
gen 1407
mp 1389 1395 1408
mp 4 1385 1409"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((n0 + n3) + (n0 * n3)) = (n1 * n2)) → (((((n2 * n4) + n3) + n0) + (((n2 * n4) + n3) * n0)) = (n2 * (((Nat.succ n0) * n4) + n1))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((n0 + n3) + (n0 * n3)) = (n1 * n2)) → (((((n2 * n4) + n3) + n0) + (((n2 * n4) + n3) * n0)) = (n2 * (((Nat.succ n0) * n4) + n1))))))))) :=
  exportedNegative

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
