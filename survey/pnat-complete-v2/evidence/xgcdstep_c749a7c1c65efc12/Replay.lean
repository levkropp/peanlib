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
  peanis_table% "v n3
s 0
v n2
* 1 2
v n1
+ 3 4
v n4
s 6
= 5 7
z
= 4 9
bot
imp 10 11
s 9
v n0
+ 13 14
= 15 2
imp 16 11
all 17
imp 18 11
= 15 4
imp 19 20
+ 2 14
= 22 13
imp 23 11
all 24
imp 25 11
= 14 9
imp 26 27
imp 28 11
imp 21 29
imp 30 11
v n6
* 32 2
v n5
s 34
+ 33 35
* 36 1
s 14
* 32 38
+ 37 39
* 32 7
* 35 1
+ 41 42
= 40 43
v n8
s 45
* 46 2
v n7
+ 47 48
* 49 1
* 46 38
+ 50 51
* 46 7
* 48 1
+ 53 54
= 52 55
imp 56 11
imp 44 57
imp 58 11
imp 31 59
imp 12 60
imp 8 61
all 62
all 63
all 64
all 65
all 66
all 67
all 68
all 69
all 70"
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
* 0 54
= 55 0
all 56
* 54 0
= 58 0
all 59
* 9 0
* 8 0
+ 62 0
= 61 63
all 64
all 65
* 0 8
= 62 67
all 68
all 69
* 20 11
* 20 8
* 20 0
+ 72 73
= 71 74
all 75
all 76
all 77
* 21 0
+ 73 62
= 79 80
all 81
all 82
all 83
* 72 0
* 20 62
= 85 86
all 87
all 88
all 89
= 5 8
bot
imp 91 92
all 93
imp 94 92
all 95
= 8 0
= 28 8
imp 98 92
all 99
imp 100 92
imp 97 101
all 102
all 103
v n3
+ 105 0
= 106 20
imp 107 92
all 108
imp 109 92
= 106 8
imp 111 92
all 112
imp 113 92
imp 101 114
imp 110 115
all 116
all 117
all 118
v n4
+ 120 0
= 121 105
imp 122 92
all 123
imp 124 92
+ 120 20
+ 126 0
+ 105 8
= 127 128
imp 129 92
all 130
imp 131 92
imp 101 132
imp 125 133
all 134
all 135
all 136
all 137
s 20
+ 139 0
= 140 9
imp 141 92
all 142
imp 143 92
imp 101 144
all 145
all 146
= 10 8
imp 148 92
all 149
imp 150 92
imp 151 92
all 152
= 0 1
imp 154 92
s 0
= 8 156
imp 157 92
all 158
imp 159 92
imp 155 160
all 161
imp 101 92
= 11 20
imp 164 92
all 165
imp 166 92
imp 163 167
all 168
all 169
imp 97 92
= 140 8
imp 172 92
all 173
imp 174 92
imp 171 175
imp 101 176
all 177
all 178
imp 167 97
imp 101 180
all 181
all 182
= 10 20
imp 184 92
all 185
imp 186 92
imp 163 187
all 188
all 189
imp 175 92
imp 191 167
all 192
all 193
= 105 8
= 20 0
+ 105 20
= 197 11
imp 196 198
imp 195 199
all 200
all 201
all 202
all 203
+ 54 0
= 156 205
all 206
* 1 20
+ 208 0
= 8 209
imp 97 210
all 211
all 212
all 213
v n6
v n5
+ 215 216
= 217 20
+ 120 105
= 219 8
* 215 0
+ 221 120
* 216 0
+ 223 105
+ 222 224
+ 73 8
= 225 226
imp 220 227
imp 218 228
all 229
all 230
all 231
all 232
all 233
all 234
all 235
= 156 8
v n8
s 238
* 239 20
v n7
+ 240 241
s 105
* 242 243
* 239 156
+ 244 245
s 120
* 239 247
* 241 243
+ 248 249
= 246 250
* 215 20
s 216
+ 252 253
* 254 243
* 215 156
+ 255 256
* 215 247
* 253 243
+ 258 259
= 257 260
hyp
* 241 105
s 215
+ 263 264
* 265 247
* 241 9
+ 266 267
= 268 0
* 215 8
+ 255 270
* 241 20
+ 266 272
= 273 0
* 243 20
+ 275 8
* 215 276
+ 277 259
* 247 105
+ 279 20
* 241 280
* 264 247
+ 281 282
* 241 0
+ 284 282
= 283 285
refl 278
law 287
subst 286 276 247 262 288
* 8 215
* 105 215
* 20 291
* 20 215
* 105 216
+ 294 216
+ 105 295
+ 293 296
+ 292 297
+ 290 298
+ 54 299
= 0 283
= 283 0
+ 292 293
+ 290 303
+ 54 296
+ 304 305
* 20 241
* 120 241
* 105 308
* 105 241
+ 309 310
+ 307 311
* 120 215
+ 313 215
+ 120 314
+ 54 315
+ 312 316
= 317 0
+ 54 298
+ 290 319
+ 307 205
+ 307 0
+ 54 322
= 321 323
* 105 238
+ 325 11
+ 325 0
+ 8 327
= 326 328
all 329
spec 37 290 262
spec 330 54 331
spec 324 298 332
+ 303 305
+ 290 334
+ 311 316
+ 307 336
= 337 322
= 336 0
+ 54 297
+ 292 340
+ 309 205
+ 309 0
+ 54 343
= 342 344
* 216 238
* 120 346
+ 347 11
+ 347 0
+ 8 349
= 348 350
all 351
spec 37 292 262
spec 352 54 353
spec 345 297 354
+ 293 305
+ 292 356
+ 310 316
+ 309 358
= 359 343
+ 310 205
+ 310 0
+ 54 362
= 361 363
* 120 238
+ 365 11
+ 365 0
+ 8 367
= 366 368
all 369
spec 37 293 262
spec 370 54 371
spec 364 296 372
refl 357
law 374
subst 360 356 340 373 375
+ 311 0
+ 309 362
= 377 378
+ 347 8
+ 380 0
= 381 348
all 382
spec 26 292 262
spec 383 293 384
spec 379 305 385
subst 339 357 341 376 386
subst 339 341 319 355 387
refl 335
law 389
subst 338 334 319 388 390
+ 312 0
+ 307 377
= 392 393
+ 325 8
+ 395 0
= 396 326
all 397
spec 26 290 262
spec 398 303 399
spec 394 305 400
subst 318 335 320 391 401
subst 318 320 300 333 402
+ 304 259
+ 312 282
= 405 392
= 282 0
+ 54 216
+ 54 105
* 408 409
+ 54 215
+ 54 120
* 411 412
= 413 0
+ 409 295
+ 412 0
+ 54 121
= 416 417
+ 54 8
+ 419 0
+ 54 11
= 420 421
all 422
spec 26 54 262
spec 423 105 424
spec 418 295 425
* 54 409
* 216 409
+ 427 428
* 54 412
* 215 412
+ 430 431
= 432 0
+ 409 428
+ 412 431
= 435 416
= 431 0
+ 216 294
+ 215 0
+ 0 215
= 439 440
spec 18 216 262
spec 441 294 442
* 216 54
* 216 105
+ 444 445
* 215 54
* 215 120
+ 447 448
= 449 0
+ 216 445
+ 215 448
= 452 439
* 0 215
= 221 454
spec 69 216 262
spec 455 105 456
refl 451
law 458
subst 453 445 294 457 459
+ 0 448
= 449 461
spec 56 216 262
refl 446
law 464
subst 462 444 216 463 465
subst 450 451 438 460 466
* 215 205
+ 447 221
= 468 469
* 241 11
* 241 8
+ 472 284
= 471 473
all 474
spec 77 216 262
spec 475 54 476
spec 470 105 477
subst 437 446 438 467 478
subst 437 438 295 443 479
refl 434
law 481
subst 436 428 295 480 482
+ 0 431
= 432 484
= 430 0
* 54 54
* 54 105
+ 487 488
* 54 120
+ 487 490
= 491 0
+ 54 488
+ 54 490
= 494 205
spec 59 105 262
refl 493
law 497
subst 495 488 105 496 498
+ 0 490
= 491 500
spec 59 54 262
refl 489
law 503
subst 501 487 54 502 504
subst 492 493 409 499 505
* 54 205
+ 487 58
= 507 508
* 54 11
* 54 8
+ 511 58
= 510 512
all 513
spec 77 54 262
spec 514 54 515
spec 509 105 516
subst 486 489 409 506 517
refl 429
law 519
subst 485 427 409 518 520
subst 433 434 415 483 521
* 411 0
+ 58 221
= 523 524
* 419 0
+ 58 62
= 526 527
all 528
spec 83 54 262
spec 529 216 530
spec 525 409 531
subst 414 429 415 522 532
subst 414 415 305 426 533
* 408 243
* 411 247
= 536 523
= 247 0
+ 105 54
+ 0 120
= 121 540
spec 18 105 262
spec 541 54 542
+ 120 54
= 0 544
= 544 0
+ 105 1
s 547
+ 120 1
s 549
= 550 156
add0 105
law 552
refl 548
law 554
subst 551 547 105 553 555
addS 105 1
law 557
subst 546 548 243 556 558
refl 539
law 560
subst 545 539 243 559 561
subst 538 539 409 543 562
refl 535
law 564
subst 537 243 409 563 565
* 0 247
= 282 567
= 264 0
+ 216 54
spec 441 54 442
+ 215 54
= 0 572
= 572 0
+ 216 1
s 575
+ 215 1
s 577
= 578 156
add0 216
law 580
refl 576
law 582
subst 579 575 216 581 583
addS 216 1
law 585
subst 574 576 253 584 586
refl 570
law 588
subst 573 570 253 587 589
subst 569 570 408 571 590
refl 259
law 592
subst 568 253 408 591 593
subst 407 535 410 566 594
subst 407 410 305 534 595
refl 404
law 597
subst 406 259 305 596 598
+ 0 282
= 283 600
= 281 0
* 20 105
+ 20 603
+ 8 604
* 215 605
* 105 120
+ 105 607
+ 20 608
* 241 609
= 610 0
* 215 604
+ 270 612
* 241 608
+ 272 614
= 615 0
+ 290 612
+ 307 614
= 618 322
= 614 0
+ 293 292
+ 0 310
= 362 622
spec 18 293 262
spec 623 292 624
* 215 603
+ 252 626
* 241 607
+ 263 628
= 629 0
+ 293 626
+ 310 628
= 632 362
= 628 0
* 215 105
* 20 635
* 241 120
* 105 637
* 105 0
= 638 639
* 0 241
= 284 641
spec 69 215 262
spec 642 105 643
refl 636
law 645
subst 640 635 291 644 646
* 293 105
* 310 0
* 105 284
= 649 650
* 120 8
* 652 0
* 120 62
= 653 654
all 655
spec 89 20 262
spec 656 215 657
spec 651 105 658
* 252 105
* 263 120
* 0 120
= 661 662
spec 642 20 643
refl 660
law 665
subst 663 252 293 664 666
= 0 661
* 263 0
* 241 639
= 669 670
* 238 8
* 672 0
* 238 62
= 673 674
all 675
spec 89 215 262
spec 676 20 677
spec 671 105 678
subst 668 660 626 679 666
subst 634 660 648 667 680
subst 634 648 636 659 681
subst 634 636 292 647 682
refl 631
law 684
subst 633 626 292 683 685
+ 0 628
= 629 687
refl 627
law 689
subst 688 252 293 664 690
subst 630 631 621 686 691
* 241 106
+ 263 284
= 693 694
* 238 11
* 238 0
+ 672 697
= 696 698
all 699
spec 77 215 262
spec 700 20 701
spec 695 603 702
subst 620 627 621 692 703
subst 620 621 303 625 704
refl 617
law 706
subst 619 612 303 705 707
+ 0 614
= 615 709
spec 642 8 643
refl 613
law 712
subst 710 270 290 711 713
subst 616 617 304 708 714
* 241 28
+ 272 284
= 716 717
spec 700 8 701
spec 718 604 719
subst 611 613 304 715 720
= 281 284
= 280 0
+ 604 8
+ 608 20
= 725 0
+ 8 603
+ 20 727
+ 105 28
+ 20 106
= 729 730
+ 120 11
+ 8 121
= 732 733
all 734
spec 37 20 262
spec 735 8 736
spec 731 603 737
+ 603 8
+ 20 739
+ 607 20
+ 105 741
= 742 106
+ 607 0
+ 0 607
= 744 745
spec 18 603 262
spec 746 8 747
refl 740
law 749
subst 743 739 727 748 750
+ 608 0
+ 105 744
= 752 753
+ 120 8
+ 755 0
= 756 732
all 757
spec 26 20 262
spec 758 603 759
spec 754 8 760
subst 726 740 728 751 761
subst 726 728 605 738 762
= 280 45
= 279 0
* 409 20
* 412 105
= 767 0
* 54 20
* 105 20
+ 769 770
* 120 105
+ 488 772
= 773 0
+ 20 770
+ 105 772
= 776 106
* 120 0
= 778 662
spec 69 105 262
spec 779 20 780
refl 775
law 782
subst 777 770 603 781 783
+ 0 772
= 773 785
spec 59 20 262
refl 771
law 788
subst 786 769 20 787 789
subst 774 775 604 784 790
* 412 0
+ 58 778
= 792 793
spec 529 105 530
spec 794 20 795
subst 768 771 604 791 796
* 0 105
= 279 798
refl 275
law 800
subst 799 243 409 563 801
subst 765 766 604 797 802
refl 276
law 804
subst 764 275 604 803 805
subst 723 724 605 763 806
refl 277
law 808
subst 722 276 605 807 809
subst 602 606 304 721 810
subst 601 277 304 811 288
subst 302 404 306 599 812
subst 302 306 300 403 813
subst 301 278 300 814 288
+ 319 290
+ 310 315
+ 309 817
+ 54 818
+ 819 307
= 820 0
+ 298 290
+ 54 822
+ 818 307
+ 54 824
= 825 205
= 824 0
+ 290 297
+ 292 828
+ 309 322
+ 307 343
= 830 831
spec 352 290 353
spec 832 297 833
+ 297 290
+ 292 835
+ 817 307
+ 309 837
= 838 343
= 837 0
+ 290 296
+ 293 841
+ 310 322
+ 307 362
= 843 844
spec 370 290 371
spec 845 296 846
+ 296 290
+ 293 848
+ 315 307
+ 310 850
= 851 362
= 850 0
+ 290 295
+ 105 854
+ 120 322
+ 307 121
= 856 857
+ 216 11
+ 216 0
+ 8 860
= 859 861
all 862
spec 37 105 262
spec 863 290 864
spec 858 295 865
+ 295 290
+ 105 867
+ 314 307
+ 120 869
= 870 121
= 869 0
+ 290 216
+ 294 873
+ 313 322
+ 313 0
+ 307 876
= 875 877
* 216 241
+ 879 11
+ 879 0
+ 8 881
= 880 882
all 883
spec 37 294 262
spec 884 290 885
spec 878 216 886
+ 216 290
+ 294 888
+ 215 307
+ 313 890
= 891 876
spec 441 290 442
refl 889
law 894
subst 892 888 873 893 895
+ 314 0
+ 313 439
= 897 898
+ 879 8
+ 900 0
= 901 880
all 902
spec 26 294 262
spec 903 216 904
spec 899 290 905
subst 872 889 874 896 906
subst 872 874 854 887 907
refl 868
law 909
subst 871 867 854 908 910
+ 315 0
+ 120 897
= 912 913
+ 216 8
+ 915 0
= 916 859
all 917
spec 26 105 262
spec 918 295 919
spec 914 290 920
subst 853 868 855 911 921
subst 853 855 841 866 922
refl 849
law 924
subst 852 848 841 923 925
+ 817 0
+ 310 912
= 927 928
+ 365 8
+ 930 0
= 931 366
all 932
spec 26 293 262
spec 933 296 934
spec 929 290 935
subst 840 849 842 926 936
subst 840 842 828 847 937
refl 836
law 939
subst 839 835 828 938 940
+ 818 0
+ 309 927
= 942 943
spec 383 297 384
spec 944 290 945
subst 827 836 829 941 946
subst 827 829 299 834 947
refl 823
law 949
subst 826 822 299 948 950
+ 819 0
+ 54 942
= 952 953
spec 423 298 424
spec 954 290 955
subst 821 823 300 951 956
+ 319 270
+ 819 272
= 959 952
refl 958
law 961
subst 960 270 290 711 962
+ 0 272
= 273 964
= 266 0
+ 293 216
+ 54 967
* 968 409
+ 310 215
+ 54 970
* 971 412
= 972 0
+ 293 295
+ 292 974
+ 409 975
+ 310 314
+ 309 977
+ 412 978
= 979 0
+ 105 975
+ 54 981
+ 120 978
+ 54 983
= 984 205
= 983 0
+ 105 974
+ 292 987
+ 120 977
+ 309 989
= 990 343
+ 120 362
+ 310 121
= 992 993
spec 863 293 864
spec 994 295 995
refl 988
law 997
subst 991 987 297 996 998
+ 120 343
+ 309 121
= 1000 1001
spec 863 292 864
spec 1002 974 1003
subst 986 988 298 999 1004
refl 982
law 1006
subst 985 981 298 1005 1007
spec 418 975 425
subst 980 982 319 1008 1009
* 967 409
+ 427 1011
* 970 412
+ 430 1013
= 1014 0
+ 409 1011
+ 412 1013
= 1017 416
= 1013 0
+ 303 295
spec 379 295 385
* 293 409
+ 1022 428
* 310 412
+ 1024 431
= 1025 0
+ 303 428
+ 311 431
= 1028 377
refl 1027
law 1030
subst 1029 428 295 480 1031
= 1025 484
= 1024 0
* 293 54
+ 1035 648
* 310 54
* 310 120
+ 1037 1038
= 1039 0
+ 293 648
+ 310 1038
= 1042 362
= 1038 0
subst 1044 636 292 647 659
refl 1041
law 1046
subst 1043 648 292 1045 1047
+ 0 1038
= 1039 1049
spec 56 293 262
refl 1036
law 1052
subst 1050 1035 293 1051 1053
subst 1040 1041 621 1048 1054
* 310 205
+ 1037 649
= 1056 1057
* 365 11
* 365 8
* 365 0
+ 1060 1061
= 1059 1062
all 1063
spec 77 293 262
spec 1064 54 1065
spec 1058 105 1066
subst 1034 1036 621 1055 1067
subst 1034 621 303 625 1068
refl 1023
law 1070
subst 1033 1022 303 1069 1071
subst 1026 1027 1020 1032 1072
* 970 0
+ 649 221
= 1074 1075
* 930 0
+ 1061 62
= 1077 1078
all 1079
spec 83 293 262
spec 1080 216 1081
spec 1076 409 1082
subst 1019 1023 1020 1073 1083
subst 1019 1020 975 1021 1084
refl 1016
law 1086
subst 1018 1011 975 1085 1087
+ 0 1013
= 1014 1089
refl 1012
law 1091
subst 1090 427 409 518 1092
subst 1015 1016 976 1088 1093
* 971 0
+ 58 1074
= 1095 1096
spec 529 967 530
spec 1097 409 1098
subst 973 1012 976 1094 1099
subst 973 976 319 1010 1100
* 968 243
* 971 247
= 1103 1095
refl 1102
law 1105
subst 1104 243 409 563 1106
= 266 567
= 265 0
+ 293 408
spec 364 216 372
+ 293 253
+ 310 264
= 1113 362
refl 1112
law 1115
subst 1114 253 408 591 1116
+ 0 264
= 265 1118
refl 254
law 1120
subst 1119 252 293 664 1121
subst 1109 1112 1110 1117 1122
subst 1109 1110 968 1111 1123
refl 255
law 1125
subst 1108 254 968 1124 1126
subst 966 1102 969 1107 1127
subst 966 969 319 1101 1128
refl 271
law 1130
subst 965 255 319 1129 1131
subst 274 958 816 963 1132
subst 274 816 300 957 1133
subst 274 300 278 815 1134
subst 274 278 260 289 1135
+ 266 284
= 268 1137
refl 257
law 1139
subst 1138 156 8 262 1140
subst 269 271 260 1136 1141
mp 261 262 1142
v n9
s 1144
* 1145 105
+ 1146 238
* 1147 247
* 1145 9
+ 1148 1149
= 1150 0
* 239 8
+ 244 1152
* 1145 20
+ 1148 1154
= 1155 0
* 239 276
+ 1157 249
* 1145 280
* 238 247
+ 1159 1160
* 1145 0
+ 1162 1160
= 1161 1163
refl 1158
law 1165
subst 1164 276 247 262 1166
* 8 238
* 20 325
* 20 238
+ 310 241
+ 1170 1171
+ 1169 1172
+ 603 1173
+ 20 1174
+ 1168 1175
+ 8 1176
= 0 1161
= 1161 0
+ 1169 1170
+ 603 1180
+ 20 1181
+ 1168 1182
+ 8 1183
+ 1184 1171
* 20 1144
* 120 1144
* 105 1187
* 105 1144
+ 1188 1189
+ 607 1190
+ 105 1191
+ 1186 1192
+ 20 1193
+ 365 238
+ 1194 1195
= 1196 0
+ 1183 1171
+ 8 1198
+ 1193 1195
+ 20 1200
= 1201 28
= 1200 0
+ 1182 1171
+ 1168 1204
+ 1192 1195
+ 1186 1206
+ 1186 0
= 1207 1208
= 1206 0
+ 1181 1171
+ 20 1211
+ 1191 1195
+ 105 1213
= 1214 106
= 1213 0
+ 1180 1171
+ 603 1217
+ 1190 1195
+ 607 1219
= 1220 744
+ 1190 0
+ 1189 0
+ 1188 1223
= 1222 1224
v n10
* 216 1226
* 120 1227
+ 1228 8
+ 1229 0
+ 1228 11
= 1230 1231
all 1232
spec 26 1169 262
spec 1233 1170 1234
spec 1225 1171 1235
refl 1218
law 1237
subst 1221 1217 1173 1236 1238
+ 1191 0
+ 607 1222
= 1240 1241
* 120 216
+ 1243 8
+ 1244 0
+ 1243 11
= 1245 1246
all 1247
spec 26 603 262
spec 1248 1180 1249
spec 1242 1171 1250
subst 1216 1218 1174 1239 1251
refl 1212
law 1253
subst 1215 1211 1174 1252 1254
+ 1192 0
+ 105 1240
= 1256 1257
spec 758 1181 759
spec 1258 1171 1259
subst 1210 1212 1175 1255 1260
refl 1205
law 1262
subst 1209 1204 1175 1261 1263
+ 1193 0
+ 1186 1256
= 1265 1266
* 105 1226
+ 1268 8
+ 1269 0
+ 1268 11
= 1270 1271
all 1272
spec 26 1168 262
spec 1273 1182 1274
spec 1267 1171 1275
subst 1203 1205 1176 1264 1276
refl 1199
law 1278
subst 1202 1198 1176 1277 1279
+ 1194 0
+ 20 1265
= 1281 1282
+ 128 0
+ 105 11
= 1284 1285
all 1286
spec 26 8 262
spec 1287 1183 1288
spec 1283 1171 1289
subst 1197 1199 1177 1280 1290
+ 1184 249
+ 1194 1160
= 1293 1281
= 1160 0
* 241 409
* 238 412
= 1297 0
+ 241 310
+ 238 0
+ 0 238
= 1300 1301
spec 18 241 262
spec 1302 310 1303
* 241 54
+ 1305 263
* 238 54
* 238 120
+ 1307 1308
= 1309 0
+ 241 263
+ 238 1308
= 1312 1300
* 0 238
= 697 1314
spec 69 241 262
spec 1315 105 1316
refl 1311
law 1318
subst 1313 263 310 1317 1319
+ 0 1308
= 1309 1321
spec 56 241 262
refl 1306
law 1324
subst 1322 1305 241 1323 1325
subst 1310 1311 1299 1320 1326
* 238 205
+ 1307 697
= 1328 1329
* 1144 11
* 1144 8
* 1144 0
+ 1332 1333
= 1331 1334
all 1335
spec 77 241 262
spec 1336 54 1337
spec 1330 105 1338
subst 1298 1306 1299 1327 1339
subst 1298 1299 1171 1304 1340
= 1160 697
refl 249
law 1343
subst 1342 243 409 563 1344
subst 1295 1296 1171 1341 1345
refl 1292
law 1347
subst 1294 249 1171 1346 1348
+ 0 1160
= 1161 1350
= 1159 0
+ 54 238
* 1353 605
+ 54 1144
* 1355 609
= 1356 0
+ 1168 1180
+ 605 1358
+ 1186 1190
+ 609 1360
= 1361 0
+ 604 1358
+ 8 1363
+ 608 1360
+ 20 1365
= 1366 28
= 1365 0
+ 1168 1181
+ 20 1369
+ 105 1208
+ 1186 106
= 1371 1372
spec 735 1168 736
spec 1373 1181 1374
+ 603 1358
+ 20 1376
+ 607 1360
+ 105 1378
= 1379 106
+ 607 1208
+ 1186 744
= 1381 1382
+ 1243 0
+ 8 1384
= 1246 1385
all 1386
spec 37 603 262
spec 1387 1168 1388
spec 1383 1180 1389
refl 1377
law 1391
subst 1380 1376 1369 1390 1392
spec 754 1358 760
subst 1368 1377 1370 1393 1394
subst 1368 1370 1183 1375 1395
refl 1364
law 1397
subst 1367 1363 1183 1396 1398
+ 609 0
+ 20 752
= 1400 1401
spec 1287 604 1288
spec 1402 1358 1403
subst 1362 1364 1184 1399 1404
* 54 605
* 238 605
+ 1406 1407
* 54 609
* 1144 609
+ 1409 1410
= 1411 0
+ 605 1407
+ 609 1410
= 1414 1400
= 1410 0
* 238 604
+ 672 1417
* 1144 20
* 1144 608
+ 1419 1420
= 1421 0
+ 1168 1417
+ 1186 1420
= 1424 1208
= 1420 0
+ 1170 1169
+ 0 1189
= 1223 1428
spec 18 1170 262
spec 1429 1169 1430
* 238 20
* 238 603
+ 1432 1433
* 1144 105
* 1144 607
+ 1435 1436
= 1437 0
+ 1170 1433
+ 1189 1436
= 1440 1223
= 1436 0
* 238 105
* 20 1443
* 1144 120
* 105 1445
= 1446 639
* 0 1144
= 1333 1448
spec 69 238 262
spec 1449 105 1450
refl 1444
law 1452
subst 1447 1443 325 1451 1453
* 1170 105
* 1189 0
* 105 1333
= 1456 1457
spec 656 238 657
spec 1458 105 1459
* 1432 105
* 1435 120
= 1462 662
spec 1449 20 1450
refl 1461
law 1465
subst 1463 1432 1170 1464 1466
= 0 1462
* 1435 0
* 1144 639
= 1469 1470
* 1226 8
* 1472 0
* 1226 62
= 1473 1474
all 1475
spec 89 238 262
spec 1476 20 1477
spec 1471 105 1478
subst 1468 1461 1433 1479 1466
subst 1442 1461 1455 1467 1480
subst 1442 1455 1444 1460 1481
subst 1442 1444 1169 1454 1482
refl 1439
law 1484
subst 1441 1433 1169 1483 1485
+ 0 1436
= 1437 1487
refl 1434
law 1489
subst 1488 1432 1170 1464 1490
subst 1438 1439 1427 1486 1491
* 1144 106
+ 1435 1333
= 1493 1494
* 1226 11
* 1226 0
+ 1472 1497
= 1496 1498
all 1499
spec 77 238 262
spec 1500 20 1501
spec 1495 603 1502
subst 1426 1434 1427 1492 1503
subst 1426 1427 1180 1431 1504
refl 1423
law 1506
subst 1425 1417 1180 1505 1507
+ 0 1420
= 1421 1509
spec 1449 8 1450
refl 1418
law 1512
subst 1510 672 1168 1511 1513
subst 1422 1423 1358 1508 1514
* 1144 28
+ 1419 1333
= 1516 1517
spec 1500 8 1501
spec 1518 604 1519
subst 1416 1418 1358 1515 1520
refl 1413
law 1522
subst 1415 1407 1358 1521 1523
+ 0 1410
= 1411 1525
= 1409 0
* 54 604
+ 511 1528
* 54 608
+ 769 1530
= 1531 0
+ 8 1528
+ 20 1530
= 1534 28
= 1530 0
* 54 603
+ 769 1537
* 54 607
+ 488 1539
= 1540 0
+ 20 1537
+ 105 1539
= 1543 106
spec 59 603 262
refl 1542
law 1546
subst 1544 1537 603 1545 1547
+ 0 1539
= 1540 1549
refl 1538
law 1551
subst 1550 769 20 787 1552
subst 1541 1542 604 1548 1553
* 54 106
+ 488 58
= 1555 1556
spec 514 20 515
spec 1557 603 1558
subst 1536 1538 604 1554 1559
refl 1533
law 1561
subst 1535 1528 604 1560 1562
+ 0 1530
= 1531 1564
spec 59 8 262
refl 1529
law 1567
subst 1565 511 8 1566 1568
subst 1532 1533 605 1563 1569
* 54 28
+ 769 58
= 1571 1572
spec 514 8 515
spec 1573 604 1574
subst 1527 1529 605 1570 1575
refl 1408
law 1577
subst 1526 1406 605 1576 1578
subst 1412 1413 1359 1524 1579
* 1355 0
+ 58 1333
= 1581 1582
spec 529 238 530
spec 1583 605 1584
subst 1357 1408 1359 1580 1585
subst 1357 1359 1184 1405 1586
* 1353 276
* 1355 280
= 1589 1581
refl 1588
law 1591
subst 1590 276 605 807 1592
* 0 280
= 1159 1594
= 1145 0
+ 238 54
+ 1144 0
+ 0 1144
= 1598 1599
spec 18 238 262
spec 1600 54 1601
+ 1144 54
= 0 1603
= 1603 0
+ 238 1
s 1606
+ 1144 1
s 1608
= 1609 156
add0 238
law 1611
refl 1607
law 1613
subst 1610 1606 238 1612 1614
addS 238 1
law 1616
subst 1605 1607 239 1615 1617
refl 1597
law 1619
subst 1604 1597 239 1618 1620
subst 1596 1597 1353 1602 1621
refl 1157
law 1623
subst 1595 239 1353 1622 1624
subst 1352 1588 1354 1593 1625
subst 1352 1354 1184 1587 1626
subst 1351 1157 1184 1627 1166
subst 1179 1292 1185 1349 1628
subst 1179 1185 1177 1291 1629
subst 1178 1158 1177 1630 1166
+ 8 1168
+ 1175 1632
+ 1189 1195
+ 1188 1634
+ 607 1635
+ 105 1636
+ 20 1186
+ 1637 1638
= 1639 0
+ 1168 1174
+ 8 1641
+ 20 1642
+ 1186 1636
+ 20 1644
+ 105 1645
= 1646 0
+ 20 1641
+ 8 1648
+ 105 1644
+ 20 1650
= 1651 28
spec 1373 1174 1374
refl 1649
law 1654
subst 1652 1648 1176 1653 1655
spec 731 1641 737
subst 1647 1649 1177 1656 1657
+ 1174 1632
+ 20 1659
+ 1636 1638
+ 105 1661
= 1662 106
= 1661 0
+ 1168 1173
+ 8 1665
+ 603 1666
+ 1186 1635
+ 20 1668
+ 607 1669
= 1670 0
+ 603 1665
+ 8 1672
+ 607 1668
+ 20 1674
= 1675 28
spec 1383 1173 1389
refl 1673
law 1678
subst 1676 1672 1641 1677 1679
+ 607 28
+ 20 744
= 1681 1682
spec 1387 8 1388
spec 1683 1665 1684
subst 1671 1673 1642 1680 1685
+ 1173 1632
+ 603 1687
+ 1635 1638
+ 607 1689
= 1690 744
= 1689 0
+ 1168 1172
+ 8 1693
+ 1169 1694
+ 1186 1634
+ 20 1696
+ 1188 1697
= 1698 0
+ 1169 1693
+ 8 1700
+ 1188 1696
+ 20 1702
= 1703 28
+ 1188 1208
+ 1188 0
+ 1186 1706
= 1705 1707
+ 1228 0
+ 8 1709
= 1231 1710
all 1711
spec 37 1169 262
spec 1712 1168 1713
spec 1708 1172 1714
refl 1701
law 1716
subst 1704 1700 1665 1715 1717
+ 1188 28
+ 20 1706
= 1719 1720
spec 1712 8 1713
spec 1721 1693 1722
subst 1699 1701 1666 1718 1723
+ 1172 1632
+ 1169 1725
+ 1634 1638
+ 1188 1727
= 1728 1706
= 1727 0
+ 1168 1171
+ 8 1731
+ 1170 1732
+ 1186 1195
+ 20 1734
+ 1189 1735
= 1736 0
+ 1170 1731
+ 8 1738
+ 1189 1734
+ 20 1740
= 1741 28
+ 1189 1208
+ 1186 1223
= 1743 1744
* 120 1226
+ 1746 11
+ 1746 0
+ 8 1748
= 1747 1749
all 1750
spec 37 1170 262
spec 1751 1168 1752
spec 1745 1171 1753
refl 1739
law 1755
subst 1742 1738 1693 1754 1756
+ 1189 28
+ 20 1223
= 1758 1759
spec 1751 8 1752
spec 1760 1731 1761
subst 1737 1739 1694 1757 1762
+ 1171 1632
+ 1170 1764
+ 1195 1638
+ 1189 1766
= 1767 1223
= 1766 0
+ 1168 241
+ 8 1770
+ 310 1771
+ 1186 238
+ 20 1773
+ 365 1774
= 1775 0
+ 310 1770
+ 8 1777
+ 365 1773
+ 20 1779
= 1780 28
+ 365 1208
+ 1186 367
= 1782 1783
* 216 1144
+ 1785 11
+ 1785 0
+ 8 1787
= 1786 1788
all 1789
spec 37 310 262
spec 1790 1168 1791
spec 1784 241 1792
refl 1778
law 1794
subst 1781 1777 1731 1793 1795
+ 365 28
+ 20 367
= 1797 1798
spec 1790 8 1791
spec 1799 1770 1800
subst 1776 1778 1732 1796 1801
+ 241 1632
+ 310 1803
+ 238 1638
+ 365 1805
= 1806 367
= 1805 0
+ 241 1168
+ 8 1809
+ 238 1186
+ 20 1811
= 1812 28
spec 1302 1168 1303
refl 1810
law 1815
subst 1813 1809 1770 1814 1816
+ 238 28
+ 20 1300
= 1818 1819
+ 1144 11
+ 8 1598
= 1821 1822
all 1823
spec 37 241 262
spec 1824 8 1825
spec 1820 1168 1826
subst 1808 1810 1771 1817 1827
refl 1804
law 1829
subst 1807 1803 1771 1828 1830
+ 1195 0
+ 365 1300
= 1832 1833
+ 1785 8
+ 1835 0
= 1836 1786
all 1837
spec 26 310 262
spec 1838 241 1839
spec 1834 1632 1840
subst 1769 1804 1772 1831 1841
subst 1769 1772 1732 1802 1842
refl 1765
law 1844
subst 1768 1764 1732 1843 1845
+ 1634 0
+ 1189 1832
= 1847 1848
+ 1746 8
+ 1850 0
= 1851 1747
all 1852
spec 26 1170 262
spec 1853 1171 1854
spec 1849 1632 1855
subst 1730 1765 1733 1846 1856
subst 1730 1733 1694 1763 1857
refl 1726
law 1859
subst 1729 1725 1694 1858 1860
+ 1635 0
+ 1188 1847
= 1862 1863
spec 1233 1172 1234
spec 1864 1632 1865
subst 1692 1726 1695 1861 1866
subst 1692 1695 1666 1724 1867
refl 1688
law 1869
subst 1691 1687 1666 1868 1870
+ 1636 0
+ 607 1862
= 1872 1873
spec 1248 1173 1249
spec 1874 1632 1875
subst 1664 1688 1667 1871 1876
subst 1664 1667 1642 1686 1877
refl 1660
law 1879
subst 1663 1659 1642 1878 1880
+ 1637 0
+ 105 1872
= 1882 1883
spec 758 1174 759
spec 1884 1632 1885
subst 1640 1660 1643 1881 1886
subst 1640 1643 1177 1658 1887
+ 1175 1152
+ 1637 1154
= 1890 1882
= 1154 0
* 1353 8
* 1355 20
= 1894 0
+ 511 672
+ 769 1419
= 1897 0
+ 8 672
+ 20 1419
= 1900 28
refl 1899
law 1902
subst 1901 672 1168 1511 1903
+ 0 1419
= 1897 1905
refl 1896
law 1907
subst 1906 511 8 1566 1908
subst 1898 1899 1632 1904 1909
spec 1583 8 1584
subst 1895 1896 1632 1910 1911
* 0 20
= 1154 1913
refl 1152
law 1915
subst 1914 239 1353 1622 1916
subst 1892 1893 1632 1912 1917
refl 1889
law 1919
subst 1891 1152 1632 1918 1920
+ 0 1154
= 1155 1922
= 1148 0
+ 1170 241
+ 20 1925
* 1926 409
+ 1189 238
+ 105 1928
* 1929 412
= 1930 0
+ 604 1173
spec 754 1173 760
* 20 409
* 1925 409
+ 1934 1935
* 105 412
* 1928 412
+ 1937 1938
= 1939 0
+ 604 1935
+ 608 1938
= 1942 752
= 1938 0
* 1170 409
+ 1945 1296
* 1189 412
+ 1947 1297
= 1948 0
+ 1180 1296
+ 1190 1297
= 1951 1222
refl 1950
law 1953
subst 1952 1296 1171 1341 1954
+ 0 1297
= 1948 1956
= 1947 0
* 1170 54
+ 1959 1455
* 1189 54
* 1189 120
+ 1961 1962
= 1963 0
+ 1170 1455
+ 1189 1962
= 1966 1223
= 1962 0
subst 1968 1444 1169 1454 1460
refl 1965
law 1970
subst 1967 1455 1169 1969 1971
+ 0 1962
= 1963 1973
spec 56 1170 262
refl 1960
law 1976
subst 1974 1959 1170 1975 1977
subst 1964 1965 1427 1972 1978
* 1189 205
+ 1961 1456
= 1980 1981
* 1746 11
* 1746 8
* 1746 0
+ 1984 1985
= 1983 1986
all 1987
spec 77 1170 262
spec 1988 54 1989
spec 1982 105 1990
subst 1958 1960 1427 1979 1991
subst 1958 1427 1180 1431 1992
refl 1946
law 1994
subst 1957 1945 1180 1993 1995
subst 1949 1950 1217 1955 1996
* 1928 0
+ 1456 697
= 1998 1999
* 1850 0
+ 1985 62
= 2001 2002
all 2003
spec 83 1170 262
spec 2004 241 2005
spec 2000 409 2006
subst 1944 1946 1217 1997 2007
subst 1944 1217 1173 1236 2008
refl 1941
law 2010
subst 1943 1935 1173 2009 2011
+ 0 1938
= 1939 2013
= 1937 0
* 20 54
+ 2016 603
* 105 54
+ 2018 607
= 2019 745
spec 56 20 262
refl 2017
law 2022
subst 2020 2016 20 2021 2023
* 105 205
+ 2018 639
= 2025 2026
* 120 11
+ 652 778
= 2028 2029
all 2030
spec 77 20 262
spec 2031 54 2032
spec 2027 105 2033
subst 2015 2017 604 2024 2034
refl 1936
law 2036
subst 2014 1934 604 2035 2037
subst 1940 1941 1932 2012 2038
* 1929 0
+ 639 1998
= 2040 2041
* 755 0
+ 778 62
= 2043 2044
all 2045
spec 83 20 262
spec 2046 1925 2047
spec 2042 409 2048
subst 1931 1936 1932 2039 2049
subst 1931 1932 1175 1933 2050
* 1926 243
* 1929 247
= 2053 2040
refl 2052
law 2055
subst 2054 243 409 563 2056
= 1148 567
= 1147 0
+ 20 1170
+ 2060 241
+ 105 1189
+ 2062 0
+ 105 1223
= 2063 2064
spec 758 1170 759
spec 2065 241 2066
= 1147 1301
= 1146 0
* 1353 20
* 1355 105
= 2071 0
+ 769 1432
+ 488 1435
= 2074 0
+ 20 1432
+ 105 1435
= 2077 106
refl 2076
law 2079
subst 2078 1432 1170 1464 2080
+ 0 1435
= 2074 2082
refl 2073
law 2084
subst 2083 769 20 787 2085
subst 2075 2076 2060 2081 2086
spec 1583 20 1584
subst 2072 2073 2060 2087 2088
= 1146 798
refl 240
law 2091
subst 2090 239 1353 1622 2092
subst 2069 2070 2060 2089 2093
refl 242
law 2095
subst 2068 240 2060 2094 2096
subst 2059 2061 1926 2067 2097
refl 244
law 2099
subst 2058 242 1926 2098 2100
subst 1924 2052 1927 2057 2101
subst 1924 1927 1175 2051 2102
refl 1153
law 2104
subst 1923 244 1175 2103 2105
subst 1156 1889 1633 1921 2106
subst 1156 1633 1177 1888 2107
subst 1156 1177 1158 1631 2108
subst 1156 1158 250 1167 2109
+ 1148 1162
= 1150 2111
refl 246
law 2113
subst 2112 156 8 262 2114
subst 1151 1153 250 2110 2115
mp 251 1143 2116
intro 2117
intro 2118
= 205 20
imp 2120 92
all 2121
imp 2122 92
= 205 8
= 9 0
+ 0 54
spec 18 0 262
spec 17 54 2127
+ 8 54
= 0 2129
= 2129 0
s 2
+ 8 1
s 2133
= 2134 156
add0 0
law 2136
refl 2132
law 2138
subst 2135 2 0 2137 2139
addS 0 1
law 2141
subst 2131 2132 156 2140 2142
refl 2126
law 2144
subst 2130 2126 156 2143 2145
subst 2125 2126 205 2128 2146
subst 2125 205 8 262 2147
intro 2148
imp 2123 2124
= 28 54
imp 2151 92
all 2152
imp 2153 92
imp 2154 154
imp 2155 92
imp 2150 2156
mp 2150 262 262
intro 2158
intro 2159
mp 2157 262 2160
intro 2161
dne 2162
mp 2123 2163 262
mp 2124 2149 2164
intro 2165
imp 2124 92
all 2167
imp 2168 92
imp 2169 2169
= 10 54
imp 2171 92
all 2172
imp 2173 92
imp 2174 92
spec 193 0 262
spec 192 54 2176
s 2129
+ 2178 0
= 2179 2129
imp 2180 92
all 2181
imp 2182 92
spec 152 2126 262
+ 54 9
+ 2185 0
= 2186 2129
imp 2187 92
all 2188
imp 2189 92
= 2179 2185
imp 2191 92
all 2192
imp 2193 92
+ 20 54
s 2195
+ 2196 0
+ 54 139
= 2197 2198
imp 2199 92
all 2200
imp 2201 92
+ 2198 0
= 2203 8
imp 2204 92
all 2205
imp 2206 92
= 2197 8
imp 2208 92
all 2209
imp 2210 92
imp 2207 2211
imp 2202 2212
s 539
+ 2214 0
= 2215 20
imp 2216 92
all 2217
imp 2218 92
= 2215 8
imp 2220 92
all 2221
imp 2222 92
imp 101 2223
imp 2219 2224
all 2225
+ 54 156
s 2126
spec 118 2228 262
spec 2226 2227 2229
spec 2213 2126 2230
+ 2228 1
= 2232 2227
spec 2192 1 262
+ 2178 1
= 2235 0
s 54
+ 58 2237
= 0 2185
= 2185 0
+ 51 54
+ 58 54
+ 2241 2242
+ 54 54
= 2244 2237
+ 1 54
= 2246 54
= 2243 2238
imp 2245 2248
imp 2247 2249
= 2244 8
+ 58 8
= 2243 2252
imp 2251 2253
imp 2247 2254
all 2255
= 2246 20
= 2243 226
imp 2251 2258
imp 2257 2259
all 2260
all 2261
= 409 8
+ 58 105
+ 2241 2264
= 2265 226
imp 2263 2266
imp 2257 2267
all 2268
all 2269
all 2270
+ 51 120
+ 2272 2264
= 2273 226
imp 220 2274
imp 2257 2275
all 2276
all 2277
all 2278
all 2279
+ 1 216
= 2281 20
+ 2272 224
= 2283 226
imp 220 2284
imp 2282 2285
all 2286
all 2287
all 2288
all 2289
all 2290
spec 235 1 262
spec 2291 54 2292
spec 2280 54 2293
spec 2271 54 2294
spec 2262 54 2295
spec 2256 2237 2296
spec 2250 0 2297
spec 6 54 262
mp 2247 2298 2299
= 2244 0
+ 54 1
s 2302
= 2303 156
spec 3 54 262
refl 2303
law 2306
subst 2304 2302 54 2305 2307
addS 54 1
law 2309
subst 2301 2303 2237 2308 2310
mp 2245 2300 2311
= 156 2242
= 54 2241
* 1 8
+ 2315 54
= 54 2316
+ 2316 0
= 2185 2318
imp 2125 2319
imp 2317 2320
= 54 8
= 139 0
= 2198 11
imp 2323 2324
imp 2322 2325
all 2326
+ 54 20
= 2328 11
imp 196 2329
imp 2322 2330
all 2331
all 2332
spec 203 54 262
spec 2333 156 2334
spec 2327 2241 2335
spec 2321 2242 2336
= 54 0
= 2302 0
+ 51 1
+ 2241 2340
= 2302 54
+ 1 1
= 2343 1
= 2341 2241
imp 2342 2345
imp 2344 2346
= 2302 8
+ 51 8
= 2341 2349
imp 2348 2350
imp 2344 2351
all 2352
= 2343 20
= 2341 226
imp 2348 2355
imp 2354 2356
all 2357
all 2358
+ 51 105
+ 2241 2360
= 2361 226
imp 2263 2362
imp 2354 2363
all 2364
all 2365
all 2366
+ 2272 2360
= 2368 226
imp 220 2369
imp 2354 2370
all 2371
all 2372
all 2373
all 2374
spec 2291 1 2292
spec 2375 54 2376
spec 2367 1 2377
spec 2359 1 2378
spec 2353 54 2379
spec 2347 0 2380
spec 3 1 262
mp 2344 2381 2382
mp 2342 2383 2305
= 1 2340
= 1 0
= 2302 2318
imp 2386 2387
imp 2317 2388
= 2302 11
imp 2386 2390
imp 2322 2391
all 2392
spec 2333 1 2334
spec 2393 2241 2394
spec 2389 2340 2395
= 54 54
+ 2315 0
= 54 2398
imp 2338 2399
spec 213 0 262
spec 212 54 2401
spec 2400 54 2402
refl 54
law 2404
mp 2397 2403 2405
mp 2314 2396 2406
= 1 1
= 1 2398
imp 2386 2409
spec 212 1 2401
spec 2410 1 2411
refl 1
law 2413
mp 2408 2412 2414
mp 2385 2407 2415
subst 2339 2341 2241 2384 2416
spec 206 1 262
subst 2338 2302 2241 2417 2418
mp 2314 2337 2419
= 419 0
+ 58 1
+ 2241 2422
= 2423 2242
imp 2342 2424
imp 2247 2425
= 2423 2252
imp 2348 2427
imp 2247 2428
all 2429
= 2423 226
imp 2348 2431
imp 2257 2432
all 2433
all 2434
spec 2271 1 2294
spec 2435 54 2436
spec 2430 54 2437
spec 2426 0 2438
mp 2247 2439 2299
mp 2342 2440 2305
= 0 2422
= 419 2318
imp 97 2443
imp 2317 2444
spec 2333 0 2334
spec 2332 2241 2446
spec 2445 2422 2447
mp 2314 2448 2406
+ 511 1
= 0 2450
= 2450 0
= 2450 2
spec 59 0 262
refl 2422
law 2455
subst 2453 58 0 2454 2456
subst 2452 2 0 2137 2457
subst 2451 2422 0 2458 2456
mp 2442 2449 2459
subst 2421 2423 2242 2441 2460
spec 206 0 262
subst 2125 205 2242 2461 2462
mp 2313 2420 2463
subst 2240 2243 2238 2312 2464
refl 2227
law 2466
subst 2239 2227 2238 2465 2467
+ 2238 2340
+ 2237 1
= 2470 2237
= 2469 2238
imp 2471 2472
imp 2342 2473
= 2470 8
= 2469 2252
imp 2475 2476
imp 2342 2477
all 2478
= 2302 20
= 2469 226
imp 2475 2481
imp 2480 2482
all 2483
all 2484
+ 2237 105
= 2486 8
+ 2238 2360
= 2488 226
imp 2487 2489
imp 2480 2490
all 2491
all 2492
all 2493
+ 58 120
+ 2495 2360
= 2496 226
imp 220 2497
imp 2480 2498
all 2499
all 2500
all 2501
all 2502
= 408 20
+ 2495 224
= 2505 226
imp 220 2506
imp 2504 2507
all 2508
all 2509
all 2510
all 2511
all 2512
spec 235 54 262
spec 2513 1 2514
spec 2503 2237 2515
spec 2494 1 2516
spec 2485 54 2517
spec 2479 2237 2518
spec 2474 0 2519
mp 2342 2520 2305
spec 3 2237 262
mp 2471 2521 2522
= 2228 2238
+ 511 2237
= 2178 2525
+ 2525 0
= 2235 2527
imp 2386 2528
imp 2526 2529
= 2196 8
+ 2196 1
= 2532 11
imp 2386 2533
imp 2531 2534
all 2535
= 2214 8
+ 2214 20
= 2538 11
imp 196 2539
imp 2537 2540
all 2541
all 2542
spec 203 2228 262
spec 2543 1 2544
spec 2536 2238 2545
spec 2530 2340 2546
= 2178 0
+ 54 2126
+ 54 2129
= 2550 0
= 2126 2242
= 2550 2318
imp 2131 2553
imp 2317 2554
= 2195 0
+ 54 2195
= 2557 11
imp 2556 2558
imp 2322 2559
all 2560
spec 2333 2126 2334
spec 2561 2241 2562
spec 2555 2242 2563
mp 2314 2564 2406
+ 2422 2241
= 2566 2242
imp 2247 2567
imp 2342 2568
= 2246 8
= 2566 2252
imp 2570 2571
imp 2342 2572
all 2573
= 2566 226
imp 2570 2575
imp 2480 2576
all 2577
all 2578
+ 1 105
= 2580 8
+ 2422 2360
= 2582 226
imp 2581 2583
imp 2480 2584
all 2585
all 2586
all 2587
spec 2503 1 2515
spec 2588 54 2589
spec 2579 54 2590
spec 2574 54 2591
spec 2569 0 2592
mp 2342 2593 2305
mp 2247 2594 2299
= 8 2450
+ 2450 0
= 2129 2597
imp 2338 2598
imp 2596 2599
= 2195 11
imp 2338 2601
imp 40 2602
all 2603
spec 203 0 262
spec 202 54 2605
spec 2604 2422 2606
spec 2600 2241 2607
mp 2442 2608 2459
mp 2314 2609 2406
subst 2131 2566 2242 2595 2610
mp 2552 2565 2611
subst 2551 2243 2238 2312 2612
spec 206 2126 262
subst 2548 2549 2238 2613 2614
mp 2524 2547 2615
mp 2385 2616 2415
subst 2236 2469 2238 2523 2617
subst 2236 2238 2227 2468 2618
mp 2233 2234 2619
intro 2620
mp 2194 2231 2621
= 2203 21
imp 2623 92
all 2624
imp 2625 92
imp 175 2626
imp 2123 2627
= 205 105
imp 2629 92
all 2630
imp 2631 92
+ 2328 0
= 2633 128
imp 2634 92
all 2635
imp 2636 92
imp 101 2637
imp 2632 2638
all 2639
all 2640
spec 137 54 262
spec 2641 0 2642
spec 2640 156 2643
spec 2628 54 2644
mp 2169 2645 262
mp 2174 2646 262
mp 2190 2622 2647
mp 2183 2184 2648
intro 2649
mp 2175 2177 2650
intro 2651
gen 2652
spec 2170 8 2653
mp 2123 2654 262
mp 2123 2166 2655
intro 2656
= 28 1
imp 2658 92
all 2659
imp 2660 92
imp 2661 92
imp 114 92
= 10 105
imp 2664 92
all 2665
imp 2666 92
imp 2663 2667
spec 189 8 262
spec 2668 1 2669
= 8 1
= 11 1
imp 2672 92
all 2673
imp 2674 92
imp 2675 154
spec 182 0 262
spec 181 1 2677
imp 2169 92
imp 2679 2675
spec 193 1 262
spec 2680 0 2681
+ 1 8
s 2683
+ 2684 0
= 2685 2683
imp 2686 92
all 2687
imp 2688 92
spec 152 5 262
+ 2129 0
= 2691 2683
imp 2692 92
all 2693
imp 2694 92
= 2685 2129
imp 2696 92
all 2697
imp 2698 92
+ 1 20
s 2700
+ 2701 0
= 2702 2195
imp 2703 92
all 2704
imp 2705 92
+ 2195 0
= 2707 8
imp 2708 92
all 2709
imp 2710 92
= 2702 8
imp 2712 92
all 2713
imp 2714 92
imp 2711 2715
imp 2706 2716
s 2580
+ 2718 0
= 2719 20
imp 2720 92
all 2721
imp 2722 92
= 2719 8
imp 2724 92
all 2725
imp 2726 92
imp 101 2727
imp 2723 2728
all 2729
s 5
spec 118 2731 262
spec 2730 2126 2732
spec 2717 5 2733
+ 2731 1
= 2735 2126
spec 2697 1 262
+ 2684 1
= 2738 0
mp 2314 2609 2419
subst 2131 2566 2242 2595 2740
subst 2130 2126 2242 2741 2145
+ 2242 2340
= 2743 2242
imp 2342 2744
imp 2342 2745
= 2743 2252
imp 2348 2747
imp 2342 2748
all 2749
= 2743 226
imp 2348 2751
imp 2480 2752
all 2753
all 2754
+ 2242 2360
= 2756 226
imp 2263 2757
imp 2480 2758
all 2759
all 2760
all 2761
spec 2503 54 2515
spec 2762 1 2763
spec 2755 54 2764
spec 2750 54 2765
spec 2746 0 2766
mp 2342 2767 2305
mp 2342 2768 2305
= 2731 2242
+ 511 54
= 2684 2771
+ 2771 0
= 2738 2773
imp 2386 2774
imp 2772 2775
= 2701 8
+ 2701 1
= 2778 11
imp 2386 2779
imp 2777 2780
all 2781
= 2718 8
+ 2718 20
= 2784 11
imp 196 2785
imp 2783 2786
all 2787
all 2788
spec 203 2731 262
spec 2789 1 2790
spec 2782 2242 2791
spec 2776 2340 2792
= 2684 0
+ 54 5
+ 54 2683
= 2796 0
= 5 2422
= 2683 0
= 2796 2318
imp 2799 2800
imp 2317 2801
= 2700 0
+ 54 2700
= 2804 11
imp 2803 2805
imp 2322 2806
all 2807
spec 2333 5 2334
spec 2808 2241 2809
spec 2802 2422 2810
mp 2314 2811 2406
+ 2340 2422
= 2813 2422
imp 2344 2814
imp 2247 2815
= 2343 8
= 2813 2252
imp 2817 2818
imp 2247 2819
all 2820
= 2813 226
imp 2817 2822
imp 2257 2823
all 2824
all 2825
+ 2340 2264
= 2827 226
imp 2581 2828
imp 2257 2829
all 2830
all 2831
all 2832
spec 2280 1 2293
spec 2833 1 2834
spec 2826 54 2835
spec 2821 1 2836
spec 2816 0 2837
mp 2247 2838 2299
mp 2344 2839 2382
+ 2315 1
= 1 2841
+ 2841 0
= 2683 2843
imp 97 2844
imp 2842 2845
= 1 8
= 2700 11
imp 196 2848
imp 2847 2849
all 2850
all 2851
spec 203 1 262
spec 2852 0 2853
spec 2851 2340 2854
spec 2846 2422 2855
mp 2385 2856 2415
mp 2442 2857 2459
subst 2799 2813 2422 2840 2858
mp 2798 2812 2859
subst 2797 2423 2242 2441 2860
spec 206 5 262
subst 2794 2795 2242 2861 2862
mp 2770 2793 2863
mp 2385 2864 2415
subst 2739 2743 2242 2769 2865
subst 2739 2242 2126 2742 2866
mp 2736 2737 2867
intro 2868
mp 2699 2734 2869
= 2707 2683
imp 2871 92
all 2872
imp 2873 92
imp 2169 2874
imp 2661 2875
= 106 1
imp 2877 92
all 2878
imp 2879 92
+ 197 0
= 2881 2683
imp 2882 92
all 2883
imp 2884 92
imp 101 2885
imp 2880 2886
all 2887
spec 137 0 262
spec 136 1 2889
spec 2888 54 2890
spec 2876 0 2891
mp 2675 2892 262
mp 2169 2893 262
mp 2695 2870 2894
mp 2689 2690 2895
intro 2896
mp 2679 2682 2897
mp 2675 2678 2898
= 10 1
imp 2900 92
all 2901
imp 2902 92
imp 2903 92
spec 192 1 2176
= 205 1
imp 2906 92
all 2907
imp 2908 92
spec 152 1 262
= 205 9
imp 2911 92
all 2912
imp 2913 92
= 205 139
imp 2915 92
all 2916
imp 2917 92
imp 175 2169
imp 2918 2919
imp 101 2169
imp 2123 2921
all 2922
spec 118 54 262
spec 2923 156 2924
spec 2920 1 2925
= 205 156
spec 2912 0 262
= 0 9
refl 156
law 2930
subst 2929 156 2242 2463 2931
mp 2314 2448 2419
mp 2442 2933 2459
subst 2421 2423 2242 2441 2934
subst 2421 2242 156 2932 2935
mp 2927 2928 2936
intro 2937
mp 2914 2926 2938
mp 2903 2939 262
mp 2909 2910 2940
intro 2941
mp 2904 2905 2942
mp 95 2899 2943
intro 2944
gen 2945
spec 2676 8 2946
mp 2661 2947 262
mp 2671 262 2948
intro 2949
mp 2662 2670 2950
mp 2123 2657 2951
mp 237 2119 2952
intro 2953
intro 2954
intro 2955
gen 2956
gen 2957
gen 2958
gen 2959
gen 2960
gen 2961
gen 2962
gen 2963
gen 2964
intro 2965
+ 472 216
+ 270 120
+ 2967 2968
= 2969 0
* 217 0
+ 2971 219
+ 241 215
* 2973 8
+ 216 120
+ 2974 2975
= 2976 0
+ 73 219
* 105 8
+ 2979 2975
+ 2979 0
= 2980 2981
refl 2978
law 2983
subst 2982 219 8 262 2984
+ 67 2975
= 2976 2986
refl 2972
law 2988
subst 2987 217 20 262 2989
subst 2977 2978 226 2985 2990
* 0 216
+ 105 120
+ 454 2993
+ 2992 2994
= 0 2976
+ 2992 454
+ 2997 2993
* 8 241
+ 290 2999
+ 3000 0
+ 2999 0
+ 290 3002
= 3001 3003
+ 307 8
+ 3005 0
+ 307 11
= 3006 3007
all 3008
spec 26 2992 262
spec 3009 454 3010
spec 3004 2993 3011
+ 2997 219
+ 3000 2975
= 3014 3001
+ 0 216
= 860 3016
spec 18 120 262
spec 3017 105 3018
refl 3013
law 3020
subst 3015 219 2993 3019 3021
+ 0 2975
= 2976 3023
= 2974 0
+ 216 215
* 3026 0
+ 215 241
* 3028 8
= 3029 0
+ 223 221
+ 270 472
= 3032 0
+ 2992 221
+ 290 472
+ 290 0
= 3035 3036
spec 642 0 643
refl 3034
law 3039
subst 3037 221 454 3038 3040
+ 0 472
= 3032 3042
spec 455 0 456
refl 3031
law 3045
subst 3043 223 2992 3044 3046
subst 3033 3034 2997 3041 3047
* 3028 0
+ 221 284
= 3049 3050
+ 241 8
* 3052 0
+ 284 62
= 3053 3054
all 3055
spec 83 216 262
spec 3056 215 3057
spec 3051 0 3058
subst 3030 3031 2997 3048 3059
= 2974 67
+ 241 0
+ 0 241
= 3062 3063
spec 18 215 262
spec 3064 216 3065
refl 2971
law 3067
subst 3061 217 3026 3066 3068
subst 3025 3027 2997 3060 3069
subst 3024 2971 2997 3070 2989
subst 2977 3013 2998 3022 3071
subst 2977 2998 2995 3012 3072
subst 2996 2972 2995 3073 2989
+ 454 120
+ 2992 105
+ 3075 3076
+ 2999 216
+ 290 120
+ 3078 3079
= 3080 0
+ 2992 2993
+ 454 3082
+ 2999 3036
= 3084 3003
+ 1170 11
+ 1170 0
+ 8 3087
= 3086 3088
all 3089
spec 37 454 262
spec 3090 2992 3091
spec 3085 2993 3092
+ 120 3076
+ 454 3094
+ 216 3079
+ 2999 3096
= 3097 3002
= 3096 0
+ 2992 219
+ 290 2975
= 3101 3036
refl 3100
law 3103
subst 3102 219 2993 3019 3104
+ 216 3036
+ 290 860
= 3106 3107
+ 215 11
+ 8 439
= 3109 3110
all 3111
spec 37 120 262
spec 3112 2992 3113
spec 3108 105 3114
subst 3099 3100 3082 3105 3115
refl 3095
law 3117
subst 3098 3094 3082 3116 3118
+ 3078 0
+ 2999 860
= 3120 3121
+ 1170 8
+ 3123 0
= 3124 3086
all 3125
spec 26 454 262
spec 3126 120 3127
spec 3122 3076 3128
subst 3081 3095 3083 3119 3129
subst 3081 3083 2995 3093 3130
+ 3075 224
+ 3078 2968
= 3133 3120
= 2968 540
refl 224
law 3136
subst 3135 223 2992 3044 3137
refl 3132
law 3139
subst 3134 224 3076 3138 3140
+ 0 2968
= 2969 3142
= 2967 3016
refl 222
law 3145
subst 3144 221 454 3038 3146
refl 225
law 3148
subst 3143 222 3075 3147 3149
subst 2970 3132 3077 3141 3150
subst 2970 3077 2995 3131 3151
subst 2970 2995 2972 3074 3152
subst 2970 2972 226 2991 3153
intro 3154
intro 3155
gen 3156
gen 3157
gen 3158
gen 3159
gen 3160
gen 3161
gen 3162
mp 236 2966 3163
intro 3164
* 1 105
+ 3166 8
= 0 3167
= 3167 0
spec 6 0 262
= 3167 16
spec 52 20 262
refl 209
law 3173
subst 3171 208 1 3172 3174
subst 3169 5 0 3170 3175
subst 3168 209 0 3176 3174
subst 196 0 209 3177 262
intro 3178
gen 3179
gen 3180
gen 3181
mp 214 3165 3182
intro 3183
gen 2147
mp 207 3184 3185
intro 3186
= 219 0
+ 8 20
+ 20 105
= 3190 28
refl 3189
law 3192
subst 3191 20 0 262 3193
+ 0 105
= 219 3195
refl 197
law 3197
subst 3196 105 8 262 3198
subst 3188 3189 11 3194 3199
intro 3200
intro 3201
gen 3202
gen 3203
gen 3204
gen 3205
mp 204 3187 3206
intro 3207
imp 167 92
spec 189 0 262
spec 188 8 3210
mp 3209 3211 262
mp 175 262 3212
intro 3213
dne 3214
intro 3215
gen 3216
gen 3217
mp 194 3208 3218
intro 3219
= 0 8
imp 3221 92
spec 178 0 262
spec 177 8 3223
= 11 105
imp 3225 92
all 3226
imp 3227 92
imp 2663 3228
spec 169 8 262
spec 3229 0 3230
mp 163 3231 262
mp 167 3224 3232
imp 196 114
spec 103 8 262
spec 3234 0 3235
refl 0
law 3237
subst 3221 0 8 262 3238
mp 97 3236 3239
mp 101 262 3240
intro 3241
mp 3222 3233 3242
intro 3243
gen 3244
gen 3245
mp 190 3220 3246
intro 3247
= 140 20
imp 3249 92
all 3250
imp 3251 92
spec 152 8 262
+ 243 0
= 3254 20
imp 3255 92
all 3256
imp 3257 92
= 3254 8
imp 3259 92
all 3260
imp 3261 92
imp 101 3262
imp 3258 3263
+ 247 0
= 3265 20
imp 3266 92
all 3267
imp 3268 92
= 3265 8
imp 3270 92
all 3271
imp 3272 92
imp 101 3273
imp 3269 3274
all 3275
spec 118 9 262
spec 3276 0 3277
spec 3264 8 3278
imp 196 92
imp 3280 3262
imp 114 3281
spec 178 8 262
spec 3282 0 3283
mp 101 3284 262
mp 171 3285 262
mp 175 3279 3286
mp 167 3287 262
mp 3252 3253 3288
intro 3289
dne 3290
intro 3291
intro 3292
gen 3293
gen 3294
mp 183 3248 3295
intro 3296
spec 161 0 262
mp 155 3298 262
= 3265 105
imp 3300 92
all 3301
imp 3302 92
spec 3301 0 262
+ 247 8
= 3305 0
= 0 105
= 0 126
refl 128
law 3309
subst 3308 128 20 262 3310
refl 20
law 3312
subst 3307 20 128 3311 3313
= 3305 121
= 0 20
refl 8
law 3317
subst 3316 8 156 262 3318
+ 54 3195
+ 105 156
+ 120 9
= 0 3322
= 3322 0
+ 105 205
+ 120 419
= 3326 0
+ 54 106
+ 54 755
= 3329 205
spec 541 0 542
refl 3328
law 3332
subst 3330 106 3195 3331 3333
+ 120 205
= 3335 417
spec 863 54 864
spec 3336 0 3337
subst 3327 3328 3320 3334 3338
= 3322 121
refl 3321
law 3341
subst 3340 156 205 2147 3342
subst 3324 3325 3320 3339 3343
subst 3323 3321 3320 3344 3342
+ 409 0
+ 412 8
= 3347 0
spec 418 0 425
subst 3348 3328 3320 3334 3349
= 3305 16
refl 3254
law 3352
subst 3351 243 409 563 3353
subst 3306 3346 3320 3350 3354
subst 3306 3320 3321 3345 3355
subst 3315 156 8 3319 3356
subst 3306 128 20 3314 3357
mp 3255 3304 3358
intro 3359
mp 3303 262 3360
intro 3361
gen 3362
mp 159 3299 3363
intro 3364
dne 3365
mp 3258 262 3366
intro 3367
= 105 0
= 105 106
subst 3221 0 1 262 3238
= 0 547
+ 20 1
add0 20
law 3374
refl 3373
law 3376
subst 3372 3373 20 3375 3377
subst 3370 1 0 3371 3378
subst 3369 28 8 262 3379
mp 40 262 3380
intro 3381
dne 3382
mp 3258 262 3383
intro 3384
mp 155 3368 3385
intro 3386
dne 3387
mp 3258 262 3388
intro 3389
gen 3390
mp 100 262 3391
intro 3392
dne 3393
intro 3394
intro 3395
gen 3396
gen 3397
mp 179 3297 3398
intro 3399
= 11 139
imp 3401 92
all 3402
imp 3403 92
imp 191 3404
all 3405
imp 169 3406
all 3407
imp 95 92
imp 3409 2675
all 3410
ind 169
spec 95 0 262
mp 95 262 3413
intro 3414
dne 3415
intro 3416
gen 3417
mp 3411 3412 3418
= 28 243
imp 3420 92
all 3421
imp 3422 92
= 11 247
imp 3424 92
all 3425
imp 3426 92
spec 146 0 262
spec 145 20 3428
= 121 8
imp 3430 92
all 3431
imp 3432 92
imp 3433 92
= 11 120
imp 3435 92
all 3436
imp 3437 92
imp 3434 3438
spec 3439 0 262
= 3265 9
imp 3441 92
all 3442
imp 3443 92
imp 3433 3444
spec 146 20 262
spec 3445 0 3446
mp 114 3447 262
subst 3273 156 8 3319 3448
mp 3258 262 3449
intro 3450
mp 2663 3440 3451
mp 3228 3429 3452
subst 3427 156 8 3319 3453
mp 3423 262 3454
intro 3455
gen 3456
mp 159 3299 3457
intro 3458
dne 3459
mp 3404 262 3460
intro 3461
= 11 243
imp 3463 92
all 3464
imp 3465 92
spec 95 9 262
subst 3466 1 0 3371 3467
mp 3404 262 3468
intro 3469
mp 155 3462 3470
intro 3471
dne 3472
intro 3473
gen 3474
intro 3475
gen 3476
mp 3408 3419 3477
mp 170 3400 3478
intro 3479
= 156 1
imp 3481 92
= 9 156
imp 3483 92
all 3484
imp 3485 92
imp 3482 3486
imp 161 3487
all 3488
imp 2408 92
= 1 156
imp 3491 92
all 3492
imp 3493 92
imp 3490 3494
ind 161
mp 2408 262 2414
intro 3497
dne 3498
intro 3499
mp 3495 3496 3500
= 156 156
spec 3484 0 262
mp 3502 3503 2931
intro 3504
intro 3505
intro 3506
gen 3507
mp 3489 3501 3508
mp 162 3480 3509
intro 3510
nz 0
law 3512
+ 8 156
= 3514 2133
+ 0 9
= 3516 2
= 9 1
imp 3517 3518
+ 0 139
= 3520 16
= 139 8
imp 3521 3522
all 3523
spec 49 156 262
spec 3524 1 3525
spec 3519 8 3526
+ 20 9
= 3528 0
+ 139 8
= 3530 0
= 0 3373
add0 8
law 3533
refl 2133
law 3535
subst 3532 2133 8 3534 3536
subst 3531 8 2133 3537 262
+ 54 16
= 0 3530
+ 2328 8
= 3541 0
+ 54 21
= 3543 205
= 28 45
spec 18 8 262
spec 3545 0 3546
refl 421
law 3548
subst 3544 11 16 3547 3549
+ 54 28
= 2633 3551
spec 423 8 424
spec 3552 0 3553
subst 3542 421 3539 3550 3554
= 3530 16
spec 3545 54 3546
= 0 2195
s 3373
= 3559 156
refl 2134
law 3561
subst 3560 2133 8 3534 3562
addS 8 1
law 3564
subst 2556 2134 9 3563 3565
refl 2129
law 3567
subst 3558 2129 9 3566 3568
subst 2323 2129 419 3557 3569
refl 10
law 3571
subst 3556 9 419 3570 3572
subst 3531 420 3539 3555 3573
subst 3540 10 3539 3574 3572
+ 8 205
+ 20 419
= 3577 0
+ 20 205
= 3579 3551
+ 8 106
= 1285 3581
all 3582
spec 37 8 262
spec 3583 54 3584
spec 3580 0 3585
subst 3578 421 3539 3550 3586
= 3528 28
refl 3514
law 3589
subst 3588 156 205 2147 3590
subst 3529 3576 3539 3587 3591
subst 3529 3539 10 3575 3592
subst 3529 10 2133 3538 3593
mp 3515 3527 3594
mp 3481 3513 3595
mp 92 262 3596
intro 3597
gen 3598
mp 150 262 3599
intro 3600
dne 3601
intro 3602
gen 3603
mp 153 3511 3604
intro 3605
= 3254 139
imp 3607 92
all 3608
imp 3609 92
spec 3608 0 262
+ 243 8
= 3612 156
= 0 128
refl 28
law 3615
subst 3614 28 8 262 3616
subst 3316 8 28 3617 3318
= 3612 0
+ 54 45
s 28
s 128
= 0 3622
= 3622 0
+ 45 54
+ 8 105
+ 3626 54
= 3627 0
+ 0 2328
= 3576 421
spec 37 0 262
spec 36 54 3631
spec 3630 20 3632
+ 0 2195
+ 8 539
= 3635 11
= 106 3195
spec 18 20 262
spec 3637 54 3638
refl 3634
law 3640
subst 3636 2195 2328 3639 3641
+ 3626 0
= 3643 3581
spec 26 0 262
spec 25 20 3645
spec 3644 54 3646
subst 3628 3634 3629 3642 3647
subst 3628 3629 3620 3633 3648
s 45
= 0 3627
+ 45 1
s 3652
+ 3626 1
s 3654
= 3655 156
add0 45
law 3657
refl 3653
law 3659
subst 3656 3652 45 3658 3660
addS 45 1
law 3662
subst 3628 3653 3650 3661 3663
refl 3625
law 3665
subst 3651 3625 3650 3664 3666
= 3622 156
spec 3637 0 3638
refl 3621
law 3670
subst 3668 28 45 3669 3671
subst 3624 3650 3625 3667 3672
subst 3624 3625 3620 3649 3673
subst 3623 3621 3620 3674 3671
+ 409 8
= 3676 0
+ 54 128
= 3678 205
refl 3551
law 3680
subst 3679 28 45 3669 3681
= 3346 3328
spec 423 20 424
spec 3683 0 3684
subst 3677 3551 3620 3682 3685
= 3612 16
= 243 0
= 0 539
= 539 0
= 548 156
refl 3559
law 3692
subst 3691 3373 20 3375 3693
addS 20 1
law 3695
subst 3690 3559 139 3694 3696
refl 2195
law 3698
subst 3689 2195 139 3697 3699
subst 3688 2195 2328 3639 3700
refl 140
law 3702
subst 3687 139 2328 3701 3703
subst 3619 2633 3620 3686 3704
subst 3619 3620 3621 3675 3705
subst 3613 28 8 3618 3706
mp 141 3611 3707
intro 3708
mp 3610 262 3709
intro 3710
gen 3711
mp 100 262 3712
intro 3713
dne 3714
intro 3715
gen 3716
gen 3717
mp 147 3606 3718
intro 3719
+ 216 105
+ 3721 0
= 3722 126
imp 3723 92
all 3724
imp 3725 92
+ 215 120
+ 3727 0
= 3728 3721
imp 3729 92
all 3730
imp 3731 92
+ 3721 11
= 3733 126
spec 3730 11 262
+ 3727 21
= 3736 3195
= 0 216
+ 215 20
= 0 3739
refl 915
law 3741
subst 3740 915 120 262 3742
refl 120
law 3744
subst 3738 120 915 3743 3745
+ 3739 0
= 3736 3747
= 0 755
refl 106
law 3750
subst 3749 106 20 262 3751
subst 3307 20 106 3752 3313
= 3736 0
+ 105 216
+ 8 3755
+ 0 3756
+ 915 106
+ 3739 755
= 0 3759
= 3759 0
+ 8 216
+ 3762 3195
+ 20 215
+ 8 120
+ 3764 3765
= 3766 0
+ 0 3755
+ 8 3768
spec 3583 0 3584
spec 35 3755 3770
+ 216 3195
+ 8 3772
+ 215 3765
+ 20 3774
= 3775 28
= 3774 0
+ 0 3721
+ 8 3727
= 3779 11
spec 441 105 442
refl 3778
law 3782
subst 3780 3721 3755 3781 3783
+ 241 11
+ 8 3062
= 3785 3786
all 3787
spec 37 216 262
spec 3788 0 3789
spec 3111 105 3790
subst 3777 3778 3768 3784 3791
refl 3773
law 3793
subst 3776 3772 3768 3792 3794
+ 3764 0
+ 20 439
= 3796 3797
spec 1287 216 1288
spec 3798 3195 3799
subst 3767 3773 3769 3795 3800
subst 3767 3769 3757 3771 3801
+ 3762 106
+ 3764 755
= 3804 3796
refl 3803
law 3806
subst 3805 106 3195 3331 3807
+ 0 755
= 3759 3809
spec 441 8 442
refl 3758
law 3812
subst 3810 915 3762 3811 3813
subst 3761 3803 3763 3808 3814
subst 3761 3763 3757 3802 3815
subst 3760 3758 3757 3816 3813
+ 3755 16
+ 120 215
+ 3819 3189
= 3820 0
+ 0 3762
+ 105 3822
+ 8 3764
+ 120 3824
= 3825 0
+ 105 3762
+ 0 3827
+ 120 3764
+ 8 3829
= 3830 11
+ 120 28
+ 20 121
= 3832 3833
spec 863 8 864
spec 3834 216 3835
refl 3828
law 3837
subst 3831 3827 3756 3836 3838
spec 863 0 864
spec 734 3762 3840
subst 3826 3828 3757 3839 3841
+ 216 16
+ 105 3843
+ 215 3189
+ 120 3845
= 3846 121
= 3845 0
+ 0 915
+ 8 3739
= 3850 11
refl 3849
law 3852
subst 3851 915 3762 3811 3853
spec 3111 8 3790
subst 3848 3849 3822 3854 3855
refl 3844
law 3857
subst 3847 3843 3822 3856 3858
+ 3819 0
+ 120 439
= 3860 3861
spec 918 216 919
spec 3862 16 3863
subst 3821 3844 3823 3859 3864
subst 3821 3823 3757 3842 3865
+ 3755 11
+ 3819 21
= 3868 3860
refl 3867
law 3870
subst 3869 11 16 3547 3871
+ 0 21
= 3736 3873
refl 3733
law 3875
subst 3874 3721 3755 3781 3876
subst 3754 3867 3818 3872 3877
subst 3754 3818 3757 3866 3878
subst 3754 3757 3758 3817 3879
subst 3748 106 20 3753 3880
subst 3737 915 120 3746 3881
mp 3734 3735 3882
intro 3883
mp 3732 262 3884
intro 3885
gen 3886
mp 109 262 3887
intro 3888
dne 3889
mp 3726 262 3890
intro 3891
gen 3892
mp 124 262 3893
intro 3894
dne 3895
intro 3896
intro 3897
gen 3898
gen 3899
gen 3900
gen 3901
mp 138 3720 3902
intro 3903
= 121 20
imp 3905 92
all 3906
imp 3907 92
= 860 105
imp 3909 92
all 3910
imp 3911 92
= 732 20
spec 3910 11 262
+ 216 21
= 3915 0
= 3915 16
= 0 120
+ 216 20
= 0 3919
refl 755
law 3921
subst 3920 755 105 262 3922
refl 105
law 3924
subst 3918 105 755 3923 3925
+ 0 3765
+ 3919 8
= 0 3928
= 3928 0
+ 3765 0
+ 20 216
+ 3932 8
= 3933 0
+ 8 540
spec 35 120 3770
+ 20 915
= 3937 28
spec 3017 0 3018
refl 733
law 3940
subst 3938 121 540 3939 3941
+ 3932 0
+ 20 860
= 3943 3944
spec 1287 120 1288
spec 3945 0 3946
subst 3934 733 3935 3942 3947
subst 3934 3935 3927 3936 3948
= 3928 16
spec 3017 8 3018
refl 756
law 3952
subst 3950 755 3765 3951 3953
subst 3930 3931 3927 3949 3954
subst 3929 756 3927 3955 3953
+ 120 16
+ 216 3189
= 3958 0
+ 8 3919
= 3960 11
refl 3809
law 3962
subst 3961 755 3765 3951 3963
spec 3112 0 3113
spec 862 8 3965
subst 3959 3809 3927 3964 3966
= 3915 860
refl 732
law 3969
subst 3968 11 16 3547 3970
subst 3916 3957 3927 3967 3971
subst 3916 3927 756 3956 3972
subst 3917 755 105 3926 3973
subst 3916 106 20 3753 3974
mp 3913 3914 3975
intro 3976
mp 3912 262 3977
intro 3978
gen 3979
mp 109 262 3980
intro 3981
dne 3982
mp 3908 262 3983
intro 3984
gen 3985
mp 109 262 3986
intro 3987
dne 3988
intro 3989
intro 3990
gen 3991
gen 3992
gen 3993
mp 119 3904 3994
intro 3995
= 2133 0
spec 99 1 262
= 3373 0
subst 3999 8 0 262 3534
mp 3997 3998 4000
intro 4001
intro 4002
gen 4003
gen 4004
mp 104 3996 4005
intro 4006
spec 93 0 262
mp 6 4008 3170
intro 4009
gen 4010
mp 96 4007 4011
intro 4012
* 72 156
* 8 156
* 20 4015
= 4014 4016
imp 87 4017
all 4018
* 62 1
* 0 1
* 8 4021
= 4020 4022
ind 87
* 72 1
= 4025 0
* 8 1
* 20 1
= 4028 73
= 0 4027
mul0 0
law 4031
refl 4021
law 4033
subst 4030 4021 1 4032 4034
refl 4027
law 4036
subst 4029 1 4021 4035 4037
= 0 4028
mul0 8
law 4040
subst 4039 4027 1 4041 4037
subst 2386 4027 4022 4038 4042
mul0 62
law 4044
subst 4026 1 4022 4043 4045
mp 4023 4024 4046
* 770 9
= 4048 0
+ 85 72
* 770 8
+ 4051 770
= 4052 0
+ 86 72
* 105 72
+ 4055 770
= 4056 0
+ 62 8
* 20 4058
+ 72 20
* 105 4060
= 4061 639
* 20 9
= 0 4063
mulS 8 0
law 4065
refl 4015
law 4067
subst 4064 4015 4058 4066 4068
refl 4059
law 4070
subst 4062 4058 4015 4069 4071
= 0 4061
+ 72 0
* 105 4074
+ 4055 639
= 4075 4076
spec 2031 62 2032
spec 4077 8 4078
subst 4073 4059 4054 4079 4071
subst 4057 4059 4016 4072 4080
+ 0 770
= 4052 4082
refl 4050
law 4084
subst 4083 85 86 262 4085
subst 4053 4054 4016 4081 4086
mulS 72 0
law 4088
subst 4049 4050 4016 4087 4089
intro 4090
gen 4091
mp 4019 4047 4092
gen 4093
gen 4094
mp 90 4013 4095
intro 4096
* 197 8
= 4098 0
* 0 21
* 8 197
= 4101 0
+ 1913 67
* 8 105
* 8 20
+ 4104 4105
= 4106 0
+ 73 67
+ 2979 4105
= 4109 2981
spec 69 0 262
spec 68 8 4111
refl 4108
law 4113
subst 4110 67 62 4112 4114
+ 0 4105
= 4106 4116
spec 68 20 4111
refl 4103
law 4119
subst 4117 1913 73 4118 4120
subst 4107 4108 80 4115 4121
* 8 106
+ 4104 62
= 4123 4124
spec 77 0 262
spec 76 20 4126
spec 4125 8 4127
subst 4102 4103 80 4122 4128
* 197 0
* 0 197
= 4130 4131
spec 69 21 262
spec 4132 0 4133
subst 4099 4100 80 4129 4134
gen 4135
gen 4136
gen 4137
mp 84 4097 4138
intro 4139
* 20 3514
* 20 156
+ 72 4142
= 4141 4143
imp 75 4144
all 4145
* 8 2
+ 62 4027
= 4147 4148
ind 75
* 20 2133
= 4151 0
= 72 0
+ 62 1
+ 72 1
= 4155 4074
refl 4154
law 4157
subst 4156 1 4027 4042 4158
= 0 4155
add0 62
law 4161
subst 4160 4154 62 4162 4158
subst 4153 4154 4148 4159 4163
= 4151 73
refl 4147
law 4166
subst 4165 2 0 2137 4167
subst 4152 62 4148 4164 4168
mp 4149 4150 4169
* 105 3528
= 4171 0
* 20 12
s 21
* 105 4174
= 4175 0
+ 71 20
* 105 21
+ 4178 105
= 4179 0
+ 74 20
+ 770 2979
+ 4182 105
= 4183 0
+ 73 20
+ 72 4185
+ 2979 105
+ 770 4187
+ 770 0
= 4188 4189
* 105 9
= 0 4191
mulS 20 0
law 4193
refl 4142
law 4195
subst 4192 4142 4185 4194 4196
refl 4186
law 4198
subst 4190 4185 4142 4197 4199
+ 4182 0
+ 770 2981
= 4201 4202
+ 772 8
+ 4204 0
+ 772 11
= 4205 4206
all 4207
spec 26 72 262
spec 4208 73 4209
spec 4203 20 4210
subst 4184 4186 4143 4200 4211
= 4179 3195
refl 4177
law 4214
subst 4213 71 74 262 4215
subst 4180 4181 4143 4212 4216
mulS 20 11
law 4218
subst 4176 4177 4143 4217 4219
= 4171 639
addS 8 0
law 4222
refl 4141
law 4224
subst 4221 3514 12 4223 4225
subst 4172 4173 4143 4220 4226
intro 4227
gen 4228
mp 4146 4170 4229
gen 4230
gen 4231
mp 78 4140 4232
intro 4233
* 156 8
= 4015 4235
imp 68 4236
all 4237
= 4021 51
ind 68
= 4027 0
= 0 2315
spec 52 0 262
refl 51
law 4244
subst 4242 51 1 4243 4245
subst 4241 1 51 4246 4032
mp 4239 4240 4247
= 4063 0
= 4060 0
+ 67 8
* 9 20
= 0 4252
spec 65 0 262
spec 64 8 4254
refl 4235
law 4256
subst 4253 4235 4251 4255 4257
= 4060 45
refl 4058
law 4260
subst 4259 62 67 262 4261
subst 4250 4251 4235 4258 4262
subst 4249 4058 4235 4263 4066
intro 4264
gen 4265
mp 4238 4248 4266
gen 4267
mp 70 4234 4268
intro 4269
* 9 156
+ 4015 156
= 4271 4272
imp 64 4273
all 4274
* 156 1
+ 4021 1
= 4276 4277
ind 64
* 9 1
= 4280 0
+ 4027 1
= 0 4282
add0 4021
law 4284
refl 4277
law 4286
subst 4283 4277 4021 4285 4287
subst 2386 4021 4277 4288 4035
mul0 156
law 4290
subst 4281 1 4277 4289 4291
mp 4278 4279 4292
* 139 9
= 4294 0
+ 61 9
* 139 8
+ 4297 139
= 4298 0
+ 63 9
+ 72 8
+ 4301 139
= 4302 0
+ 63 8
s 4304
+ 4301 20
s 4306
= 4307 0
+ 4058 0
s 4309
+ 4060 8
s 4311
= 4312 0
+ 4058 156
+ 4060 9
= 4315 3516
refl 4314
law 4317
subst 4316 4058 4015 4069 4318
= 0 4315
addS 4058 0
law 4321
subst 4320 4314 4310 4322 4318
subst 4313 4314 4272 4319 4323
= 4307 156
+ 4301 0
+ 4074 8
= 4326 4327
+ 770 8
+ 4329 0
+ 4189 8
= 4330 4331
all 4332
spec 32 62 262
spec 4333 0 4334
spec 4328 8 4335
refl 4305
law 4337
subst 4325 4304 4309 4336 4338
subst 4308 4310 4272 4324 4339
addS 63 8
law 4341
subst 4303 4305 4272 4340 4342
= 4298 3520
refl 4296
law 4345
subst 4344 61 63 262 4346
subst 4299 4300 4272 4343 4347
mulS 9 0
law 4349
subst 4295 4296 4272 4348 4350
intro 4351
gen 4352
mp 4275 4293 4353
gen 4354
mp 66 4270 4355
intro 4356
* 54 156
= 4358 156
imp 59 4359
all 4360
* 54 1
= 4362 1
ind 59
mul0 54
law 4365
mp 4363 4364 4366
* 54 9
= 4368 0
= 2771 0
s 2422
s 2450
= 4372 0
s 58
s 511
= 4375 156
refl 4374
law 4377
subst 4376 58 0 262 4378
= 4372 156
add0 58
law 4381
refl 4371
law 4383
subst 4380 2422 58 4382 4384
subst 4373 4374 156 4379 4385
addS 58 1
law 4387
subst 4370 4371 156 4386 4388
mulS 54 0
law 4390
subst 4369 2242 156 4389 4391
intro 4392
gen 4393
mp 4361 4367 4394
mp 60 4357 4395
intro 4396
* 8 54
= 4398 0
+ 4021 0
+ 4027 8
= 4401 0
= 4401 16
refl 4400
law 4404
subst 4403 4021 1 4032 4405
subst 4402 5 0 3170 4406
mulS 0 1
law 4408
subst 4399 4400 0 4407 4409
gen 4410
mp 57 4397 4411
intro 4412
* 1 156
= 4414 1
imp 52 4415
all 4416
* 1 1
= 4418 1
ind 52
mul0 1
law 4421
mp 4419 4420 4422
* 1 9
= 4424 0
= 2841 0
add0 51
law 4427
subst 4426 51 1 262 4428
mulS 1 0
law 4430
subst 4425 2340 1 4429 4431
intro 4432
gen 4433
mp 4417 4423 4434
mp 53 4413 4435
intro 4436
= 106 28
= 105 20
imp 4438 4439
= 121 11
= 120 8
imp 4441 4442
all 4443
spec 43 20 262
spec 4444 8 4445
spec 4440 0 4446
= 128 0
= 3626 0
spec 17 8 2127
subst 4449 16 11 4450 262
subst 4448 45 11 4451 3669
mp 39 4447 4452
intro 4453
gen 4454
gen 4455
gen 4456
mp 50 4437 4457
intro 4458
+ 20 156
= 4460 3514
imp 4461 40
imp 41 4462
all 4463
= 2133 2
imp 4465 97
ind 41
subst 3999 2 0 2137 262
subst 196 2133 0 4468 3537
intro 4469
mp 4466 4467 4470
= 3621 12
inj 28 11
law 4473
+ 105 9
= 4475 0
subst 4476 3514 12 4223 262
= 0 4475
addS 20 0
law 4479
refl 4460
law 4481
subst 4478 4460 3621 4480 4482
subst 3624 4460 12 4477 4483
mp 4472 4474 4484
mp 39 262 4485
intro 4486
intro 4487
gen 4488
mp 4464 4471 4489
gen 4490
gen 4491
mp 44 4459 4492
intro 4493
+ 105 21
= 4495 0
+ 197 8
= 4497 0
+ 3189 0
+ 3190 0
= 4500 730
spec 1287 20 1288
spec 4501 0 4502
= 4497 16
spec 3637 8 3638
refl 22
law 4506
subst 4504 21 3189 4505 4507
subst 4498 4499 34 4503 4508
= 0 4497
= 2881 729
spec 758 8 759
spec 4511 0 4512
subst 4510 22 23 4513 4507
subst 4496 22 34 4509 4514
gen 4515
gen 4516
gen 4517
mp 38 4494 4518
intro 4519
+ 20 16
+ 128 20
= 0 4522
spec 758 0 759
spec 1286 8 4524
refl 29
law 4526
subst 4523 29 4521 4525 4527
= 4495 106
refl 23
law 4530
subst 4529 11 16 3547 4531
subst 4496 4521 29 4528 4532
subst 4498 23 29 4533 4513
gen 4534
gen 4535
gen 4536
mp 33 4520 4537
intro 4538
+ 21 156
+ 20 3514
= 4540 4541
imp 24 4542
all 4543
+ 11 1
+ 8 2
= 4545 4546
ind 24
+ 21 1
= 4549 0
= 21 28
= 0 2133
refl 2
law 4553
subst 4552 2 0 2137 4554
refl 11
law 4556
subst 4551 0 2 4555 4557
add0 11
law 4559
subst 4550 11 4546 4558 4560
mp 4547 4548 4561
+ 197 9
= 4563 0
s 22
s 4497
= 4566 0
s 23
s 4495
= 4569 0
+ 20 12
+ 105 4174
= 4572 106
= 0 3528
subst 4574 3514 12 4223 3590
refl 4571
law 4576
subst 4573 12 3514 4575 4577
= 0 4572
addS 20 11
law 4580
subst 4579 4571 4568 4581 4577
subst 4570 4571 4541 4578 4582
= 4566 156
refl 4565
law 4585
subst 4584 22 23 262 4586
subst 4567 4568 4541 4583 4587
addS 21 0
law 4589
subst 4564 4565 4541 4588 4590
intro 4591
gen 4592
mp 4544 4562 4593
gen 4594
gen 4595
mp 27 4539 4596
intro 4597
+ 156 8
= 3514 4599
imp 17 4600
all 4601
= 2 5
ind 17
= 0 2683
refl 5
law 4606
subst 4605 5 0 3170 4607
subst 3997 0 5 4608 2137
mp 4603 4604 4609
= 4174 0
s 16
+ 9 20
= 0 4613
spec 14 0 262
spec 13 8 4615
refl 4599
law 4617
subst 4614 4599 4612 4616 4618
= 4174 156
refl 12
law 4621
subst 4620 11 16 262 4622
subst 4611 4612 4599 4619 4623
subst 3529 12 4599 4624 4223
intro 4625
gen 4626
mp 4602 4610 4627
gen 4628
mp 19 4598 4629
intro 4630
+ 9 156
s 3514
= 4632 4633
imp 13 4634
all 4635
+ 156 1
= 4637 2132
ind 13
+ 9 1
= 4640 0
subst 3483 0 2 4555 2931
add0 156
law 4643
subst 4641 156 2132 4642 4644
mp 4638 4639 4645
+ 139 9
= 4647 0
s 10
s 3530
= 4650 0
s 12
s 4174
= 4653 156
refl 4652
law 4655
subst 4654 12 3514 4575 4656
= 4650 156
refl 4649
law 4659
subst 4658 10 12 262 4660
subst 4651 4652 4633 4657 4661
addS 9 0
law 4663
subst 4648 4649 4633 4662 4664
intro 4665
gen 4666
mp 4636 4646 4667
gen 4668
mp 15 4631 4669
intro 4670
+ 1 156
= 4672 156
imp 6 4673
all 4674
ind 6
add0 1
law 4677
mp 2344 4676 4678
+ 1 9
= 4680 0
= 2684 156
refl 2731
law 4683
subst 4682 5 0 262 4684
addS 1 0
law 4686
subst 4681 2731 156 4685 4687
intro 4688
gen 4689
mp 4675 4679 4690
mp 7 4671 4691
intro 4692
gen 2137
mp 4 4693 4694"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 9
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 9 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((((Nat.succ n5) * n6) + n7) = (Nat.succ n4)) → (((n7 = 0) → False) → ((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = n7) → False)) → False) → (((Nat.succ 0) + n8) = n7)) → ((((∀ n9 : Nat, (((n7 + n9) = (Nat.succ 0)) → False)) → False) → (n8 = 0)) → False)) → False) → (((((((n2 * n6) + (Nat.succ n3)) * (Nat.succ n5)) + (n2 * (Nat.succ n8))) = ((n2 * (Nat.succ n4)) + ((Nat.succ n3) * (Nat.succ n5)))) → (((((((Nat.succ n0) * n6) + n1) * (Nat.succ n5)) + ((Nat.succ n0) * (Nat.succ n8))) = (((Nat.succ n0) * (Nat.succ n4)) + (n1 * (Nat.succ n5)))) → False)) → False))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((((Nat.succ n5) * n6) + n7) = (Nat.succ n4)) → (((n7 = 0) → False) → ((((∃ n9 : Nat, (((Nat.succ 0) + n9) = n7)) → (((Nat.succ 0) + n8) = n7)) ∧ ((∃ n9 : Nat, ((n7 + n9) = (Nat.succ 0))) → (n8 = 0))) → ((((((n2 * n6) + (Nat.succ n3)) * (Nat.succ n5)) + (n2 * (Nat.succ n8))) = ((n2 * (Nat.succ n4)) + ((Nat.succ n3) * (Nat.succ n5)))) ∧ ((((((Nat.succ n0) * n6) + n1) * (Nat.succ n5)) + ((Nat.succ n0) * (Nat.succ n8))) = (((Nat.succ n0) * (Nat.succ n4)) + (n1 * (Nat.succ n5))))))))))))))))) :=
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
