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
  peanis_table% "v n1
v n0
* 0 1
v n4
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n2
= 2 9
imp 10 5
all 11
imp 12 5
z
s 14
= 1 15
imp 13 16
imp 8 17
all 18
v n3
= 2 20
imp 21 5
all 22
imp 23 5
imp 24 17
all 25
* 3 20
= 2 27
imp 28 5
all 29
imp 30 5
imp 31 17
all 32
imp 26 33
imp 19 34
all 35
all 36
all 37"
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
* 69 1
* 17 59
= 82 83
all 84
all 85
all 86
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 5 1
= 25 5
imp 115 89
all 116
imp 117 89
imp 114 118
all 119
all 120
v n3
+ 122 1
= 123 17
imp 124 89
all 125
imp 126 89
= 123 5
imp 128 89
all 129
imp 130 89
imp 118 131
imp 127 132
all 133
all 134
all 135
v n4
+ 137 1
= 138 122
imp 139 89
all 140
imp 141 89
+ 137 17
+ 143 1
+ 122 5
= 144 145
imp 146 89
all 147
imp 148 89
imp 118 149
imp 142 150
all 151
all 152
all 153
all 154
* 137 17
+ 156 1
* 122 5
= 157 158
imp 159 89
all 160
imp 161 89
imp 118 162
imp 142 163
all 164
all 165
all 166
all 167
+ 145 1
= 169 18
imp 170 89
all 171
imp 172 89
imp 173 127
all 174
all 175
all 176
s 17
+ 178 1
= 179 6
imp 180 89
all 181
imp 182 89
imp 118 183
all 184
all 185
= 7 5
imp 187 89
all 188
imp 189 89
imp 190 89
all 191
= 179 5
imp 193 89
all 194
imp 195 89
imp 114 89
imp 196 197
all 198
all 199
= 1 0
imp 201 89
s 1
= 5 203
imp 204 89
all 205
imp 206 89
imp 202 207
all 208
imp 118 89
= 8 17
imp 211 89
all 212
imp 213 89
imp 210 214
all 215
all 216
imp 197 196
imp 118 218
all 219
all 220
imp 214 114
imp 118 222
all 223
all 224
= 8 0
imp 226 201
all 227
all 228
* 17 203
* 5 203
= 230 231
imp 232 37
imp 127 233
all 234
all 235
all 236
all 233
all 238
all 239
= 59 122
imp 241 89
all 242
imp 243 89
= 59 17
imp 245 89
all 246
imp 247 89
= 1 51
imp 248 249
imp 244 250
all 251
imp 244 249
imp 248 253
all 254
imp 252 255
all 256
all 257
+ 51 1
= 259 5
imp 260 89
all 261
imp 262 89
= 25 69
imp 264 89
all 265
imp 266 89
imp 263 267
all 268
all 269
= 70 5
imp 271 89
all 272
imp 273 89
imp 202 118
imp 274 275
all 276
all 277
= 48 5
imp 279 89
all 280
imp 281 89
imp 282 201
all 283
imp 248 114
imp 274 285
all 286
all 287
= 59 51
imp 289 89
all 290
imp 291 89
imp 292 249
all 293
= 59 137
imp 295 89
all 296
imp 297 89
imp 244 248
imp 298 299
all 300
imp 301 89
imp 248 302
imp 303 89
imp 304 89
imp 244 305
imp 306 89
imp 298 253
all 308
imp 309 249
imp 249 309
imp 311 89
imp 310 312
imp 313 89
imp 307 314
all 315
all 316
all 317
* 122 1
= 319 17
imp 320 89
all 321
imp 322 89
= 319 69
imp 324 89
all 325
imp 326 89
imp 323 327
all 328
all 329
all 330
imp 226 89
all 332
imp 333 89
imp 334 201
all 335
imp 248 248
imp 102 337
all 338
imp 339 89
imp 92 340
imp 341 89
imp 342 89
imp 102 343
imp 344 89
all 345
imp 263 207
all 347
= 259 6
imp 349 89
all 350
imp 351 89
all 352
s 122
= 7 354
imp 355 89
all 356
imp 357 89
* 354 1
+ 359 5
= 360 17
imp 361 89
all 362
imp 363 89
imp 364 89
imp 358 365
imp 366 89
imp 367 89
all 368
imp 369 89
all 370
all 371
= 7 122
imp 373 89
all 374
imp 375 89
+ 69 1
= 377 122
imp 378 89
imp 376 379
imp 380 89
imp 381 89
all 382
imp 383 89
imp 384 89
all 385
imp 386 89
imp 263 387
all 388
all 389
= 17 0
= 1 122
imp 391 392
= 259 122
imp 394 89
all 395
imp 396 89
+ 319 5
= 398 137
imp 399 89
all 400
imp 401 89
imp 402 89
imp 376 403
imp 404 89
imp 397 405
imp 406 89
imp 393 407
imp 408 89
imp 381 409
all 410
all 411
all 412
all 413
= 5 0
= 1 17
imp 415 416
= 259 17
imp 418 89
all 419
imp 420 89
= 7 17
imp 422 89
all 423
imp 424 89
+ 70 5
= 426 122
imp 427 89
all 428
imp 429 89
imp 430 89
imp 425 431
imp 432 89
imp 421 433
imp 434 89
imp 417 435
imp 436 89
imp 437 89
all 438
imp 439 89
all 440
all 441
imp 183 118
all 443
all 444
imp 298 248
imp 244 446
all 447
imp 448 89
imp 244 449
imp 450 89
imp 451 89
imp 248 452
imp 453 89
imp 307 454
all 455
all 456
all 457
= 319 18
imp 459 89
all 460
imp 461 89
= 319 5
imp 463 89
all 464
imp 465 89
imp 462 466
imp 323 467
all 468
all 469
all 470
imp 462 323
imp 466 472
all 473
all 474
all 475
+ 17 158
+ 0 319
= 477 478
imp 479 89
all 480
imp 481 89
imp 482 89
all 483
imp 484 89
imp 485 274
all 486
all 487
v n5
* 489 5
+ 137 490
* 489 1
+ 122 492
= 491 493
imp 494 89
all 495
imp 496 89
imp 497 89
all 498
imp 499 89
+ 122 490
+ 17 492
= 501 502
imp 503 89
all 504
imp 505 89
imp 506 89
all 507
imp 508 89
= 491 502
imp 510 89
all 511
imp 512 89
imp 513 89
all 514
imp 515 89
imp 509 516
imp 500 517
all 518
all 519
all 520
all 521
* 137 5
+ 122 523
* 137 1
+ 17 525
= 524 526
imp 527 89
all 528
imp 529 89
imp 530 89
all 531
imp 532 89
+ 17 523
+ 122 525
= 534 535
imp 536 89
all 537
imp 538 89
imp 539 89
all 540
imp 541 89
imp 533 542
all 543
all 544
all 545
= 525 122
imp 547 89
all 548
imp 549 89
imp 533 509
imp 550 551
all 552
all 553
all 554
all 555
imp 274 485
all 557
all 558
= 59 489
imp 560 89
all 561
imp 562 89
imp 563 248
imp 298 564
all 565
imp 566 89
imp 298 567
imp 568 89
imp 569 89
imp 244 570
imp 571 89
imp 244 564
all 573
imp 574 89
imp 298 575
imp 576 89
imp 577 89
imp 248 578
imp 579 89
imp 572 580
imp 500 581
all 582
all 583
all 584
all 585
imp 391 415
= 7 137
imp 588 89
all 589
imp 590 89
* 122 17
+ 592 1
= 593 137
imp 594 89
imp 591 595
imp 596 89
imp 597 89
all 598
imp 599 89
imp 397 600
imp 601 89
imp 587 602
imp 603 89
imp 381 604
all 605
all 606
all 607
all 608
imp 415 201
imp 421 384
imp 611 89
imp 610 612
imp 613 89
imp 614 89
all 615
imp 616 89
all 617
all 618
imp 210 425
all 620
all 621
s 137
+ 623 1
s 489
= 624 625
imp 626 89
all 627
imp 628 89
* 623 5
+ 630 122
= 631 489
* 623 1
+ 633 17
= 634 489
imp 635 214
imp 632 636
imp 629 637
all 638
all 639
all 640
all 641
all 642
all 643
+ 354 1
= 645 489
imp 646 89
all 647
imp 648 89
* 137 122
+ 650 17
= 651 489
imp 652 89
imp 649 653
imp 654 89
= 7 489
imp 656 89
all 657
imp 658 89
+ 523 1
= 660 489
imp 661 89
imp 659 662
imp 663 89
= 122 5
= 17 1
imp 666 89
imp 665 667
imp 668 89
imp 664 669
imp 655 670
all 671
all 672
all 673
all 674
all 675
all 676
imp 409 381
imp 604 678
imp 397 679
all 680
all 681
all 682
all 683
imp 409 378
imp 604 685
all 686
all 687
all 688
all 689
+ 137 319
= 477 691
imp 692 89
all 693
imp 694 89
imp 695 89
all 696
imp 697 89
imp 437 698
all 699
all 700
all 701
= 122 0
= 5 17
imp 703 704
= 259 137
imp 706 89
all 707
imp 708 89
= 179 137
imp 710 89
all 711
imp 712 89
+ 525 17
= 714 122
imp 715 89
all 716
imp 717 89
imp 718 89
imp 713 719
imp 720 89
imp 709 721
imp 722 89
imp 705 723
imp 724 89
imp 563 446
all 726
imp 727 89
imp 244 728
imp 729 89
imp 730 89
imp 298 731
imp 732 89
imp 580 733
imp 725 734
all 735
all 736
all 737
all 738
= 25 122
imp 740 89
all 741
imp 742 89
imp 307 89
all 744
imp 745 89
imp 743 746
all 747
all 748
all 749
all 746
all 751
imp 274 466
imp 323 753
all 754
all 755
all 756
* 592 1
= 758 158
imp 759 89
all 760
imp 761 89
imp 274 762
all 763
all 764
all 765
imp 391 89
imp 762 274
imp 767 768
all 769
all 770
all 771
= 319 489
imp 773 89
all 774
imp 775 89
= 319 137
imp 777 89
all 778
imp 779 89
v n6
= 59 781
imp 782 89
all 783
imp 784 89
imp 563 298
imp 785 786
all 787
imp 788 89
imp 780 789
imp 790 89
imp 791 89
imp 776 792
imp 793 89
* 17 489
= 59 795
imp 796 89
all 797
imp 798 89
* 17 137
= 59 800
imp 801 89
all 802
imp 803 89
* 17 122
= 59 805
imp 806 89
all 807
imp 808 89
imp 804 809
imp 799 810
imp 794 811
all 812
all 813
all 814
all 815
all 816
imp 114 274
all 818
all 819
= 55 17
imp 821 89
all 822
imp 823 89
imp 248 292
imp 244 825
all 826
imp 827 89
imp 97 828
imp 829 89
imp 830 89
imp 824 831
imp 832 89
imp 252 833
all 834
all 835
= 59 592
imp 837 89
all 838
imp 839 89
imp 840 244
imp 244 840
imp 842 89
imp 841 843
imp 844 89
imp 255 845
all 846
all 847
all 848
imp 298 250
all 850
imp 252 851
imp 323 852
all 853
all 854
all 855
imp 563 253
all 857
= 59 650
imp 859 89
all 860
imp 861 89
imp 862 248
imp 563 863
all 864
imp 865 89
imp 840 866
imp 867 89
imp 868 89
imp 298 869
imp 870 89
imp 733 871
imp 858 872
all 873
all 874
all 875
all 876
imp 862 249
imp 248 878
all 879
hyp
spec 257 1 881
spec 256 69 882
= 51 51
imp 880 884
imp 884 880
imp 886 89
imp 885 887
= 55 592
imp 889 89
all 890
imp 891 89
imp 862 292
imp 248 893
all 894
imp 895 89
imp 892 896
imp 897 89
imp 898 89
imp 97 899
imp 900 89
* 489 137
= 59 902
imp 903 89
all 904
imp 905 89
imp 906 248
imp 244 907
all 908
imp 909 89
imp 862 910
imp 911 89
imp 912 89
imp 248 913
imp 914 89
imp 906 249
imp 244 916
all 917
imp 918 249
imp 249 918
imp 920 89
imp 919 921
imp 922 89
imp 915 923
spec 317 1 881
spec 316 69 925
spec 924 51 926
= 55 122
imp 928 89
all 929
imp 930 89
imp 298 292
imp 248 932
all 933
imp 934 89
imp 931 935
imp 936 89
imp 937 89
imp 97 938
imp 939 89
imp 298 249
imp 244 941
all 942
imp 580 915
imp 943 944
imp 785 248
imp 298 946
all 947
imp 948 89
imp 563 949
imp 950 89
imp 951 89
imp 244 952
imp 953 89
* 489 17
= 59 955
imp 956 89
all 957
imp 958 89
* 781 122
= 59 960
imp 961 89
all 962
imp 963 89
imp 964 248
imp 298 965
all 966
imp 967 89
imp 959 968
imp 969 89
imp 970 89
imp 244 971
imp 972 89
imp 954 973
imp 309 974
all 975
spec 876 1 881
spec 875 17 977
spec 976 5 978
spec 945 51 979
imp 248 941
all 981
imp 851 982
spec 257 5 881
spec 983 1 984
mp 252 985 881
mp 255 980 986
spec 835 1 881
spec 834 17 988
imp 563 250
all 990
imp 563 249
imp 248 992
all 993
imp 991 994
spec 257 17 881
spec 995 1 996
mp 851 997 881
mp 982 989 998
mp 940 987 999
mp 901 927 1000
mp 886 881 881
intro 1002
intro 1003
mp 888 1001 1004
intro 1005
dne 1006
refl 51
law 1008
mp 884 1007 1009
mp 880 883 1010
intro 1011
intro 1012
gen 1013
gen 1014
gen 1015
intro 1016
mp 298 881 881
intro 1018
intro 1019
mp 732 881 1020
intro 1021
dne 1022
mp 298 881 1023
= 70 137
imp 1025 89
all 1026
imp 1027 89
= 70 523
imp 1029 89
all 1030
imp 1031 89
imp 1028 1032
spec 330 1 881
spec 329 17 1034
spec 1033 5 1035
mp 730 881 881
intro 1037
intro 1038
mp 732 881 1039
intro 1040
dne 1041
mp 244 881 881
intro 1043
intro 1044
mp 729 1042 1045
intro 1046
dne 1047
mp 244 1036 1048
mp 840 881 1049
imp 563 244
imp 785 1051
all 1052
imp 1053 89
imp 1028 1054
= 70 489
imp 1056 89
all 1057
imp 1058 89
imp 1055 89
imp 1060 89
imp 1059 1061
mp 1060 881 881
intro 1063
intro 1064
mp 1062 881 1065
intro 1066
dne 1067
mp 1053 881 881
intro 1069
intro 1070
mp 1055 1068 1071
intro 1072
dne 1073
spec 1052 1 1074
mp 563 1075 881
imp 862 298
imp 298 862
imp 1078 89
imp 1077 1079
imp 906 563
imp 563 906
imp 1082 89
imp 1081 1083
imp 1084 89
imp 994 1085
* 781 17
= 59 1087
imp 1088 89
all 1089
imp 1090 89
imp 1091 785
imp 785 1091
imp 1093 89
imp 1092 1094
imp 1095 89
imp 255 1096
all 1097
spec 848 122 881
spec 1098 17 1099
spec 1086 1 1100
imp 785 941
all 1102
= 70 781
imp 1104 89
all 1105
imp 1106 89
v n7
= 59 1108
imp 1109 89
all 1110
imp 1111 89
imp 1112 250
all 1113
imp 1114 252
imp 1107 1115
spec 855 1 881
spec 854 137 1117
spec 1116 17 1118
mp 563 1119 881
mp 1103 1120 881
mp 982 1101 1121
mp 1077 881 881
intro 1123
intro 1124
mp 1080 1122 1125
intro 1126
dne 1127
mp 862 1128 881
mp 298 1076 1129
intro 1130
intro 1131
gen 1132
mp 865 1050 1133
intro 1134
mp 868 1024 1135
intro 1136
intro 1137
intro 1138
gen 1139
gen 1140
gen 1141
gen 1142
mp 877 1017 1143
intro 1144
spec 308 1 881
= 492 5
imp 1147 89
all 1148
imp 1149 89
imp 1150 274
imp 1059 1151
spec 756 1 881
spec 755 122 1153
spec 1152 17 1154
mp 298 1155 881
mp 550 1156 881
mp 244 1146 1157
mp 248 1158 881
intro 1159
intro 1160
gen 1161
intro 1162
intro 1163
gen 1164
gen 1165
gen 1166
mp 856 1145 1167
intro 1168
* 17 51
spec 53 17 881
= 59 158
imp 1172 89
all 1173
imp 1174 89
imp 244 292
imp 248 1176
all 1177
imp 1178 89
imp 824 1179
imp 1180 89
imp 1181 89
imp 97 1182
imp 1183 89
imp 244 932
all 1185
imp 1186 89
imp 931 1187
imp 1188 89
imp 1189 89
imp 824 1190
imp 1191 89
= 59 156
imp 1193 89
all 1194
imp 1195 89
* 137 51
= 59 1197
imp 1198 89
all 1199
imp 1200 89
imp 862 1201
imp 1196 1202
imp 1192 1203
= 55 137
imp 1205 89
all 1206
imp 1207 89
imp 563 292
imp 298 1209
all 1210
imp 1211 89
imp 1208 1212
imp 1213 89
imp 1214 89
imp 931 1215
imp 1216 89
= 59 1170
imp 1218 89
all 1219
imp 1220 89
imp 804 1221
imp 809 1222
imp 1217 1223
all 1224
imp 785 298
imp 563 1226
all 1227
imp 1228 89
imp 776 1229
imp 1230 89
imp 1231 89
imp 780 1232
imp 1233 89
imp 799 809
imp 804 1235
imp 1234 1236
all 1237
all 1238
spec 816 1 881
spec 815 5 1240
spec 1239 51 1241
spec 1225 17 1242
spec 1204 1 1243
spec 834 5 988
mp 255 1245 881
mp 1184 1244 1246
* 1 17
= 1248 70
spec 1173 17 881
= 1 158
* 1 122
= 319 1252
spec 66 17 881
spec 1253 1 1254
refl 70
law 1256
subst 1251 70 1248 1255 1257
mp 1249 1250 1258
intro 1259
mp 1175 1247 1260
mp 840 1261 881
subst 274 1170 17 1171 1262
intro 1263
mp 841 881 1264
mp 244 1036 881
intro 1266
mp 842 1265 1267
intro 1268
intro 1269
gen 1270
gen 1271
gen 1272
mp 849 1169 1273
intro 1274
spec 97 5 881
mp 824 881 1276
spec 97 1 881
mp 97 881 1278
spec 819 1 881
spec 818 51 1280
mp 244 1146 881
mp 248 1282 881
mp 249 1281 1283
intro 1284
intro 1285
gen 1286
mp 827 1279 1287
intro 1288
mp 830 1277 1289
intro 1290
intro 1291
gen 1292
gen 1293
mp 836 1275 1294
intro 1295
spec 92 5 881
subst 466 5 1 881 1297
intro 1298
gen 1299
gen 1300
mp 820 1296 1301
intro 1302
imp 415 89
* 122 781
= 59 1305
imp 1306 89
all 1307
imp 1308 89
* 122 489
= 59 1310
imp 1311 89
all 1312
imp 1313 89
* 137 1108
= 59 1315
imp 1316 89
all 1317
imp 1318 89
* 137 781
= 59 1320
imp 1321 89
all 1322
imp 1323 89
imp 1324 248
imp 1319 1325
all 1326
imp 1327 89
imp 1314 1328
imp 1329 89
imp 1330 89
imp 1309 1331
imp 1332 89
imp 1333 89
all 1334
v n8
* 489 1336
= 59 1337
imp 1338 89
all 1339
imp 1340 89
imp 1341 299
all 1342
imp 1343 89
imp 248 1344
imp 1345 89
imp 1346 89
imp 1319 1347
imp 1348 89
imp 1349 89
all 1350
imp 1351 89
* 5 122
* 5 137
spec 751 1354 881
spec 1352 1353 1355
* 122 137
= 70 1357
imp 1358 89
all 1359
imp 1360 89
= 319 1310
imp 1362 89
all 1363
imp 1364 89
= 319 1305
imp 1366 89
all 1367
imp 1368 89
mp 1330 881 881
intro 1370
intro 1371
mp 1332 881 1372
intro 1373
dne 1374
mp 1327 881 881
intro 1376
intro 1377
mp 1329 1375 1378
intro 1379
dne 1380
spec 1326 17 1381
= 795 795
spec 1367 489 881
refl 795
law 1385
mp 1383 1384 1386
intro 1387
mp 1369 1382 1388
= 800 800
spec 1363 137 881
refl 800
law 1392
mp 1390 1391 1393
intro 1394
mp 1365 1389 1395
* 137 489
= 319 1397
imp 1398 89
all 1399
imp 1400 89
= 70 1397
imp 1402 89
all 1403
imp 1404 89
= 525 5
imp 1406 89
all 1407
imp 1408 89
imp 466 1409
imp 550 1410
= 492 17
imp 1412 89
all 1413
imp 1414 89
imp 274 1150
imp 1415 1416
all 1417
spec 756 17 881
spec 1418 5 1419
spec 1411 1357 1420
= 319 1320
imp 1422 89
all 1423
imp 1424 89
= 319 1315
imp 1426 89
all 1427
imp 1428 89
* 489 1108
= 59 1430
imp 1431 89
all 1432
imp 1433 89
imp 1434 244
imp 1341 1435
= 70 1320
imp 1437 89
all 1438
imp 1439 89
all 1436
imp 1441 89
imp 1440 1442
= 70 1315
imp 1444 89
all 1445
imp 1446 89
imp 1443 89
imp 1448 89
imp 1447 1449
mp 1448 881 881
intro 1451
intro 1452
mp 1450 881 1453
intro 1454
dne 1455
mp 1441 881 881
intro 1457
intro 1458
mp 1443 1456 1459
intro 1460
dne 1461
spec 1436 17 1462
mp 1429 1463 881
mp 1425 1464 881
mp 323 1421 1465
* 489 781
= 59 1467
imp 1468 89
all 1469
imp 1470 89
* 955 1
= 1472 490
imp 1473 89
all 1474
imp 1475 89
imp 274 1476
* 1087 1
* 781 5
= 1478 1479
imp 1480 89
all 1481
imp 1482 89
imp 274 1483
all 1484
spec 765 122 881
spec 1485 1 1486
spec 1477 137 1487
= 59 1336
imp 1489 89
all 1490
imp 1491 89
imp 1112 785
imp 1492 1493
= 492 781
imp 1495 89
all 1496
imp 1497 89
all 1494
imp 1499 89
imp 1498 1500
= 492 1108
imp 1502 89
all 1503
imp 1504 89
imp 1501 89
imp 1506 89
imp 1505 1507
mp 1506 881 881
intro 1509
intro 1510
mp 1508 881 1511
intro 1512
dne 1513
mp 1499 881 881
intro 1515
intro 1516
mp 1501 1514 1517
intro 1518
dne 1519
spec 1494 1 1520
* 523 1
= 1522 1315
imp 1523 89
all 1524
imp 1525 89
imp 703 89
= 137 0
imp 1528 89
imp 1476 274
imp 1529 1530
= 489 0
imp 1532 89
imp 1483 274
imp 1533 1534
all 1535
spec 771 122 881
spec 1536 1 1537
spec 1531 781 1538
mp 1527 1539 881
= 1 523
refl 319
law 1542
subst 1541 319 5 881 1543
mp 1447 881 881
intro 1545
intro 1546
mp 1450 881 1547
intro 1548
dne 1549
subst 1341 5 319 1544 1550
mp 1526 1540 1551
mp 1112 1521 1552
= 1522 1320
imp 1554 89
all 1555
imp 1556 89
spec 1531 489 1538
mp 1527 1558 881
mp 1440 881 881
intro 1560
intro 1561
mp 1443 1456 1562
intro 1563
dne 1564
subst 1434 5 319 1544 1565
mp 1557 1559 1566
mp 785 1553 1567
mp 563 1488 1568
subst 1471 319 5 881 1569
mp 1405 1466 1570
mp 1401 881 1571
intro 1572
gen 1573
mp 465 1396 1574
intro 1575
dne 1576
mp 1361 881 1577
intro 1578
gen 1579
mp 1335 1356 1580
intro 1581
dne 1582
mp 809 881 1583
intro 1584
* 5 17
= 1 805
= 1252 0
refl 5
law 1589
subst 416 5 0 881 1590
spec 49 17 881
subst 1588 0 5 1591 1592
refl 1586
law 1594
subst 1587 1586 0 1593 1595
spec 102 1 881
subst 274 0 1586 1596 1597
mp 809 881 1598
intro 1599
mp 1304 1585 1600
intro 1601
dne 1602
intro 1603
intro 1604
intro 1605
gen 1606
gen 1607
gen 1608
gen 1609
gen 1610
mp 817 1303 1611
intro 1612
spec 321 1 881
= 137 203
imp 1615 89
all 1616
spec 208 122 881
mp 1527 1618 881
= 158 17
* 158 203
= 1621 230
* 156 203
* 122 203
= 1623 1624
= 156 122
imp 1625 1626
* 489 122
* 1628 203
= 1629 231
= 1628 5
imp 1630 1631
all 1632
spec 239 158 881
spec 1633 17 1634
spec 1627 1 1635
* 156 1
= 1637 319
* 156 489
= 1639 1
* 650 5
* 902 17
= 1642 1
* 1 489
= 492 1644
spec 66 137 881
spec 1645 17 1646
subst 1643 156 800 1647 881
* 5 1357
= 1 1642
* 1357 5
* 1397 17
= 1652 1
* 122 1354
* 137 795
= 1655 1
* 1353 137
* 800 1
* 17 525
= 1658 1659
* 158 1
* 122 59
= 1661 1662
all 1663
spec 86 5 881
spec 1664 122 1665
spec 1660 137 1666
* 158 137
= 1639 1644
* 1 137
= 525 1670
spec 66 122 881
spec 1671 5 1672
refl 1668
law 1674
subst 1669 158 1353 1673 1675
= 1 1639
* 137 70
= 1637 1678
* 490 1
* 489 59
= 1680 1681
all 1682
spec 86 122 881
spec 1683 5 1684
spec 1679 137 1685
subst 1677 1668 1654 1686 1675
subst 1656 1668 1657 1676 1687
subst 1656 1657 1649 1667 1688
* 122 523
* 137 955
= 1691 525
spec 1645 5 1646
refl 1690
law 1694
subst 1692 523 1354 1693 1695
* 1397 1
* 137 492
= 1697 1698
spec 1683 137 1684
spec 1699 5 1700
subst 1653 1690 1654 1696 1701
subst 1653 1654 1649 1689 1702
= 1642 1248
spec 1645 122 1646
refl 1641
law 1706
subst 1704 650 1357 1705 1707
subst 1643 1651 1649 1703 1708
subst 1650 1641 1649 1709 1707
subst 1640 1657 1649 1667 1676
subst 1640 1649 1641 1710 1711
subst 1640 1641 800 1648 1712
subst 1638 137 203 881 1713
mp 1622 1636 1714
mp 1620 881 1715
intro 1716
gen 1717
mp 1617 1619 1718
intro 1719
dne 1720
mp 271 1614 1721
intro 1722
mp 323 881 1723
intro 1724
gen 1725
mp 761 881 1726
intro 1727
dne 1728
intro 1729
intro 1730
gen 1731
gen 1732
gen 1733
mp 772 1613 1734
intro 1735
* 650 1
= 1737 156
imp 1738 89
all 1739
imp 1740 89
spec 1739 1 881
= 1641 1
* 122 70
* 137 158
= 1745 525
refl 1744
law 1747
subst 1746 70 5 881 1748
* 1 805
= 1 1745
= 1745 1
* 122 1248
* 137 1353
= 1754 1
* 1 592
* 5 650
= 1757 59
spec 1671 17 1672
refl 1756
law 1760
subst 1758 592 805 1759 1761
* 1252 17
* 1354 1
* 5 525
= 1764 1765
spec 86 1 881
spec 85 122 1767
spec 1766 17 1768
* 319 17
* 523 122
= 1771 1252
spec 1671 1 1672
refl 1770
law 1774
subst 1772 319 1252 1773 1775
= 1 1771
* 137 59
= 1522 1778
spec 1683 1 1684
spec 1779 17 1780
subst 1777 1770 1753 1781 1775
subst 1755 1770 1763 1776 1782
subst 1755 1763 1756 1769 1783
subst 1755 1756 1750 1762 1784
subst 1746 70 1248 1255 1748
subst 1752 1753 1750 1785 1786
subst 1751 1744 1750 1787 1748
* 805 1
= 1651 1
* 17 1252
= 1654 1
* 1248 122
* 1353 1
* 5 319
= 1794 1795
spec 85 17 1767
spec 1796 122 1797
* 70 122
= 1668 1670
refl 1799
law 1801
subst 1800 70 1248 1255 1802
= 1 1668
all 1779
spec 86 17 881
spec 1805 1 1806
spec 1663 122 1807
subst 1804 1799 1791 1808 1802
subst 1792 1799 1793 1803 1809
subst 1792 1793 1750 1798 1810
* 17 319
= 1690 319
refl 1812
law 1814
subst 1813 319 1252 1773 1815
* 1357 1
* 122 525
= 1817 1818
spec 1805 122 1806
spec 1819 1 1820
subst 1790 1812 1791 1816 1821
subst 1790 1791 1750 1811 1822
= 1641 64
refl 758
law 1825
subst 1824 592 805 1759 1826
subst 1743 1789 1750 1823 1827
subst 1743 1750 1744 1788 1828
subst 1743 1744 158 1749 1829
mp 759 1742 1830
intro 1831
mp 1741 881 1832
intro 1833
gen 1834
mp 273 881 1835
intro 1836
dne 1837
intro 1838
gen 1839
gen 1840
gen 1841
mp 766 1736 1842
intro 1843
= 525 17
imp 1845 89
all 1846
imp 1847 89
= 492 122
imp 1849 89
all 1850
imp 1851 89
= 1778 17
spec 1850 59 881
* 489 69
= 1855 1
* 955 5
= 1857 1
= 1857 64
refl 1522
law 1860
subst 1859 523 122 881 1861
subst 1858 319 17 881 1862
= 1 1857
* 489 70
= 1472 1865
* 1479 1
* 781 59
= 1867 1868
all 1869
spec 86 137 881
spec 1870 5 1871
spec 1866 1 1872
subst 1864 1522 1778 1873 1861
subst 1856 1522 17 1863 1874
mp 1853 1854 1875
intro 1876
mp 1852 881 1877
intro 1878
gen 1879
mp 322 881 1880
intro 1881
dne 1882
mp 1848 881 1883
intro 1884
gen 1885
mp 322 881 1886
intro 1887
dne 1888
intro 1889
intro 1890
gen 1891
gen 1892
gen 1893
mp 757 1844 1894
intro 1895
= 25 17
imp 1897 89
all 1898
imp 1899 89
= 123 122
imp 1901 89
all 1902
imp 1903 89
imp 563 299
all 1905
imp 1906 89
imp 248 1907
imp 1908 89
imp 1909 89
imp 298 1910
imp 1911 89
imp 1912 89
all 1913
imp 1914 89
imp 1904 1915
= 25 137
imp 1917 89
all 1918
imp 1919 89
imp 1920 746
all 1921
spec 749 5 881
spec 1922 5 1923
spec 1916 1 1924
spec 107 5 881
mp 1900 1925 1926
gen 1927
gen 1928
mp 752 1896 1929
intro 1930
= 25 354
imp 1932 89
all 1933
imp 1934 89
imp 1935 746
all 1936
all 1937
imp 749 1938
all 1939
= 25 0
imp 1941 89
all 1942
imp 1943 89
imp 1944 746
all 1945
all 1946
ind 749
imp 244 337
all 1949
imp 1950 89
imp 92 1951
imp 1952 89
imp 1953 89
imp 248 1954
imp 1955 89
spec 744 1 881
= 70 17
imp 1958 89
all 1959
imp 1960 89
imp 244 244
imp 248 1962
all 1963
imp 1964 89
imp 1961 1965
imp 1966 89
imp 1967 89
imp 274 1968
imp 1969 89
spec 335 5 881
mp 1944 1971 881
subst 416 5 0 1972 1590
spec 345 1 881
subst 1970 0 5 1973 1974
mp 1956 1957 1975
intro 1976
intro 1977
gen 1978
gen 1979
mp 1947 1948 1980
= 1 5
imp 391 1982
= 398 17
imp 1984 89
all 1985
imp 1986 89
imp 1987 89
imp 376 1988
imp 1989 89
imp 397 1990
imp 1991 89
imp 1983 1992
imp 1993 89
imp 1994 89
all 1995
spec 441 1 881
spec 440 5 1997
imp 733 89
all 1999
imp 2000 89
imp 580 89
all 2002
= 8 137
imp 2004 89
all 2005
imp 2006 89
= 25 489
imp 2008 89
all 2009
imp 2010 89
imp 2011 746
= 25 781
imp 2013 89
all 2014
imp 2015 89
imp 2016 746
all 2017
spec 2018 1 881
spec 2012 17 2019
= 7 623
imp 2021 89
all 2022
imp 2023 89
spec 444 1 881
spec 443 122 2025
= 123 623
imp 2027 89
all 2028
imp 2029 89
= 138 5
imp 2031 89
all 2032
imp 2033 89
imp 2034 196
imp 713 2035
= 645 17
imp 2037 89
all 2038
imp 2039 89
= 645 5
imp 2041 89
all 2042
imp 2043 89
imp 118 2044
imp 2040 2045
all 2046
spec 135 203 881
spec 2047 17 2048
spec 2036 354 2049
mp 1991 881 881
intro 2051
intro 2052
mp 1993 881 2053
intro 2054
dne 2055
= 0 17
imp 2057 89
= 2 122
imp 2059 89
all 2060
imp 2061 89
= 0 1
imp 2063 89
imp 2064 263
imp 112 2065
spec 220 0 881
spec 2066 17 2067
spec 112 17 881
mp 2062 2068 2069
refl 0
law 2071
subst 201 0 17 881 2072
mp 391 881 2073
intro 2074
mp 2058 2070 2075
mp 397 2056 2076
mp 376 881 881
intro 2078
intro 2079
mp 1989 2077 2080
intro 2081
dne 2082
mp 376 2050 2083
mp 2030 2084 881
mp 2024 2026 2085
mp 2007 2020 2086
imp 785 564
all 2088
imp 2089 89
imp 298 2090
imp 2091 89
imp 2092 89
imp 563 2093
imp 2094 89
imp 2095 89
all 2096
imp 2097 89
spec 2096 1 881
= 17 122
imp 1528 2100
= 259 489
imp 2102 89
all 2103
imp 2104 89
+ 492 122
= 2106 137
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
imp 649 2111
imp 2112 89
imp 2105 2113
imp 2114 89
imp 2101 2115
imp 2116 89
imp 954 2095
imp 2117 2118
= 5 137
imp 1532 2120
= 259 781
imp 2122 89
all 2123
imp 2124 89
= 179 781
imp 2126 89
all 2127
imp 2128 89
* 781 1
+ 2130 17
= 2131 489
imp 2132 89
all 2133
imp 2134 89
imp 2135 89
imp 2129 2136
imp 2137 89
imp 2125 2138
imp 2139 89
imp 2121 2140
imp 2141 89
imp 1112 248
imp 244 2143
all 2144
imp 2145 89
imp 785 2146
imp 2147 89
imp 2148 89
imp 248 2149
imp 2150 89
imp 1112 946
all 2152
imp 2153 89
imp 563 2154
imp 2155 89
imp 2156 89
imp 785 2157
imp 2158 89
imp 2151 2159
imp 2142 2160
all 2161
= 781 0
imp 2163 704
= 259 1108
imp 2165 89
all 2166
imp 2167 89
= 179 1108
imp 2169 89
all 2170
imp 2171 89
* 1108 1
+ 2173 17
= 2174 122
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
imp 2172 2179
imp 2180 89
imp 2168 2181
imp 2182 89
imp 2164 2183
imp 2184 89
imp 1492 248
imp 244 2186
all 2187
imp 2188 89
imp 1112 2189
imp 2190 89
imp 2191 89
imp 248 2192
imp 2193 89
imp 1492 446
all 2195
imp 2196 89
imp 244 2197
imp 2198 89
imp 2199 89
imp 1112 2200
imp 2201 89
imp 2194 2202
imp 2185 2203
all 2204
all 2205
spec 738 122 881
spec 2206 17 2207
spec 2162 5 2208
spec 2119 1 2209
mp 725 2210 881
mp 580 2211 881
mp 733 2099 2212
intro 2213
mp 2098 881 2214
intro 2215
gen 2216
mp 2003 2087 2217
intro 2218
dne 2219
mp 2001 881 2220
intro 2221
gen 2222
mp 1996 1998 2223
intro 2224
dne 2225
mp 746 881 2226
intro 2227
subst 1970 0 5 1591 1974
mp 1956 1957 2229
intro 2230
mp 746 881 2231
intro 2232
mp 1304 2228 2233
intro 2234
dne 2235
intro 2236
gen 2237
gen 2238
intro 2239
gen 2240
mp 1940 1981 2241
mp 750 1931 2242
intro 2243
imp 563 946
all 2245
imp 2246 89
imp 563 2247
imp 2248 89
imp 2249 89
imp 298 2250
imp 2251 89
imp 2252 2095
imp 785 299
all 2254
imp 2255 89
imp 248 2256
imp 2257 89
imp 2258 89
imp 563 2259
imp 2260 89
imp 244 946
all 2262
imp 2263 89
imp 563 2264
imp 2265 89
imp 2266 89
imp 248 2267
imp 2268 89
imp 2261 2269
all 2270
spec 457 17 881
spec 2271 122 2272
spec 2253 1 2273
+ 137 492
= 501 2275
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
+ 137 1479
+ 489 2130
= 2283 2284
imp 2285 89
all 2286
imp 2287 89
imp 2288 89
all 2289
imp 2290 89
imp 954 2252
imp 2291 2292
* 1108 5
+ 489 2294
+ 122 2173
= 2295 2296
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
all 2301
imp 2302 89
imp 563 2143
all 2304
imp 2305 89
imp 785 2306
imp 2307 89
imp 2308 89
imp 298 2309
imp 2310 89
imp 2311 2151
imp 2303 2312
all 2313
* 1336 5
+ 137 2315
* 1336 1
+ 122 2317
= 2316 2318
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
all 2323
imp 2324 89
imp 298 2186
all 2326
imp 2327 89
imp 1112 2328
imp 2329 89
imp 2330 89
imp 244 2331
imp 2332 89
imp 2333 2194
imp 2325 2334
all 2335
all 2336
spec 585 122 881
spec 2337 5 2338
spec 2314 17 2339
spec 2293 1 2340
imp 1528 392
+ 492 5
= 2343 137
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
imp 659 2348
imp 2349 89
imp 2105 2350
imp 2351 89
imp 2342 2352
imp 2353 89
+ 17 1479
= 2355 2284
imp 2356 89
all 2357
imp 2358 89
imp 2359 89
all 2360
imp 2361 89
imp 2354 2362
= 1 137
imp 415 2364
= 426 489
imp 2366 89
all 2367
imp 2368 89
imp 2369 89
imp 425 2370
imp 2371 89
imp 421 2372
imp 2373 89
imp 2365 2374
imp 2375 89
+ 781 319
= 477 2377
imp 2378 89
all 2379
imp 2380 89
imp 2381 89
all 2382
imp 2383 89
imp 2376 2384
all 2385
spec 701 17 881
spec 2386 122 2387
spec 2363 5 2388
mp 725 2389 881
mp 2282 2341 2390
mp 580 2391 881
mp 572 2274 2392
intro 2393
intro 2394
gen 2395
gen 2396
gen 2397
gen 2398
mp 739 2244 2399
intro 2400
imp 391 201
+ 158 1
= 2403 137
imp 2404 89
imp 591 2405
imp 2406 89
imp 2407 89
all 2408
imp 2409 89
imp 397 2410
imp 2411 89
imp 2402 2412
imp 2413 89
imp 2414 89
all 2415
= 377 489
imp 2417 89
imp 376 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
imp 421 2423
imp 2424 89
imp 610 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
spec 618 17 881
spec 2430 5 2431
+ 489 525
= 524 2433
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
spec 2438 1 881
+ 5 70
* 17 0
+ 122 2443
= 2442 2444
spec 693 0 881
= 477 1
+ 158 17
= 2448 1
* 122 0
+ 137 2450
= 1 2451
= 2451 1
+ 122 0
add0 122
law 2455
= 2451 138
mul0 17
law 2458
refl 2444
law 2460
subst 2457 2443 0 2459 2461
subst 2453 2454 122 2456 2462
subst 2452 2444 122 2463 2461
= 5 122
imp 391 2465
= 179 122
imp 2467 89
all 2468
imp 2469 89
+ 319 17
= 2471 137
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
imp 2470 2476
imp 2477 89
imp 397 2478
imp 2479 89
imp 2466 2480
imp 2481 89
imp 703 415
= 157 489
imp 2484 89
imp 659 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
imp 709 2490
imp 2491 89
imp 2483 2492
imp 2493 89
imp 703 2364
+ 525 5
= 2496 489
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
imp 591 2501
imp 2502 89
imp 709 2503
imp 2504 89
imp 2495 2505
imp 2506 89
imp 2507 2404
imp 2494 2508
imp 1528 415
= 7 781
imp 2511 89
all 2512
imp 2513 89
+ 955 1
= 2515 781
imp 2516 89
imp 2514 2517
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
imp 2105 2522
imp 2523 89
imp 2510 2524
imp 2525 89
= 1 489
imp 1528 2527
= 2343 781
imp 2529 89
all 2530
imp 2531 89
imp 2532 89
imp 659 2533
imp 2534 89
imp 2105 2535
imp 2536 89
imp 2528 2537
imp 2538 89
imp 2539 661
imp 2526 2540
all 2541
= 593 1108
imp 2543 89
imp 591 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
imp 397 2549
imp 2550 89
imp 587 2551
imp 2552 89
= 1 781
imp 391 2554
= 398 1108
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
imp 376 2560
imp 2561 89
imp 397 2562
imp 2563 89
imp 2555 2564
imp 2565 89
= 377 781
imp 2566 2567
imp 2553 2568
all 2569
all 2570
spec 689 122 881
spec 2571 17 2572
spec 2542 1 2573
spec 2509 5 2574
mp 2414 2575 881
mp 2482 2576 881
subst 2449 122 2444 2464 2577
+ 1248 5
= 1 2448
= 2448 42
refl 426
law 2582
subst 2581 70 1248 1255 2583
subst 2580 426 2579 2584 2583
+ 5 1248
= 25 42
spec 15 5 881
spec 2587 1248 2588
= 477 25
refl 2442
law 2591
subst 2590 70 1248 1255 2592
subst 2447 2586 2579 2589 2593
subst 2447 2579 426 2585 2594
subst 2447 426 2444 2578 2595
mp 2445 2446 2596
intro 2597
mp 695 2441 2598
intro 2599
mp 2440 881 2600
intro 2601
gen 2602
mp 2416 2432 2603
intro 2604
dne 2605
intro 2606
gen 2607
gen 2608
gen 2609
mp 702 2401 2610
intro 2611
imp 703 391
+ 650 1
= 2614 489
imp 2615 89
imp 659 2616
imp 2617 89
imp 2618 89
all 2619
imp 2620 89
imp 709 2621
imp 2622 89
imp 2613 2623
imp 2624 89
imp 2507 597
imp 2625 2626
imp 709 2627
imp 2539 664
imp 2526 2629
imp 2105 2630
all 2631
imp 2567 89
imp 376 2633
imp 2634 89
imp 2566 2635
imp 2553 2636
imp 397 2637
all 2638
all 2639
spec 683 122 881
spec 2640 17 2641
spec 2632 5 2642
spec 2628 1 2643
mp 397 2644 2076
mp 604 2645 881
mp 409 2646 881
mp 378 881 881
intro 2648
intro 2649
mp 380 2647 2650
intro 2651
dne 2652
mp 378 881 2653
intro 2654
+ 592 5
= 2656 1
mp 393 881 881
intro 2658
intro 2659
mp 408 881 2660
intro 2661
dne 2662
mp 391 2663 881
spec 3 1 881
= 2656 13
= 592 1
* 0 5
spec 49 5 881
= 592 1248
refl 69
law 2671
subst 2670 17 0 881 2672
subst 2667 2668 0 2669 2673
refl 377
law 2675
subst 2666 69 0 2674 2676
subst 2657 2 1 2665 2677
subst 2657 1 122 2664 2678
mp 378 881 2679
intro 2680
mp 767 2655 2681
intro 2682
dne 2683
intro 2684
intro 2685
gen 2686
gen 2687
gen 2688
gen 2689
mp 690 2612 2690
intro 2691
mp 601 881 881
intro 2693
intro 2694
mp 603 881 2695
intro 2696
dne 2697
mp 397 2698 881
= 2656 137
imp 2700 89
imp 713 2701
imp 2702 89
= 714 489
imp 2704 89
all 2705
imp 2706 89
imp 2707 89
imp 713 2708
imp 2709 89
imp 649 2705
imp 2711 89
+ 902 1
= 2713 781
imp 2714 89
imp 2514 2715
imp 2716 89
= 122 1
imp 704 89
imp 2718 2719
= 179 489
imp 2721 89
all 2722
imp 2723 89
+ 650 5
= 2725 489
imp 2726 89
imp 2724 2727
imp 2728 89
= 645 781
imp 2730 89
all 2731
imp 2732 89
+ 902 17
= 2734 781
imp 2735 89
imp 2733 2736
imp 2737 89
+ 490 1
= 2739 781
imp 2740 89
imp 2514 2741
imp 2742 89
= 137 5
imp 2744 667
imp 2745 89
imp 2743 2746
imp 2738 2747
= 624 1108
imp 2749 89
all 2750
imp 2751 89
* 781 489
+ 2753 122
= 2754 1108
imp 2755 89
imp 2752 2756
imp 2757 89
= 7 1108
imp 2759 89
all 2760
imp 2761 89
+ 1479 1
= 2763 1108
imp 2764 89
imp 2762 2765
imp 2766 89
= 489 5
imp 2718 89
imp 2768 2769
imp 2770 89
imp 2767 2771
imp 2758 2772
all 2773
= 645 1336
imp 2775 89
all 2776
imp 2777 89
* 1108 781
+ 2779 17
= 2780 1336
imp 2781 89
imp 2778 2782
imp 2783 89
= 7 1336
imp 2785 89
all 2786
imp 2787 89
+ 2294 1
= 2789 1336
imp 2790 89
imp 2788 2791
imp 2792 89
= 781 5
imp 2794 667
imp 2795 89
imp 2793 2796
imp 2784 2797
all 2798
all 2799
v n9
= 645 2801
imp 2802 89
all 2803
imp 2804 89
* 1336 122
+ 2806 17
= 2807 2801
imp 2808 89
imp 2805 2809
imp 2810 89
= 7 2801
imp 2812 89
all 2813
imp 2814 89
+ 2315 1
= 2816 2801
imp 2817 89
imp 2815 2818
imp 2819 89
imp 2820 669
imp 2811 2821
all 2822
all 2823
all 2824
v n10
= 651 2826
imp 2827 89
imp 649 2828
imp 2829 89
= 660 2826
imp 2831 89
imp 659 2832
imp 2833 89
imp 2834 669
imp 2830 2835
all 2836
all 2837
all 2838
all 2839
spec 676 489 881
spec 2840 137 2841
spec 2825 122 2842
spec 2800 5 2843
spec 2774 1 2844
spec 2748 17 2845
mp 2729 2846 881
mp 2712 2847 881
mp 704 881 881
intro 2849
intro 2850
mp 2720 2848 2851
intro 2852
dne 2853
subst 2717 5 17 2854 881
intro 2855
mp 649 881 881
mp 2704 2857 881
intro 2858
mp 2712 2856 2859
mp 655 881 2860
intro 2861
gen 2862
mp 2706 881 2863
intro 2864
dne 2865
intro 2866
mp 2707 881 881
intro 2868
intro 2869
mp 2709 881 2870
intro 2871
dne 2872
mp 2707 2867 2873
intro 2874
mp 713 881 881
intro 2876
intro 2877
mp 2709 881 2878
intro 2879
dne 2880
mp 713 2875 2881
intro 2882
imp 703 2120
imp 709 2710
imp 2885 89
imp 2884 2886
mp 2885 881 881
intro 2888
intro 2889
mp 2887 881 2890
intro 2891
dne 2892
mp 709 2893 881
mp 2710 2883 2894
intro 2895
mp 594 881 881
intro 2897
intro 2898
mp 596 881 2899
intro 2900
dne 2901
mp 594 2896 2902
intro 2903
mp 591 881 881
intro 2905
intro 2906
mp 596 881 2907
intro 2908
dne 2909
mp 591 2904 2910
intro 2911
mp 597 2912 881
mp 2703 881 2913
intro 2914
gen 2915
mp 599 2699 2916
intro 2917
dne 2918
intro 2919
intro 2920
intro 2921
gen 2922
gen 2923
gen 2924
gen 2925
mp 684 2692 2926
intro 2927
= 489 203
imp 2929 89
all 2930
spec 347 137 881
= 259 354
imp 2933 89
all 2934
imp 2935 89
= 259 623
imp 2937 89
all 2938
imp 2939 89
= 624 5
imp 2941 89
all 2942
imp 2943 89
imp 2944 263
imp 2940 2945
imp 118 263
imp 421 2947
all 2948
spec 135 51 881
spec 2949 178 2950
spec 2946 137 2951
imp 112 352
spec 185 0 881
spec 2953 17 2954
mp 2062 2955 2069
mp 2936 2952 2956
intro 2857
intro 2958
mp 654 881 2959
intro 2960
dne 2961
mp 649 2957 2962
mp 2105 2932 2963
= 137 17
imp 665 89
imp 2965 2966
imp 2967 89
= 624 6
imp 2969 89
all 2970
imp 2971 89
* 203 137
+ 2973 122
= 2974 781
imp 2975 89
imp 2972 2976
imp 2977 89
* 203 17
+ 2979 5
= 2980 781
imp 2981 89
imp 183 2982
imp 2983 89
= 123 489
imp 2985 89
all 2986
imp 2987 89
+ 489 1
= 2989 122
imp 2990 89
all 2991
imp 2992 89
+ 781 1
= 2994 5
imp 2995 89
all 2996
imp 2997 89
= 8 781
imp 2999 89
all 3000
imp 3001 89
= 489 1
imp 3002 3003
imp 2998 3004
spec 224 137 881
spec 3005 17 3006
= 645 178
imp 3008 89
all 3009
imp 3010 89
* 6 122
+ 3012 17
= 3013 1108
+ 58 137
= 3015 1108
imp 3016 2007
imp 3014 3017
imp 3011 3018
= 624 354
imp 3020 89
all 3021
imp 3022 89
* 178 5
+ 3024 122
= 3025 1336
* 178 1
+ 3027 489
= 3028 1336
imp 3029 214
imp 3026 3030
imp 3023 3031
all 3032
+ 625 1
= 3034 623
imp 3035 89
all 3036
imp 3037 89
* 354 5
+ 3039 137
= 3040 2801
+ 359 17
= 3042 2801
imp 3043 214
imp 3041 3044
imp 3038 3045
all 3046
all 3047
= 631 2826
= 634 2826
imp 3050 214
imp 3049 3051
imp 629 3052
all 3053
all 3054
all 3055
v n11
= 631 3057
= 634 3057
imp 3059 214
imp 3058 3060
imp 629 3061
all 3062
all 3063
all 3064
all 3065
spec 643 781 881
spec 3066 1 3067
spec 3056 5 3068
spec 3048 122 3069
spec 3033 17 3070
spec 3019 137 3071
mp 183 3072 881
mp 2981 3073 881
mp 2975 3074 881
mp 2993 3007 3075
= 3034 178
imp 3077 89
all 3078
imp 3079 89
* 6 489
+ 3081 137
= 3082 1108
+ 58 17
= 3084 1108
imp 3085 3002
imp 3083 3086
imp 3080 3087
s 781
+ 3089 1
= 3090 354
imp 3091 89
all 3092
imp 3093 89
+ 3024 489
= 3095 1336
+ 3027 122
= 3097 1336
imp 3098 214
imp 3096 3099
imp 3094 3100
all 3101
s 1108
+ 3103 1
= 3104 623
imp 3105 89
all 3106
imp 3107 89
+ 3039 781
= 3109 2801
imp 3110 3044
imp 3108 3111
all 3112
all 3113
spec 3056 122 3068
spec 3114 5 3115
spec 3102 137 3116
spec 3088 17 3117
mp 2972 3118 881
mp 2975 3119 881
mp 2981 3120 881
mp 2988 3076 3121
mp 2965 881 3122
+ 2973 5
= 2974 3124
+ 1 137
= 3126 42
imp 3127 2965
+ 1 489
= 3129 13
imp 3130 2768
all 3131
spec 46 122 881
spec 3132 5 3133
spec 3128 2973 3134
= 3082 1
= 1108 1
= 3013 3084
refl 137
law 3139
subst 2527 137 17 3122 3140
refl 2980
law 3142
subst 3138 17 137 3141 3143
= 1 3013
subst 3145 2980 781 881 3143
subst 3137 2980 3124 3144 3146
subst 3136 781 3124 3147 881
mp 3125 3135 3148
mp 665 3123 3149
intro 3150
intro 3151
mp 2981 881 881
intro 3153
intro 3154
mp 2983 881 3155
intro 3156
dne 3157
mp 2981 3152 3158
intro 3159
mp 183 881 881
intro 3161
intro 3162
mp 2983 881 3163
intro 3164
dne 3165
mp 183 3160 3166
intro 3167
+ 1252 17
= 3169 1108
imp 3170 89
imp 2044 3171
imp 3172 89
subst 3173 489 203 881 881
mp 2984 3168 3174
intro 3175
mp 2975 881 881
intro 3177
intro 3178
mp 2977 881 3179
intro 3180
dne 3181
mp 2975 3176 3182
intro 3183
mp 2972 881 881
intro 3185
intro 3186
mp 2977 881 3187
intro 3188
dne 3189
mp 2972 3184 3190
intro 3191
= 3034 5
imp 3193 89
all 3194
imp 3195 89
+ 1644 137
= 3197 1108
imp 3198 89
imp 3196 3199
imp 3200 89
subst 3201 489 203 881 881
mp 2978 3192 3202
mp 2968 881 3203
intro 3204
gen 3205
mp 2931 2964 3206
intro 3207
dne 3208
intro 3209
intro 3210
gen 3211
gen 3212
gen 3213
gen 3214
gen 3215
gen 3216
mp 677 2928 3217
intro 3218
* 625 17
+ 3220 137
s 3221
+ 3222 1
= 3223 3221
imp 3224 89
all 3225
imp 3226 89
spec 191 631 881
* 625 5
+ 3229 122
+ 3230 1
= 3231 3221
imp 3232 89
all 3233
imp 3234 89
= 3223 3230
imp 3236 89
all 3237
imp 3238 89
* 3089 122
+ 3240 489
s 3241
+ 3242 1
* 3089 17
+ 3244 137
= 3243 3245
imp 3246 89
all 3247
imp 3248 89
+ 3245 1
= 3250 5
imp 3251 89
all 3252
imp 3253 89
= 3243 5
imp 3255 89
all 3256
imp 3257 89
imp 3254 3258
imp 3249 3259
* 3103 137
+ 3261 781
s 3262
+ 3263 1
= 3264 17
imp 3265 89
all 3266
imp 3267 89
= 3264 5
imp 3269 89
all 3270
imp 3271 89
imp 118 3272
imp 3268 3273
all 3274
s 631
spec 135 3276 881
spec 3275 634 3277
spec 3260 631 3278
+ 3220 625
+ 3280 1
= 3281 3230
imp 3282 89
all 3283
imp 3284 89
= 3223 3280
imp 3286 89
all 3287
imp 3288 89
+ 3240 3089
= 3243 3290
imp 3291 89
all 3292
imp 3293 89
+ 3290 1
= 3295 5
imp 3296 89
all 3297
imp 3298 89
imp 3299 3258
imp 3294 3300
+ 630 623
spec 3275 3302 3277
spec 3301 634 3303
+ 3220 623
+ 3305 1
= 3306 3280
imp 3307 89
all 3308
imp 3309 89
= 3223 3305
imp 3311 89
all 3312
imp 3313 89
+ 3240 625
= 3243 3315
imp 3316 89
all 3317
imp 3318 89
+ 3315 1
= 3320 5
imp 3321 89
all 3322
imp 3323 89
imp 3324 3258
imp 3319 3325
+ 630 354
spec 3275 3327 3277
spec 3326 3302 3328
= 3276 3327
= 3222 1
imp 3331 3258
spec 120 3276 881
spec 3332 3327 3333
= 1 3305
addS 630 122
law 3336
refl 3327
law 3338
subst 3335 3327 3276 3337 3339
mp 3330 3334 3340
mp 3314 3329 3341
+ 3220 1
= 3343 3220
imp 3344 89
all 3345
imp 3346 89
+ 3240 1
= 3348 3240
imp 3349 89
all 3350
imp 3351 89
+ 3240 5
= 3320 3353
imp 3354 89
all 3355
imp 3356 89
imp 3196 3357
imp 3352 3358
+ 3261 1
= 3360 3261
imp 3361 89
all 3362
imp 3363 89
+ 3261 17
+ 3365 1
+ 3261 5
= 3366 3367
imp 3368 89
all 3369
imp 3370 89
imp 118 3371
imp 3364 3372
all 3373
s 1336
* 3375 489
+ 3376 1
= 3377 122
imp 3378 89
all 3379
imp 3380 89
+ 3376 17
+ 3382 1
= 3383 145
imp 3384 89
all 3385
imp 3386 89
imp 118 3387
imp 3381 3388
all 3389
all 3390
spec 154 630 881
spec 3391 630 3392
spec 3374 354 3393
spec 3359 623 3394
spec 107 630 881
mp 3347 3395 3396
mp 629 3397 881
mp 3310 3342 3398
mp 3289 3304 3399
+ 3229 1
= 3401 3230
imp 3402 89
all 3403
imp 3404 89
= 3281 3229
imp 3406 89
all 3407
imp 3408 89
= 3295 3244
imp 3410 89
all 3411
imp 3412 89
+ 3244 1
= 3414 5
imp 3415 89
all 3416
imp 3417 89
imp 3418 3299
imp 3413 3419
+ 3261 3103
+ 3421 1
= 3422 17
imp 3423 89
all 3424
imp 3425 89
= 3422 5
imp 3427 89
all 3428
imp 3429 89
imp 118 3430
imp 3426 3431
all 3432
spec 135 3302 881
spec 3433 633 3434
spec 3420 634 3435
* 625 178
+ 3437 1
= 3438 3229
imp 3439 89
all 3440
imp 3441 89
= 3281 3437
imp 3443 89
all 3444
imp 3445 89
* 3089 354
= 3295 3447
imp 3448 89
all 3449
imp 3450 89
+ 3447 1
= 3452 5
imp 3453 89
all 3454
imp 3455 89
imp 3456 3299
imp 3451 3457
* 623 6
spec 3433 3459 3434
spec 3458 633 3460
= 3302 3459
= 3280 1
imp 3463 3299
spec 120 3302 881
spec 3464 3459 3465
= 1 3437
mulS 623 5
law 3468
refl 3459
law 3470
subst 3467 3459 3302 3469 3471
mp 3462 3466 3472
mp 3446 3461 3473
= 3034 625
imp 3475 89
all 3476
imp 3477 89
= 3090 3089
imp 3479 89
all 3480
imp 3481 89
* 3089 5
= 3452 3483
imp 3484 89
all 3485
imp 3486 89
imp 2044 3487
imp 3482 3488
= 3104 3103
imp 3490 89
all 3491
imp 3492 89
* 3103 17
+ 3494 1
* 3103 5
= 3495 3496
imp 3497 89
all 3498
imp 3499 89
imp 118 3500
imp 3493 3501
all 3502
+ 3375 1
= 3504 122
imp 3505 89
all 3506
imp 3507 89
* 3375 17
+ 3509 1
= 3510 158
imp 3511 89
all 3512
imp 3513 89
imp 118 3514
imp 3508 3515
all 3516
all 3517
spec 167 623 881
spec 3518 623 3519
spec 3503 6 3520
spec 3489 1 3521
spec 107 623 881
mp 3478 3522 3523
mp 196 3524 881
mp 3442 3474 3525
mp 3409 3436 3526
= 634 634
spec 3403 17 881
refl 634
law 3530
mp 3528 3529 3531
intro 3532
mp 3405 3527 3533
mp 3285 3400 3534
mp 3239 3279 3535
= 634 631
= 3230 1
imp 3538 3254
spec 120 634 881
spec 3539 631 3540
= 1 3221
refl 631
law 3543
subst 3542 631 489 881 3544
subst 3538 489 631 3545 881
mp 3537 3541 3546
mp 3235 3536 3547
mp 3227 3228 3548
intro 3549
imp 214 89
spec 621 1 881
spec 620 5 3552
mp 3551 3553 881
mp 196 3550 3554
intro 3555
dne 3556
intro 3557
intro 3558
intro 3559
gen 3560
gen 3561
gen 3562
gen 3563
gen 3564
gen 3565
mp 644 3219 3566
intro 3567
imp 1982 89
spec 220 1 881
spec 219 5 3570
imp 131 89
= 8 122
imp 3573 89
all 3574
imp 3575 89
imp 3572 3576
spec 216 5 881
spec 3577 1 3578
mp 210 3579 881
mp 214 3571 3580
imp 666 131
spec 120 5 881
spec 3582 1 3583
refl 1
law 3585
subst 1982 1 5 881 3586
mp 114 3584 3587
mp 118 881 3588
intro 3589
mp 3569 3581 3590
intro 3591
gen 3592
gen 3593
mp 622 3568 3594
intro 3595
= 377 137
imp 3597 89
imp 376 3598
imp 3599 89
imp 3600 89
all 3601
imp 3602 89
imp 3603 89
all 3604
imp 3605 89
imp 263 3606
spec 389 5 881
spec 3607 1 3608
spec 2066 1 2067
spec 112 1 881
mp 112 3610 3611
subst 201 0 1 881 2072
mp 201 881 3613
intro 3614
mp 2064 3612 3615
mp 263 3609 3616
imp 2416 89
imp 703 201
imp 664 89
all 3620
imp 3621 89
imp 709 3622
imp 3623 89
imp 3619 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
spec 3627 5 881
imp 597 2625
imp 664 2526
all 3632
imp 2635 2553
all 3634
all 3635
spec 608 122 881
spec 3636 17 3637
spec 3633 5 3638
spec 3631 1 3639
mp 381 3640 881
mp 604 3630 3641
intro 3642
mp 3629 881 3643
intro 3644
gen 3645
mp 383 881 3646
intro 3647
dne 3648
mp 3618 881 3649
intro 3650
gen 3651
mp 386 3617 3652
intro 3653
dne 3654
mp 617 881 3655
intro 3656
= 0 0
imp 201 3658
* 5 0
+ 3660 1
= 3661 17
imp 3662 89
imp 425 3663
imp 3664 89
imp 3665 89
all 3666
imp 3667 89
imp 263 3668
imp 3669 89
imp 3659 3670
imp 3671 89
spec 615 0 881
intro 2072
mp 3659 881 3674
imp 263 2064
spec 199 0 881
spec 3676 1 3677
mp 263 3678 881
subst 1982 1 0 881 3586
mp 2063 3679 3680
intro 3681
dne 3682
intro 3683
mp 3669 3675 3684
intro 3685
mp 3672 3673 3686
intro 3687
mp 617 881 3688
intro 3689
mp 202 3657 3690
intro 3691
dne 3692
gen 3693
gen 3694
mp 619 3596 3695
intro 3696
spec 3676 17 3677
= 259 178
imp 3699 89
all 3700
imp 3701 89
imp 196 263
imp 3702 3703
spec 2949 203 2950
spec 3704 17 3705
spec 2953 1 2954
mp 112 3707 3611
mp 352 3706 3708
mp 380 881 2080
intro 3710
dne 3711
mp 376 3709 3712
mp 397 3698 3713
refl 17
law 3715
subst 392 17 0 881 3716
mp 2057 3714 3717
intro 3718
dne 3719
intro 3720
mp 587 881 3721
spec 598 1 881
mp 381 3723 881
intro 3724
intro 3725
mp 601 3722 3726
intro 3727
intro 3728
gen 3729
gen 3730
gen 3731
gen 3732
mp 609 3697 3733
intro 3734
+ 122 69
+ 0 70
= 3736 3737
imp 3738 89
all 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
spec 487 1 881
spec 486 5 3745
+ 137 69
= 3747 3737
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
all 3752
imp 3753 89
+ 137 70
= 3736 3755
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
+ 137 158
+ 489 319
= 3763 3764
imp 3765 89
all 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
+ 489 158
+ 17 319
= 3772 3773
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
= 3763 3773
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
imp 3780 3787
imp 3771 3788
+ 489 523
= 3790 535
imp 3791 89
all 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
= 3790 526
imp 3798 89
all 3799
imp 3800 89
imp 3801 89
all 3802
imp 3803 89
imp 533 3804
imp 3797 3805
all 3806
spec 521 1 881
spec 520 5 3808
spec 3807 17 3809
spec 3789 0 3810
+ 122 70
= 3747 3812
imp 3813 89
all 3814
imp 3815 89
imp 3816 89
all 3817
imp 3818 89
= 477 3764
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
imp 3780 3826
spec 545 1 881
spec 544 17 3828
spec 3827 5 3829
+ 489 1479
+ 17 2130
= 3831 3832
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
imp 3839 3780
imp 1059 3840
= 319 781
imp 3842 89
all 3843
imp 3844 89
+ 122 2294
+ 17 2173
= 3846 3847
imp 3848 89
all 3849
imp 3850 89
imp 3851 89
all 3852
imp 3853 89
imp 3854 533
imp 3845 3855
all 3856
spec 555 1 881
spec 554 122 3858
spec 3857 17 3859
spec 3841 5 3860
mp 569 881 881
intro 3862
intro 3863
mp 571 881 3864
intro 3865
dne 3866
mp 568 3867 1020
intro 3868
dne 3869
mp 298 3861 3870
mp 500 3871 881
mp 3819 3830 3872
mp 3762 3811 3873
spec 558 1 881
spec 557 17 3875
mp 571 881 1045
intro 3877
dne 3878
mp 244 3876 3879
mp 3754 3874 3880
mp 3744 3746 3881
mp 248 881 3882
mp 298 881 3870
imp 785 244
imp 563 3885
all 3886
imp 3887 89
imp 1059 3888
imp 3889 89
imp 3890 89
imp 1028 3891
mp 3890 881 881
intro 3893
intro 3894
mp 3892 881 3895
intro 3896
dne 3897
mp 3887 881 881
intro 3899
intro 3900
mp 3889 3898 3901
intro 3902
dne 3903
spec 3886 1 3904
+ 489 69
= 3906 3737
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
spec 486 122 3745
= 3906 3755
imp 3915 89
all 3916
imp 3917 89
imp 3918 89
all 3919
imp 3920 89
+ 781 158
= 3922 3764
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
= 3922 3773
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
imp 3780 3936
imp 3929 3937
+ 1108 523
= 3939 535
imp 3940 89
all 3941
imp 3942 89
imp 3943 89
all 3944
imp 3945 89
= 3939 526
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
imp 533 3953
imp 3946 3954
all 3955
spec 520 122 3808
spec 3956 17 3957
spec 3938 0 3958
+ 489 70
= 3747 3960
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
all 3965
imp 3966 89
spec 3827 122 3829
= 2295 3847
imp 3969 89
all 3970
imp 3971 89
imp 3972 89
all 3973
imp 3974 89
imp 3975 3780
imp 1107 3976
= 319 1108
imp 3978 89
all 3979
imp 3980 89
+ 122 2315
+ 17 2317
= 3982 3983
imp 3984 89
all 3985
imp 3986 89
imp 3987 89
all 3988
imp 3989 89
imp 3990 533
imp 3981 3991
all 3992
spec 554 137 3858
spec 3993 17 3994
spec 3977 122 3995
mp 563 3996 881
+ 137 2130
= 3831 3998
imp 3999 89
all 4000
imp 4001 89
imp 4002 89
all 4003
imp 4004 89
+ 781 2294
= 4006 3847
imp 4007 89
all 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
+ 17 2294
+ 781 2173
= 4014 4015
imp 4016 89
all 4017
imp 4018 89
imp 4019 89
all 4020
imp 4021 89
imp 4013 4022
+ 17 2315
= 4024 2318
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
all 4029
imp 4030 89
imp 3990 4031
all 4032
spec 545 137 881
spec 4033 122 4034
spec 4023 17 4035
mp 4005 4036 881
mp 2291 3997 4037
mp 3967 3968 4038
mp 3921 3959 4039
mp 244 3876 881
mp 3754 4040 4041
mp 3913 3914 4042
mp 298 3905 4043
mp 563 4044 881
intro 4045
intro 4046
gen 4047
mp 574 3884 4048
intro 4049
mp 577 3883 4050
intro 4051
intro 4052
intro 4053
gen 4054
gen 4055
gen 4056
gen 4057
mp 586 3735 4058
intro 4059
+ 0 525
= 524 4061
imp 4062 89
all 4063
imp 4064 89
imp 4065 89
all 4066
imp 4067 89
+ 17 2450
= 4069 478
imp 4070 89
all 4071
imp 4072 89
spec 4066 0 881
+ 5 2443
= 4075 3737
spec 4071 1 881
= 4069 1
= 158 1
+ 0 158
= 1 4080
= 4080 1
+ 0 1248
spec 3 1248 881
= 4080 2
refl 3737
law 4086
subst 4085 70 1248 1255 4087
subst 4082 4083 1248 4084 4088
subst 4081 3737 1248 4089 4087
subst 4079 1248 3737 4090 1255
subst 1251 70 5 881 1257
subst 666 70 3737 4091 4092
+ 5 0
add0 5
law 4095
= 4069 25
refl 4075
law 4098
subst 4097 2443 0 2459 4099
subst 4078 4094 5 4096 4100
subst 4078 5 3737 4093 4101
mp 4076 4077 4102
intro 4103
mp 4073 4074 4104
intro 4105
mp 4068 881 4106
intro 4107
gen 4108
mp 273 881 4109
intro 4110
dne 4111
intro 4112
gen 4113
gen 4114
mp 559 4060 4115
intro 4116
+ 122 2130
= 2283 4118
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
+ 137 2173
= 2295 4126
imp 4127 89
all 4128
imp 4129 89
imp 4130 89
all 4131
imp 4132 89
+ 781 2315
+ 489 2317
= 4134 4135
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
* 1108 592
+ 489 4143
= 4144 4126
imp 4145 89
all 4146
imp 4147 89
spec 4140 69 881
* 781 69
+ 137 4150
* 781 70
+ 122 4152
= 4151 4153
spec 4146 70 881
= 4144 1
* 1087 5
+ 137 4157
* 1108 122
* 4159 17
+ 489 4160
= 4161 1
+ 489 1087
= 4163 1
= 2283 1
+ 122 1478
* 4159 5
+ 137 4167
= 4168 1
* 17 781
* 1 4170
+ 4171 122
* 1108 158
+ 137 4173
= 1 4174
= 4174 1
+ 122 4171
= 138 3126
spec 15 122 881
spec 4178 4171 4179
= 4174 138
= 4173 1
* 781 1248
* 1108 1353
= 4184 1
* 1 1087
* 5 4159
= 4187 59
* 1 1108
= 2173 4189
spec 66 781 881
spec 4190 17 4191
refl 4186
law 4193
subst 4188 1087 4170 4192 4194
* 1 781
* 4196 17
* 5 1108
* 4198 1
* 5 2173
= 4199 4200
spec 85 781 1767
spec 4201 17 4202
* 2130 17
* 2294 122
= 4205 1252
spec 4190 1 4191
refl 4204
law 4208
subst 4206 2130 4196 4207 4209
= 1 4205
* 2294 1
* 1108 59
= 4212 4213
* 2315 1
* 1336 59
= 4215 4216
all 4217
spec 86 781 881
spec 4218 1 4219
spec 4214 17 4220
subst 4211 4204 4183 4221 4209
subst 4185 4204 4197 4210 4222
subst 4185 4197 4186 4203 4223
subst 4185 4186 4171 4195 4224
= 4173 2173
refl 4152
law 4227
subst 4226 70 1248 1255 4228
subst 4182 4183 4171 4225 4229
refl 4153
law 4231
subst 4181 4152 4171 4230 4232
subst 4176 4177 4172 4180 4233
subst 4175 4153 4172 4234 4232
= 4168 138
= 4167 1
* 4170 1
* 122 1108
* 4239 5
= 4240 1
* 17 4196
* 122 4198
= 4243 1
* 1248 781
spec 1796 781 1797
* 70 781
* 158 1108
= 4248 4189
refl 4247
law 4250
subst 4249 70 1248 1255 4251
= 1 4248
spec 1663 781 1807
subst 4253 4247 4242 4254 4251
subst 4244 4247 4245 4252 4255
subst 4244 4245 4171 4246 4256
* 17 2130
* 122 2294
= 4259 319
refl 4258
law 4261
subst 4260 2130 4196 4207 4262
* 4239 1
* 122 2173
= 4264 4265
spec 1805 781 1806
spec 4266 1 4267
subst 4241 4258 4242 4263 4268
subst 4241 4242 4171 4257 4269
= 4167 64
refl 1478
law 4272
subst 4271 1087 4170 4192 4273
subst 4237 4238 4171 4270 4274
refl 4166
law 4276
subst 4236 1478 4171 4275 4277
subst 4169 4177 4172 4180 4278
subst 4169 4172 4153 4235 4279
+ 137 64
= 2283 4281
= 1 4159
refl 1087
law 4284
subst 4283 1087 489 881 4285
refl 493
law 4287
subst 4282 489 1087 4286 4288
subst 4165 4166 4153 4280 4289
subst 4164 493 4153 4290 881
+ 489 1248
= 4161 4292
refl 4158
law 4294
subst 4293 1087 489 881 4295
subst 4162 491 4153 4291 4296
* 5 4170
+ 4298 137
= 1 4161
+ 137 4298
= 2989 3129
spec 15 137 881
spec 4302 4298 4303
= 4161 2989
= 4160 1
* 4170 5
* 4239 17
= 4308 1
* 5 781
* 17 4310
* 17 1108
* 122 4312
= 4313 1
* 1586 781
= 1789 1812
spec 1664 17 1665
spec 4316 781 4317
* 69 781
* 592 1108
= 4320 4189
spec 1253 5 1254
refl 4319
law 4323
subst 4321 69 1586 4322 4324
= 1 4320
= 758 1744
spec 1805 5 1806
spec 4327 781 4328
subst 4326 4319 4311 4329 4324
subst 4314 4319 4315 4325 4330
subst 4314 4315 4298 4318 4331
* 17 1479
* 1108 17
* 122 4334
= 4335 319
spec 4190 5 4191
refl 4333
law 4338
subst 4336 1479 4310 4337 4339
spec 4266 5 4267
subst 4309 4333 4311 4340 4341
subst 4309 4311 4298 4332 4342
= 4160 1248
refl 4157
law 4345
subst 4344 1087 4170 4192 4346
subst 4306 4307 4298 4343 4347
subst 4305 4157 4298 4348 4295
subst 4162 4301 4299 4304 4349
subst 4300 4158 4299 4350 4295
= 4144 2989
= 4143 1
* 781 1586
* 1108 805
= 4355 1
* 5 1087
* 17 4159
= 4358 70
refl 4357
law 4360
subst 4359 1087 4170 4192 4361
* 4310 17
* 4312 1
* 17 2173
= 4364 4365
spec 1664 781 1665
spec 4366 17 4367
* 1479 17
* 4334 122
= 4370 1252
refl 4369
law 4372
subst 4371 1479 4310 4337 4373
= 1 4370
* 4334 1
* 1108 70
= 4376 4377
spec 4218 5 4219
spec 4378 17 4379
subst 4375 4369 4354 4380 4373
subst 4356 4369 4363 4374 4381
subst 4356 4363 4357 4368 4382
subst 4356 4357 4298 4362 4383
= 4143 2173
refl 4150
law 4386
subst 4385 69 1586 4322 4387
subst 4353 4354 4298 4384 4388
refl 4151
law 4390
subst 4352 4150 4298 4389 4391
subst 4156 4301 4299 4304 4392
subst 4156 4299 4158 4351 4393
subst 4156 4158 4153 4297 4394
mp 4154 4155 4395
intro 4396
mp 4148 4149 4397
intro 4398
mp 4142 881 4399
intro 4400
gen 4401
mp 496 881 4402
intro 4403
dne 4404
mp 4133 881 4405
intro 4406
gen 4407
mp 499 881 4408
intro 4409
dne 4410
mp 4125 881 4411
intro 4412
gen 4413
mp 549 881 4414
intro 4415
dne 4416
intro 4417
intro 4418
gen 4419
gen 4420
gen 4421
gen 4422
mp 556 4117 4423
intro 4424
spec 2289 1 881
= 526 524
spec 2277 5 881
+ 137 955
= 1 4429
refl 524
law 4431
subst 4430 524 526 881 4432
mp 4427 4428 4433
intro 4434
mp 2279 4426 4435
intro 4436
mp 2291 881 4437
intro 4438
gen 4439
mp 529 881 4440
intro 4441
dne 4442
mp 2282 881 4443
intro 4444
gen 4445
mp 532 881 4446
intro 4447
dne 4448
intro 4449
gen 4450
gen 4451
gen 4452
mp 546 4425 4453
intro 4454
= 3831 4118
imp 4456 89
all 4457
imp 4458 89
imp 4459 89
all 4460
imp 4461 89
= 4006 4126
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
all 4467
imp 4468 89
+ 1108 2315
= 4470 4135
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
* 2801 5
+ 1336 4478
* 2801 1
+ 781 4480
= 4479 4481
imp 4482 89
all 4483
imp 4484 89
imp 4485 89
all 4486
imp 4487 89
* 1336 143
+ 1108 4489
= 4490 4135
imp 4491 89
all 4492
imp 4493 89
spec 4486 145 881
* 1108 145
+ 781 4496
* 1108 25
+ 137 4498
= 4497 4499
spec 4492 25 881
= 4490 1
+ 781 4159
+ 4503 2294
* 1336 137
+ 1108 4505
* 1336 17
+ 4506 4507
= 4508 1
+ 489 4334
+ 4510 2294
+ 781 2806
+ 4512 4507
= 4513 1
+ 2295 4334
+ 781 4507
+ 4516 2806
= 4517 1
+ 4126 4334
+ 489 2315
+ 4520 2806
= 4521 1
+ 4312 137
+ 4189 4523
* 1336 145
+ 489 4525
= 1 4526
= 4526 1
+ 4189 4312
+ 137 4529
* 5 1336
* 122 1336
+ 4531 4532
+ 489 4533
= 4534 1
+ 137 4312
+ 4189 4536
+ 489 4532
+ 4531 4538
+ 4531 1
= 4539 4540
spec 4302 4312 4303
refl 4537
law 4543
subst 4541 4536 4523 4542 4544
+ 489 4540
+ 4531 2989
= 4546 4547
+ 781 8
+ 5 2994
= 4549 4550
all 4551
spec 34 137 881
spec 4552 4189 4553
spec 4548 4312 4554
subst 4535 4537 4524 4545 4555
= 4526 2989
= 4525 1
* 1108 42
+ 5 122
* 1336 4560
= 4561 1
+ 2173 4334
+ 2315 2806
= 4564 1
+ 4189 4334
+ 4531 2806
= 4567 4540
* 1 1336
= 2317 4569
spec 66 1108 881
spec 4570 17 4571
refl 4566
law 4573
subst 4568 4334 4312 4572 4574
+ 1 2806
= 4564 4576
spec 4570 1 4571
refl 4563
law 4579
subst 4577 2173 4189 4578 4580
subst 4565 4566 4529 4575 4581
* 1336 8
+ 2315 2317
= 4583 4584
* 2801 8
+ 4478 4480
= 4586 4587
all 4588
spec 74 1108 881
spec 4589 1 4590
spec 4585 17 4591
subst 4562 4563 4529 4582 4592
= 4525 2317
+ 1 122
= 123 4595
spec 15 17 881
spec 4596 1 4597
refl 4498
law 4599
subst 4594 25 42 4598 4600
subst 4558 4559 4529 4593 4601
refl 4499
law 4603
subst 4557 4498 4529 4602 4604
subst 4528 4530 4524 4556 4605
subst 4527 4499 4524 4606 4604
+ 4189 137
+ 4608 4312
+ 4531 489
+ 4610 4532
= 4611 1
+ 4610 1
= 4613 4547
* 17 2801
+ 4615 5
+ 4616 1
+ 4615 8
= 4617 4618
all 4619
spec 23 4189 881
spec 4620 137 4621
spec 4614 4312 4622
subst 4612 4537 4524 4545 4623
+ 4608 4334
+ 4610 2806
= 4626 4613
refl 4625
law 4628
subst 4627 4334 4312 4572 4629
= 4521 4576
= 4520 1
+ 137 4189
spec 4302 4189 4303
= 4520 2989
refl 4126
law 4636
subst 4635 2173 4189 4578 4637
subst 4632 4633 4608 4634 4638
refl 4519
law 4640
subst 4631 4126 4608 4639 4641
subst 4522 4625 4609 4630 4642
subst 4522 4609 4524 4624 4643
subst 4522 4524 4499 4607 4644
= 4517 4576
refl 4515
law 4647
subst 4646 2295 4126 881 4648
subst 4518 4519 4499 4645 4649
+ 4312 489
+ 4198 4651
= 1 4517
+ 4198 489
+ 4654 4312
* 17 1336
+ 4656 781
+ 4657 4532
= 4658 1
+ 489 4312
+ 4198 4660
+ 781 4532
+ 4656 4662
+ 4656 1
= 4663 4664
+ 1 781
= 2994 4666
spec 15 489 881
spec 4667 4312 4668
refl 4661
law 4670
subst 4665 4660 4651 4669 4671
+ 4657 1
+ 4656 2994
= 4673 4674
* 122 2801
+ 4676 5
+ 4677 1
+ 4676 8
= 4678 4679
all 4680
spec 23 4198 881
spec 4681 489 4682
spec 4675 4312 4683
subst 4659 4661 4652 4672 4684
+ 4654 4334
+ 4657 2806
= 4687 4673
refl 4686
law 4689
subst 4688 4334 4312 4572 4690
= 4516 1
+ 489 4198
spec 4667 4198 4668
= 4516 2994
spec 4570 5 4571
refl 2295
law 4697
subst 4695 2294 4198 4696 4698
subst 4692 4693 4654 4694 4699
subst 4646 2295 4654 4700 4648
subst 4518 4686 4655 4691 4701
subst 4518 4655 4652 4685 4702
subst 4653 4515 4652 4703 4648
+ 4651 4198
+ 4532 781
+ 4706 4656
= 4707 1
+ 4312 4654
+ 4532 4664
+ 4532 1
+ 4656 4711
= 4710 4712
* 137 2801
+ 4714 8
+ 4714 1
+ 5 4716
= 4715 4717
all 4718
spec 34 4312 881
spec 4719 4198 4720
spec 4713 489 4721
+ 4312 4693
+ 781 4656
+ 4532 4724
= 4725 4711
refl 4723
law 4727
subst 4726 4693 4654 4694 4728
+ 4706 1
+ 4532 2994
= 4730 4731
+ 4714 5
+ 4733 1
= 4734 4715
all 4735
spec 23 4312 881
spec 4736 489 4737
spec 4732 4198 4738
subst 4708 4723 4709 4729 4739
subst 4708 4709 4652 4722 4740
+ 4651 2294
+ 4706 4507
= 4743 4730
refl 4742
law 4745
subst 4744 2294 4198 4696 4746
+ 1 4507
= 4513 4748
= 4512 1
= 4512 2994
refl 4510
law 4752
subst 4751 4334 4312 4572 4753
subst 4750 4660 4651 4669 4754
refl 4511
law 4756
subst 4749 4510 4651 4755 4757
subst 4514 4742 4705 4747 4758
subst 4514 4705 4652 4741 4759
subst 4514 4652 4515 4704 4760
subst 4514 4515 4499 4650 4761
= 4508 4748
refl 4504
law 4764
subst 4763 4503 4510 881 4765
subst 4509 4511 4499 4762 4766
+ 4239 781
+ 4198 4768
= 1 4508
+ 4768 4198
* 137 1336
+ 4772 1108
+ 4773 4656
= 4774 1
+ 4198 781
+ 4239 4776
+ 4772 4664
+ 4772 1
+ 4656 4779
= 4778 4780
* 489 2801
+ 4782 8
+ 4782 1
+ 5 4784
= 4783 4785
all 4786
spec 34 4239 881
spec 4787 4198 4788
spec 4781 781 4789
+ 781 4198
+ 4239 4791
+ 1108 4656
+ 4772 4793
= 4794 4779
+ 1108 1
+ 1 1108
= 4796 4797
spec 15 781 881
spec 4798 4198 4799
refl 4792
law 4801
subst 4795 4791 4776 4800 4802
+ 4773 1
+ 4772 4796
= 4804 4805
+ 4782 5
+ 4807 1
= 4808 4783
all 4809
spec 23 4239 881
spec 4810 781 4811
spec 4806 4198 4812
subst 4775 4792 4777 4803 4813
subst 4775 4777 4769 4790 4814
+ 4768 2294
+ 4773 4507
= 4817 4804
refl 4816
law 4819
subst 4818 2294 4198 4696 4820
= 4506 1
+ 781 4239
spec 4798 4239 4799
= 4506 4796
spec 4570 122 4571
refl 4503
law 4827
subst 4825 4159 4239 4826 4828
subst 4822 4823 4768 4824 4829
subst 4763 4503 4768 4830 4765
subst 4509 4816 4771 4821 4831
subst 4509 4771 4769 4815 4832
subst 4770 4504 4769 4833 4765
+ 4198 4239
+ 781 4835
+ 4656 4772
+ 1108 4837
= 4838 1
+ 4198 4823
+ 1108 4772
+ 4656 4841
= 4842 4664
refl 4840
law 4844
subst 4843 4823 4768 4824 4845
+ 1108 4664
+ 4656 4796
= 4847 4848
+ 1336 8
+ 1336 1
+ 5 4851
= 4850 4852
all 4853
spec 34 781 881
spec 4854 4198 4855
spec 4849 4239 4856
subst 4839 4840 4769 4846 4857
= 4490 4796
= 4489 1
* 1108 4560
+ 17 137
* 1336 4862
= 4863 1
+ 2294 4159
+ 4507 4505
= 4866 1
+ 4198 4159
+ 4656 4505
= 4869 4664
refl 4868
law 4871
subst 4870 4159 4239 4826 4872
+ 1 4505
= 4866 4874
refl 4865
law 4876
subst 4875 2294 4198 4696 4877
subst 4867 4868 4835 4873 4878
* 1336 25
+ 4507 2317
= 4880 4881
spec 4589 5 4590
spec 4882 122 4883
subst 4864 4865 4835 4879 4884
= 4489 2317
spec 4178 5 4179
refl 4496
law 4888
subst 4886 145 4560 4887 4889
subst 4860 4861 4835 4885 4890
refl 4497
law 4892
subst 4859 4496 4835 4891 4893
subst 4502 4836 4769 4858 4894
subst 4502 4769 4504 4834 4895
subst 4502 4504 4499 4767 4896
mp 4500 4501 4897
intro 4898
mp 4494 4495 4899
intro 4900
mp 4488 881 4901
intro 4902
gen 4903
mp 4129 881 4904
intro 4905
dne 4906
mp 4477 881 4907
intro 4908
gen 4909
mp 4132 881 4910
intro 4911
dne 4912
mp 4469 881 4913
intro 4914
gen 4915
mp 496 881 4916
intro 4917
dne 4918
mp 4462 881 4919
intro 4920
gen 4921
mp 499 881 4922
intro 4923
dne 4924
intro 4925
intro 4926
gen 4927
gen 4928
gen 4929
gen 4930
mp 522 4455 4931
intro 4932
+ 122 156
= 525 4934
imp 4935 89
all 4936
imp 4937 89
= 525 156
imp 4939 89
all 4940
imp 4941 89
+ 137 5
= 492 4943
imp 4944 89
all 4945
imp 4946 89
= 492 137
imp 4948 89
all 4949
imp 4950 89
imp 4947 4951
imp 1150 4952
= 2130 5
imp 4954 89
all 4955
imp 4956 89
= 2130 18
imp 4958 89
all 4959
imp 4960 89
= 2130 17
imp 4962 89
all 4963
imp 4964 89
imp 4961 4965
imp 4957 4966
all 4967
spec 475 122 881
spec 4968 17 4969
spec 4953 158 4970
= 158 158
spec 4940 5 881
refl 158
law 4974
mp 4972 4973 4975
intro 4976
mp 4942 4971 4977
= 319 477
spec 4936 1 881
= 523 1
= 1 4934
refl 477
law 4983
subst 4982 477 478 881 4984
+ 0 523
= 1 4986
= 4986 1
+ 0 1252
spec 3 1252 881
= 4986 2
refl 478
law 4992
subst 4991 319 1252 1773 4993
subst 4988 4989 1252 4990 4994
subst 4987 478 1252 4995 4993
subst 4981 1252 478 4996 1773
subst 4981 478 477 4985 4997
mp 4979 4980 4998
intro 4999
mp 4938 4978 5000
mp 550 881 5001
intro 5002
gen 5003
mp 481 881 5004
intro 5005
dne 5006
mp 323 881 5007
intro 5008
gen 5009
mp 484 881 5010
intro 5011
dne 5012
intro 5013
gen 5014
gen 5015
mp 488 4933 5016
intro 5017
+ 5 17
= 319 5019
imp 5020 89
all 5021
imp 5022 89
= 525 18
imp 5024 89
all 5025
imp 5026 89
imp 5027 1409
imp 1848 5028
= 492 18
imp 5030 89
all 5031
imp 5032 89
imp 5033 1150
imp 1415 5034
all 5035
spec 470 17 881
spec 5036 1 5037
spec 5029 5 5038
mp 466 5039 881
spec 2587 1 2588
subst 1409 8 13 5041 881
mp 5023 5040 5042
intro 5043
intro 5044
gen 5045
gen 5046
gen 5047
mp 476 5018 5048
intro 5049
+ 122 17
= 525 5051
imp 5052 89
all 5053
+ 137 122
+ 5055 1
= 5056 137
imp 5057 89
all 5058
imp 5059 89
spec 102 137 881
subst 4957 0 17 3717 5061
intro 5062
= 123 0
imp 5064 89
all 5065
imp 5066 89
spec 335 17 881
+ 122 137
+ 5069 1
+ 0 137
= 5070 5071
imp 5072 89
all 5073
imp 5074 89
+ 4943 1
+ 0 5
= 5076 5077
imp 5078 89
all 5079
imp 5080 89
= 138 0
imp 5082 89
all 5083
imp 5084 89
imp 5081 5085
+ 489 5
+ 5087 1
= 5088 18
imp 5089 89
all 5090
imp 5091 89
= 2989 17
imp 5093 89
all 5094
imp 5095 89
imp 5092 5096
all 5097
spec 176 17 881
spec 5098 0 5099
spec 5086 122 5100
= 5056 5071
imp 5102 89
all 5103
imp 5104 89
= 5070 5055
imp 5106 89
all 5107
imp 5108 89
+ 137 489
+ 5110 1
+ 489 137
= 5111 5112
imp 5113 89
all 5114
imp 5115 89
+ 5112 1
= 5117 5
imp 5118 89
all 5119
imp 5120 89
= 5111 5
imp 5122 89
all 5123
imp 5124 89
imp 5121 5125
imp 5116 5126
+ 0 122
+ 489 781
+ 5129 1
= 5130 17
imp 5131 89
all 5132
imp 5133 89
= 5130 5
imp 5135 89
all 5136
imp 5137 89
imp 118 5138
imp 5134 5139
all 5140
+ 17 122
spec 135 5142 881
spec 5141 5051 5143
spec 5127 5128 5144
= 5142 5051
= 5069 1
imp 5147 5125
spec 120 5142 881
spec 5148 5051 5149
= 1 5055
spec 4178 17 4179
refl 5051
law 5153
subst 5151 5051 5142 5152 5154
mp 5146 5150 5155
mp 5109 5145 5156
= 138 5071
imp 5158 89
all 5159
imp 5160 89
= 5117 489
imp 5162 89
all 5163
imp 5164 89
= 2989 5
imp 5166 89
all 5167
imp 5168 89
imp 5169 5121
imp 5165 5170
+ 781 489
+ 5172 1
= 5173 17
imp 5174 89
all 5175
imp 5176 89
= 5173 5
imp 5178 89
all 5179
imp 5180 89
imp 118 5181
imp 5177 5182
all 5183
spec 135 5051 881
spec 5184 122 5185
spec 5171 5128 5186
mp 5060 5187 881
= 122 5128
= 137 1
imp 5190 5169
spec 120 122 881
spec 5191 5128 5192
= 1 5071
spec 3 122 881
refl 5128
law 5196
subst 5194 5128 122 5195 5197
mp 5189 5193 5198
mp 5161 5188 5199
mp 5105 5157 5200
mp 5075 5101 5201
mp 5067 5068 5202
mp 391 5063 5203
intro 5204
= 2739 137
imp 5206 89
all 5207
imp 5208 89
= 5056 490
imp 5210 89
all 5211
imp 5212 89
= 5117 1087
imp 5214 89
all 5215
imp 5216 89
+ 1087 1
= 5218 5
imp 5219 89
all 5220
imp 5221 89
imp 5222 5121
imp 5217 5223
spec 5184 525 5185
spec 5224 122 5225
= 5051 525
= 5055 1
imp 5228 5121
spec 120 5051 881
spec 5229 525 5230
= 1 490
refl 525
law 5233
subst 5232 525 5051 881 5234
mp 5227 5231 5235
mp 5213 5226 5236
= 2515 137
imp 5238 89
all 5239
imp 5240 89
= 2739 955
imp 5242 89
all 5243
imp 5244 89
= 5218 960
imp 5246 89
all 5247
imp 5248 89
+ 960 1
= 5250 5
imp 5251 89
all 5252
imp 5253 89
imp 5254 5222
imp 5249 5255
+ 4159 1
= 5257 17
imp 5258 89
all 5259
imp 5260 89
= 5257 5
imp 5262 89
all 5263
imp 5264 89
imp 118 5265
imp 5261 5266
all 5267
spec 135 525 881
spec 5268 523 5269
spec 5256 122 5270
= 2989 489
imp 5272 89
all 5273
imp 5274 89
= 2994 781
imp 5276 89
all 5277
imp 5278 89
= 5218 1479
imp 5280 89
all 5281
imp 5282 89
imp 118 5283
imp 5279 5284
= 4796 1108
imp 5286 89
all 5287
imp 5288 89
+ 4334 1
= 5290 2294
imp 5291 89
all 5292
imp 5293 89
imp 118 5294
imp 5289 5295
all 5296
= 4851 122
imp 5298 89
all 5299
imp 5300 89
+ 4507 1
= 5302 158
imp 5303 89
all 5304
imp 5305 89
imp 118 5306
imp 5301 5307
all 5308
all 5309
spec 167 137 881
spec 5310 137 5311
spec 5297 1 5312
spec 5285 5 5313
spec 107 137 881
mp 5275 5314 5315
mp 214 5316 3580
mp 5245 5271 5317
= 523 122
= 955 1
imp 5320 5254
spec 120 523 881
spec 5321 122 5322
mp 5319 5323 881
mp 5241 5318 5324
mp 5209 5237 5325
mp 5060 5205 5326
mp 1852 881 5327
intro 5328
= 2130 137
imp 5330 89
all 5331
imp 5332 89
spec 5331 1 881
= 2275 5055
+ 1 1479
= 5336 3126
= 1479 137
imp 5337 5338
+ 1 4334
= 5340 13
= 4334 5
imp 5341 5342
all 5343
spec 46 492 881
spec 5344 122 5345
spec 5339 137 5346
= 3831 1
+ 955 492
+ 960 1479
= 5350 1
* 489 25
* 781 145
= 5353 1
= 5353 2130
refl 5352
law 5356
subst 5355 25 5 881 5357
subst 5354 490 5055 881 5358
= 1 5353
* 781 123
+ 960 2130
= 5361 5362
* 1108 8
+ 2294 2173
= 5364 5365
all 5366
spec 74 489 881
spec 5367 17 5368
spec 5363 1 5369
subst 5360 5352 5349 5370 5357
subst 5351 5352 5055 5359 5371
= 3831 5336
= 1 960
refl 955
law 5375
subst 5374 955 137 881 5376
refl 2275
law 5378
subst 5373 137 955 5377 5379
subst 5348 5349 5055 5372 5380
mp 5335 5347 5381
mp 1849 5334 5382
intro 5383
mp 5333 881 5384
intro 5385
gen 5386
mp 117 881 5387
intro 5388
dne 5389
mp 1852 881 5390
intro 5391
mp 210 5329 5392
intro 5393
dne 5394
mp 1852 881 5395
intro 5396
gen 5397
mp 5054 881 5398
intro 5399
dne 5400
mp 1848 881 5401
intro 5402
gen 5403
mp 322 881 5404
intro 5405
dne 5406
intro 5407
intro 5408
gen 5409
gen 5410
gen 5411
mp 471 5050 5412
intro 5413
mp 304 881 881
intro 5415
intro 5416
mp 306 881 5417
intro 5418
dne 5419
mp 248 881 881
intro 5421
intro 5422
mp 303 5420 5423
intro 5424
dne 5425
mp 248 881 5426
mp 306 881 1045
intro 5428
dne 5429
mp 244 881 5430
imp 298 244
imp 563 5432
= 70 122
imp 5434 89
all 5435
imp 5436 89
all 5433
imp 5438 89
imp 5437 5439
imp 5440 89
imp 5441 89
imp 1028 5442
mp 5441 881 881
intro 5444
intro 5445
mp 5443 881 5446
intro 5447
dne 5448
mp 5438 881 881
intro 5450
intro 5451
mp 5440 5449 5452
intro 5453
dne 5454
spec 5433 1 5455
mp 298 5456 881
mp 244 5457 881
intro 5458
intro 5459
gen 5460
mp 448 5431 5461
intro 5462
mp 451 5427 5463
intro 5464
intro 5465
gen 5466
gen 5467
gen 5468
mp 458 5414 5469
intro 5470
+ 17 51
+ 5472 1
+ 5 51
= 5473 5474
imp 5475 89
all 5476
imp 5477 89
= 5076 18
imp 5479 89
all 5480
imp 5481 89
= 138 17
imp 5483 89
all 5484
imp 5485 89
imp 5482 5486
all 5487
spec 176 5 881
spec 5488 1 5489
spec 174 51 5490
= 179 5474
imp 5492 89
all 5493
imp 5494 89
= 5473 178
imp 5496 89
all 5497
imp 5498 89
+ 122 51
+ 5500 1
= 5501 354
imp 5502 89
all 5503
imp 5504 89
= 5501 5
imp 5506 89
all 5507
imp 5508 89
imp 2044 5509
imp 5505 5510
+ 1 51
+ 137 51
+ 5513 1
= 5514 17
imp 5515 89
all 5516
imp 5517 89
= 5514 5
imp 5519 89
all 5520
imp 5521 89
imp 118 5522
imp 5518 5523
all 5524
spec 135 5474 881
spec 5525 6 5526
spec 5511 5512 5527
= 5474 6
= 5472 1
imp 5530 5509
spec 120 5474 881
spec 5531 6 5532
+ 51 5
= 1 178
= 178 1
spec 2587 51 2588
= 1 5472
s 4094
+ 17 0
s 5540
= 5541 203
refl 5539
law 5543
subst 5542 4094 5 4096 5544
addS 5 0
law 5546
subst 5530 5539 6 5545 5547
refl 5474
law 5549
subst 5538 5474 6 5548 5550
subst 5536 5474 5534 5537 5551
refl 6
law 5553
subst 5535 6 5534 5552 5554
subst 5530 5534 6 5555 5537
mp 5529 5533 5556
mp 5499 5528 5557
= 7 5474
imp 5559 89
all 5560
imp 5561 89
imp 196 2044
imp 3011 5563
= 624 17
imp 5565 89
all 5566
imp 5567 89
imp 118 2944
imp 5568 5569
all 5570
spec 135 6 881
spec 5571 203 5572
spec 5564 5512 5573
mp 183 5574 881
= 203 5512
= 6 1
imp 5577 196
spec 120 203 881
spec 5578 5512 5579
= 1 5474
spec 15 1 881
spec 14 51 5582
refl 5512
law 5584
subst 5581 5512 259 5583 5585
= 5474 1
+ 1 0
s 5588
= 5539 203
add0 1
law 5591
refl 5589
law 5593
subst 5590 5588 1 5592 5594
addS 1 0
law 5596
subst 5587 5589 203 5595 5597
subst 5581 5512 203 5598 5585
subst 5577 5512 259 5583 5599
subst 5577 259 5512 5586 5600
mp 5576 5580 5601
mp 5562 5575 5602
mp 5495 5558 5603
mp 5478 5491 5604
intro 5605
gen 5606
gen 5607
mp 445 5471 5608
intro 5609
imp 409 89
all 5611
imp 5612 89
imp 2507 89
all 5614
imp 5615 89
spec 5614 1 881
imp 597 2507
imp 664 2539
all 5619
imp 2635 2566
all 5621
all 5622
spec 413 122 881
spec 5623 17 5624
spec 5620 5 5625
spec 5618 1 5626
mp 381 5627 881
mp 409 5617 5628
intro 5629
mp 5616 881 5630
intro 5631
gen 5632
mp 383 881 5633
intro 5634
dne 5635
mp 5613 881 5636
intro 5637
gen 5638
mp 386 3617 5639
intro 5640
dne 5641
mp 440 881 5642
intro 5643
= 5 5
imp 201 5645
+ 59 17
= 5647 17
imp 5648 89
all 5649
imp 5650 89
imp 5651 89
imp 196 5652
imp 5653 89
imp 263 5654
imp 5655 89
imp 5646 5656
imp 5657 89
spec 438 5 881
intro 1590
mp 5646 881 5660
mp 5655 5661 3684
intro 5662
mp 5658 5659 5663
intro 5664
mp 440 881 5665
intro 5666
mp 202 5644 5667
intro 5668
dne 5669
gen 5670
gen 5671
mp 442 5610 5672
intro 5673
mp 393 881 3721
mp 376 881 3712
spec 400 5 881
mp 380 881 2650
intro 5678
dne 5679
mp 378 5677 5680
intro 5681
mp 402 5676 5682
intro 5683
intro 5684
mp 406 5675 5685
intro 5686
intro 5687
gen 5688
gen 5689
gen 5690
gen 5691
mp 414 5674 5692
intro 5693
spec 347 1 881
mp 263 5695 881
imp 2410 89
all 5697
imp 5698 89
imp 2423 89
all 5700
imp 5701 89
subst 416 5 203 881 1590
= 7 178
imp 5704 89
all 5705
imp 5706 89
+ 3027 5
= 5708 137
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
imp 5707 5713
imp 5714 89
imp 5715 89
all 5716
spec 371 1 881
spec 370 17 5718
+ 3039 1
= 5720 489
imp 5721 89
imp 2024 5722
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
imp 5727 89
all 5728
imp 5729 89
= 7 625
imp 5731 89
all 5732
imp 5733 89
+ 630 1
= 5735 781
imp 5736 89
imp 5734 5737
imp 5738 89
imp 5739 89
all 5740
imp 5741 89
imp 5742 89
all 5743
imp 5744 89
spec 5743 1 881
= 179 354
imp 5747 89
all 5748
imp 5749 89
imp 5750 5710
imp 5751 89
spec 5725 5 881
mp 5750 881 881
mp 5709 5754 881
intro 5755
mp 5752 5753 5756
intro 5757
mp 5727 5746 5758
intro 5759
mp 5745 881 5760
intro 5761
gen 5762
mp 5711 881 5763
intro 5764
dne 5765
intro 5766
mp 5712 881 881
intro 5768
intro 5769
mp 5714 881 5770
intro 5771
dne 5772
mp 5712 5767 5773
intro 5774
mp 5707 881 881
intro 5776
intro 5777
mp 5714 881 5778
intro 5779
dne 5780
mp 5707 5775 5781
intro 5782
mp 5715 5783 881
mp 5730 881 5784
intro 5785
gen 5786
mp 5717 5719 5787
intro 5788
dne 5789
subst 5702 203 5 5703 5790
mp 5699 881 5791
intro 5792
gen 5793
mp 206 5696 5794
intro 5795
dne 5796
intro 5797
gen 5798
gen 5799
mp 390 5694 5800
intro 5801
= 360 178
imp 5803 89
all 5804
imp 5805 89
imp 5806 89
imp 358 5807
imp 5808 89
imp 5809 89
all 5810
imp 5811 89
imp 370 5812
all 5813
= 5708 0
imp 5815 89
all 5816
imp 5817 89
imp 5818 89
imp 5707 5819
imp 5820 89
imp 5821 89
all 5822
imp 5823 89
ind 370
+ 58 0
= 5826 0
imp 5827 89
all 5828
imp 5829 89
imp 5830 89
imp 352 5831
imp 5832 89
spec 5822 0 881
spec 352 1 881
mp 352 881 5835
* 203 0
+ 5837 0
= 5838 0
spec 5828 0 881
* 6 0
+ 5841 0
= 5842 1
mul0 203
law 5844
add0 5837
law 5846
subst 5843 5837 0 5845 5847
mp 5839 5840 5848
intro 5849
mp 5830 5836 5850
intro 5851
mp 5833 5834 5852
intro 5853
mp 5824 5825 5854
+ 633 5
= 5856 354
imp 5857 89
all 5858
imp 5859 89
imp 5860 89
imp 2024 5861
imp 5862 89
imp 5863 89
all 5864
imp 5865 89
mp 364 881 881
intro 5867
intro 5868
mp 366 881 5869
intro 5870
dne 5871
* 625 1
+ 5873 5
= 5874 623
imp 5875 89
all 5876
imp 5877 89
imp 5878 89
imp 5734 5879
imp 5880 89
imp 5881 89
all 5882
imp 5883 89
= 6 354
imp 5885 89
s 178
+ 5887 1
= 5888 623
imp 5889 89
all 5890
imp 5891 89
+ 633 178
= 5893 354
imp 5894 89
all 5895
imp 5896 89
imp 5897 89
imp 5892 5898
imp 5899 89
spec 5882 6 881
= 179 623
imp 5902 89
all 5903
imp 5904 89
imp 5536 89
s 354
+ 5907 1
= 5908 5
imp 5909 89
all 5910
imp 5911 89
imp 5906 5912
imp 2044 5913
spec 220 6 881
spec 5914 354 5915
mp 5905 5916 881
mp 5886 5917 881
mp 5892 881 5918
+ 359 6
= 5920 178
spec 5895 1 881
+ 630 178
= 5923 1
s 360
+ 630 17
s 5926
= 5927 203
refl 5925
law 5929
subst 5928 360 17 881 5930
addS 359 5
law 5932
subst 5924 5925 178 5931 5933
mp 5921 5922 5934
intro 5935
mp 5897 5919 5936
intro 5937
mp 5900 5901 5938
intro 5939
mp 5884 881 5940
intro 5941
+ 633 0
= 5943 354
imp 5944 89
all 5945
imp 5946 89
imp 5947 89
imp 2940 5948
imp 5949 89
spec 5882 0 881
spec 352 122 881
mp 2940 881 5952
* 354 203
+ 5954 0
= 5955 178
spec 5945 203 881
+ 3459 0
= 5958 1
+ 359 354
= 3302 1
+ 64 1
+ 64 178
= 5962 5963
= 1 623
subst 5535 6 354 881 5554
refl 354
law 5967
subst 5965 354 6 5966 5968
+ 58 6
refl 5970
law 5971
subst 5964 6 354 5969 5972
subst 5961 5920 178 5934 5973
mulS 354 1
law 5975
add0 5954
law 5977
subst 5959 5954 5960 5976 5978
subst 5959 5960 178 5974 5979
mp 5956 5957 5980
intro 5981
mp 5947 5953 5982
intro 5983
mp 5950 5951 5984
intro 5985
mp 5884 881 5986
intro 5987
mp 5886 5942 5988
intro 5989
dne 5990
mp 5884 881 5991
intro 5992
gen 5993
mp 363 5872 5994
intro 5995
dne 5996
intro 5997
mp 358 881 881
intro 5999
intro 6000
mp 366 881 6001
intro 6002
dne 6003
mp 358 5998 6004
mp 5866 881 6005
intro 6006
gen 6007
mp 369 881 6008
intro 6009
dne 6010
intro 6011
gen 6012
mp 5814 5855 6013
gen 6014
mp 372 5802 6015
intro 6016
gen 3708
mp 353 6017 6018
intro 6019
spec 208 1 881
mp 202 6021 3682
intro 6022
gen 6023
mp 348 6020 6024
intro 6025
mp 102 881 1597
spec 92 1 881
mp 92 881 6028
intro 881
intro 6030
gen 6031
mp 339 6029 6032
intro 6033
mp 342 6027 6034
intro 6035
gen 6036
mp 346 6026 6037
intro 6038
spec 224 1 881
spec 223 0 6040
mp 334 6041 881
mp 112 6042 3611
intro 6043
gen 6044
mp 336 6039 6045
intro 6046
= 525 592
imp 6048 89
all 6049
imp 6050 89
* 122 64
= 6052 69
spec 6049 64 881
* 137 1586
= 6055 1
* 319 5
* 523 17
= 6058 1248
refl 6057
law 6060
subst 6059 319 17 881 6061
= 1 6058
spec 1779 5 1780
subst 6063 6057 6052 6064 6061
subst 6056 6057 69 6062 6065
mp 6053 6054 6066
intro 6067
mp 6051 881 6068
intro 6069
gen 6070
mp 322 881 6071
intro 6072
dne 6073
intro 6074
gen 6075
gen 6076
gen 6077
mp 331 6047 6078
intro 6079
mp 244 1146 5430
mp 248 6081 5426
intro 6082
mp 310 881 6083
spec 293 1 881
subst 274 5 51 881 5458
mp 292 6085 6086
intro 6087
intro 6088
gen 6089
intro 6090
mp 311 6084 6091
intro 6092
intro 6093
gen 6094
gen 6095
gen 6096
mp 318 6080 6097
intro 6098
spec 287 1 881
spec 286 51 6100
mp 292 6101 881
mp 97 6102 1278
intro 6103
gen 6104
mp 294 6099 6105
intro 6106
imp 3576 666
imp 131 6108
spec 224 5 881
spec 6109 1 6110
imp 202 131
imp 466 6112
spec 277 5 881
spec 6113 1 6114
mp 274 6115 881
mp 202 6116 881
mp 118 6111 6117
spec 277 1 881
spec 276 5 6119
mp 248 6120 881
mp 1304 6121 881
mp 214 6118 6122
mp 114 881 6123
intro 6124
subst 114 0 5 1591 881
intro 6126
= 48 17
imp 6128 89
all 6129
imp 6130 89
spec 283 5 881
subst 244 1 0 881 881
mp 6131 6132 6133
mp 415 6127 6134
subst 1982 1 5 6135 3586
mp 114 881 6136
intro 6137
mp 202 6125 6138
intro 6139
dne 6140
mp 114 881 6141
intro 6142
subst 666 0 1 3680 881
intro 6144
spec 283 1 881
subst 248 5 0 881 881
mp 282 6146 6147
mp 201 6145 6148
mp 114 881 6149
intro 6150
mp 1304 6143 6151
intro 6152
dne 6153
intro 6154
intro 6155
gen 6156
gen 6157
mp 288 6107 6158
intro 6159
spec 49 1 881
= 1 2668
refl 48
law 6163
subst 6162 48 5 881 6164
subst 666 48 0 6161 6165
mp 415 881 6166
intro 6167
gen 6168
mp 281 881 6169
intro 6170
dne 6171
intro 6172
gen 6173
mp 284 6160 6174
intro 6175
= 2403 17
imp 6177 89
all 6178
imp 6179 89
= 123 158
imp 6181 89
all 6182
imp 6183 89
= 138 156
imp 6185 89
all 6186
imp 6187 89
= 157 5
imp 6189 89
all 6190
imp 6191 89
imp 6192 2034
imp 6188 6193
imp 118 5169
imp 5096 6195
all 6196
spec 135 17 881
spec 6197 70 6198
spec 6194 5 6199
= 138 523
imp 6201 89
all 6202
imp 6203 89
imp 263 6204
spec 269 17 881
spec 6205 1 6206
mp 263 6207 3616
mp 6184 6200 6208
imp 4079 6192
spec 120 70 881
spec 6210 5 6211
mp 271 6212 881
mp 6180 6209 6213
intro 6214
= 158 319
subst 6216 1 0 881 1257
subst 4079 2443 0 2459 6217
subst 666 70 0 6218 4092
mp 415 881 6219
intro 6220
mp 202 6215 6221
mp 127 881 6222
intro 6223
gen 6224
mp 273 881 6225
intro 6226
dne 6227
intro 6228
intro 6229
gen 6230
gen 6231
mp 278 6176 6232
intro 6233
+ 1170 1
= 6235 69
imp 6236 89
all 6237
imp 6238 89
= 25 1170
imp 6240 89
all 6241
imp 6242 89
* 122 51
= 123 6244
imp 6245 89
all 6246
imp 6247 89
+ 6244 1
= 6249 5
imp 6250 89
all 6251
imp 6252 89
imp 6253 131
imp 6248 6254
imp 118 2034
imp 5486 6256
all 6257
* 5 51
spec 135 5 881
spec 6258 6259 6260
spec 6255 59 6261
= 5 6259
spec 3582 6259 3583
= 1 1170
spec 53 5 881
refl 6259
law 6267
subst 6265 6259 5 6266 6268
mp 6263 6264 6269
mp 6243 6262 6270
= 6249 158
imp 6272 89
all 6273
imp 6274 89
imp 263 6275
imp 1904 6276
= 138 137
imp 6278 89
all 6279
imp 6280 89
= 157 523
imp 6282 89
all 6283
imp 6284 89
imp 118 6285
imp 6281 6286
all 6287
= 2515 158
imp 6289 89
all 6290
imp 6291 89
imp 118 6292
imp 2993 6293
all 6294
all 6295
spec 167 5 881
spec 6296 5 6297
spec 6288 51 6298
spec 6277 1 6299
mp 1900 6300 1926
mp 263 6301 881
mp 6239 6271 6302
intro 6303
gen 6304
gen 6305
mp 270 6234 6306
intro 6307
intro 1283
intro 6309
gen 6310
intro 6311
gen 6312
gen 6313
mp 258 6308 6314
intro 6315
imp 127 89
= 231 230
= 123 137
imp 6319 89
all 6320
imp 6321 89
= 230 1624
imp 6323 2100
imp 6322 6324
= 1624 231
imp 6326 665
imp 5486 6327
all 6328
spec 236 5 881
spec 6329 17 6330
spec 6325 1 6331
imp 2034 89
imp 6333 2007
spec 216 17 881
spec 6334 5 6335
mp 6317 6336 881
mp 743 6332 6337
* 122 6
= 1 6339
refl 230
law 6341
subst 6340 230 231 881 6342
mp 6318 6338 6343
subst 416 5 17 6344 1590
mp 37 881 6345
intro 6346
= 1624 230
= 122 17
imp 6348 6349
imp 142 6350
* 137 203
= 6352 231
imp 6353 2744
imp 5096 6354
all 6355
spec 236 17 881
spec 6356 5 6357
spec 6351 1 6358
mp 127 6359 881
mp 232 6360 881
mp 37 881 6361
intro 6362
mp 6317 6347 6363
intro 6364
dne 6365
intro 6366
gen 6367
gen 6368
gen 6369
mp 240 6316 6370
intro 6371
* 1 6
= 6373 0
= 137 138
+ 137 0
= 1 6376
refl 2454
law 6378
subst 6377 2454 122 2456 6379
subst 6375 0 1 3680 6380
subst 5190 123 17 881 6381
intro 6382
= 5962 0
+ 1586 1
= 6385 0
imp 6386 201
spec 228 64 881
spec 6387 1 6388
+ 1586 5
= 6390 1
* 5 178
= 1 6392
mulS 1 5
law 6394
refl 6373
law 6396
subst 6393 6373 5962 6395 6397
subst 6391 6373 0 881 6398
mp 6384 6389 6399
mp 201 6383 6400
intro 6401
+ 6339 6373
+ 6339 0
= 6403 6404
+ 1 6392
= 6406 5588
= 6392 0
imp 6407 6408
* 17 354
+ 1 6410
= 6411 13
= 6410 5
imp 6412 6413
all 6414
spec 46 6373 881
spec 6415 0 6416
spec 6409 6339 6417
* 137 178
+ 6419 6392
= 6420 1
* 123 6
* 4943 178
= 6423 1
* 17 6
* 122 178
= 6426 1
+ 6419 0
= 1 6428
add0 6339
law 6430
refl 6404
law 6432
subst 6429 6404 6339 6431 6433
= 1 6419
refl 6339
law 6436
subst 6435 6339 6425 881 6437
subst 6427 6339 6404 6434 6438
* 1 178
= 6423 6440
refl 6422
law 6442
subst 6441 123 17 881 6443
subst 6424 6425 6404 6439 6444
+ 1353 122
+ 64 6446
+ 1 6447
= 1 6423
* 4595 5534
+ 5 137
+ 51 17
* 6451 6452
= 6453 1
+ 1 64
+ 6455 6446
+ 5 1586
+ 6457 1
+ 5 6385
= 6458 6459
spec 23 1 881
spec 22 64 6461
spec 6460 6446 6462
* 1 5534
* 122 5534
+ 6464 6465
* 5 6452
* 137 6452
+ 6467 6468
= 6469 1
+ 6455 6465
+ 6457 6468
= 6472 6458
= 6468 1
+ 122 1353
spec 4178 1353 4179
+ 6244 158
+ 1197 156
= 6478 1
+ 122 158
+ 137 156
= 6481 138
refl 6480
law 6483
subst 6482 158 1353 1673 6484
+ 1 156
= 6478 6486
spec 53 122 881
refl 6477
law 6489
subst 6487 6244 122 6488 6490
subst 6479 6480 6475 6485 6491
* 137 259
+ 1197 525
= 6493 6494
* 489 8
+ 490 492
= 6496 6497
all 6498
spec 74 122 881
spec 6499 51 6500
spec 6495 5 6501
subst 6474 6477 6475 6492 6502
subst 6474 6475 6446 6476 6503
refl 6471
law 6505
subst 6473 6465 6446 6504 6506
+ 1 6468
= 6469 6508
= 6467 1
+ 52 64
+ 6259 1586
+ 1 1586
= 6512 6513
spec 53 1 881
refl 6511
law 6516
subst 6514 52 1 6515 6517
* 5 259
+ 6259 59
= 6519 6520
spec 74 1 881
spec 73 51 6522
spec 6521 5 6523
subst 6510 6511 6455 6518 6524
refl 6466
law 6526
subst 6509 6464 6455 6525 6527
subst 6470 6471 6456 6507 6528
* 6451 1
+ 59 525
= 6530 6531
spec 80 1 881
spec 79 122 6533
spec 6532 5534 6534
subst 6454 6466 6456 6529 6535
subst 6454 6456 6448 6463 6536
* 4595 6
* 6451 178
= 6539 6530
refl 6538
law 6541
subst 6540 6 5534 5552 6542
spec 4178 1 4179
subst 6441 123 4595 6544 6443
subst 6424 6538 6450 6543 6545
subst 6424 6450 6448 6537 6546
subst 6449 6422 6448 6547 6443
+ 6446 6455
+ 800 137
+ 6550 6457
= 6551 1
+ 64 122
+ 1 6553
+ 1353 6554
+ 1586 137
+ 5 6556
+ 800 6557
= 6558 1
+ 1353 6553
+ 1 6560
+ 800 6556
+ 5 6562
= 6563 8
+ 800 6385
+ 800 1
+ 1586 6566
= 6565 6567
+ 1310 8
+ 1310 1
+ 5 6570
= 6569 6571
all 6572
spec 34 1353 881
spec 6573 64 6574
spec 6568 122 6575
refl 6561
law 6577
subst 6564 6560 6447 6576 6578
+ 800 8
+ 5 6566
= 6580 6581
spec 6573 1 6574
spec 6582 6553 6583
subst 6559 6561 6448 6579 6584
+ 122 6455
+ 1353 6586
+ 137 6457
+ 800 6588
= 6589 6566
= 6588 1
+ 122 64
+ 1 6592
+ 137 1586
+ 5 6594
= 6595 8
spec 4178 64 4179
refl 6593
law 6598
subst 6596 6592 6553 6597 6599
+ 137 8
+ 5 138
= 6601 6602
+ 489 8
+ 5 2989
= 6604 6605
all 6606
spec 34 122 881
spec 6607 1 6608
spec 6603 64 6609
subst 6591 6593 6554 6600 6610
refl 6587
law 6612
subst 6590 6586 6554 6611 6613
+ 6550 1
+ 800 138
= 6615 6616
+ 1310 5
+ 6618 1
= 6619 6569
all 6620
spec 23 1353 881
spec 6621 122 6622
spec 6617 6455 6623
subst 6552 6587 6555 6614 6624
subst 6552 6555 6448 6585 6625
+ 6446 6373
+ 6550 6392
= 6628 6615
= 6392 1
= 6392 59
subst 6631 6 5534 5552 6397
subst 6630 6464 6455 6525 6632
refl 6627
law 6634
subst 6629 6373 6455 6633 6635
= 6420 6406
= 6419 1
= 6419 525
subst 6639 6 5534 5552 6437
subst 6638 6465 6446 6504 6640
refl 6403
law 6642
subst 6637 6339 6446 6641 6643
subst 6421 6627 6549 6636 6644
subst 6421 6549 6448 6626 6645
subst 6421 6448 6422 6548 6646
subst 6421 6422 6404 6445 6647
mp 6405 6418 6648
mp 6374 6402 6649
mp 6349 881 6650
intro 6651
gen 6652
mp 126 881 6653
intro 6654
dne 6655
intro 6656
intro 6657
gen 6658
gen 6659
gen 6660
mp 237 6372 6661
intro 6662
+ 5 203
= 6664 0
= 203 0
imp 6665 6666
imp 227 6667
all 6668
= 5588 0
imp 6670 3658
ind 227
mp 6671 6672 3674
= 9 0
nz 8
law 6675
s 18
= 6677 1
+ 17 6
= 1 6679
addS 5 1
law 6681
refl 6664
law 6683
subst 6680 6664 9 6682 6684
subst 6678 6664 0 881 6685
mp 6674 6676 6686
intro 6687
dne 6688
intro 6689
intro 6690
gen 6691
mp 6669 6673 6692
gen 6693
mp 229 6663 6694
intro 6695
= 179 17
imp 6697 89
all 6698
imp 6699 89
spec 191 5 881
spec 5571 1 5572
spec 2046 5 6702
imp 667 2044
imp 131 6704
spec 220 5 881
spec 6705 1 6706
mp 118 6707 881
mp 197 6708 881
mp 196 6703 6709
mp 214 6710 881
mp 6700 6701 6711
intro 6712
dne 6713
intro 6714
intro 6715
gen 6716
gen 6717
mp 225 6696 6718
intro 6719
mp 202 6021 881
= 624 122
imp 6722 89
all 6723
imp 6724 89
spec 6723 1 881
+ 623 5
= 6727 1
= 1 143
refl 145
law 6730
subst 6729 145 17 881 6731
subst 392 17 145 6732 3716
= 6727 138
+ 51 4595
+ 122 203
+ 137 6
= 1 6737
= 6737 1
+ 122 259
+ 137 5534
= 6741 1
+ 51 123
+ 51 4943
= 6744 259
refl 6743
law 6746
subst 6745 123 4595 6544 6747
+ 137 259
+ 51 138
= 6749 6750
spec 6607 51 6608
spec 6751 1 6752
subst 6742 6743 6735 6748 6753
= 6737 138
refl 6736
law 6756
subst 6755 203 259 5600 6757
subst 6739 6740 6735 6754 6758
subst 6738 6736 6735 6759 6757
+ 51 122
+ 6761 1
+ 51 137
+ 6763 5
= 6764 1
+ 6763 1
= 6766 6750
+ 5534 1
+ 51 8
= 6768 6769
all 6770
spec 23 51 881
spec 6771 122 6772
spec 6767 1 6773
subst 6765 6743 6735 6748 6774
= 6727 13
= 623 1
spec 4178 51 4179
= 1 5513
= 5513 1
s 2454
s 6376
= 6782 203
refl 6781
law 6784
subst 6783 2454 122 2456 6785
addS 122 0
law 6787
subst 6780 6781 354 6786 6788
refl 5500
law 6790
subst 6779 5500 354 6789 6791
subst 6777 5500 6761 6778 6792
refl 645
law 6794
subst 6776 354 6761 6793 6795
subst 6728 6762 6735 6775 6796
subst 6728 6735 6736 6760 6797
subst 6734 203 5 5703 6798
subst 6728 145 17 6733 6799
mp 2037 6726 6800
intro 6801
mp 6725 881 6802
intro 6803
gen 6804
mp 206 6721 6805
intro 6806
dne 6807
mp 2040 881 6808
intro 6809
= 122 123
= 1 2454
add0 17
law 6813
refl 5540
law 6815
subst 6812 5540 17 6814 6816
subst 6811 0 1 3680 6817
subst 2718 25 5 881 6818
mp 37 881 6819
intro 6820
dne 6821
mp 2040 881 6822
intro 6823
mp 202 6810 6824
intro 6825
dne 6826
mp 2040 881 6827
intro 6828
gen 6829
mp 117 881 6830
intro 6831
dne 6832
intro 6833
intro 6834
gen 6835
gen 6836
mp 221 6720 6837
intro 6838
imp 196 89
= 8 178
imp 6841 89
all 6842
imp 6843 89
imp 6840 6844
all 6845
imp 216 6846
all 6847
imp 112 89
imp 6849 334
all 6850
ind 216
mp 112 881 3611
intro 6853
dne 6854
intro 6855
gen 6856
mp 6851 6852 6857
= 8 623
imp 6859 89
all 6860
imp 6861 89
spec 185 1 881
spec 184 17 6863
spec 6334 1 881
imp 2034 2972
spec 185 17 881
spec 6866 1 6867
mp 131 6868 881
subst 2944 203 5 5703 6869
mp 2040 881 6870
intro 6871
mp 3572 6865 6872
mp 3576 6864 6873
subst 6862 203 5 5703 6874
mp 1935 881 6875
intro 6876
gen 6877
mp 206 6721 6878
intro 6879
dne 6880
mp 6844 881 6881
intro 6882
= 8 354
imp 6884 89
all 6885
imp 6886 89
spec 112 6 881
subst 6887 0 1 3680 6888
mp 6844 881 6889
intro 6890
mp 202 6883 6891
intro 6892
dne 6893
intro 6894
gen 6895
intro 6896
gen 6897
mp 6848 6858 6898
mp 217 6839 6899
intro 6900
imp 6666 89
= 6 203
imp 6903 89
all 6904
imp 6905 89
imp 6902 6906
imp 208 6907
all 6908
imp 3658 89
= 0 203
imp 6911 89
all 6912
imp 6913 89
imp 6910 6914
ind 208
mp 3658 881 2072
intro 6917
dne 6918
intro 6919
mp 6915 6916 6920
= 203 203
spec 6904 1 881
refl 203
law 6924
mp 6922 6923 6925
intro 6926
intro 6927
intro 6928
gen 6929
mp 6909 6921 6930
mp 209 6901 6931
intro 6932
mp 196 6703 881
spec 120 1 881
spec 119 5 6935
subst 416 5 1 881 1590
mp 1982 6936 6937
mp 214 6934 6938
mp 6700 6701 6939
intro 6940
intro 6941
gen 6942
gen 6943
mp 200 6933 6944
intro 6945
nz 1
law 6947
= 6664 4094
+ 1 6
= 6950 5588
= 6 0
imp 6951 6952
+ 1 178
= 6954 13
= 178 5
imp 6955 6956
all 6957
spec 46 203 881
spec 6958 0 6959
spec 6953 5 6960
= 6679 1
+ 178 5
= 6963 1
= 1 5540
refl 4094
law 6966
subst 6965 4094 5 4096 6967
subst 6964 5 4094 6968 881
+ 51 13
= 1 6963
+ 6452 5
= 6972 1
+ 51 18
= 6974 259
refl 6769
law 6976
subst 6975 8 13 5041 6977
+ 6452 1
+ 51 25
= 6979 6980
spec 6771 5 6772
spec 6981 1 6982
subst 6973 6769 6970 6978 6983
= 6963 13
refl 7
law 6986
subst 6985 6 5534 5552 6987
subst 6964 6768 6970 6984 6988
subst 6971 7 6970 6989 6987
+ 5 259
+ 17 5534
= 6992 1
+ 17 259
= 6994 6980
+ 122 8
+ 5 123
= 6996 6997
all 6998
spec 34 5 881
spec 6999 51 7000
spec 6995 1 7001
subst 6993 6769 6970 6978 7002
= 6679 25
subst 7004 203 259 5600 6684
subst 6962 6991 6970 7003 7005
subst 6962 6970 7 6990 7006
subst 6962 7 4094 6969 7007
mp 6949 6961 7008
mp 6666 6948 7009
mp 89 881 7010
intro 7011
gen 7012
mp 189 881 7013
intro 7014
dne 7015
intro 7016
gen 7017
mp 192 6946 7018
intro 7019
spec 3009 1 881
+ 354 5
= 7022 203
= 1 145
refl 25
law 7025
subst 7024 25 5 881 7026
subst 416 5 25 7027 1590
= 7022 1
+ 51 42
s 25
s 145
= 1 7032
= 7032 1
+ 42 51
+ 4560 51
= 7036 1
+ 1 6452
= 6991 6769
spec 34 1 881
spec 33 51 7040
spec 7039 17 7041
+ 1 5472
+ 5 5500
= 7044 8
spec 4596 51 4597
refl 7043
law 7047
subst 7045 5472 6452 7046 7048
+ 4560 1
= 7050 6997
spec 22 17 6461
spec 7051 51 7052
subst 7037 7043 7038 7049 7053
subst 7037 7038 7030 7042 7054
s 42
= 1 7036
+ 42 0
s 7058
+ 4560 0
s 7060
= 7061 203
add0 42
law 7063
refl 7059
law 7065
subst 7062 7058 42 7064 7066
addS 42 0
law 7068
subst 7037 7059 7056 7067 7069
refl 7035
law 7071
subst 7057 7035 7056 7070 7072
= 7032 203
refl 7031
law 7075
subst 7074 25 42 4598 7076
subst 7034 7056 7035 7073 7077
subst 7034 7035 7030 7055 7078
subst 7033 7031 7030 7079 7076
+ 6761 5
= 7081 1
+ 51 145
= 7083 259
refl 6980
law 7085
subst 7084 25 42 4598 7086
= 6762 6743
spec 6771 17 6772
spec 7088 1 7089
subst 7082 6980 7030 7087 7090
= 7022 13
= 354 1
= 1 5500
= 5500 1
= 6781 203
refl 5541
law 7097
subst 7096 5540 17 6814 7098
addS 17 0
law 7100
subst 7095 5541 178 7099 7101
refl 5472
law 7103
subst 7094 5472 178 7102 7104
subst 7093 5472 6452 7046 7105
refl 179
law 7107
subst 7092 178 6452 7106 7108
subst 7029 6979 7030 7091 7109
subst 7029 7030 7031 7080 7110
subst 7023 25 5 7028 7111
mp 180 7021 7112
intro 7113
mp 3011 881 7114
intro 7115
gen 7116
mp 117 881 7117
intro 7118
dne 7119
intro 7120
gen 7121
gen 7122
mp 186 7020 7123
intro 7124
spec 140 1 881
+ 123 5
= 7127 18
= 5076 123
= 4943 122
imp 7129 7130
+ 489 17
+ 7132 1
= 7133 8
= 7132 5
imp 7134 7135
all 7136
spec 40 123 881
spec 7137 17 7138
spec 7131 5 7139
+ 4943 17
= 7141 1
+ 1 4560
+ 143 5
= 1 7144
= 7144 1
+ 4862 5
= 7147 1
+ 5 4595
spec 6999 1 7000
spec 32 122 7150
+ 17 4943
= 7152 25
refl 6997
law 7154
subst 7153 123 4595 6544 7155
+ 4862 1
+ 17 138
= 7157 7158
= 169 6996
all 7160
spec 23 5 881
spec 7161 122 7162
spec 7159 1 7163
subst 7148 6997 7149 7156 7164
subst 7148 7149 7143 7151 7165
= 7144 13
refl 169
law 7168
subst 7167 145 4560 4887 7169
subst 7146 7050 7143 7166 7170
subst 7145 169 7143 7171 7169
+ 4595 5
+ 6451 17
= 7174 1
+ 1 145
+ 5 143
= 7177 8
refl 7176
law 7179
subst 7178 145 4560 4887 7180
+ 6451 1
= 7182 6602
spec 22 122 6461
spec 7183 5 7184
subst 7175 7176 7143 7181 7185
= 7141 42
refl 7127
law 7188
subst 7187 123 4595 6544 7189
subst 7142 7173 7143 7186 7190
subst 7142 7143 169 7172 7191
subst 7142 169 18 881 7192
mp 7128 7140 7193
mp 124 7126 7194
intro 7195
mp 142 881 7196
intro 7197
gen 7198
mp 172 881 7199
intro 7200
dne 7201
intro 7202
gen 7203
gen 7204
gen 7205
mp 177 7125 7206
intro 7207
+ 1628 1
= 7209 156
imp 7210 89
all 7211
imp 7212 89
* 781 137
+ 7214 1
= 7215 1628
imp 7216 89
all 7217
imp 7218 89
+ 1353 525
+ 1628 7220
= 7221 156
spec 7217 7220 881
+ 800 64
+ 7214 7224
= 7225 1252
+ 781 17
= 1 7227
refl 5087
law 7229
subst 7228 5087 137 881 7230
subst 2527 137 5087 7231 3140
* 7227 5
+ 800 7233
+ 7214 7234
* 7227 1
= 7235 7236
= 1 4943
refl 123
law 7239
subst 7238 123 17 881 7240
subst 392 17 123 7241 3716
= 7235 1
+ 1353 1310
+ 1644 7244
+ 64 7245
* 5087 123
* 7227 4943
= 1 7248
= 7248 1
+ 5 489
* 7251 4595
+ 17 781
* 7253 6451
= 7254 1
+ 64 1353
+ 1644 1310
+ 7256 7257
+ 1586 800
+ 4310 1320
+ 7259 7260
= 7261 1
+ 1353 7257
+ 64 7263
+ 800 7260
+ 1586 7265
= 7266 6385
+ 4310 1
+ 800 7268
+ 4310 6566
= 7269 7270
spec 6573 1644 6574
spec 7271 1310 7272
refl 7264
law 7274
subst 7267 7263 7245 7273 7275
+ 7259 1
= 7277 6567
+ 805 5
+ 7279 1
+ 805 8
= 7280 7281
all 7282
spec 23 64 881
spec 7283 1353 7284
spec 7278 7257 7285
subst 7262 7264 7246 7276 7286
* 5 4595
* 489 4595
+ 7288 7289
* 17 6451
* 781 6451
+ 7291 7292
= 7293 1
+ 7256 7289
+ 7259 7292
= 7296 7277
= 7292 1
+ 492 1628
+ 1479 7214
= 7300 1
+ 1644 1628
+ 4310 7214
= 7303 7268
= 2130 4196
spec 66 489 881
spec 7305 122 7306
refl 7302
law 7308
subst 7304 1628 1310 7307 7309
+ 1 7214
= 7300 7311
spec 7305 1 7306
refl 7299
law 7314
subst 7312 492 1644 7313 7315
subst 7301 7302 7257 7310 7316
* 781 8
+ 1479 2130
= 7318 7319
spec 5367 1 5368
spec 7320 122 7321
subst 7298 7299 7257 7317 7322
refl 7295
law 7324
subst 7297 7289 7257 7323 7325
+ 1 7292
= 7293 7327
= 7291 1
+ 59 1353
+ 69 800
+ 1 800
= 7331 7332
= 70 1248
spec 66 5 881
spec 7334 1 7335
refl 7330
law 7337
subst 7333 59 64 7336 7338
* 122 8
+ 158 319
= 7340 7341
all 7342
spec 74 5 881
spec 7343 1 7344
spec 72 122 7345
subst 7329 7330 7256 7339 7346
refl 7290
law 7348
subst 7328 7288 7256 7347 7349
subst 7294 7295 7258 7326 7350
* 7253 1
+ 70 2130
= 7352 7353
* 145 1
+ 319 59
= 7355 7356
all 7357
spec 80 5 881
spec 7358 489 7359
spec 7354 4595 7360
subst 7255 7290 7258 7351 7361
subst 7255 7258 7246 7287 7362
* 7251 123
* 7253 4943
= 7365 7352
refl 7364
law 7367
subst 7366 123 4595 6544 7368
* 1 4943
= 7248 7370
spec 4667 5 4668
refl 7247
law 7373
subst 7371 5087 7251 7372 7374
subst 7250 7364 7252 7369 7375
subst 7250 7252 7246 7363 7376
subst 7249 7247 7246 7377 7374
+ 1644 1353
+ 64 7379
+ 1310 7380
+ 4310 800
+ 1586 7382
+ 1320 7383
= 7384 1
+ 1310 7379
+ 64 7386
+ 1320 7382
+ 1586 7388
= 7389 6385
= 7388 1
+ 1310 1353
+ 1644 7392
+ 1320 800
+ 4310 7394
= 7395 7268
+ 1320 1
+ 1 1320
= 7397 7398
spec 15 1310 881
spec 7399 1353 7400
refl 7393
law 7402
subst 7396 7392 7244 7401 7403
+ 1320 7268
+ 4310 7397
= 7405 7406
+ 1430 8
+ 1430 1
+ 5 7409
= 7408 7410
all 7411
spec 34 1310 881
spec 7412 1644 7413
spec 7407 1353 7414
subst 7391 7393 7245 7404 7415
refl 7387
law 7417
subst 7390 7386 7245 7416 7418
+ 1320 6385
+ 1586 7397
= 7420 7421
spec 7412 64 7413
spec 7422 7379 7423
subst 7385 7387 7246 7419 7424
* 5087 1
+ 1353 7426
+ 1310 7427
+ 1320 7234
= 7429 7397
= 7234 1
+ 64 1644
+ 1353 7432
+ 1586 4310
+ 800 7434
= 7435 1
+ 1353 1644
+ 64 7437
+ 800 4310
+ 1586 7439
= 7440 6385
= 6566 7332
spec 15 1353 881
spec 7442 1644 7443
refl 7438
law 7445
subst 7441 7437 7379 7444 7446
spec 6568 1644 6575
subst 7436 7438 7380 7447 7448
= 7234 6566
= 7233 1
* 7251 1
* 7253 5
= 7453 1
+ 59 492
+ 69 1479
= 7456 1
+ 64 492
+ 1586 1479
= 7459 6385
refl 7458
law 7461
subst 7460 492 1644 7313 7462
= 7456 5336
refl 7455
law 7465
subst 7464 59 64 7336 7466
subst 7457 7458 7432 7463 7467
spec 7354 1 7360
subst 7454 7455 7432 7468 7469
= 7233 64
refl 7426
law 7472
subst 7471 5087 7251 7372 7473
subst 7451 7452 7432 7470 7474
refl 7427
law 7476
subst 7450 7426 7432 7475 7477
subst 7431 7433 7380 7449 7478
refl 7428
law 7480
subst 7430 7427 7380 7479 7481
+ 1 7234
= 7235 7483
+ 1628 7427
refl 7485
law 7486
subst 7484 1628 1310 7307 7487
subst 7243 7428 7381 7482 7488
subst 7243 7381 7246 7425 7489
subst 7243 7246 7247 7378 7490
subst 7237 123 17 7242 7491
subst 7226 5087 137 7232 7492
mp 7222 7223 7493
intro 7494
mp 7219 881 7495
intro 7496
gen 7497
mp 126 881 7498
intro 7499
dne 7500
mp 7213 881 7501
intro 7502
gen 7503
mp 141 881 7504
intro 7505
dne 7506
intro 7507
intro 7508
gen 7509
gen 7510
gen 7511
gen 7512
mp 168 7208 7513
intro 7514
+ 489 122
+ 7516 1
= 7517 143
imp 7518 89
all 7519
imp 7520 89
+ 781 137
+ 7522 1
= 7523 7516
imp 7524 89
all 7525
imp 7526 89
+ 7516 8
= 7528 143
spec 7525 8 881
+ 7522 18
= 7531 4595
+ 7227 1
= 7531 7533
= 7531 1
+ 122 489
+ 5 7536
+ 1 7537
+ 5087 123
+ 7227 4943
= 1 7540
= 7540 1
+ 7251 4595
+ 7253 6451
= 7544 1
+ 1 7536
+ 5 7546
spec 32 7536 7150
+ 489 4595
+ 5 7549
+ 781 6451
+ 17 7551
= 7552 25
= 7551 1
+ 1 7516
+ 5 7522
= 7556 8
spec 4667 122 4668
refl 7555
law 7559
subst 7557 7516 7536 7558 7560
+ 1108 8
+ 5 4796
= 7562 7563
all 7564
spec 34 489 881
spec 7565 1 7566
spec 4551 122 7567
subst 7554 7555 7546 7561 7568
refl 7550
law 7570
subst 7553 7549 7546 7569 7571
+ 7253 1
+ 17 2994
= 7573 7574
spec 7161 489 7162
spec 7575 4595 7576
subst 7545 7550 7547 7572 7577
subst 7545 7547 7538 7548 7578
+ 7251 123
+ 7253 4943
= 7581 7573
refl 7580
law 7583
subst 7582 123 4595 6544 7584
+ 1 4943
= 7540 7586
refl 7539
law 7588
subst 7587 5087 7251 7372 7589
subst 7542 7580 7543 7585 7590
subst 7542 7543 7538 7579 7591
subst 7541 7539 7538 7592 7589
+ 7536 13
+ 137 781
+ 7595 5019
= 7596 1
+ 1 7251
+ 122 7598
+ 5 7253
+ 137 7600
= 7601 1
+ 122 7251
+ 1 7603
+ 137 7253
+ 5 7605
= 7606 8
+ 137 25
= 7608 7158
spec 6607 5 6608
spec 7609 489 7610
refl 7604
law 7612
subst 7607 7603 7537 7611 7613
spec 6603 7251 6609
subst 7602 7604 7538 7614 7615
+ 489 13
+ 122 7617
+ 781 5019
+ 137 7619
= 7620 138
= 7619 1
+ 1 5087
+ 5 7227
= 7624 8
refl 7623
law 7626
subst 7625 5087 7251 7372 7627
spec 4551 5 7567
subst 7622 7623 7598 7628 7629
refl 7618
law 7631
subst 7621 7617 7598 7630 7632
+ 7595 1
+ 137 2994
= 7634 7635
= 5088 6604
all 7637
spec 23 122 881
spec 7638 489 7639
spec 7636 13 7640
subst 7597 7618 7599 7633 7641
subst 7597 7599 7538 7616 7642
+ 7536 8
+ 7595 18
= 7645 7634
refl 7644
law 7647
subst 7646 8 13 5041 7648
+ 1 18
= 7531 7650
refl 7528
law 7652
subst 7651 7516 7536 7558 7653
subst 7535 7644 7594 7649 7654
subst 7535 7594 7538 7643 7655
subst 7535 7538 7539 7593 7656
subst 7534 123 17 7242 7657
subst 7532 5087 137 7232 7658
mp 7529 7530 7659
intro 7660
mp 7527 881 7661
intro 7662
gen 7663
mp 126 881 7664
intro 7665
dne 7666
mp 7521 881 7667
intro 7668
gen 7669
mp 141 881 7670
intro 7671
dne 7672
intro 7673
intro 7674
gen 7675
gen 7676
gen 7677
gen 7678
mp 155 7515 7679
intro 7680
= 6601 17
spec 2991 8 881
+ 489 18
= 7684 1
= 7684 13
= 1 7132
refl 4943
law 7688
subst 7687 4943 122 881 7689
refl 122
law 7691
subst 2364 122 4943 7690 7692
+ 1 6451
+ 7132 5
= 1 7695
= 7695 1
+ 17 489
+ 7698 5
= 7699 1
+ 5 3126
spec 32 137 7150
+ 17 5087
= 7703 25
spec 4302 1 4303
refl 6602
law 7706
subst 7704 138 3126 7705 7707
+ 7698 1
+ 17 2989
= 7709 7710
spec 7161 137 7162
spec 7711 1 7712
subst 7700 6602 7701 7708 7713
subst 7700 7701 7694 7702 7714
= 7695 13
spec 4302 5 4303
refl 5076
law 7718
subst 7716 4943 6451 7717 7719
subst 7697 7182 7694 7715 7720
subst 7696 5076 7694 7721 7719
+ 137 13
+ 489 5019
= 7724 1
+ 5 7132
= 7726 8
refl 7586
law 7728
subst 7727 4943 6451 7717 7729
spec 4552 1 4553
spec 6606 5 7731
subst 7725 7586 7694 7730 7732
= 7684 2989
refl 6601
law 7735
subst 7734 8 13 5041 7736
subst 7685 7723 7694 7733 7737
subst 7685 7694 5076 7722 7738
subst 7686 4943 122 7693 7739
subst 7685 123 17 7242 7740
mp 7682 7683 7741
intro 7742
mp 2993 881 7743
intro 7744
gen 7745
mp 126 881 7746
intro 7747
dne 7748
mp 5486 881 7749
intro 7750
gen 7751
mp 126 881 7752
intro 7753
dne 7754
intro 7755
intro 7756
gen 7757
gen 7758
gen 7759
mp 136 7681 7760
intro 7761
= 4094 1
spec 116 0 881
= 5540 1
subst 7765 5 1 881 4096
mp 7763 7764 7766
intro 7767
intro 7768
gen 7769
gen 7770
mp 121 7762 7771
intro 7772
spec 110 1 881
mp 3 7774 2665
intro 7775
gen 7776
mp 113 7773 7777
intro 7778
= 5588 1
spec 105 0 881
mp 7780 7781 5592
intro 7782
gen 7783
mp 108 7779 7784
intro 7785
* 1 0
= 7787 0
spec 100 0 881
mul0 1
law 7790
mp 7788 7789 7791
intro 7792
gen 7793
mp 103 7786 7794
intro 7795
spec 95 1 881
spec 56 1 881
mp 56 7797 7798
intro 7799
gen 7800
mp 98 7796 7801
intro 7802
spec 90 51 881
mp 53 7804 6515
intro 7805
gen 7806
mp 93 7803 7807
intro 7808
* 69 203
* 17 231
= 7810 7811
imp 84 7812
all 7813
* 59 0
* 5 7787
= 7815 7816
ind 84
* 69 0
= 7819 1
= 2443 70
= 1 3660
refl 7787
law 7823
subst 7822 7787 0 7791 7824
refl 3660
law 7826
subst 7821 0 7787 7825 7827
= 1 2443
mul0 5
law 7830
subst 7829 3660 0 7831 7827
subst 2063 3660 7816 7828 7832
mul0 59
law 7834
subst 7820 0 7816 7833 7835
mp 7817 7818 7836
* 592 6
= 7838 1
+ 82 69
* 592 5
+ 7841 592
= 7842 1
+ 83 69
* 122 69
+ 7845 592
= 7846 1
+ 59 5
* 17 7848
+ 69 17
* 122 7850
= 7851 319
= 1 6425
mulS 5 1
law 7854
refl 231
law 7856
subst 7853 231 7848 7855 7857
refl 7849
law 7859
subst 7852 7848 231 7858 7860
= 1 7851
* 122 377
+ 7845 319
= 7863 7864
* 137 8
+ 523 525
= 7866 7867
all 7868
spec 74 17 881
spec 7869 59 7870
spec 7865 5 7871
subst 7862 7849 7844 7872 7860
subst 7847 7849 7811 7861 7873
+ 1 592
= 7842 7875
refl 7840
law 7877
subst 7876 82 83 881 7878
subst 7843 7844 7811 7874 7879
mulS 69 1
law 7881
subst 7839 7840 7811 7880 7882
intro 7883
gen 7884
mp 7814 7837 7885
gen 7886
gen 7887
mp 87 7809 7888
intro 7889
* 5051 5
= 7891 1
* 1 18
* 5 5051
= 7894 1
+ 1248 64
+ 1353 1586
= 7897 1
+ 70 64
+ 158 1586
= 7900 2403
spec 66 1 881
spec 65 5 7902
refl 7899
law 7904
subst 7901 64 59 7903 7905
= 7897 6513
spec 65 17 7902
refl 7896
law 7909
subst 7907 1248 70 7908 7910
subst 7898 7899 77 7906 7911
* 5 123
+ 1353 59
= 7913 7914
spec 73 17 6522
spec 7915 5 7916
subst 7895 7896 77 7912 7917
* 5051 1
* 1 5051
= 7919 7920
spec 66 18 881
spec 7921 1 7922
subst 7892 7893 77 7918 7923
gen 7924
gen 7925
gen 7926
mp 81 7890 7927
intro 7928
* 17 6664
+ 69 230
= 7930 7931
imp 72 7932
all 7933
* 5 5588
+ 59 3660
= 7935 7936
ind 72
* 17 4094
= 7939 1
= 69 1
+ 59 0
+ 69 0
= 7943 377
refl 7942
law 7945
subst 7944 0 3660 7832 7946
= 1 7943
add0 59
law 7949
subst 7948 7942 59 7950 7946
subst 7941 7942 7936 7947 7951
= 7939 70
refl 7935
law 7954
subst 7953 5588 1 5592 7955
subst 7940 59 7936 7952 7956
mp 7937 7938 7957
* 122 6679
= 7959 1
* 17 9
* 122 6677
= 7962 1
+ 68 17
* 122 18
+ 7965 122
= 7966 1
+ 71 17
+ 592 158
+ 7969 122
= 7970 1
+ 70 17
+ 69 7972
+ 158 122
+ 592 7974
= 7975 593
mulS 17 1
law 7977
subst 6340 230 7972 7978 6342
refl 7973
law 7980
subst 7976 7972 230 7979 7981
+ 7969 1
+ 592 2403
= 7983 7984
+ 2725 1
+ 650 8
= 7986 7987
all 7988
spec 23 69 881
spec 7989 70 7990
spec 7985 17 7991
subst 7971 7973 7931 7982 7992
= 7966 4595
refl 7964
law 7995
subst 7994 68 71 881 7996
subst 7967 7968 7931 7993 7997
mulS 17 8
law 7999
subst 7963 7964 7931 7998 8000
= 7959 319
refl 7930
law 8003
subst 8002 6664 9 6682 8004
subst 7960 7961 7931 8001 8005
intro 8006
gen 8007
mp 7934 7958 8008
gen 8009
gen 8010
mp 75 7929 8011
intro 8012
* 203 5
= 231 8014
imp 65 8015
all 8016
= 7787 48
ind 65
= 3660 1
subst 6162 48 0 6161 6164
subst 8020 0 48 8021 7791
mp 8018 8019 8022
= 6425 1
= 7850 1
+ 64 5
* 6 17
= 1 8027
spec 62 1 881
spec 61 5 8029
refl 8014
law 8031
subst 8028 8014 8026 8030 8032
= 7850 42
refl 7848
law 8035
subst 8034 59 64 881 8036
subst 8025 8026 8014 8033 8037
subst 8024 7848 8014 8038 7855
intro 8039
gen 8040
mp 8017 8023 8041
gen 8042
mp 67 8013 8043
intro 8044
* 6 203
+ 231 203
= 8046 8047
imp 61 8048
all 8049
+ 7787 0
= 5837 8051
ind 61
= 5841 1
+ 3660 0
= 1 8055
add0 7787
law 8057
refl 8051
law 8059
subst 8056 8051 7787 8058 8060
subst 2063 7787 8051 8061 7825
subst 8054 0 8051 8062 5845
mp 8052 8053 8063
* 178 6
= 8065 1
+ 3024 178
= 8067 1
+ 60 6
+ 69 5
+ 8070 178
= 8071 1
+ 60 5
s 8073
+ 8070 17
s 8075
= 8076 1
+ 7848 1
s 8078
+ 7850 5
s 8080
= 8081 1
+ 7848 203
+ 7850 6
= 8084 6950
refl 8083
law 8086
subst 8085 7848 231 7858 8087
= 1 8084
addS 7848 1
law 8090
subst 8089 8083 8079 8091 8087
subst 8082 8083 8047 8088 8092
= 8076 203
+ 8070 1
+ 377 5
= 8095 8096
+ 2656 1
+ 593 5
= 8098 8099
all 8100
spec 29 59 881
spec 8101 1 8102
spec 8097 5 8103
refl 8074
law 8105
subst 8094 8073 8078 8104 8106
subst 8077 8079 8047 8093 8107
addS 60 5
law 8109
subst 8072 8074 8047 8108 8110
= 8067 6954
subst 8112 58 60 881 5972
subst 8068 8069 8047 8111 8113
mulS 6 1
law 8115
subst 8066 5970 8047 8114 8116
intro 8117
gen 8118
mp 8050 8064 8119
gen 8120
mp 63 8045 8121
intro 8122
* 51 203
= 8124 203
imp 56 8125
all 8126
* 51 0
= 8128 0
ind 56
mul0 51
law 8131
mp 8129 8130 8132
* 51 6
= 8134 1
+ 55 51
* 51 5
+ 8137 51
= 8138 1
+ 55 0
s 8140
+ 8137 0
s 8142
= 8143 1
s 55
s 8137
= 8146 203
refl 8145
law 8148
subst 8147 55 1 881 8149
= 8143 203
add0 55
law 8152
refl 8141
law 8154
subst 8151 8140 55 8153 8155
subst 8144 8145 203 8150 8156
addS 55 0
law 8158
subst 8139 8141 203 8157 8159
mulS 51 1
law 8161
subst 8135 8136 203 8160 8162
intro 8163
gen 8164
mp 8127 8133 8165
mp 57 8123 8166
intro 8167
= 6259 1
+ 7787 1
+ 3660 5
= 8171 1
= 8171 13
refl 8170
law 8174
subst 8173 7787 0 7791 8175
subst 8172 2 1 2665 8176
mulS 1 0
law 8178
subst 8169 8170 1 8177 8179
gen 8180
mp 54 8168 8181
intro 8182
* 0 203
= 8184 0
imp 49 8185
all 8186
* 0 0
= 8188 0
ind 49
mul0 0
law 8191
mp 8189 8190 8192
* 0 6
= 8194 1
+ 48 0
+ 2668 0
= 8197 1
add0 48
law 8199
subst 8198 48 0 881 8200
mulS 0 1
law 8202
subst 8195 8196 0 8201 8203
intro 8204
gen 8205
mp 8187 8193 8206
mp 50 8183 8207
intro 8208
= 123 25
imp 8210 6349
= 138 8
imp 8212 2744
all 8213
spec 40 17 881
spec 8214 5 8215
spec 8211 1 8216
= 145 1
= 4560 1
spec 14 5 5582
subst 8219 13 8 8220 881
subst 8218 42 8 8221 4598
mp 36 8217 8222
intro 8223
gen 8224
gen 8225
gen 8226
mp 47 8209 8227
intro 8228
+ 17 203
= 8230 6664
imp 8231 37
imp 38 8232
all 8233
= 4094 5588
imp 8235 114
ind 38
subst 7765 5588 1 5592 881
subst 666 4094 1 8238 6968
intro 8239
mp 8236 8237 8240
= 7031 9
inj 25 8
law 8243
+ 122 6
= 8245 1
subst 8246 6664 9 6682 881
= 1 8245
addS 17 1
law 8249
refl 8230
law 8251
subst 8248 8230 7031 8250 8252
subst 7034 8230 9 8247 8253
mp 8242 8244 8254
mp 36 881 8255
intro 8256
intro 8257
gen 8258
mp 8234 8241 8259
gen 8260
gen 8261
mp 41 8229 8262
intro 8263
+ 122 18
= 8265 1
+ 5051 5
= 8267 1
+ 5019 1
+ 5142 1
+ 17 123
= 8270 8271
spec 7161 17 7162
spec 8272 1 8273
= 8267 13
spec 4596 5 4597
refl 19
law 8277
subst 8275 18 5019 8276 8278
subst 8268 8269 31 8274 8279
= 1 8267
+ 5051 1
+ 122 25
= 8282 8283
= 5076 6601
all 8285
spec 23 17 881
spec 8286 5 8287
spec 8284 1 8288
subst 8281 19 20 8289 8278
subst 8266 19 31 8280 8290
gen 8291
gen 8292
gen 8293
mp 35 8264 8294
intro 8295
+ 17 13
+ 145 17
= 1 8298
spec 8286 1 8287
spec 7160 5 8300
refl 26
law 8302
subst 8299 26 8297 8301 8303
= 8265 123
refl 20
law 8306
subst 8305 8 13 5041 8307
subst 8266 8297 26 8304 8308
subst 8268 20 26 8309 8289
gen 8310
gen 8311
gen 8312
mp 30 8296 8313
intro 8314
+ 18 203
+ 17 6664
= 8316 8317
imp 21 8318
all 8319
+ 8 0
+ 5 5588
= 8321 8322
ind 21
+ 18 0
= 8325 1
= 18 25
= 1 4094
refl 5588
law 8329
subst 8328 5588 1 5592 8330
refl 8
law 8332
subst 8327 1 5588 8331 8333
add0 8
law 8335
subst 8326 8 8322 8334 8336
mp 8323 8324 8337
+ 5051 6
= 8339 1
s 19
s 8267
= 8342 1
s 20
s 8265
= 8345 1
+ 17 9
+ 122 6677
= 8348 123
refl 8347
law 8350
subst 8349 9 6664 6685 8351
= 1 8348
addS 17 8
law 8354
subst 8353 8347 8344 8355 8351
subst 8346 8347 8317 8352 8356
= 8342 203
refl 8341
law 8359
subst 8358 19 20 881 8360
subst 8343 8344 8317 8357 8361
addS 18 1
law 8363
subst 8340 8341 8317 8362 8364
intro 8365
gen 8366
mp 8320 8338 8367
gen 8368
gen 8369
mp 24 8315 8370
intro 8371
+ 203 5
= 6664 8373
imp 14 8374
all 8375
= 5588 2
ind 14
= 1 5077
refl 2
law 8380
subst 8379 2 1 2665 8381
subst 7763 1 2 8382 5592
mp 8377 8378 8383
s 13
+ 6 17
= 1 8386
spec 11 1 881
spec 10 5 8388
refl 8373
law 8390
subst 8387 8373 8385 8389 8391
= 6677 203
refl 9
law 8394
subst 8393 8 13 881 8395
subst 6678 8385 8373 8392 8396
subst 6962 9 8373 8397 6682
intro 8398
gen 8399
mp 8376 8384 8400
gen 8401
mp 16 8372 8402
intro 8403
+ 6 203
s 6664
= 8405 8406
imp 10 8407
all 8408
+ 203 0
= 8410 5589
ind 10
+ 6 0
= 8413 1
subst 6903 1 5588 8331 6925
add0 203
law 8416
subst 8414 203 5589 8415 8417
mp 8411 8412 8418
+ 178 6
= 8420 1
s 7
s 6963
= 8423 1
s 9
s 6677
= 8426 203
refl 8425
law 8428
subst 8427 9 6664 6685 8429
= 8423 203
refl 8422
law 8432
subst 8431 7 9 881 8433
subst 8424 8425 8406 8430 8434
addS 6 1
law 8436
subst 8421 8422 8406 8435 8437
intro 8438
gen 8439
mp 8409 8419 8440
gen 8441
mp 12 8404 8442
intro 8443
+ 0 203
= 8445 203
imp 3 8446
all 8447
+ 0 0
= 8449 0
ind 3
add0 0
law 8452
mp 8450 8451 8453
+ 0 6
= 8455 1
s 2
s 5077
= 8458 203
refl 8457
law 8460
subst 8459 2 1 881 8461
addS 0 1
law 8463
subst 8456 8457 203 8462 8464
intro 8465
gen 8466
mp 8448 8454 8467
mp 4 8444 8468"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 16
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 7
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 10
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 6
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 16 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 7 result4
    (link Peanis.Theory.pa target part4.rest 10 result5
    (link Peanis.Theory.pa target part5.rest 6 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0))))) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = (n0 * n1)) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0))))) → ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = (n0 * n1))) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0)))))))))) :=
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
