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
v n3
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
v n4
= 2 14
imp 15 5
all 16
imp 17 5
imp 8 13
imp 18 19
all 20
imp 21 5
imp 13 22
imp 23 5
imp 24 5
imp 8 25
imp 26 5
= 1 9
* 3 1
= 29 9
imp 30 5
all 31
imp 32 5
imp 28 33
imp 33 28
imp 35 5
imp 34 36
imp 37 5
imp 27 38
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
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
* 127 17
+ 133 1
* 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
= 7 5
imp 146 89
all 147
imp 148 89
imp 149 89
all 150
= 1 0
imp 152 89
s 1
= 5 154
imp 155 89
all 156
imp 157 89
imp 153 158
all 159
imp 104 89
s 17
+ 162 1
= 163 5
imp 164 89
all 165
imp 166 89
imp 161 167
imp 108 168
all 169
all 170
= 8 17
imp 172 89
all 173
imp 174 89
imp 175 104
imp 108 176
all 177
all 178
+ 51 1
= 180 5
imp 181 89
all 182
imp 183 89
= 25 69
imp 185 89
all 186
imp 187 89
imp 184 188
all 189
all 190
= 70 5
imp 192 89
all 193
imp 194 89
imp 153 108
imp 195 196
all 197
all 198
= 48 5
imp 200 89
all 201
imp 202 89
imp 203 152
all 204
= 59 17
imp 206 89
all 207
imp 208 89
imp 209 104
imp 195 210
all 211
all 212
= 70 127
imp 214 89
all 215
imp 216 89
= 70 112
imp 218 89
all 219
imp 220 89
v n5
= 59 222
imp 223 89
all 224
imp 225 89
= 59 127
imp 227 89
all 228
imp 229 89
= 59 112
imp 231 89
all 232
imp 233 89
imp 230 234
imp 226 235
all 236
imp 237 89
imp 221 238
imp 239 89
imp 240 89
imp 217 241
imp 242 89
imp 230 209
imp 226 244
all 245
imp 246 89
imp 234 247
imp 248 89
imp 249 89
imp 230 250
imp 251 89
imp 252 104
imp 243 253
all 254
all 255
all 256
all 257
= 70 17
imp 259 89
all 260
imp 261 89
imp 209 234
imp 234 263
all 264
imp 265 89
imp 195 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
imp 195 271
all 272
all 273
* 112 1
= 275 17
imp 276 89
all 277
imp 278 89
= 1 17
imp 279 280
imp 280 279
hyp
imp 234 209
imp 230 284
all 285
imp 286 89
imp 209 287
imp 288 89
imp 289 89
imp 234 290
mp 289 283 283
intro 292
intro 293
mp 291 283 294
intro 295
dne 296
mp 209 283 283
intro 298
intro 299
mp 288 297 300
intro 301
dne 302
subst 234 1 17 283 303
intro 304
mp 282 283 305
= 275 112
imp 307 89
all 308
imp 309 89
imp 234 230
imp 230 311
all 312
imp 313 89
imp 279 314
imp 315 89
imp 316 89
imp 310 317
imp 318 89
imp 291 89
= 70 222
imp 321 89
all 322
imp 323 89
v n6
= 59 325
imp 326 89
all 327
imp 328 89
imp 226 234
imp 329 330
all 331
imp 332 89
imp 217 333
imp 334 89
imp 335 89
imp 324 336
imp 337 89
imp 226 209
imp 329 339
all 340
imp 341 89
imp 230 342
imp 343 89
imp 344 89
imp 226 345
imp 346 89
imp 347 104
imp 338 348
all 349
= 70 325
imp 351 89
all 352
imp 353 89
v n7
= 59 355
imp 356 89
all 357
imp 358 89
imp 359 235
all 360
imp 361 89
imp 221 362
imp 363 89
imp 364 89
imp 354 365
imp 366 89
imp 359 244
all 368
imp 369 89
imp 234 370
imp 371 89
imp 372 89
imp 329 373
imp 374 89
imp 375 104
imp 367 376
all 377
all 378
spec 257 17 283
spec 379 5 380
spec 350 1 381
spec 254 17 382
mp 320 383 283
* 127 1
= 385 5
imp 386 89
all 387
imp 388 89
= 385 127
imp 390 89
all 391
imp 392 89
imp 209 226
imp 226 394
all 395
imp 396 89
imp 389 397
imp 398 89
imp 399 89
imp 393 400
imp 401 89
imp 389 402
spec 273 17 283
spec 403 5 404
mp 279 405 283
mp 319 384 406
intro 407
mp 281 306 408
intro 409
intro 410
gen 411
gen 412
gen 413
intro 414
spec 92 5 283
mp 262 283 416
mp 195 283 283
intro 283
intro 419
gen 420
mp 265 418 421
intro 422
mp 268 417 423
intro 424
intro 425
gen 426
gen 427
mp 274 415 428
intro 429
= 275 5
imp 431 89
all 432
imp 433 89
= 17 1
imp 234 435
imp 434 436
spec 212 5 283
spec 437 1 438
mp 249 283 283
intro 440
intro 441
mp 251 283 442
intro 443
dne 444
mp 246 283 283
intro 446
intro 447
mp 248 445 448
intro 449
dne 450
spec 245 5 451
mp 217 283 283
intro 453
intro 454
mp 242 283 455
intro 456
dne 457
mp 217 452 458
mp 240 283 283
intro 460
intro 461
mp 242 283 462
intro 463
dne 464
mp 221 283 283
intro 466
intro 467
mp 239 465 468
intro 469
dne 470
mp 221 459 471
mp 195 439 472
mp 237 283 283
intro 474
intro 475
mp 239 465 476
intro 477
dne 478
spec 236 1 479
mp 230 283 283
intro 481
intro 482
mp 251 283 483
intro 484
dne 485
mp 230 480 486
mp 234 283 283
intro 488
intro 489
mp 248 445 490
intro 491
dne 492
mp 234 487 493
mp 209 473 494
intro 495
intro 496
gen 497
gen 498
gen 499
gen 500
mp 258 430 501
intro 502
= 5 0
imp 504 89
= 8 112
imp 506 89
all 507
imp 508 89
imp 509 435
imp 121 510
spec 178 5 283
spec 511 1 512
imp 153 121
imp 434 514
spec 198 5 283
spec 515 1 516
mp 195 517 283
mp 153 518 283
mp 108 513 519
spec 198 1 283
spec 197 5 521
mp 209 522 283
mp 505 523 283
mp 175 520 524
mp 104 283 525
intro 526
= 1 5
refl 5
law 529
subst 280 5 0 283 530
subst 104 0 5 531 283
intro 532
= 48 17
imp 534 89
all 535
imp 536 89
spec 204 5 283
subst 234 1 0 283 283
mp 537 538 539
mp 504 533 540
refl 1
law 542
subst 528 1 5 541 543
mp 104 283 544
intro 545
mp 153 527 546
intro 547
dne 548
mp 104 283 549
intro 550
subst 528 1 0 283 543
subst 435 0 1 552 283
intro 553
spec 204 1 283
subst 209 5 0 283 283
mp 203 555 556
mp 152 554 557
mp 104 283 558
intro 559
mp 505 551 560
intro 561
dne 562
intro 563
intro 564
gen 565
gen 566
mp 213 503 567
intro 568
spec 49 1 283
* 0 5
= 1 571
refl 48
law 573
subst 572 48 5 283 574
subst 435 48 0 570 575
mp 504 283 576
intro 577
gen 578
mp 202 283 579
intro 580
dne 581
intro 582
gen 583
mp 205 569 584
intro 585
+ 135 1
= 587 17
imp 588 89
all 589
imp 590 89
= 113 135
imp 592 89
all 593
imp 594 89
= 128 133
imp 596 89
all 597
imp 598 89
= 134 5
imp 600 89
all 601
imp 602 89
= 128 5
imp 604 89
all 605
imp 606 89
imp 603 607
imp 599 608
+ 222 1
= 610 17
imp 611 89
all 612
imp 613 89
= 610 5
imp 615 89
all 616
imp 617 89
imp 108 618
imp 614 619
all 620
spec 125 17 283
spec 621 70 622
spec 609 5 623
* 127 5
= 128 625
imp 626 89
all 627
imp 628 89
imp 184 629
spec 190 17 283
spec 630 1 631
= 0 1
imp 633 89
imp 634 184
imp 102 635
spec 170 0 283
spec 636 1 637
spec 102 1 283
mp 102 638 639
refl 0
law 641
subst 152 0 1 283 642
mp 152 283 643
intro 644
mp 634 640 645
mp 184 632 646
mp 595 624 647
= 135 1
imp 649 603
spec 110 70 283
spec 650 5 651
mp 192 652 283
mp 591 648 653
intro 654
* 17 0
mul0 17
law 657
= 135 275
refl 70
law 660
subst 659 1 0 283 661
subst 649 656 0 658 662
= 1 135
subst 664 70 5 283 661
subst 435 70 0 663 665
mp 504 283 666
intro 667
mp 153 655 668
mp 117 283 669
intro 670
gen 671
mp 194 283 672
intro 673
dne 674
intro 675
intro 676
gen 677
gen 678
mp 199 586 679
intro 680
* 17 51
+ 682 1
= 683 69
imp 684 89
all 685
imp 686 89
= 25 682
imp 688 89
all 689
imp 690 89
* 112 51
= 113 692
imp 693 89
all 694
imp 695 89
+ 692 1
= 697 5
imp 698 89
all 699
imp 700 89
imp 701 121
imp 696 702
= 128 17
imp 704 89
all 705
imp 706 89
imp 108 607
imp 707 708
all 709
* 5 51
spec 125 5 283
spec 710 711 712
spec 703 59 713
= 5 711
imp 435 121
spec 110 5 283
spec 716 711 717
= 1 682
spec 53 5 283
refl 711
law 721
subst 719 711 5 720 722
mp 715 718 723
mp 691 714 724
= 25 17
imp 726 89
all 727
imp 728 89
= 113 112
imp 730 89
all 731
imp 732 89
= 697 135
imp 734 89
all 735
imp 736 89
imp 184 737
imp 733 738
= 128 127
imp 740 89
all 741
imp 742 89
= 134 625
imp 744 89
all 745
imp 746 89
imp 108 747
imp 743 748
all 749
= 610 112
imp 751 89
all 752
imp 753 89
* 222 17
+ 755 1
= 756 135
imp 757 89
all 758
imp 759 89
imp 108 760
imp 754 761
all 762
all 763
spec 144 5 283
spec 764 5 765
spec 750 51 766
spec 739 1 767
spec 97 5 283
mp 729 768 769
mp 184 770 283
mp 687 725 771
intro 772
gen 773
gen 774
mp 191 681 775
intro 776
= 163 17
imp 778 89
all 779
imp 780 89
spec 150 5 283
s 112
+ 783 1
= 784 17
imp 785 89
all 786
imp 787 89
= 784 5
imp 789 89
all 790
imp 791 89
imp 108 792
imp 788 793
s 127
+ 795 1
= 796 17
imp 797 89
all 798
imp 799 89
= 796 5
imp 801 89
all 802
imp 803 89
imp 108 804
imp 800 805
all 806
spec 125 6 283
spec 807 1 808
spec 794 5 809
imp 435 89
imp 811 792
imp 121 812
spec 170 5 283
spec 813 1 814
mp 108 815 283
mp 161 816 283
mp 167 810 817
mp 175 818 283
mp 781 782 819
intro 820
dne 821
intro 822
intro 823
gen 824
gen 825
mp 179 777 826
intro 827
spec 159 1 283
mp 153 829 283
= 796 112
imp 831 89
all 832
imp 833 89
spec 832 1 283
+ 795 5
= 836 1
+ 112 5
= 1 112
+ 127 17
= 1 840
refl 838
law 842
subst 841 838 17 283 843
refl 17
law 845
subst 839 17 838 844 846
= 836 128
subst 280 5 154 283 530
+ 1 112
+ 51 850
+ 112 154
+ 127 6
= 1 853
= 853 1
+ 112 180
+ 51 5
+ 127 857
= 858 1
+ 51 113
+ 127 5
+ 51 861
= 862 180
+ 1 127
= 128 864
spec 15 112 283
spec 865 1 866
refl 860
law 868
subst 863 113 850 867 869
+ 127 180
+ 51 128
= 871 872
+ 222 8
+ 5 610
= 874 875
all 876
spec 34 112 283
spec 877 51 878
spec 873 1 879
subst 859 860 851 870 880
= 853 128
= 6 1
+ 1 51
spec 15 1 283
spec 14 51 885
+ 5 51
= 1 887
= 887 1
+ 1 0
s 890
+ 5 0
s 892
= 893 154
add0 1
law 895
refl 891
law 897
subst 894 890 1 896 898
addS 1 0
law 900
subst 889 891 154 899 901
refl 884
law 903
subst 888 884 154 902 904
subst 883 884 180 886 905
refl 852
law 907
subst 882 154 180 906 908
subst 855 856 851 881 909
subst 854 852 851 910 908
+ 51 112
+ 912 1
+ 51 127
+ 914 5
= 915 1
+ 914 1
= 917 872
+ 857 1
+ 51 8
= 919 920
all 921
spec 23 51 283
spec 922 112 923
spec 918 1 924
subst 916 860 851 870 925
= 836 13
= 795 1
+ 112 51
spec 865 51 866
+ 127 51
= 1 931
= 931 1
+ 112 0
s 934
+ 127 0
s 936
= 937 154
add0 112
law 939
refl 935
law 941
subst 938 934 112 940 942
addS 112 0
law 944
subst 933 935 783 943 945
refl 929
law 947
subst 932 929 783 946 948
subst 928 929 912 930 949
refl 784
law 951
subst 927 783 912 950 952
subst 837 913 851 926 953
subst 837 851 852 911 954
subst 848 154 5 849 955
subst 837 838 17 847 956
mp 785 835 957
intro 958
mp 834 283 959
intro 960
gen 961
mp 157 830 962
intro 963
dne 964
mp 788 283 965
intro 966
= 112 1
= 112 113
= 1 934
+ 17 0
add0 17
law 972
refl 971
law 974
subst 970 971 17 973 975
subst 969 0 1 552 976
subst 968 25 5 283 977
mp 37 283 978
intro 979
dne 980
mp 788 283 981
intro 982
mp 153 967 983
intro 984
dne 985
mp 788 283 986
intro 987
gen 988
mp 107 283 989
intro 990
dne 991
intro 992
intro 993
gen 994
gen 995
mp 171 828 996
intro 997
= 154 0
imp 999 89
= 6 154
imp 1001 89
all 1002
imp 1003 89
imp 1000 1004
imp 159 1005
all 1006
= 0 0
imp 1008 89
= 0 154
imp 1010 89
all 1011
imp 1012 89
imp 1009 1013
ind 159
mp 1008 283 642
intro 1016
dne 1017
intro 1018
mp 1014 1015 1019
= 154 154
spec 1002 1 283
refl 154
law 1023
mp 1021 1022 1024
intro 1025
intro 1026
intro 1027
gen 1028
mp 1007 1020 1029
mp 160 998 1030
intro 1031
nz 1
law 1033
+ 5 154
= 1035 892
+ 1 6
= 1037 890
= 6 0
imp 1038 1039
+ 1 162
= 1041 13
= 162 5
imp 1042 1043
all 1044
spec 46 154 283
spec 1045 0 1046
spec 1040 5 1047
+ 17 6
= 1049 1
+ 162 5
= 1051 1
= 1 971
add0 5
law 1054
refl 892
law 1056
subst 1053 892 5 1055 1057
subst 1052 5 892 1058 283
+ 51 13
= 1 1051
+ 51 17
+ 1062 5
= 1063 1
+ 51 18
= 1065 180
= 25 42
spec 15 5 283
spec 1067 1 1068
refl 920
law 1070
subst 1066 8 13 1069 1071
+ 1062 1
+ 51 25
= 1073 1074
spec 922 5 923
spec 1075 1 1076
subst 1064 920 1060 1072 1077
= 1051 13
= 162 1
spec 1067 51 1068
+ 17 51
= 1 1082
= 1082 1
s 971
= 1085 154
refl 893
law 1087
subst 1086 892 5 1055 1088
addS 5 0
law 1090
subst 1084 893 6 1089 1091
refl 887
law 1093
subst 1083 887 6 1092 1094
subst 1080 887 857 1081 1095
refl 7
law 1097
subst 1079 6 857 1096 1098
subst 1052 919 1060 1078 1099
subst 1061 7 1060 1100 1098
+ 5 180
+ 17 857
= 1103 1
+ 17 180
= 1105 1074
+ 112 8
+ 5 113
= 1107 1108
all 1109
spec 34 5 283
spec 1110 51 1111
spec 1106 1 1112
subst 1104 920 1060 1072 1113
= 1049 25
refl 1035
law 1116
subst 1115 154 180 906 1117
subst 1050 1102 1060 1114 1118
subst 1050 1060 7 1101 1119
subst 1050 7 892 1059 1120
mp 1036 1048 1121
mp 999 1034 1122
mp 89 283 1123
intro 1124
gen 1125
mp 148 283 1126
intro 1127
dne 1128
intro 1129
gen 1130
mp 151 1032 1131
intro 1132
* 222 112
+ 1134 1
= 1135 133
imp 1136 89
all 1137
imp 1138 89
* 325 127
+ 1140 1
= 1141 1134
imp 1142 89
all 1143
imp 1144 89
* 5 112
+ 1146 385
+ 1134 1147
= 1148 133
spec 1143 1147 283
* 17 127
+ 1151 64
+ 1140 1152
* 1 112
= 1153 1154
+ 222 5
= 1 222
+ 325 17
= 1 1158
refl 1156
law 1160
subst 1159 1156 127 283 1161
refl 127
law 1163
subst 1157 127 1156 1162 1164
* 1158 5
+ 1151 1166
+ 1140 1167
* 1158 1
= 1168 1169
= 1 861
refl 113
law 1172
subst 1171 113 17 283 1173
subst 839 17 113 1174 846
= 1168 1
* 1 222
* 112 222
+ 1146 1178
+ 1177 1179
+ 64 1180
* 1156 113
* 1158 861
= 1 1183
= 1183 1
+ 5 222
* 1186 850
+ 17 325
+ 5 127
* 1188 1189
= 1190 1
+ 64 1146
+ 1177 1178
+ 1192 1193
* 5 17
+ 1195 1151
* 5 325
* 127 325
+ 1197 1198
+ 1196 1199
= 1200 1
+ 1146 1193
+ 64 1202
+ 1151 1199
+ 1195 1204
+ 1195 1
= 1205 1206
+ 1197 1
+ 1151 1208
+ 1151 1
+ 1197 1210
= 1209 1211
+ 1178 8
+ 1178 1
+ 5 1214
= 1213 1215
all 1216
spec 34 1146 283
spec 1217 1177 1218
spec 1212 1178 1219
refl 1203
law 1221
subst 1207 1202 1180 1220 1222
+ 1196 1
+ 1195 1210
= 1224 1225
* 17 112
+ 1227 5
+ 1228 1
+ 1227 8
= 1229 1230
all 1231
spec 23 64 283
spec 1232 1146 1233
spec 1226 1193 1234
subst 1201 1203 1181 1223 1235
* 5 850
* 222 850
+ 1237 1238
* 17 1189
* 325 1189
+ 1240 1241
= 1242 1
+ 1192 1238
+ 1196 1241
= 1245 1224
= 1241 1
* 222 1
+ 1248 1134
* 325 5
+ 1250 1140
= 1251 1
+ 1177 1134
+ 1197 1140
= 1254 1208
* 325 1
* 1 325
= 1256 1257
spec 66 222 283
spec 1258 112 1259
refl 1253
law 1261
subst 1255 1134 1178 1260 1262
+ 1 1140
= 1251 1264
spec 1258 1 1259
refl 1249
law 1267
subst 1265 1248 1177 1266 1268
subst 1252 1253 1193 1263 1269
* 325 8
+ 1250 1256
= 1271 1272
* 355 8
* 355 5
* 355 1
+ 1275 1276
= 1274 1277
all 1278
spec 74 222 283
spec 1279 1 1280
spec 1273 112 1281
subst 1247 1249 1193 1270 1282
refl 1244
law 1284
subst 1246 1238 1193 1283 1285
+ 1 1241
= 1242 1287
= 1240 1
+ 59 1146
+ 69 1151
+ 1 1151
= 1291 1292
* 1 17
= 70 1294
spec 66 5 283
spec 1295 1 1296
refl 1290
law 1298
subst 1293 59 64 1297 1299
* 112 8
+ 135 275
= 1301 1302
all 1303
spec 74 5 283
spec 1304 1 1305
spec 72 112 1306
subst 1289 1290 1192 1300 1307
refl 1239
law 1309
subst 1288 1237 1192 1308 1310
subst 1243 1244 1194 1286 1311
* 1188 1
+ 70 1256
= 1313 1314
* 838 1
+ 275 59
= 1316 1317
all 1318
spec 80 5 283
spec 1319 222 1320
spec 1315 850 1321
subst 1191 1239 1194 1312 1322
subst 1191 1194 1181 1236 1323
* 1186 113
* 1188 861
= 1326 1313
refl 1325
law 1328
subst 1327 113 850 867 1329
* 1 861
= 1183 1331
+ 325 1
+ 1 325
= 1333 1334
spec 15 222 283
spec 1335 5 1336
refl 1182
law 1338
subst 1332 1156 1186 1337 1339
subst 1185 1325 1187 1330 1340
subst 1185 1187 1181 1324 1341
subst 1184 1182 1181 1342 1339
+ 1177 1146
+ 64 1344
+ 1178 1345
+ 1197 1151
+ 1195 1347
+ 1198 1348
= 1349 1
+ 1178 1344
+ 64 1351
+ 1198 1347
+ 1195 1353
= 1354 1206
= 1353 1
+ 1178 1146
+ 1177 1357
+ 1198 1151
+ 1197 1359
= 1360 1208
+ 1198 1
+ 1 1198
= 1362 1363
spec 15 1178 283
spec 1364 1146 1365
refl 1358
law 1367
subst 1361 1357 1179 1366 1368
+ 1198 1208
+ 1197 1362
= 1370 1371
* 222 355
+ 1373 8
+ 1373 1
+ 5 1375
= 1374 1376
all 1377
spec 34 1178 283
spec 1378 1177 1379
spec 1372 1146 1380
subst 1356 1358 1180 1369 1381
refl 1352
law 1383
subst 1355 1351 1180 1382 1384
+ 1198 1206
+ 1195 1362
= 1386 1387
spec 1378 64 1379
spec 1388 1344 1389
subst 1350 1352 1181 1385 1390
* 1156 1
+ 1146 1392
+ 1178 1393
+ 1198 1167
= 1395 1362
= 1167 1
+ 64 1177
+ 1146 1398
+ 1195 1197
+ 1151 1400
= 1401 1
+ 1146 1177
+ 64 1403
+ 1151 1197
+ 1195 1405
= 1406 1206
= 1210 1292
spec 15 1146 283
spec 1408 1177 1409
refl 1404
law 1411
subst 1407 1403 1344 1410 1412
+ 1151 1206
= 1414 1225
spec 1217 64 1218
spec 1415 1177 1416
subst 1402 1404 1345 1413 1417
= 1167 1210
= 1166 1
* 1186 1
* 1188 5
= 1422 1
+ 59 1248
+ 69 1250
= 1425 1
+ 64 1248
+ 1195 1250
= 1428 1206
refl 1427
law 1430
subst 1429 1248 1177 1266 1431
+ 1 1250
= 1425 1433
refl 1424
law 1435
subst 1434 59 64 1297 1436
subst 1426 1427 1398 1432 1437
spec 1315 1 1321
subst 1423 1424 1398 1438 1439
= 1166 64
refl 1392
law 1442
subst 1441 1156 1186 1337 1443
subst 1420 1421 1398 1440 1444
refl 1393
law 1446
subst 1419 1392 1398 1445 1447
subst 1397 1399 1345 1418 1448
refl 1394
law 1450
subst 1396 1393 1345 1449 1451
+ 1 1167
= 1168 1453
+ 1134 1393
refl 1455
law 1456
subst 1454 1134 1178 1260 1457
subst 1176 1394 1346 1452 1458
subst 1176 1346 1181 1391 1459
subst 1176 1181 1182 1343 1460
subst 1170 113 17 1175 1461
subst 1155 1156 127 1165 1462
mp 1149 1150 1463
intro 1464
mp 1145 283 1465
intro 1466
gen 1467
mp 116 283 1468
intro 1469
dne 1470
mp 1139 283 1471
intro 1472
gen 1473
mp 131 283 1474
intro 1475
dne 1476
intro 1477
intro 1478
gen 1479
gen 1480
gen 1481
gen 1482
mp 145 1133 1483
intro 1484
+ 127 8
= 1486 17
spec 752 8 283
+ 222 18
= 1489 1
= 1489 13
= 1 127
+ 222 17
= 1 1493
refl 861
law 1495
subst 1494 861 112 283 1496
refl 112
law 1498
subst 1492 112 861 1497 1499
+ 1 1189
+ 861 1
+ 1493 5
= 1 1503
= 1503 1
+ 1189 1
+ 17 222
+ 1507 5
= 1508 1
+ 5 864
spec 1110 1 1111
spec 32 127 1511
+ 5 128
+ 17 1156
= 1514 25
+ 1 222
= 610 1516
spec 15 127 283
spec 1517 1 1518
refl 1513
law 1520
subst 1515 128 864 1519 1521
+ 1507 1
+ 17 610
= 1523 1524
+ 838 1
= 1526 1107
all 1527
spec 23 5 283
spec 1528 127 1529
spec 1525 1 1530
subst 1509 1513 1510 1522 1531
subst 1509 1510 1501 1512 1532
= 1503 13
spec 1517 5 1518
refl 1502
law 1536
subst 1534 861 1189 1535 1537
subst 1505 1506 1501 1533 1538
subst 1504 1502 1501 1539 1537
+ 127 13
+ 5 17
+ 222 1542
= 1543 1
+ 1 861
+ 5 1493
= 1546 8
refl 1545
law 1548
subst 1547 861 1189 1535 1549
+ 325 8
+ 5 1333
= 1551 1552
all 1553
spec 34 127 283
spec 1554 1 1555
spec 876 5 1556
subst 1544 1545 1501 1550 1557
= 1489 610
refl 1486
law 1560
subst 1559 8 13 1069 1561
subst 1490 1541 1501 1558 1562
subst 1490 1501 1502 1540 1563
subst 1491 861 112 1500 1564
subst 1490 113 17 1175 1565
mp 1487 1488 1566
intro 1567
mp 754 283 1568
intro 1569
gen 1570
mp 116 283 1571
intro 1572
dne 1573
mp 707 283 1574
intro 1575
gen 1576
mp 116 283 1577
intro 1578
dne 1579
intro 1580
intro 1581
gen 1582
gen 1583
gen 1584
mp 126 1485 1585
intro 1586
= 892 1
spec 106 0 283
= 971 1
subst 1590 5 1 283 1055
mp 1588 1589 1591
intro 1592
intro 1593
gen 1594
gen 1595
mp 111 1587 1596
intro 1597
spec 100 1 283
spec 3 1 283
mp 3 1599 1600
intro 1601
gen 1602
mp 103 1598 1603
intro 1604
= 890 1
spec 95 0 283
mp 1606 1607 896
intro 1608
gen 1609
mp 98 1605 1610
intro 1611
spec 90 51 283
spec 53 1 283
mp 53 1613 1614
intro 1615
gen 1616
mp 93 1612 1617
intro 1618
* 69 154
* 5 154
* 17 1621
= 1620 1622
imp 84 1623
all 1624
* 59 0
* 1 0
* 5 1627
= 1626 1628
ind 84
* 69 0
= 1631 1
* 5 0
= 656 70
= 1 1633
mul0 1
law 1636
refl 1627
law 1638
subst 1635 1627 0 1637 1639
refl 1633
law 1641
subst 1634 0 1627 1640 1642
= 1 656
mul0 5
law 1645
subst 1644 1633 0 1646 1642
subst 633 1633 1628 1643 1647
mul0 59
law 1649
subst 1632 0 1628 1648 1650
mp 1629 1630 1651
* 112 17
* 1653 6
= 1654 1
+ 82 69
* 1653 5
+ 1657 1653
= 1658 1
+ 83 69
* 112 69
+ 1661 1653
= 1662 1
+ 59 5
* 17 1664
+ 69 17
* 112 1666
= 1667 275
* 17 6
= 1 1669
mulS 5 1
law 1671
refl 1621
law 1673
subst 1670 1621 1664 1672 1674
refl 1665
law 1676
subst 1668 1664 1621 1675 1677
= 1 1667
+ 69 1
* 112 1680
+ 1661 275
= 1681 1682
* 127 8
+ 625 385
= 1684 1685
all 1686
spec 74 17 283
spec 1687 59 1688
spec 1683 5 1689
subst 1679 1665 1660 1690 1677
subst 1663 1665 1622 1678 1691
+ 1 1653
= 1658 1693
refl 1656
law 1695
subst 1694 82 83 283 1696
subst 1659 1660 1622 1692 1697
mulS 69 1
law 1699
subst 1655 1656 1622 1698 1700
intro 1701
gen 1702
mp 1625 1652 1703
gen 1704
gen 1705
mp 87 1619 1706
intro 1707
+ 112 17
* 1709 5
= 1710 1
* 1 18
* 5 1709
= 1713 1
+ 1294 64
+ 1146 1195
= 1716 1
+ 70 64
+ 135 1195
= 1719 587
spec 66 1 283
spec 65 5 1721
refl 1718
law 1723
subst 1720 64 59 1722 1724
+ 1 1195
= 1716 1726
spec 65 17 1721
refl 1715
law 1729
subst 1727 1294 70 1728 1730
subst 1717 1718 77 1725 1731
* 5 113
+ 1146 59
= 1733 1734
spec 74 1 283
spec 73 17 1736
spec 1735 5 1737
subst 1714 1715 77 1732 1738
* 1709 1
* 1 1709
= 1740 1741
spec 66 18 283
spec 1742 1 1743
subst 1711 1712 77 1739 1744
gen 1745
gen 1746
gen 1747
mp 81 1708 1748
intro 1749
* 17 1035
* 17 154
+ 69 1752
= 1751 1753
imp 72 1754
all 1755
* 5 890
+ 59 1633
= 1757 1758
ind 72
* 17 892
= 1761 1
= 69 1
+ 59 0
+ 69 0
= 1765 1680
refl 1764
law 1767
subst 1766 0 1633 1647 1768
= 1 1765
add0 59
law 1771
subst 1770 1764 59 1772 1768
subst 1763 1764 1758 1769 1773
= 1761 70
refl 1757
law 1776
subst 1775 890 1 896 1777
subst 1762 59 1758 1774 1778
mp 1759 1760 1779
* 112 1049
= 1781 1
* 17 9
s 18
* 112 1784
= 1785 1
+ 68 17
* 112 18
+ 1788 112
= 1789 1
+ 71 17
+ 1653 135
+ 1792 112
= 1793 1
+ 70 17
+ 69 1795
+ 135 112
+ 1653 1797
+ 1653 1
= 1798 1799
* 112 6
= 1 1801
mulS 17 1
law 1803
refl 1752
law 1805
subst 1802 1752 1795 1804 1806
refl 1796
law 1808
subst 1800 1795 1752 1807 1809
+ 1792 1
+ 1653 587
= 1811 1812
* 127 112
+ 1814 5
+ 1815 1
+ 1814 8
= 1816 1817
all 1818
spec 23 69 283
spec 1819 70 1820
spec 1813 17 1821
subst 1794 1796 1753 1810 1822
= 1789 850
refl 1787
law 1825
subst 1824 68 71 283 1826
subst 1790 1791 1753 1823 1827
mulS 17 8
law 1829
subst 1786 1787 1753 1828 1830
= 1781 275
addS 5 1
law 1833
refl 1751
law 1835
subst 1832 1035 9 1834 1836
subst 1782 1783 1753 1831 1837
intro 1838
gen 1839
mp 1756 1780 1840
gen 1841
gen 1842
mp 75 1750 1843
intro 1844
* 154 5
= 1621 1846
imp 65 1847
all 1848
= 1627 48
ind 65
= 1633 1
subst 572 48 0 570 574
subst 1852 0 48 1853 1637
mp 1850 1851 1854
= 1669 1
= 1666 1
+ 64 5
* 6 17
= 1 1859
spec 62 1 283
spec 61 5 1861
refl 1846
law 1863
subst 1860 1846 1858 1862 1864
= 1666 42
refl 1664
law 1867
subst 1866 59 64 283 1868
subst 1857 1858 1846 1865 1869
subst 1856 1664 1846 1870 1672
intro 1871
gen 1872
mp 1849 1855 1873
gen 1874
mp 67 1845 1875
intro 1876
* 6 154
+ 1621 154
= 1878 1879
imp 61 1880
all 1881
* 154 0
+ 1627 0
= 1883 1884
ind 61
* 6 0
= 1887 1
+ 1633 0
= 1 1889
add0 1627
law 1891
refl 1884
law 1893
subst 1890 1884 1627 1892 1894
subst 633 1627 1884 1895 1640
mul0 154
law 1897
subst 1888 0 1884 1896 1898
mp 1885 1886 1899
* 162 6
= 1901 1
+ 58 6
* 162 5
+ 1904 162
= 1905 1
+ 60 6
+ 69 5
+ 1908 162
= 1909 1
+ 60 5
s 1911
+ 1908 17
s 1913
= 1914 1
+ 1664 1
s 1916
+ 1666 5
s 1918
= 1919 1
+ 1664 154
+ 1666 6
= 1922 1037
refl 1921
law 1924
subst 1923 1664 1621 1675 1925
= 1 1922
addS 1664 1
law 1928
subst 1927 1921 1917 1929 1925
subst 1920 1921 1879 1926 1930
= 1914 154
+ 1908 1
+ 1680 5
= 1933 1934
+ 1653 5
+ 1936 1
+ 1799 5
= 1937 1938
all 1939
spec 29 59 283
spec 1940 1 1941
spec 1935 5 1942
refl 1912
law 1944
subst 1932 1911 1916 1943 1945
subst 1915 1917 1879 1931 1946
addS 60 5
law 1948
subst 1910 1912 1879 1947 1949
= 1905 1041
refl 1903
law 1952
subst 1951 58 60 283 1953
subst 1906 1907 1879 1950 1954
mulS 6 1
law 1956
subst 1902 1903 1879 1955 1957
intro 1958
gen 1959
mp 1882 1900 1960
gen 1961
mp 63 1877 1962
intro 1963
* 51 154
= 1965 154
imp 56 1966
all 1967
* 51 0
= 1969 0
ind 56
mul0 51
law 1972
mp 1970 1971 1973
* 51 6
= 1975 1
+ 55 51
* 51 5
+ 1978 51
= 1979 1
+ 55 0
s 1981
+ 1978 0
s 1983
= 1984 1
s 55
s 1978
= 1987 154
refl 1986
law 1989
subst 1988 55 1 283 1990
= 1984 154
add0 55
law 1993
refl 1982
law 1995
subst 1992 1981 55 1994 1996
subst 1985 1986 154 1991 1997
addS 55 0
law 1999
subst 1980 1982 154 1998 2000
mulS 51 1
law 2002
subst 1976 1977 154 2001 2003
intro 2004
gen 2005
mp 1968 1974 2006
mp 57 1964 2007
intro 2008
= 711 1
+ 1627 1
+ 1633 5
= 2012 1
= 2012 13
refl 2011
law 2015
subst 2014 1627 0 1637 2016
subst 2013 2 1 1600 2017
mulS 1 0
law 2019
subst 2010 2011 1 2018 2020
gen 2021
mp 54 2009 2022
intro 2023
* 0 154
= 2025 0
imp 49 2026
all 2027
* 0 0
= 2029 0
ind 49
mul0 0
law 2032
mp 2030 2031 2033
* 0 6
= 2035 1
+ 48 0
+ 571 0
= 2038 1
add0 48
law 2040
subst 2039 48 0 283 2041
mulS 0 1
law 2043
subst 2036 2037 0 2042 2044
intro 2045
gen 2046
mp 2028 2034 2047
mp 50 2024 2048
intro 2049
= 113 25
= 112 17
imp 2051 2052
= 128 8
= 127 5
imp 2054 2055
all 2056
spec 40 17 283
spec 2057 5 2058
spec 2053 1 2059
= 838 1
+ 5 112
= 2062 1
spec 14 5 885
subst 2063 13 8 2064 283
= 113 850
spec 15 17 283
spec 2066 1 2067
subst 2061 42 8 2065 2068
mp 36 2060 2069
intro 2070
gen 2071
gen 2072
gen 2073
mp 47 2050 2074
intro 2075
+ 17 154
= 2077 1035
imp 2078 37
imp 38 2079
all 2080
= 892 890
imp 2082 104
ind 38
subst 1590 890 1 896 283
subst 435 892 1 2085 1058
intro 2086
mp 2083 2084 2087
s 25
= 2089 9
inj 25 8
law 2091
s 838
= 2093 1
+ 112 6
= 2095 1
subst 2096 1035 9 1834 283
= 1 2095
addS 17 1
law 2099
refl 2077
law 2101
subst 2098 2077 2089 2100 2102
subst 2094 2077 9 2097 2103
mp 2090 2092 2104
mp 36 283 2105
intro 2106
intro 2107
gen 2108
mp 2081 2088 2109
gen 2110
gen 2111
mp 41 2076 2112
intro 2113
+ 112 18
= 2115 1
+ 1709 5
= 2117 1
+ 1542 1
+ 17 112
+ 2120 1
+ 17 113
= 2121 2122
spec 1528 17 1529
spec 2123 1 2124
= 2117 13
spec 2066 5 2067
refl 19
law 2128
subst 2126 18 1542 2127 2129
subst 2118 2119 31 2125 2130
= 1 2117
+ 1709 1
+ 112 25
= 2133 2134
= 1502 1486
all 2136
spec 23 17 283
spec 2137 5 2138
spec 2135 1 2139
subst 2132 19 20 2140 2129
subst 2116 19 31 2131 2141
gen 2142
gen 2143
gen 2144
mp 35 2114 2145
intro 2146
+ 17 13
+ 838 17
= 1 2149
spec 2137 1 2138
spec 1527 5 2151
refl 26
law 2153
subst 2150 26 2148 2152 2154
= 2115 113
refl 20
law 2157
subst 2156 8 13 1069 2158
subst 2116 2148 26 2155 2159
subst 2118 20 26 2160 2140
gen 2161
gen 2162
gen 2163
mp 30 2147 2164
intro 2165
+ 18 154
+ 17 1035
= 2167 2168
imp 21 2169
all 2170
+ 8 0
+ 5 890
= 2172 2173
ind 21
+ 18 0
= 2176 1
= 18 25
= 1 892
refl 890
law 2180
subst 2179 890 1 896 2181
refl 8
law 2183
subst 2178 1 890 2182 2184
add0 8
law 2186
subst 2177 8 2173 2185 2187
mp 2174 2175 2188
+ 1709 6
= 2190 1
s 19
s 2117
= 2193 1
s 20
s 2115
= 2196 1
+ 17 9
+ 112 1784
= 2199 113
= 1 1049
subst 2201 1035 9 1834 1117
refl 2198
law 2203
subst 2200 9 1035 2202 2204
= 1 2199
addS 17 8
law 2207
subst 2206 2198 2195 2208 2204
subst 2197 2198 2168 2205 2209
= 2193 154
refl 2192
law 2212
subst 2211 19 20 283 2213
subst 2194 2195 2168 2210 2214
addS 18 1
law 2216
subst 2191 2192 2168 2215 2217
intro 2218
gen 2219
mp 2171 2189 2220
gen 2221
gen 2222
mp 24 2166 2223
intro 2224
+ 154 5
= 1035 2226
imp 14 2227
all 2228
= 890 2
ind 14
+ 0 5
= 1 2232
refl 2
law 2234
subst 2233 2 1 1600 2235
subst 1588 1 2 2236 896
mp 2230 2231 2237
= 1784 1
s 13
+ 6 17
= 1 2241
spec 11 1 283
spec 10 5 2243
refl 2226
law 2245
subst 2242 2226 2240 2244 2246
= 1784 154
refl 9
law 2249
subst 2248 8 13 283 2250
subst 2239 2240 2226 2247 2251
subst 1050 9 2226 2252 1834
intro 2253
gen 2254
mp 2229 2238 2255
gen 2256
mp 16 2225 2257
intro 2258
+ 6 154
s 1035
= 2260 2261
imp 10 2262
all 2263
+ 154 0
= 2265 891
ind 10
+ 6 0
= 2268 1
subst 1001 1 890 2182 1024
add0 154
law 2271
subst 2269 154 891 2270 2272
mp 2266 2267 2273
+ 162 6
= 2275 1
s 7
s 1051
= 2278 1
s 9
s 1784
= 2281 154
refl 2280
law 2283
subst 2282 9 1035 2202 2284
= 2278 154
refl 2277
law 2287
subst 2286 7 9 283 2288
subst 2279 2280 2261 2285 2289
addS 6 1
law 2291
subst 2276 2277 2261 2290 2292
intro 2293
gen 2294
mp 2264 2274 2295
gen 2296
mp 12 2259 2297
intro 2298
+ 0 154
= 2300 154
imp 3 2301
all 2302
+ 0 0
= 2304 0
ind 3
add0 0
law 2307
mp 2305 2306 2308
+ 0 6
= 2310 1
s 2
s 2232
= 2313 154
refl 2312
law 2315
subst 2314 2 1 283 2316
addS 0 1
law 2318
subst 2311 2312 154 2317 2319
intro 2320
gen 2321
mp 2303 2309 2322
mp 4 2299 2323"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 8
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 8 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False)))) → False)) → False) → False)) → False) → ((((n2 = n0) → ((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False)) → ((((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → (n2 = n0)) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, ((n2 * n3) = n0)) ∧ ((∃ n3 : Nat, ((n2 * n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (∃ n4 : Nat, ((n3 * n4) = n2))))))) → (((n2 = n0) → (∃ n3 : Nat, ((n0 * n3) = n1))) ∧ ((∃ n3 : Nat, ((n0 * n3) = n1)) → (n2 = n0))))))) :=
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
