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
  peanis_table% "v n2
s 0
v n0
* 1 2
v n1
s 4
= 3 5
bot
imp 6 7
all 8
imp 9 7
* 5 2
= 11 1
imp 12 7
all 13
imp 14 7
s 2
= 5 16
imp 15 17
imp 10 18
all 19
all 20"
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
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 5 1
= 25 5
imp 100 89
all 101
imp 102 89
imp 99 103
all 104
all 105
v n3
+ 107 1
= 108 17
imp 109 89
all 110
imp 111 89
= 108 5
imp 113 89
all 114
imp 115 89
imp 103 116
imp 112 117
all 118
all 119
all 120
v n4
+ 122 1
= 123 107
imp 124 89
all 125
imp 126 89
* 122 17
+ 128 1
* 107 5
= 129 130
imp 131 89
all 132
imp 133 89
imp 103 134
imp 127 135
all 136
all 137
all 138
all 139
= 7 5
imp 141 89
all 142
imp 143 89
imp 144 89
all 145
= 1 0
imp 147 89
s 1
= 5 149
imp 150 89
all 151
imp 152 89
imp 148 153
all 154
imp 99 89
s 17
+ 157 1
= 158 5
imp 159 89
all 160
imp 161 89
imp 156 162
imp 103 163
all 164
all 165
= 8 17
imp 167 89
all 168
imp 169 89
imp 170 99
imp 103 171
all 172
all 173
+ 51 1
= 175 5
imp 176 89
all 177
imp 178 89
= 25 69
imp 180 89
all 181
imp 182 89
imp 179 183
all 184
all 185
= 70 5
imp 187 89
all 188
imp 189 89
imp 148 103
imp 190 191
all 192
all 193
= 48 5
imp 195 89
all 196
imp 197 89
imp 198 147
all 199
= 59 17
imp 201 89
all 202
imp 203 89
imp 204 99
imp 190 205
all 206
all 207
= 58 157
imp 209 89
all 210
imp 211 89
* 157 1
= 213 6
imp 214 89
all 215
imp 216 89
s 107
* 218 1
= 219 5
imp 220 89
all 221
imp 222 89
= 59 218
imp 224 89
all 225
imp 226 89
= 157 1
imp 227 228
imp 223 229
hyp
spec 207 6 231
spec 230 149 232
mp 217 233 231
mp 212 234 231
intro 235
intro 236
gen 237
gen 238
intro 239
= 5 0
imp 241 89
= 8 107
imp 243 89
all 244
imp 245 89
= 17 1
imp 246 247
imp 116 248
spec 173 5 231
spec 249 1 250
* 107 1
= 252 5
imp 253 89
all 254
imp 255 89
imp 148 116
imp 256 257
spec 193 5 231
spec 258 1 259
mp 190 260 231
mp 148 261 231
mp 103 251 262
spec 193 1 231
spec 192 5 264
mp 204 265 231
mp 242 266 231
mp 170 263 267
mp 99 231 268
intro 269
= 1 5
= 1 17
refl 5
law 273
subst 272 5 0 231 274
subst 99 0 5 275 231
intro 276
= 48 17
imp 278 89
all 279
imp 280 89
spec 199 5 231
= 59 107
imp 283 89
all 284
imp 285 89
subst 286 1 0 231 231
mp 281 282 287
mp 241 277 288
refl 1
law 290
subst 271 1 5 289 291
mp 99 231 292
intro 293
mp 148 270 294
intro 295
dne 296
mp 99 231 297
intro 298
subst 271 1 0 231 291
subst 247 0 1 300 231
intro 301
spec 199 1 231
subst 204 5 0 231 231
mp 198 303 304
mp 147 302 305
mp 99 231 306
intro 307
mp 242 299 308
intro 309
dne 310
intro 311
intro 312
gen 313
gen 314
mp 208 240 315
intro 316
spec 49 1 231
* 0 5
= 1 319
refl 48
law 321
subst 320 48 5 231 322
subst 247 48 0 318 323
mp 241 231 324
intro 325
gen 326
mp 197 231 327
intro 328
dne 329
intro 330
gen 331
mp 200 317 332
intro 333
+ 130 1
= 335 17
imp 336 89
all 337
imp 338 89
= 108 130
imp 340 89
all 341
imp 342 89
= 123 128
imp 344 89
all 345
imp 346 89
= 129 5
imp 348 89
all 349
imp 350 89
= 123 5
imp 352 89
all 353
imp 354 89
imp 351 355
imp 347 356
v n5
+ 358 1
= 359 17
imp 360 89
all 361
imp 362 89
= 359 5
imp 364 89
all 365
imp 366 89
imp 103 367
imp 363 368
all 369
spec 120 17 231
spec 370 70 371
spec 357 5 372
* 122 5
= 123 374
imp 375 89
all 376
imp 377 89
imp 179 378
spec 185 17 231
spec 379 1 380
= 0 1
imp 382 89
imp 383 179
imp 97 384
spec 165 0 231
spec 385 1 386
spec 97 1 231
mp 97 387 388
refl 0
law 390
subst 147 0 1 231 391
mp 147 231 392
intro 393
mp 383 389 394
mp 179 381 395
mp 343 373 396
= 130 1
imp 398 351
spec 105 70 231
spec 399 5 400
mp 187 401 231
mp 339 397 402
intro 403
* 17 0
mul0 17
law 406
= 130 252
refl 70
law 409
subst 408 1 0 231 410
subst 398 405 0 407 411
= 1 130
subst 413 70 5 231 410
subst 247 70 0 412 414
mp 241 231 415
intro 416
mp 148 404 417
mp 112 231 418
intro 419
gen 420
mp 189 231 421
intro 422
dne 423
intro 424
intro 425
gen 426
gen 427
mp 194 334 428
intro 429
* 17 51
+ 431 1
= 432 69
imp 433 89
all 434
imp 435 89
= 25 431
imp 437 89
all 438
imp 439 89
* 107 51
= 108 441
imp 442 89
all 443
imp 444 89
+ 441 1
= 446 5
imp 447 89
all 448
imp 449 89
imp 450 116
imp 445 451
= 123 17
imp 453 89
all 454
imp 455 89
imp 103 355
imp 456 457
all 458
* 5 51
spec 120 5 231
spec 459 460 461
spec 452 59 462
= 5 460
imp 247 116
spec 105 5 231
spec 465 460 466
= 1 431
spec 53 5 231
refl 460
law 470
subst 468 460 5 469 471
mp 464 467 472
mp 440 463 473
= 25 17
imp 475 89
all 476
imp 477 89
= 108 107
imp 479 89
all 480
imp 481 89
= 446 130
imp 483 89
all 484
imp 485 89
imp 179 486
imp 482 487
= 123 122
imp 489 89
all 490
imp 491 89
= 129 374
imp 493 89
all 494
imp 495 89
imp 103 496
imp 492 497
all 498
= 359 107
imp 500 89
all 501
imp 502 89
* 358 17
+ 504 1
= 505 130
imp 506 89
all 507
imp 508 89
imp 103 509
imp 503 510
all 511
all 512
spec 139 5 231
spec 513 5 514
spec 499 51 515
spec 488 1 516
spec 92 5 231
mp 478 517 518
mp 179 519 231
mp 436 474 520
intro 521
gen 522
gen 523
mp 186 430 524
intro 525
= 158 17
imp 527 89
all 528
imp 529 89
spec 145 5 231
+ 218 1
= 532 17
imp 533 89
all 534
imp 535 89
= 532 5
imp 537 89
all 538
imp 539 89
imp 103 540
imp 536 541
s 122
+ 543 1
= 544 17
imp 545 89
all 546
imp 547 89
= 544 5
imp 549 89
all 550
imp 551 89
imp 103 552
imp 548 553
all 554
spec 120 6 231
spec 555 1 556
spec 542 5 557
imp 247 89
imp 559 540
imp 116 560
spec 165 5 231
spec 561 1 562
mp 103 563 231
mp 156 564 231
mp 162 558 565
mp 170 566 231
mp 530 531 567
intro 568
dne 569
intro 570
intro 571
gen 572
gen 573
mp 174 526 574
intro 575
spec 154 1 231
mp 148 577 231
= 544 107
imp 579 89
all 580
imp 581 89
spec 580 1 231
+ 543 5
= 584 1
+ 107 5
= 1 107
+ 122 17
= 1 588
refl 586
law 590
subst 589 586 17 231 591
refl 17
law 593
subst 587 17 586 592 594
= 584 123
subst 272 5 149 231 274
+ 1 107
+ 51 598
+ 107 149
+ 122 6
= 1 601
= 601 1
+ 107 175
+ 51 5
+ 122 605
= 606 1
+ 51 108
+ 122 5
+ 51 609
= 610 175
+ 1 122
= 123 612
spec 15 107 231
spec 613 1 614
refl 608
law 616
subst 611 108 598 615 617
+ 122 175
+ 51 123
= 619 620
+ 358 8
+ 5 359
= 622 623
all 624
spec 34 107 231
spec 625 51 626
spec 621 1 627
subst 607 608 599 618 628
= 601 123
= 6 1
+ 1 51
spec 15 1 231
spec 14 51 633
+ 5 51
= 1 635
= 635 1
+ 1 0
s 638
+ 5 0
s 640
= 641 149
add0 1
law 643
refl 639
law 645
subst 642 638 1 644 646
addS 1 0
law 648
subst 637 639 149 647 649
refl 632
law 651
subst 636 632 149 650 652
subst 631 632 175 634 653
refl 600
law 655
subst 630 149 175 654 656
subst 603 604 599 629 657
subst 602 600 599 658 656
+ 51 107
+ 660 1
+ 51 122
+ 662 5
= 663 1
+ 662 1
= 665 620
+ 605 1
+ 51 8
= 667 668
all 669
spec 23 51 231
spec 670 107 671
spec 666 1 672
subst 664 608 599 618 673
= 584 13
= 543 1
+ 107 51
spec 613 51 614
+ 122 51
= 1 679
= 679 1
+ 107 0
s 682
+ 122 0
s 684
= 685 149
add0 107
law 687
refl 683
law 689
subst 686 682 107 688 690
addS 107 0
law 692
subst 681 683 218 691 693
refl 677
law 695
subst 680 677 218 694 696
subst 676 677 660 678 697
refl 532
law 699
subst 675 218 660 698 700
subst 585 661 599 674 701
subst 585 599 600 659 702
subst 596 149 5 597 703
subst 585 586 17 595 704
mp 533 583 705
intro 706
mp 582 231 707
intro 708
gen 709
mp 152 578 710
intro 711
dne 712
mp 536 231 713
intro 714
= 107 1
= 107 108
= 1 682
+ 17 0
add0 17
law 720
refl 719
law 722
subst 718 719 17 721 723
subst 717 0 1 300 724
subst 716 25 5 231 725
mp 37 231 726
intro 727
dne 728
mp 536 231 729
intro 730
mp 148 715 731
intro 732
dne 733
mp 536 231 734
intro 735
gen 736
mp 102 231 737
intro 738
dne 739
intro 740
intro 741
gen 742
gen 743
mp 166 576 744
intro 745
= 149 0
imp 747 89
= 6 149
imp 749 89
all 750
imp 751 89
imp 748 752
imp 154 753
all 754
= 0 0
imp 756 89
= 0 149
imp 758 89
all 759
imp 760 89
imp 757 761
ind 154
mp 756 231 391
intro 764
dne 765
intro 766
mp 762 763 767
= 149 149
spec 750 1 231
refl 149
law 771
mp 769 770 772
intro 773
intro 774
intro 775
gen 776
mp 755 768 777
mp 155 746 778
intro 779
nz 1
law 781
+ 5 149
= 783 640
+ 1 6
= 785 638
= 6 0
imp 786 787
+ 1 157
= 789 13
= 157 5
imp 790 791
all 792
spec 46 149 231
spec 793 0 794
spec 788 5 795
+ 17 6
= 797 1
+ 157 5
= 799 1
= 1 719
add0 5
law 802
refl 640
law 804
subst 801 640 5 803 805
subst 800 5 640 806 231
+ 51 13
= 1 799
+ 51 17
+ 810 5
= 811 1
+ 51 18
= 813 175
= 25 42
spec 15 5 231
spec 815 1 816
refl 668
law 818
subst 814 8 13 817 819
+ 810 1
+ 51 25
= 821 822
spec 670 5 671
spec 823 1 824
subst 812 668 808 820 825
= 799 13
spec 815 51 816
+ 17 51
= 1 829
= 829 1
s 719
= 832 149
refl 641
law 834
subst 833 640 5 803 835
addS 5 0
law 837
subst 831 641 6 836 838
refl 635
law 840
subst 830 635 6 839 841
subst 228 635 605 828 842
refl 7
law 844
subst 827 6 605 843 845
subst 800 667 808 826 846
subst 809 7 808 847 845
+ 5 175
+ 17 605
= 850 1
+ 17 175
= 852 822
+ 107 8
+ 5 108
= 854 855
all 856
spec 34 5 231
spec 857 51 858
spec 853 1 859
subst 851 668 808 820 860
= 797 25
refl 783
law 863
subst 862 149 175 654 864
subst 798 849 808 861 865
subst 798 808 7 848 866
subst 798 7 640 807 867
mp 784 796 868
mp 747 782 869
mp 89 231 870
intro 871
gen 872
mp 143 231 873
intro 874
dne 875
intro 876
gen 877
mp 146 780 878
intro 879
* 358 107
+ 881 1
= 882 128
imp 883 89
all 884
imp 885 89
v n6
* 887 122
+ 888 1
= 889 881
imp 890 89
all 891
imp 892 89
* 5 107
* 122 1
+ 894 895
+ 881 896
= 897 128
spec 891 896 231
* 17 122
+ 900 64
+ 888 901
* 1 107
= 902 903
+ 358 5
= 1 358
+ 887 17
= 1 907
refl 905
law 909
subst 908 905 122 231 910
refl 122
law 912
subst 906 122 905 911 913
* 907 5
+ 900 915
+ 888 916
* 907 1
= 917 918
= 1 609
refl 108
law 921
subst 920 108 17 231 922
subst 587 17 108 923 594
= 917 1
* 1 358
* 107 358
+ 894 927
+ 926 928
+ 64 929
* 905 108
* 907 609
= 1 932
= 932 1
+ 5 358
* 935 598
+ 17 887
+ 5 122
* 937 938
= 939 1
+ 64 894
+ 926 927
+ 941 942
* 5 17
+ 944 900
* 5 887
* 122 887
+ 946 947
+ 945 948
= 949 1
+ 894 942
+ 64 951
+ 900 948
+ 944 953
+ 944 1
= 954 955
+ 946 1
+ 900 957
+ 900 1
+ 946 959
= 958 960
+ 927 8
+ 927 1
+ 5 963
= 962 964
all 965
spec 34 894 231
spec 966 926 967
spec 961 927 968
refl 952
law 970
subst 956 951 929 969 971
+ 945 1
+ 944 959
= 973 974
* 17 107
+ 976 5
+ 977 1
+ 976 8
= 978 979
all 980
spec 23 64 231
spec 981 894 982
spec 975 942 983
subst 950 952 930 972 984
* 5 598
* 358 598
+ 986 987
* 17 938
* 887 938
+ 989 990
= 991 1
+ 941 987
+ 945 990
= 994 973
= 990 1
* 358 1
+ 997 881
* 887 5
+ 999 888
= 1000 1
+ 926 881
+ 946 888
= 1003 957
* 887 1
* 1 887
= 1005 1006
spec 66 358 231
spec 1007 107 1008
refl 1002
law 1010
subst 1004 881 927 1009 1011
+ 1 888
= 1000 1013
spec 1007 1 1008
refl 998
law 1016
subst 1014 997 926 1015 1017
subst 1001 1002 942 1012 1018
* 887 8
+ 999 1005
= 1020 1021
v n7
* 1023 8
* 1023 5
* 1023 1
+ 1025 1026
= 1024 1027
all 1028
spec 74 358 231
spec 1029 1 1030
spec 1022 107 1031
subst 996 998 942 1019 1032
refl 993
law 1034
subst 995 987 942 1033 1035
+ 1 990
= 991 1037
= 989 1
+ 59 894
+ 69 900
+ 1 900
= 1041 1042
* 1 17
= 70 1044
spec 66 5 231
spec 1045 1 1046
refl 1040
law 1048
subst 1043 59 64 1047 1049
* 107 8
+ 130 252
= 1051 1052
all 1053
spec 74 5 231
spec 1054 1 1055
spec 72 107 1056
subst 1039 1040 941 1050 1057
refl 988
law 1059
subst 1038 986 941 1058 1060
subst 992 993 943 1036 1061
* 937 1
+ 70 1005
= 1063 1064
* 586 1
+ 252 59
= 1066 1067
all 1068
spec 80 5 231
spec 1069 358 1070
spec 1065 598 1071
subst 940 988 943 1062 1072
subst 940 943 930 985 1073
* 935 108
* 937 609
= 1076 1063
refl 1075
law 1078
subst 1077 108 598 615 1079
* 1 609
= 932 1081
+ 887 1
+ 1 887
= 1083 1084
spec 15 358 231
spec 1085 5 1086
refl 931
law 1088
subst 1082 905 935 1087 1089
subst 934 1075 936 1080 1090
subst 934 936 930 1074 1091
subst 933 931 930 1092 1089
+ 926 894
+ 64 1094
+ 927 1095
+ 946 900
+ 944 1097
+ 947 1098
= 1099 1
+ 927 1094
+ 64 1101
+ 947 1097
+ 944 1103
= 1104 955
= 1103 1
+ 927 894
+ 926 1107
+ 947 900
+ 946 1109
= 1110 957
+ 947 1
+ 1 947
= 1112 1113
spec 15 927 231
spec 1114 894 1115
refl 1108
law 1117
subst 1111 1107 928 1116 1118
+ 947 957
+ 946 1112
= 1120 1121
* 358 1023
+ 1123 8
+ 1123 1
+ 5 1125
= 1124 1126
all 1127
spec 34 927 231
spec 1128 926 1129
spec 1122 894 1130
subst 1106 1108 929 1119 1131
refl 1102
law 1133
subst 1105 1101 929 1132 1134
+ 947 955
+ 944 1112
= 1136 1137
spec 1128 64 1129
spec 1138 1094 1139
subst 1100 1102 930 1135 1140
* 905 1
+ 894 1142
+ 927 1143
+ 947 916
= 1145 1112
= 916 1
+ 64 926
+ 894 1148
+ 944 946
+ 900 1150
= 1151 1
+ 894 926
+ 64 1153
+ 900 946
+ 944 1155
= 1156 955
= 959 1042
spec 15 894 231
spec 1158 926 1159
refl 1154
law 1161
subst 1157 1153 1094 1160 1162
+ 900 955
= 1164 974
spec 966 64 967
spec 1165 926 1166
subst 1152 1154 1095 1163 1167
= 916 959
= 915 1
* 935 1
* 937 5
= 1172 1
+ 59 997
+ 69 999
= 1175 1
+ 64 997
+ 944 999
= 1178 955
refl 1177
law 1180
subst 1179 997 926 1015 1181
+ 1 999
= 1175 1183
refl 1174
law 1185
subst 1184 59 64 1047 1186
subst 1176 1177 1148 1182 1187
spec 1065 1 1071
subst 1173 1174 1148 1188 1189
= 915 64
refl 1142
law 1192
subst 1191 905 935 1087 1193
subst 1170 1171 1148 1190 1194
refl 1143
law 1196
subst 1169 1142 1148 1195 1197
subst 1147 1149 1095 1168 1198
refl 1144
law 1200
subst 1146 1143 1095 1199 1201
+ 1 916
= 917 1203
+ 881 1143
refl 1205
law 1206
subst 1204 881 927 1009 1207
subst 925 1144 1096 1202 1208
subst 925 1096 930 1141 1209
subst 925 930 931 1093 1210
subst 919 108 17 924 1211
subst 904 905 122 914 1212
mp 898 899 1213
intro 1214
mp 893 231 1215
intro 1216
gen 1217
mp 111 231 1218
intro 1219
dne 1220
mp 886 231 1221
intro 1222
gen 1223
mp 126 231 1224
intro 1225
dne 1226
intro 1227
intro 1228
gen 1229
gen 1230
gen 1231
gen 1232
mp 140 880 1233
intro 1234
+ 122 8
= 1236 17
spec 501 8 231
+ 358 18
= 1239 1
= 1239 13
= 1 122
+ 358 17
= 1 1243
refl 609
law 1245
subst 1244 609 107 231 1246
refl 107
law 1248
subst 1242 107 609 1247 1249
+ 1 938
+ 609 1
+ 1243 5
= 1 1253
= 1253 1
+ 938 1
+ 17 358
+ 1257 5
= 1258 1
+ 5 612
spec 857 1 858
spec 32 122 1261
+ 5 123
+ 17 905
= 1264 25
+ 1 358
= 359 1266
spec 15 122 231
spec 1267 1 1268
refl 1263
law 1270
subst 1265 123 612 1269 1271
+ 1257 1
+ 17 359
= 1273 1274
+ 586 1
= 1276 854
all 1277
spec 23 5 231
spec 1278 122 1279
spec 1275 1 1280
subst 1259 1263 1260 1272 1281
subst 1259 1260 1251 1262 1282
= 1253 13
spec 1267 5 1268
refl 1252
law 1286
subst 1284 609 938 1285 1287
subst 1255 1256 1251 1283 1288
subst 1254 1252 1251 1289 1287
+ 122 13
+ 5 17
+ 358 1292
= 1293 1
+ 1 609
+ 5 1243
= 1296 8
refl 1295
law 1298
subst 1297 609 938 1285 1299
+ 887 8
+ 5 1083
= 1301 1302
all 1303
spec 34 122 231
spec 1304 1 1305
spec 624 5 1306
subst 1294 1295 1251 1300 1307
= 1239 359
refl 1236
law 1310
subst 1309 8 13 817 1311
subst 1240 1291 1251 1308 1312
subst 1240 1251 1252 1290 1313
subst 1241 609 107 1250 1314
subst 1240 108 17 924 1315
mp 1237 1238 1316
intro 1317
mp 503 231 1318
intro 1319
gen 1320
mp 111 231 1321
intro 1322
dne 1323
mp 456 231 1324
intro 1325
gen 1326
mp 111 231 1327
intro 1328
dne 1329
intro 1330
intro 1331
gen 1332
gen 1333
gen 1334
mp 121 1235 1335
intro 1336
= 640 1
spec 101 0 231
= 719 1
subst 1340 5 1 231 803
mp 1338 1339 1341
intro 1342
intro 1343
gen 1344
gen 1345
mp 106 1337 1346
intro 1347
spec 95 1 231
spec 3 1 231
mp 3 1349 1350
intro 1351
gen 1352
mp 98 1348 1353
intro 1354
= 638 1
spec 90 0 231
mp 1356 1357 644
intro 1358
gen 1359
mp 93 1355 1360
intro 1361
* 69 149
* 5 149
* 17 1364
= 1363 1365
imp 84 1366
all 1367
* 59 0
* 1 0
* 5 1370
= 1369 1371
ind 84
* 69 0
= 1374 1
* 5 0
= 405 70
= 1 1376
mul0 1
law 1379
refl 1370
law 1381
subst 1378 1370 0 1380 1382
refl 1376
law 1384
subst 1377 0 1370 1383 1385
= 1 405
mul0 5
law 1388
subst 1387 1376 0 1389 1385
subst 382 1376 1371 1386 1390
mul0 59
law 1392
subst 1375 0 1371 1391 1393
mp 1372 1373 1394
* 107 17
* 1396 6
= 1397 1
+ 82 69
* 1396 5
+ 1400 1396
= 1401 1
+ 83 69
* 107 69
+ 1404 1396
= 1405 1
+ 59 5
* 17 1407
+ 69 17
* 107 1409
= 1410 252
* 17 6
= 1 1412
mulS 5 1
law 1414
refl 1364
law 1416
subst 1413 1364 1407 1415 1417
refl 1408
law 1419
subst 1411 1407 1364 1418 1420
= 1 1410
+ 69 1
* 107 1423
+ 1404 252
= 1424 1425
* 122 8
+ 374 895
= 1427 1428
all 1429
spec 74 17 231
spec 1430 59 1431
spec 1426 5 1432
subst 1422 1408 1403 1433 1420
subst 1406 1408 1365 1421 1434
+ 1 1396
= 1401 1436
refl 1399
law 1438
subst 1437 82 83 231 1439
subst 1402 1403 1365 1435 1440
mulS 69 1
law 1442
subst 1398 1399 1365 1441 1443
intro 1444
gen 1445
mp 1368 1395 1446
gen 1447
gen 1448
mp 87 1362 1449
intro 1450
+ 107 17
* 1452 5
= 1453 1
* 1 18
* 5 1452
= 1456 1
+ 1044 64
+ 894 944
= 1459 1
+ 70 64
+ 130 944
= 1462 335
spec 66 1 231
spec 65 5 1464
refl 1461
law 1466
subst 1463 64 59 1465 1467
+ 1 944
= 1459 1469
spec 65 17 1464
refl 1458
law 1472
subst 1470 1044 70 1471 1473
subst 1460 1461 77 1468 1474
* 5 108
+ 894 59
= 1476 1477
spec 74 1 231
spec 73 17 1479
spec 1478 5 1480
subst 1457 1458 77 1475 1481
* 1452 1
* 1 1452
= 1483 1484
spec 66 18 231
spec 1485 1 1486
subst 1454 1455 77 1482 1487
gen 1488
gen 1489
gen 1490
mp 81 1451 1491
intro 1492
* 17 783
* 17 149
+ 69 1495
= 1494 1496
imp 72 1497
all 1498
* 5 638
+ 59 1376
= 1500 1501
ind 72
* 17 640
= 1504 1
= 69 1
+ 59 0
+ 69 0
= 1508 1423
refl 1507
law 1510
subst 1509 0 1376 1390 1511
= 1 1508
add0 59
law 1514
subst 1513 1507 59 1515 1511
subst 1506 1507 1501 1512 1516
= 1504 70
refl 1500
law 1519
subst 1518 638 1 644 1520
subst 1505 59 1501 1517 1521
mp 1502 1503 1522
* 107 797
= 1524 1
* 17 9
s 18
* 107 1527
= 1528 1
+ 68 17
* 107 18
+ 1531 107
= 1532 1
+ 71 17
+ 1396 130
+ 1535 107
= 1536 1
+ 70 17
+ 69 1538
+ 130 107
+ 1396 1540
+ 1396 1
= 1541 1542
* 107 6
= 1 1544
mulS 17 1
law 1546
refl 1495
law 1548
subst 1545 1495 1538 1547 1549
refl 1539
law 1551
subst 1543 1538 1495 1550 1552
+ 1535 1
+ 1396 335
= 1554 1555
* 122 107
+ 1557 5
+ 1558 1
+ 1557 8
= 1559 1560
all 1561
spec 23 69 231
spec 1562 70 1563
spec 1556 17 1564
subst 1537 1539 1496 1553 1565
= 1532 598
refl 1530
law 1568
subst 1567 68 71 231 1569
subst 1533 1534 1496 1566 1570
mulS 17 8
law 1572
subst 1529 1530 1496 1571 1573
= 1524 252
addS 5 1
law 1576
refl 1494
law 1578
subst 1575 783 9 1577 1579
subst 1525 1526 1496 1574 1580
intro 1581
gen 1582
mp 1499 1523 1583
gen 1584
gen 1585
mp 75 1493 1586
intro 1587
* 149 5
= 1364 1589
imp 65 1590
all 1591
= 1370 48
ind 65
= 1376 1
subst 320 48 0 318 322
subst 1595 0 48 1596 1380
mp 1593 1594 1597
= 1412 1
= 1409 1
+ 64 5
* 6 17
= 1 1602
spec 62 1 231
spec 61 5 1604
refl 1589
law 1606
subst 1603 1589 1601 1605 1607
= 1409 42
refl 1407
law 1610
subst 1609 59 64 231 1611
subst 1600 1601 1589 1608 1612
subst 1599 1407 1589 1613 1415
intro 1614
gen 1615
mp 1592 1598 1616
gen 1617
mp 67 1588 1618
intro 1619
* 6 149
+ 1364 149
= 1621 1622
imp 61 1623
all 1624
* 149 0
+ 1370 0
= 1626 1627
ind 61
* 6 0
= 1630 1
+ 1376 0
= 1 1632
add0 1370
law 1634
refl 1627
law 1636
subst 1633 1627 1370 1635 1637
subst 382 1370 1627 1638 1383
mul0 149
law 1640
subst 1631 0 1627 1639 1641
mp 1628 1629 1642
* 157 6
= 1644 1
+ 58 6
* 157 5
+ 1647 157
= 1648 1
+ 60 6
+ 69 5
+ 1651 157
= 1652 1
+ 60 5
s 1654
+ 1651 17
s 1656
= 1657 1
+ 1407 1
s 1659
+ 1409 5
s 1661
= 1662 1
+ 1407 149
+ 1409 6
= 1665 785
refl 1664
law 1667
subst 1666 1407 1364 1418 1668
= 1 1665
addS 1407 1
law 1671
subst 1670 1664 1660 1672 1668
subst 1663 1664 1622 1669 1673
= 1657 149
+ 1651 1
+ 1423 5
= 1676 1677
+ 1396 5
+ 1679 1
+ 1542 5
= 1680 1681
all 1682
spec 29 59 231
spec 1683 1 1684
spec 1678 5 1685
refl 1655
law 1687
subst 1675 1654 1659 1686 1688
subst 1658 1660 1622 1674 1689
addS 60 5
law 1691
subst 1653 1655 1622 1690 1692
= 1648 789
refl 1646
law 1695
subst 1694 58 60 231 1696
subst 1649 1650 1622 1693 1697
mulS 6 1
law 1699
subst 1645 1646 1622 1698 1700
intro 1701
gen 1702
mp 1625 1643 1703
gen 1704
mp 63 1620 1705
intro 1706
* 51 149
= 1708 149
imp 56 1709
all 1710
* 51 0
= 1712 0
ind 56
mul0 51
law 1715
mp 1713 1714 1716
* 51 6
= 1718 1
+ 55 51
* 51 5
+ 1721 51
= 1722 1
+ 55 0
s 1724
+ 1721 0
s 1726
= 1727 1
s 55
s 1721
= 1730 149
refl 1729
law 1732
subst 1731 55 1 231 1733
= 1727 149
add0 55
law 1736
refl 1725
law 1738
subst 1735 1724 55 1737 1739
subst 1728 1729 149 1734 1740
addS 55 0
law 1742
subst 1723 1725 149 1741 1743
mulS 51 1
law 1745
subst 1719 1720 149 1744 1746
intro 1747
gen 1748
mp 1711 1717 1749
mp 57 1707 1750
intro 1751
= 460 1
+ 1370 1
+ 1376 5
= 1755 1
= 1755 13
refl 1754
law 1758
subst 1757 1370 0 1380 1759
subst 1756 2 1 1350 1760
mulS 1 0
law 1762
subst 1753 1754 1 1761 1763
gen 1764
mp 54 1752 1765
intro 1766
* 0 149
= 1768 0
imp 49 1769
all 1770
* 0 0
= 1772 0
ind 49
mul0 0
law 1775
mp 1773 1774 1776
* 0 6
= 1778 1
+ 48 0
+ 319 0
= 1781 1
add0 48
law 1783
subst 1782 48 0 231 1784
mulS 0 1
law 1786
subst 1779 1780 0 1785 1787
intro 1788
gen 1789
mp 1771 1777 1790
mp 50 1767 1791
intro 1792
= 108 25
= 107 17
imp 1794 1795
= 123 8
= 122 5
imp 1797 1798
all 1799
spec 40 17 231
spec 1800 5 1801
spec 1796 1 1802
= 586 1
+ 5 107
= 1805 1
spec 14 5 633
subst 1806 13 8 1807 231
= 108 598
spec 15 17 231
spec 1809 1 1810
subst 1804 42 8 1808 1811
mp 36 1803 1812
intro 1813
gen 1814
gen 1815
gen 1816
mp 47 1793 1817
intro 1818
+ 17 149
= 1820 783
imp 1821 37
imp 38 1822
all 1823
= 640 638
imp 1825 99
ind 38
subst 1340 638 1 644 231
subst 247 640 1 1828 806
intro 1829
mp 1826 1827 1830
s 25
= 1832 9
inj 25 8
law 1834
s 586
= 1836 1
+ 107 6
= 1838 1
subst 1839 783 9 1577 231
= 1 1838
addS 17 1
law 1842
refl 1820
law 1844
subst 1841 1820 1832 1843 1845
subst 1837 1820 9 1840 1846
mp 1833 1835 1847
mp 36 231 1848
intro 1849
intro 1850
gen 1851
mp 1824 1831 1852
gen 1853
gen 1854
mp 41 1819 1855
intro 1856
+ 107 18
= 1858 1
+ 1452 5
= 1860 1
+ 1292 1
+ 17 107
+ 1863 1
+ 17 108
= 1864 1865
spec 1278 17 1279
spec 1866 1 1867
= 1860 13
spec 1809 5 1810
refl 19
law 1871
subst 1869 18 1292 1870 1872
subst 1861 1862 31 1868 1873
= 1 1860
+ 1452 1
+ 107 25
= 1876 1877
= 1252 1236
all 1879
spec 23 17 231
spec 1880 5 1881
spec 1878 1 1882
subst 1875 19 20 1883 1872
subst 1859 19 31 1874 1884
gen 1885
gen 1886
gen 1887
mp 35 1857 1888
intro 1889
+ 17 13
+ 586 17
= 1 1892
spec 1880 1 1881
spec 1277 5 1894
refl 26
law 1896
subst 1893 26 1891 1895 1897
= 1858 108
refl 20
law 1900
subst 1899 8 13 817 1901
subst 1859 1891 26 1898 1902
subst 1861 20 26 1903 1883
gen 1904
gen 1905
gen 1906
mp 30 1890 1907
intro 1908
+ 18 149
+ 17 783
= 1910 1911
imp 21 1912
all 1913
+ 8 0
+ 5 638
= 1915 1916
ind 21
+ 18 0
= 1919 1
= 18 25
= 1 640
refl 638
law 1923
subst 1922 638 1 644 1924
refl 8
law 1926
subst 1921 1 638 1925 1927
add0 8
law 1929
subst 1920 8 1916 1928 1930
mp 1917 1918 1931
+ 1452 6
= 1933 1
s 19
s 1860
= 1936 1
s 20
s 1858
= 1939 1
+ 17 9
+ 107 1527
= 1942 108
= 1 797
subst 1944 783 9 1577 864
refl 1941
law 1946
subst 1943 9 783 1945 1947
= 1 1942
addS 17 8
law 1950
subst 1949 1941 1938 1951 1947
subst 1940 1941 1911 1948 1952
= 1936 149
refl 1935
law 1955
subst 1954 19 20 231 1956
subst 1937 1938 1911 1953 1957
addS 18 1
law 1959
subst 1934 1935 1911 1958 1960
intro 1961
gen 1962
mp 1914 1932 1963
gen 1964
gen 1965
mp 24 1909 1966
intro 1967
+ 149 5
= 783 1969
imp 14 1970
all 1971
= 638 2
ind 14
+ 0 5
= 1 1975
refl 2
law 1977
subst 1976 2 1 1350 1978
subst 1338 1 2 1979 644
mp 1973 1974 1980
= 1527 1
s 13
+ 6 17
= 1 1984
spec 11 1 231
spec 10 5 1986
refl 1969
law 1988
subst 1985 1969 1983 1987 1989
= 1527 149
refl 9
law 1992
subst 1991 8 13 231 1993
subst 1982 1983 1969 1990 1994
subst 798 9 1969 1995 1577
intro 1996
gen 1997
mp 1972 1981 1998
gen 1999
mp 16 1968 2000
intro 2001
+ 6 149
s 783
= 2003 2004
imp 10 2005
all 2006
+ 149 0
= 2008 639
ind 10
+ 6 0
= 2011 1
subst 749 1 638 1925 772
add0 149
law 2014
subst 2012 149 639 2013 2015
mp 2009 2010 2016
+ 157 6
= 2018 1
s 7
s 799
= 2021 1
s 9
s 1527
= 2024 149
refl 2023
law 2026
subst 2025 9 783 1945 2027
= 2021 149
refl 2020
law 2030
subst 2029 7 9 231 2031
subst 2022 2023 2004 2028 2032
addS 6 1
law 2034
subst 2019 2020 2004 2033 2035
intro 2036
gen 2037
mp 2007 2017 2038
gen 2039
mp 12 2002 2040
intro 2041
+ 0 149
= 2043 149
imp 3 2044
all 2045
+ 0 0
= 2047 0
ind 3
add0 0
law 2050
mp 2048 2049 2051
+ 0 6
= 2053 1
s 2
s 1975
= 2056 149
refl 2055
law 2058
subst 2057 2 1 231 2059
addS 0 1
law 2061
subst 2054 2055 149 2060 2062
intro 2063
gen 2064
mp 2046 2052 2065
mp 4 2042 2066"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 6
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 6 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n0) * n2) = (Nat.succ n1)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) * n2) = (Nat.succ n0)) → False)) → False) → ((Nat.succ n0) = (Nat.succ n1)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) * n2) = (Nat.succ n1))) → ((∃ n2 : Nat, (((Nat.succ n1) * n2) = (Nat.succ n0))) → ((Nat.succ n0) = (Nat.succ n1)))))) :=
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
