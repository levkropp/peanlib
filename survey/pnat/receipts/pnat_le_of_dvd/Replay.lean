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
+ 1 2
= 11 5
imp 12 7
all 13
imp 14 7
imp 10 15
all 16
all 17"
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
s 17
+ 141 1
= 142 6
imp 143 89
all 144
imp 145 89
imp 103 146
all 147
all 148
= 7 5
imp 150 89
all 151
imp 152 89
imp 153 89
all 154
= 142 5
imp 156 89
all 157
imp 158 89
imp 99 89
imp 159 160
all 161
all 162
= 1 0
imp 164 89
s 1
= 5 166
imp 167 89
all 168
imp 169 89
imp 165 170
all 171
imp 160 159
imp 103 173
all 174
all 175
+ 51 1
= 177 5
imp 178 89
all 179
imp 180 89
= 25 69
imp 182 89
all 183
imp 184 89
imp 181 185
all 186
all 187
= 70 5
imp 189 89
all 190
imp 191 89
imp 165 103
imp 192 193
all 194
all 195
= 177 6
imp 197 89
all 198
imp 199 89
all 200
= 166 0
imp 202 89
* 141 1
= 204 6
imp 205 89
all 206
imp 207 89
s 107
* 209 1
= 210 5
imp 211 89
all 212
imp 213 89
+ 209 1
= 215 5
imp 216 89
all 217
imp 218 89
imp 165 219
imp 214 220
hyp
spec 195 6 222
spec 221 166 223
mp 208 224 222
= 0 166
= 0 1
imp 227 89
imp 181 228
spec 162 0 222
spec 229 166 230
spec 200 1 222
mp 200 231 232
= 1 6
refl 166
law 235
subst 234 166 0 222 236
mp 226 233 237
intro 238
mp 203 225 239
intro 240
gen 241
gen 242
intro 243
imp 97 200
spec 148 0 222
spec 245 1 246
spec 97 1 222
mp 97 247 248
gen 249
mp 201 244 250
intro 251
+ 130 1
= 253 17
imp 254 89
all 255
imp 256 89
= 108 130
imp 258 89
all 259
imp 260 89
= 123 128
imp 262 89
all 263
imp 264 89
= 129 5
imp 266 89
all 267
imp 268 89
= 123 5
imp 270 89
all 271
imp 272 89
imp 269 273
imp 265 274
v n5
+ 276 1
= 277 17
imp 278 89
all 279
imp 280 89
= 277 5
imp 282 89
all 283
imp 284 89
imp 103 285
imp 281 286
all 287
spec 120 17 222
spec 288 70 289
spec 275 5 290
* 122 5
= 123 292
imp 293 89
all 294
imp 295 89
imp 181 296
spec 187 17 222
spec 297 1 298
imp 228 181
imp 97 300
spec 175 0 222
spec 301 1 302
mp 97 303 248
refl 0
law 305
subst 164 0 1 222 306
mp 164 222 307
intro 308
mp 228 304 309
mp 181 299 310
mp 261 291 311
= 130 1
imp 313 269
spec 105 70 222
spec 314 5 315
mp 189 316 222
mp 257 312 317
intro 318
= 5 0
= 17 1
* 17 0
mul0 17
law 323
* 107 1
= 130 325
refl 70
law 327
subst 326 1 0 222 328
subst 313 322 0 324 329
= 1 130
subst 331 70 5 222 328
subst 321 70 0 330 332
mp 320 222 333
intro 334
mp 165 319 335
mp 112 222 336
intro 337
gen 338
mp 191 222 339
intro 340
dne 341
intro 342
intro 343
gen 344
gen 345
mp 196 252 346
intro 347
* 17 51
+ 349 1
= 350 69
imp 351 89
all 352
imp 353 89
= 25 349
imp 355 89
all 356
imp 357 89
* 107 51
= 108 359
imp 360 89
all 361
imp 362 89
+ 359 1
= 364 5
imp 365 89
all 366
imp 367 89
imp 368 116
imp 363 369
= 123 17
imp 371 89
all 372
imp 373 89
imp 103 273
imp 374 375
all 376
* 5 51
spec 120 5 222
spec 377 378 379
spec 370 59 380
= 5 378
imp 321 116
spec 105 5 222
spec 383 378 384
= 1 349
spec 53 5 222
refl 378
law 388
subst 386 378 5 387 389
mp 382 385 390
mp 358 381 391
= 25 17
imp 393 89
all 394
imp 395 89
= 108 107
imp 397 89
all 398
imp 399 89
= 364 130
imp 401 89
all 402
imp 403 89
imp 181 404
imp 400 405
= 123 122
imp 407 89
all 408
imp 409 89
= 129 292
imp 411 89
all 412
imp 413 89
imp 103 414
imp 410 415
all 416
= 277 107
imp 418 89
all 419
imp 420 89
* 276 17
+ 422 1
= 423 130
imp 424 89
all 425
imp 426 89
imp 103 427
imp 421 428
all 429
all 430
spec 139 5 222
spec 431 5 432
spec 417 51 433
spec 406 1 434
spec 92 5 222
mp 396 435 436
mp 181 437 222
mp 354 392 438
intro 439
gen 440
gen 441
mp 188 348 442
intro 443
= 215 17
imp 445 89
all 446
imp 447 89
spec 171 1 222
mp 165 449 222
s 122
+ 451 1
= 452 107
imp 453 89
all 454
imp 455 89
spec 454 1 222
+ 451 5
= 458 1
+ 107 5
= 1 107
+ 122 17
= 1 462
refl 460
law 464
subst 463 460 17 222 465
refl 17
law 467
subst 461 17 460 466 468
= 458 123
= 1 17
refl 5
law 472
subst 471 5 166 222 473
+ 1 107
+ 51 475
+ 107 166
+ 122 6
= 1 478
= 478 1
+ 107 177
+ 51 5
+ 122 482
= 483 1
+ 51 108
+ 122 5
+ 51 486
= 487 177
+ 1 122
= 123 489
spec 15 107 222
spec 490 1 491
refl 485
law 493
subst 488 108 475 492 494
+ 122 177
+ 51 123
= 496 497
+ 276 8
+ 5 277
= 499 500
all 501
spec 34 107 222
spec 502 51 503
spec 498 1 504
subst 484 485 476 495 505
= 478 123
= 6 1
+ 1 51
spec 15 1 222
spec 14 51 510
+ 5 51
= 1 512
= 512 1
+ 1 0
s 515
+ 5 0
s 517
= 518 166
add0 1
law 520
refl 516
law 522
subst 519 515 1 521 523
addS 1 0
law 525
subst 514 516 166 524 526
refl 509
law 528
subst 513 509 166 527 529
subst 508 509 177 511 530
refl 477
law 532
subst 507 166 177 531 533
subst 480 481 476 506 534
subst 479 477 476 535 533
+ 51 107
+ 537 1
+ 51 122
+ 539 5
= 540 1
+ 539 1
= 542 497
+ 482 1
+ 51 8
= 544 545
all 546
spec 23 51 222
spec 547 107 548
spec 543 1 549
subst 541 485 476 495 550
= 458 13
= 451 1
+ 107 51
spec 490 51 491
+ 122 51
= 1 556
= 556 1
+ 107 0
s 559
+ 122 0
s 561
= 562 166
add0 107
law 564
refl 560
law 566
subst 563 559 107 565 567
addS 107 0
law 569
subst 558 560 209 568 570
refl 554
law 572
subst 557 554 209 571 573
subst 553 554 537 555 574
refl 215
law 576
subst 552 209 537 575 577
subst 459 538 476 551 578
subst 459 476 477 536 579
subst 470 166 5 474 580
subst 459 460 17 469 581
mp 445 457 582
intro 583
mp 456 222 584
intro 585
gen 586
mp 169 450 587
intro 588
dne 589
mp 448 222 590
intro 591
= 107 1
= 107 108
= 1 5
refl 1
law 596
subst 595 1 0 222 597
= 1 559
+ 17 0
add0 17
law 601
refl 600
law 603
subst 599 600 17 602 604
subst 594 0 1 598 605
subst 593 25 5 222 606
mp 37 222 607
intro 608
dne 609
mp 448 222 610
intro 611
mp 165 592 612
intro 613
dne 614
mp 448 222 615
intro 616
gen 617
mp 102 222 618
intro 619
dne 620
intro 621
intro 622
gen 623
gen 624
mp 176 444 625
intro 626
= 6 166
imp 628 89
all 629
imp 630 89
imp 203 631
imp 171 632
all 633
= 0 0
imp 635 89
imp 226 89
all 637
imp 638 89
imp 636 639
ind 171
mp 635 222 306
intro 642
dne 643
intro 644
mp 640 641 645
= 166 166
spec 629 1 222
mp 647 648 236
intro 649
intro 650
intro 651
gen 652
mp 634 646 653
mp 172 627 654
intro 655
= 142 17
imp 657 89
all 658
imp 659 89
spec 154 5 222
= 8 17
imp 662 89
all 663
imp 664 89
imp 103 219
imp 448 666
= 452 17
imp 668 89
all 669
imp 670 89
= 452 5
imp 672 89
all 673
imp 674 89
imp 103 675
imp 671 676
all 677
spec 120 6 222
spec 678 1 679
spec 667 5 680
mp 159 681 222
spec 105 1 222
spec 104 5 683
subst 471 5 1 222 473
mp 595 684 685
mp 665 682 686
mp 660 661 687
intro 688
intro 689
gen 690
gen 691
mp 163 656 692
intro 693
nz 1
law 695
+ 5 166
= 697 517
+ 1 6
= 699 515
= 6 0
imp 700 701
+ 1 141
= 703 13
= 141 5
imp 704 705
all 706
spec 46 166 222
spec 707 0 708
spec 702 5 709
+ 17 6
= 711 1
+ 141 5
= 713 1
= 1 600
add0 5
law 716
refl 517
law 718
subst 715 517 5 717 719
subst 714 5 517 720 222
+ 51 13
= 1 713
+ 51 17
+ 724 5
= 725 1
+ 51 18
= 727 177
= 25 42
spec 15 5 222
spec 729 1 730
refl 545
law 732
subst 728 8 13 731 733
+ 724 1
+ 51 25
= 735 736
spec 547 5 548
spec 737 1 738
subst 726 545 722 734 739
= 713 13
= 141 1
spec 729 51 730
+ 17 51
= 1 744
= 744 1
s 600
= 747 166
refl 518
law 749
subst 748 517 5 717 750
addS 5 0
law 752
subst 746 518 6 751 753
refl 512
law 755
subst 745 512 6 754 756
subst 742 512 482 743 757
refl 7
law 759
subst 741 6 482 758 760
subst 714 544 722 740 761
subst 723 7 722 762 760
+ 5 177
+ 17 482
= 765 1
+ 17 177
= 767 736
+ 107 8
+ 5 108
= 769 770
all 771
spec 34 5 222
spec 772 51 773
spec 768 1 774
subst 766 545 722 734 775
= 711 25
refl 697
law 778
subst 777 166 177 531 779
subst 712 764 722 776 780
subst 712 722 7 763 781
subst 712 7 517 721 782
mp 698 710 783
mp 202 696 784
mp 89 222 785
intro 786
gen 787
mp 152 222 788
intro 789
dne 790
intro 791
gen 792
mp 155 694 793
intro 794
= 215 141
imp 796 89
all 797
imp 798 89
spec 797 1 222
+ 209 5
= 801 166
= 1 460
refl 25
law 804
subst 803 25 5 222 805
subst 471 5 25 806 473
= 801 1
+ 51 42
s 25
s 460
= 1 811
= 811 1
+ 42 51
+ 5 107
+ 815 51
= 816 1
+ 1 724
= 764 545
spec 34 1 222
spec 33 51 820
spec 819 17 821
+ 1 744
+ 5 554
= 824 8
= 108 475
spec 15 17 222
spec 826 51 827
refl 823
law 829
subst 825 744 724 828 830
+ 815 1
= 832 770
spec 23 1 222
spec 22 17 834
spec 833 51 835
subst 817 823 818 831 836
subst 817 818 809 822 837
s 42
= 1 816
+ 42 0
s 841
+ 815 0
s 843
= 844 166
add0 42
law 846
refl 842
law 848
subst 845 841 42 847 849
addS 42 0
law 851
subst 817 842 839 850 852
refl 814
law 854
subst 840 814 839 853 855
= 811 166
spec 826 1 827
refl 810
law 859
subst 857 25 42 858 860
subst 813 839 814 856 861
subst 813 814 809 838 862
subst 812 810 809 863 860
+ 537 5
= 865 1
+ 51 460
= 867 177
refl 736
law 869
subst 868 25 42 858 870
= 538 485
spec 547 17 548
spec 872 1 873
subst 866 736 809 871 874
= 801 13
= 209 1
= 1 554
= 554 1
= 560 166
refl 747
law 881
subst 880 600 17 602 882
addS 17 0
law 884
subst 879 747 141 883 885
refl 744
law 887
subst 878 744 141 886 888
subst 877 744 724 828 889
refl 142
law 891
subst 876 141 724 890 892
subst 808 735 809 875 893
subst 808 809 810 864 894
subst 802 25 5 807 895
mp 143 800 896
intro 897
mp 799 222 898
intro 899
gen 900
mp 102 222 901
intro 902
dne 903
intro 904
gen 905
gen 906
mp 149 795 907
intro 908
* 276 107
+ 910 1
= 911 128
imp 912 89
all 913
imp 914 89
v n6
* 916 122
+ 917 1
= 918 910
imp 919 89
all 920
imp 921 89
* 5 107
* 122 1
+ 923 924
+ 910 925
= 926 128
spec 920 925 222
* 17 122
+ 929 64
+ 917 930
* 1 107
= 931 932
+ 276 5
= 1 276
+ 916 17
= 1 936
refl 934
law 938
subst 937 934 122 222 939
refl 122
law 941
subst 935 122 934 940 942
* 936 5
+ 929 944
+ 917 945
* 936 1
= 946 947
= 1 486
refl 108
law 950
subst 949 108 17 222 951
subst 461 17 108 952 468
= 946 1
* 1 276
* 107 276
+ 923 956
+ 955 957
+ 64 958
* 934 108
* 936 486
= 1 961
= 961 1
+ 5 276
* 964 475
+ 17 916
+ 5 122
* 966 967
= 968 1
+ 64 923
+ 955 956
+ 970 971
* 5 17
+ 973 929
* 5 916
* 122 916
+ 975 976
+ 974 977
= 978 1
+ 923 971
+ 64 980
+ 929 977
+ 973 982
+ 973 1
= 983 984
+ 975 1
+ 929 986
+ 929 1
+ 975 988
= 987 989
+ 956 8
+ 956 1
+ 5 992
= 991 993
all 994
spec 34 923 222
spec 995 955 996
spec 990 956 997
refl 981
law 999
subst 985 980 958 998 1000
+ 974 1
+ 973 988
= 1002 1003
* 17 107
+ 1005 5
+ 1006 1
+ 1005 8
= 1007 1008
all 1009
spec 23 64 222
spec 1010 923 1011
spec 1004 971 1012
subst 979 981 959 1001 1013
* 5 475
* 276 475
+ 1015 1016
* 17 967
* 916 967
+ 1018 1019
= 1020 1
+ 970 1016
+ 974 1019
= 1023 1002
= 1019 1
* 276 1
+ 1026 910
* 916 5
+ 1028 917
= 1029 1
+ 955 910
+ 975 917
= 1032 986
* 916 1
* 1 916
= 1034 1035
spec 66 276 222
spec 1036 107 1037
refl 1031
law 1039
subst 1033 910 956 1038 1040
+ 1 917
= 1029 1042
spec 1036 1 1037
refl 1027
law 1045
subst 1043 1026 955 1044 1046
subst 1030 1031 971 1041 1047
* 916 8
+ 1028 1034
= 1049 1050
v n7
* 1052 8
* 1052 5
* 1052 1
+ 1054 1055
= 1053 1056
all 1057
spec 74 276 222
spec 1058 1 1059
spec 1051 107 1060
subst 1025 1027 971 1048 1061
refl 1022
law 1063
subst 1024 1016 971 1062 1064
+ 1 1019
= 1020 1066
= 1018 1
+ 59 923
+ 69 929
+ 1 929
= 1070 1071
* 1 17
= 70 1073
spec 66 5 222
spec 1074 1 1075
refl 1069
law 1077
subst 1072 59 64 1076 1078
* 107 8
+ 130 325
= 1080 1081
all 1082
spec 74 5 222
spec 1083 1 1084
spec 72 107 1085
subst 1068 1069 970 1079 1086
refl 1017
law 1088
subst 1067 1015 970 1087 1089
subst 1021 1022 972 1065 1090
* 966 1
+ 70 1034
= 1092 1093
* 460 1
+ 325 59
= 1095 1096
all 1097
spec 80 5 222
spec 1098 276 1099
spec 1094 475 1100
subst 969 1017 972 1091 1101
subst 969 972 959 1014 1102
* 964 108
* 966 486
= 1105 1092
refl 1104
law 1107
subst 1106 108 475 492 1108
* 1 486
= 961 1110
+ 916 1
+ 1 916
= 1112 1113
spec 15 276 222
spec 1114 5 1115
refl 960
law 1117
subst 1111 934 964 1116 1118
subst 963 1104 965 1109 1119
subst 963 965 959 1103 1120
subst 962 960 959 1121 1118
+ 955 923
+ 64 1123
+ 956 1124
+ 975 929
+ 973 1126
+ 976 1127
= 1128 1
+ 956 1123
+ 64 1130
+ 976 1126
+ 973 1132
= 1133 984
= 1132 1
+ 956 923
+ 955 1136
+ 976 929
+ 975 1138
= 1139 986
+ 976 1
+ 1 976
= 1141 1142
spec 15 956 222
spec 1143 923 1144
refl 1137
law 1146
subst 1140 1136 957 1145 1147
+ 976 986
+ 975 1141
= 1149 1150
* 276 1052
+ 1152 8
+ 1152 1
+ 5 1154
= 1153 1155
all 1156
spec 34 956 222
spec 1157 955 1158
spec 1151 923 1159
subst 1135 1137 958 1148 1160
refl 1131
law 1162
subst 1134 1130 958 1161 1163
+ 976 984
+ 973 1141
= 1165 1166
spec 1157 64 1158
spec 1167 1123 1168
subst 1129 1131 959 1164 1169
* 934 1
+ 923 1171
+ 956 1172
+ 976 945
= 1174 1141
= 945 1
+ 64 955
+ 923 1177
+ 973 975
+ 929 1179
= 1180 1
+ 923 955
+ 64 1182
+ 929 975
+ 973 1184
= 1185 984
= 988 1071
spec 15 923 222
spec 1187 955 1188
refl 1183
law 1190
subst 1186 1182 1123 1189 1191
+ 929 984
= 1193 1003
spec 995 64 996
spec 1194 955 1195
subst 1181 1183 1124 1192 1196
= 945 988
= 944 1
* 964 1
* 966 5
= 1201 1
+ 59 1026
+ 69 1028
= 1204 1
+ 64 1026
+ 973 1028
= 1207 984
refl 1206
law 1209
subst 1208 1026 955 1044 1210
+ 1 1028
= 1204 1212
refl 1203
law 1214
subst 1213 59 64 1076 1215
subst 1205 1206 1177 1211 1216
spec 1094 1 1100
subst 1202 1203 1177 1217 1218
= 944 64
refl 1171
law 1221
subst 1220 934 964 1116 1222
subst 1199 1200 1177 1219 1223
refl 1172
law 1225
subst 1198 1171 1177 1224 1226
subst 1176 1178 1124 1197 1227
refl 1173
law 1229
subst 1175 1172 1124 1228 1230
+ 1 945
= 946 1232
+ 910 1172
refl 1234
law 1235
subst 1233 910 956 1038 1236
subst 954 1173 1125 1231 1237
subst 954 1125 959 1170 1238
subst 954 959 960 1122 1239
subst 948 108 17 953 1240
subst 933 934 122 943 1241
mp 927 928 1242
intro 1243
mp 922 222 1244
intro 1245
gen 1246
mp 111 222 1247
intro 1248
dne 1249
mp 915 222 1250
intro 1251
gen 1252
mp 126 222 1253
intro 1254
dne 1255
intro 1256
intro 1257
gen 1258
gen 1259
gen 1260
gen 1261
mp 140 909 1262
intro 1263
+ 122 8
= 1265 17
spec 419 8 222
+ 276 18
= 1268 1
= 1268 13
= 1 122
+ 276 17
= 1 1272
refl 486
law 1274
subst 1273 486 107 222 1275
refl 107
law 1277
subst 1271 107 486 1276 1278
+ 1 967
+ 486 1
+ 1272 5
= 1 1282
= 1282 1
+ 967 1
+ 17 276
+ 1286 5
= 1287 1
+ 5 489
spec 772 1 773
spec 32 122 1290
+ 5 123
+ 17 934
= 1293 25
+ 1 276
= 277 1295
spec 15 122 222
spec 1296 1 1297
refl 1292
law 1299
subst 1294 123 489 1298 1300
+ 1286 1
+ 17 277
= 1302 1303
+ 460 1
= 1305 769
all 1306
spec 23 5 222
spec 1307 122 1308
spec 1304 1 1309
subst 1288 1292 1289 1301 1310
subst 1288 1289 1280 1291 1311
= 1282 13
spec 1296 5 1297
refl 1281
law 1315
subst 1313 486 967 1314 1316
subst 1284 1285 1280 1312 1317
subst 1283 1281 1280 1318 1316
+ 122 13
+ 5 17
+ 276 1321
= 1322 1
+ 1 486
+ 5 1272
= 1325 8
refl 1324
law 1327
subst 1326 486 967 1314 1328
+ 916 8
+ 5 1112
= 1330 1331
all 1332
spec 34 122 222
spec 1333 1 1334
spec 501 5 1335
subst 1323 1324 1280 1329 1336
= 1268 277
refl 1265
law 1339
subst 1338 8 13 731 1340
subst 1269 1320 1280 1337 1341
subst 1269 1280 1281 1319 1342
subst 1270 486 107 1279 1343
subst 1269 108 17 953 1344
mp 1266 1267 1345
intro 1346
mp 421 222 1347
intro 1348
gen 1349
mp 111 222 1350
intro 1351
dne 1352
mp 374 222 1353
intro 1354
gen 1355
mp 111 222 1356
intro 1357
dne 1358
intro 1359
intro 1360
gen 1361
gen 1362
gen 1363
mp 121 1264 1364
intro 1365
= 517 1
spec 101 0 222
= 600 1
subst 1369 5 1 222 717
mp 1367 1368 1370
intro 1371
intro 1372
gen 1373
gen 1374
mp 106 1366 1375
intro 1376
spec 95 1 222
spec 3 1 222
mp 3 1378 1379
intro 1380
gen 1381
mp 98 1377 1382
intro 1383
= 515 1
spec 90 0 222
mp 1385 1386 521
intro 1387
gen 1388
mp 93 1384 1389
intro 1390
* 69 166
* 5 166
* 17 1393
= 1392 1394
imp 84 1395
all 1396
* 59 0
* 1 0
* 5 1399
= 1398 1400
ind 84
* 69 0
= 1403 1
* 5 0
= 322 70
= 1 1405
mul0 1
law 1408
refl 1399
law 1410
subst 1407 1399 0 1409 1411
refl 1405
law 1413
subst 1406 0 1399 1412 1414
= 1 322
mul0 5
law 1417
subst 1416 1405 0 1418 1414
subst 227 1405 1400 1415 1419
mul0 59
law 1421
subst 1404 0 1400 1420 1422
mp 1401 1402 1423
* 107 17
* 1425 6
= 1426 1
+ 82 69
* 1425 5
+ 1429 1425
= 1430 1
+ 83 69
* 107 69
+ 1433 1425
= 1434 1
+ 59 5
* 17 1436
+ 69 17
* 107 1438
= 1439 325
* 17 6
= 1 1441
mulS 5 1
law 1443
refl 1393
law 1445
subst 1442 1393 1436 1444 1446
refl 1437
law 1448
subst 1440 1436 1393 1447 1449
= 1 1439
+ 69 1
* 107 1452
+ 1433 325
= 1453 1454
* 122 8
+ 292 924
= 1456 1457
all 1458
spec 74 17 222
spec 1459 59 1460
spec 1455 5 1461
subst 1451 1437 1432 1462 1449
subst 1435 1437 1394 1450 1463
+ 1 1425
= 1430 1465
refl 1428
law 1467
subst 1466 82 83 222 1468
subst 1431 1432 1394 1464 1469
mulS 69 1
law 1471
subst 1427 1428 1394 1470 1472
intro 1473
gen 1474
mp 1397 1424 1475
gen 1476
gen 1477
mp 87 1391 1478
intro 1479
+ 107 17
* 1481 5
= 1482 1
* 1 18
* 5 1481
= 1485 1
+ 1073 64
+ 923 973
= 1488 1
+ 70 64
+ 130 973
= 1491 253
spec 66 1 222
spec 65 5 1493
refl 1490
law 1495
subst 1492 64 59 1494 1496
+ 1 973
= 1488 1498
spec 65 17 1493
refl 1487
law 1501
subst 1499 1073 70 1500 1502
subst 1489 1490 77 1497 1503
* 5 108
+ 923 59
= 1505 1506
spec 74 1 222
spec 73 17 1508
spec 1507 5 1509
subst 1486 1487 77 1504 1510
* 1481 1
* 1 1481
= 1512 1513
spec 66 18 222
spec 1514 1 1515
subst 1483 1484 77 1511 1516
gen 1517
gen 1518
gen 1519
mp 81 1480 1520
intro 1521
* 17 697
* 17 166
+ 69 1524
= 1523 1525
imp 72 1526
all 1527
* 5 515
+ 59 1405
= 1529 1530
ind 72
* 17 517
= 1533 1
= 69 1
+ 59 0
+ 69 0
= 1537 1452
refl 1536
law 1539
subst 1538 0 1405 1419 1540
= 1 1537
add0 59
law 1543
subst 1542 1536 59 1544 1540
subst 1535 1536 1530 1541 1545
= 1533 70
refl 1529
law 1548
subst 1547 515 1 521 1549
subst 1534 59 1530 1546 1550
mp 1531 1532 1551
* 107 711
= 1553 1
* 17 9
s 18
* 107 1556
= 1557 1
+ 68 17
* 107 18
+ 1560 107
= 1561 1
+ 71 17
+ 1425 130
+ 1564 107
= 1565 1
+ 70 17
+ 69 1567
+ 130 107
+ 1425 1569
+ 1425 1
= 1570 1571
* 107 6
= 1 1573
mulS 17 1
law 1575
refl 1524
law 1577
subst 1574 1524 1567 1576 1578
refl 1568
law 1580
subst 1572 1567 1524 1579 1581
+ 1564 1
+ 1425 253
= 1583 1584
* 122 107
+ 1586 5
+ 1587 1
+ 1586 8
= 1588 1589
all 1590
spec 23 69 222
spec 1591 70 1592
spec 1585 17 1593
subst 1566 1568 1525 1582 1594
= 1561 475
refl 1559
law 1597
subst 1596 68 71 222 1598
subst 1562 1563 1525 1595 1599
mulS 17 8
law 1601
subst 1558 1559 1525 1600 1602
= 1553 325
addS 5 1
law 1605
refl 1523
law 1607
subst 1604 697 9 1606 1608
subst 1554 1555 1525 1603 1609
intro 1610
gen 1611
mp 1528 1552 1612
gen 1613
gen 1614
mp 75 1522 1615
intro 1616
* 166 5
= 1393 1618
imp 65 1619
all 1620
= 1399 48
ind 65
= 1405 1
* 0 5
= 1 1625
spec 49 1 222
refl 48
law 1628
subst 1626 48 0 1627 1629
subst 1624 0 48 1630 1409
mp 1622 1623 1631
= 1441 1
= 1438 1
+ 64 5
* 6 17
= 1 1636
spec 62 1 222
spec 61 5 1638
refl 1618
law 1640
subst 1637 1618 1635 1639 1641
= 1438 42
refl 1436
law 1644
subst 1643 59 64 222 1645
subst 1634 1635 1618 1642 1646
subst 1633 1436 1618 1647 1444
intro 1648
gen 1649
mp 1621 1632 1650
gen 1651
mp 67 1617 1652
intro 1653
* 6 166
+ 1393 166
= 1655 1656
imp 61 1657
all 1658
* 166 0
+ 1399 0
= 1660 1661
ind 61
* 6 0
= 1664 1
+ 1405 0
= 1 1666
add0 1399
law 1668
refl 1661
law 1670
subst 1667 1661 1399 1669 1671
subst 227 1399 1661 1672 1412
mul0 166
law 1674
subst 1665 0 1661 1673 1675
mp 1662 1663 1676
* 141 6
= 1678 1
+ 58 6
* 141 5
+ 1681 141
= 1682 1
+ 60 6
+ 69 5
+ 1685 141
= 1686 1
+ 60 5
s 1688
+ 1685 17
s 1690
= 1691 1
+ 1436 1
s 1693
+ 1438 5
s 1695
= 1696 1
+ 1436 166
+ 1438 6
= 1699 699
refl 1698
law 1701
subst 1700 1436 1393 1447 1702
= 1 1699
addS 1436 1
law 1705
subst 1704 1698 1694 1706 1702
subst 1697 1698 1656 1703 1707
= 1691 166
+ 1685 1
+ 1452 5
= 1710 1711
+ 1425 5
+ 1713 1
+ 1571 5
= 1714 1715
all 1716
spec 29 59 222
spec 1717 1 1718
spec 1712 5 1719
refl 1689
law 1721
subst 1709 1688 1693 1720 1722
subst 1692 1694 1656 1708 1723
addS 60 5
law 1725
subst 1687 1689 1656 1724 1726
= 1682 703
refl 1680
law 1729
subst 1728 58 60 222 1730
subst 1683 1684 1656 1727 1731
mulS 6 1
law 1733
subst 1679 1680 1656 1732 1734
intro 1735
gen 1736
mp 1659 1677 1737
gen 1738
mp 63 1654 1739
intro 1740
* 51 166
= 1742 166
imp 56 1743
all 1744
* 51 0
= 1746 0
ind 56
mul0 51
law 1749
mp 1747 1748 1750
* 51 6
= 1752 1
+ 55 51
* 51 5
+ 1755 51
= 1756 1
+ 55 0
s 1758
+ 1755 0
s 1760
= 1761 1
s 55
s 1755
= 1764 166
refl 1763
law 1766
subst 1765 55 1 222 1767
= 1761 166
add0 55
law 1770
refl 1759
law 1772
subst 1769 1758 55 1771 1773
subst 1762 1763 166 1768 1774
addS 55 0
law 1776
subst 1757 1759 166 1775 1777
mulS 51 1
law 1779
subst 1753 1754 166 1778 1780
intro 1781
gen 1782
mp 1745 1751 1783
mp 57 1741 1784
intro 1785
= 378 1
+ 1399 1
+ 1405 5
= 1789 1
= 1789 13
refl 1788
law 1792
subst 1791 1399 0 1409 1793
subst 1790 2 1 1379 1794
mulS 1 0
law 1796
subst 1787 1788 1 1795 1797
gen 1798
mp 54 1786 1799
intro 1800
* 0 166
= 1802 0
imp 49 1803
all 1804
* 0 0
= 1806 0
ind 49
mul0 0
law 1809
mp 1807 1808 1810
* 0 6
= 1812 1
+ 48 0
+ 1625 0
= 1815 1
add0 48
law 1817
subst 1816 48 0 222 1818
mulS 0 1
law 1820
subst 1813 1814 0 1819 1821
intro 1822
gen 1823
mp 1805 1811 1824
mp 50 1801 1825
intro 1826
= 108 25
= 107 17
imp 1828 1829
= 123 8
= 122 5
imp 1831 1832
all 1833
spec 40 17 222
spec 1834 5 1835
spec 1830 1 1836
= 460 1
= 815 1
spec 14 5 510
subst 1839 13 8 1840 222
subst 1838 42 8 1841 858
mp 36 1837 1842
intro 1843
gen 1844
gen 1845
gen 1846
mp 47 1827 1847
intro 1848
+ 17 166
= 1850 697
imp 1851 37
imp 38 1852
all 1853
= 517 515
imp 1855 99
ind 38
subst 1369 515 1 521 222
subst 321 517 1 1858 720
intro 1859
mp 1856 1857 1860
= 810 9
inj 25 8
law 1863
+ 107 6
= 1865 1
subst 1866 697 9 1606 222
= 1 1865
addS 17 1
law 1869
refl 1850
law 1871
subst 1868 1850 810 1870 1872
subst 813 1850 9 1867 1873
mp 1862 1864 1874
mp 36 222 1875
intro 1876
intro 1877
gen 1878
mp 1854 1861 1879
gen 1880
gen 1881
mp 41 1849 1882
intro 1883
+ 107 18
= 1885 1
+ 1481 5
= 1887 1
+ 1321 1
+ 17 107
+ 1890 1
+ 17 108
= 1891 1892
spec 1307 17 1308
spec 1893 1 1894
= 1887 13
spec 826 5 827
refl 19
law 1898
subst 1896 18 1321 1897 1899
subst 1888 1889 31 1895 1900
= 1 1887
+ 1481 1
+ 107 25
= 1903 1904
= 1281 1265
all 1906
spec 23 17 222
spec 1907 5 1908
spec 1905 1 1909
subst 1902 19 20 1910 1899
subst 1886 19 31 1901 1911
gen 1912
gen 1913
gen 1914
mp 35 1884 1915
intro 1916
+ 17 13
+ 460 17
= 1 1919
spec 1907 1 1908
spec 1306 5 1921
refl 26
law 1923
subst 1920 26 1918 1922 1924
= 1885 108
refl 20
law 1927
subst 1926 8 13 731 1928
subst 1886 1918 26 1925 1929
subst 1888 20 26 1930 1910
gen 1931
gen 1932
gen 1933
mp 30 1917 1934
intro 1935
+ 18 166
+ 17 697
= 1937 1938
imp 21 1939
all 1940
+ 8 0
+ 5 515
= 1942 1943
ind 21
+ 18 0
= 1946 1
= 18 25
= 1 517
refl 515
law 1950
subst 1949 515 1 521 1951
refl 8
law 1953
subst 1948 1 515 1952 1954
add0 8
law 1956
subst 1947 8 1943 1955 1957
mp 1944 1945 1958
+ 1481 6
= 1960 1
s 19
s 1887
= 1963 1
s 20
s 1885
= 1966 1
+ 17 9
+ 107 1556
= 1969 108
= 1 711
subst 1971 697 9 1606 779
refl 1968
law 1973
subst 1970 9 697 1972 1974
= 1 1969
addS 17 8
law 1977
subst 1976 1968 1965 1978 1974
subst 1967 1968 1938 1975 1979
= 1963 166
refl 1962
law 1982
subst 1981 19 20 222 1983
subst 1964 1965 1938 1980 1984
addS 18 1
law 1986
subst 1961 1962 1938 1985 1987
intro 1988
gen 1989
mp 1941 1959 1990
gen 1991
gen 1992
mp 24 1936 1993
intro 1994
+ 166 5
= 697 1996
imp 14 1997
all 1998
= 515 2
ind 14
+ 0 5
= 1 2002
refl 2
law 2004
subst 2003 2 1 1379 2005
subst 1367 1 2 2006 521
mp 2000 2001 2007
= 1556 1
s 13
+ 6 17
= 1 2011
spec 11 1 222
spec 10 5 2013
refl 1996
law 2015
subst 2012 1996 2010 2014 2016
= 1556 166
refl 9
law 2019
subst 2018 8 13 222 2020
subst 2009 2010 1996 2017 2021
subst 712 9 1996 2022 1606
intro 2023
gen 2024
mp 1999 2008 2025
gen 2026
mp 16 1995 2027
intro 2028
+ 6 166
s 697
= 2030 2031
imp 10 2032
all 2033
+ 166 0
= 2035 516
ind 10
+ 6 0
= 2038 1
subst 628 1 515 1952 236
add0 166
law 2041
subst 2039 166 516 2040 2042
mp 2036 2037 2043
+ 141 6
= 2045 1
s 7
s 713
= 2048 1
s 9
s 1556
= 2051 166
refl 2050
law 2053
subst 2052 9 697 1972 2054
= 2048 166
refl 2047
law 2057
subst 2056 7 9 222 2058
subst 2049 2050 2031 2055 2059
addS 6 1
law 2061
subst 2046 2047 2031 2060 2062
intro 2063
gen 2064
mp 2034 2044 2065
gen 2066
mp 12 2029 2067
intro 2068
+ 0 166
= 2070 166
imp 3 2071
all 2072
+ 0 0
= 2074 0
ind 3
add0 0
law 2077
mp 2075 2076 2078
+ 0 6
= 2080 1
s 2
s 2002
= 2083 166
refl 2082
law 2085
subst 2084 2 1 222 2086
addS 0 1
law 2088
subst 2081 2082 166 2087 2089
intro 2090
gen 2091
mp 2073 2079 2092
mp 4 2069 2093"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n0) * n2) = (Nat.succ n1)) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (Nat.succ n1)) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) * n2) = (Nat.succ n1))) → (∃ n2 : Nat, (((Nat.succ n0) + n2) = (Nat.succ n1)))))) :=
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
