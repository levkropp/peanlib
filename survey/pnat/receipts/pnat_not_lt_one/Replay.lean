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
  peanis_table% "v n1
s 0
s 1
v n0
+ 2 3
z
s 5
= 4 6
bot
imp 7 8
all 9
imp 10 8
imp 11 8
all 12"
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
= 2 5
bot
imp 88 89
all 90
imp 91 89
all 92
v n3
+ 94 1
= 95 17
imp 96 89
all 97
imp 98 89
= 25 5
imp 100 89
all 101
imp 102 89
= 95 5
imp 104 89
all 105
imp 106 89
imp 103 107
imp 99 108
all 109
all 110
all 111
s 17
+ 113 1
= 114 6
imp 115 89
all 116
imp 117 89
imp 103 118
all 119
all 120
= 7 5
imp 122 89
all 123
imp 124 89
imp 125 89
all 126
+ 51 1
= 128 6
imp 129 89
all 130
imp 131 89
all 132
s 6
+ 134 1
= 135 6
imp 136 89
all 137
imp 138 89
s 1
hyp
spec 126 140 141
= 135 51
imp 143 89
all 144
imp 145 89
s 113
+ 147 1
= 148 51
imp 149 89
all 150
imp 151 89
= 128 5
imp 153 89
all 154
imp 155 89
= 148 5
imp 157 89
all 158
imp 159 89
imp 156 160
imp 152 161
s 94
s 163
+ 164 1
= 165 17
imp 166 89
all 167
imp 168 89
= 165 5
imp 170 89
all 171
imp 172 89
imp 103 173
imp 169 174
all 175
s 140
spec 111 177 141
spec 176 51 178
spec 162 140 179
mp 146 180 141
spec 132 1 141
mp 132 181 182
mp 139 142 183
intro 184
gen 185
intro 186
imp 92 132
spec 120 0 141
spec 188 1 189
spec 92 1 141
mp 92 190 191
gen 192
mp 133 187 193
intro 194
= 140 0
nz 1
law 197
+ 5 140
+ 5 0
= 199 200
+ 1 6
+ 1 0
= 202 203
= 6 0
imp 204 205
+ 1 113
= 207 13
= 113 5
imp 208 209
all 210
spec 46 140 141
spec 211 0 212
spec 206 5 213
+ 17 6
= 215 1
+ 113 5
= 217 1
+ 17 0
= 1 219
add0 5
law 221
refl 200
law 223
subst 220 200 5 222 224
subst 218 5 200 225 141
+ 51 13
= 1 217
+ 51 5
+ 229 1
+ 51 17
+ 231 5
= 232 1
+ 51 8
+ 51 18
= 235 128
= 25 42
spec 15 5 141
spec 237 1 238
refl 234
law 240
subst 236 8 13 239 241
+ 231 1
+ 51 25
= 243 244
= 230 234
all 246
spec 23 51 141
spec 247 5 248
spec 245 1 249
subst 233 234 227 242 250
= 217 13
= 113 1
+ 5 51
spec 237 51 238
+ 17 51
= 1 256
= 256 1
s 200
s 219
= 260 140
refl 259
law 262
subst 261 200 5 222 263
addS 5 0
law 265
subst 258 259 6 264 266
refl 254
law 268
subst 257 254 6 267 269
subst 253 254 229 255 270
refl 7
law 272
subst 252 6 229 271 273
subst 218 230 227 251 274
subst 228 7 227 275 273
+ 5 128
+ 17 229
= 278 1
+ 17 128
= 280 244
+ 94 8
+ 5 95
= 282 283
all 284
spec 34 5 141
spec 285 51 286
spec 281 1 287
subst 279 234 227 242 288
= 215 25
= 6 1
+ 1 51
spec 15 1 141
spec 14 51 293
= 1 254
= 254 1
s 203
= 259 140
add0 1
law 299
refl 297
law 301
subst 298 203 1 300 302
addS 1 0
law 304
subst 296 297 140 303 305
refl 292
law 307
subst 295 292 140 306 308
subst 291 292 128 294 309
refl 199
law 311
subst 290 140 128 310 312
subst 216 277 227 289 313
subst 216 227 7 276 314
subst 216 7 200 226 315
mp 201 214 316
mp 196 198 317
mp 89 141 318
intro 319
gen 320
mp 124 141 321
intro 322
dne 323
intro 324
gen 325
mp 127 195 326
intro 327
+ 163 1
= 329 113
imp 330 89
all 331
imp 332 89
spec 331 1 141
+ 163 5
= 335 140
= 1 17
+ 94 5
= 1 338
refl 25
law 340
subst 339 25 5 141 341
refl 5
law 343
subst 337 5 25 342 344
= 335 1
+ 51 42
s 25
s 338
= 1 349
= 349 1
+ 42 51
+ 5 94
+ 353 51
= 354 1
+ 1 231
= 277 234
spec 34 1 141
spec 33 51 358
spec 357 17 359
+ 1 256
+ 94 51
+ 5 362
= 363 8
+ 1 94
= 95 365
spec 15 17 141
spec 366 51 367
refl 361
law 369
subst 364 256 231 368 370
+ 353 1
= 372 283
spec 23 1 141
spec 22 17 374
spec 373 51 375
subst 355 361 356 371 376
subst 355 356 347 360 377
s 42
= 1 354
+ 42 0
s 381
+ 353 0
s 383
= 384 140
add0 42
law 386
refl 382
law 388
subst 385 381 42 387 389
addS 42 0
law 391
subst 355 382 379 390 392
refl 352
law 394
subst 380 352 379 393 395
= 349 140
spec 366 1 367
refl 348
law 399
subst 397 25 42 398 400
subst 351 379 352 396 401
subst 351 352 347 378 402
subst 350 348 347 403 400
+ 51 94
+ 405 5
= 406 1
+ 51 338
= 408 128
refl 244
law 410
subst 409 25 42 398 411
+ 405 1
+ 51 95
= 413 414
spec 247 17 248
spec 415 1 416
subst 407 244 347 412 417
= 335 13
= 163 1
= 1 362
= 362 1
+ 94 0
s 423
= 424 140
add0 17
law 426
refl 260
law 428
subst 425 219 17 427 429
addS 17 0
law 431
subst 422 260 113 430 432
refl 256
law 434
subst 421 256 113 433 435
subst 420 256 231 368 436
refl 114
law 438
subst 419 113 231 437 439
subst 346 243 347 418 440
subst 346 347 348 404 441
subst 336 25 5 345 442
mp 115 334 443
intro 444
mp 333 141 445
intro 446
gen 447
mp 102 141 448
intro 449
dne 450
intro 451
gen 452
gen 453
mp 121 328 454
intro 455
v n4
+ 457 1
= 458 17
imp 459 89
all 460
imp 461 89
v n5
+ 463 1
= 464 94
imp 465 89
all 466
imp 467 89
+ 457 8
= 469 17
spec 466 8 141
+ 463 18
= 472 1
= 1 94
+ 457 5
= 1 475
refl 95
law 477
subst 476 95 17 141 478
refl 17
law 480
subst 474 17 95 479 481
= 472 13
= 1 457
+ 463 17
= 1 485
refl 475
law 487
subst 486 475 94 141 488
refl 94
law 490
subst 484 94 475 489 491
+ 5 457
+ 1 493
+ 475 1
+ 485 5
= 1 496
= 496 1
+ 493 1
+ 17 463
+ 500 5
= 501 1
+ 1 457
+ 5 503
spec 285 1 286
spec 32 457 505
+ 5 458
+ 463 5
+ 17 508
= 509 25
+ 1 463
= 464 511
spec 15 457 141
spec 512 1 513
refl 507
law 515
subst 510 458 503 514 516
+ 500 1
+ 17 464
= 518 519
+ 338 1
= 521 282
all 522
spec 23 5 141
spec 523 457 524
spec 520 1 525
subst 502 507 504 517 526
subst 502 504 494 506 527
= 496 13
spec 512 5 513
refl 495
law 531
subst 529 475 493 530 532
subst 498 499 494 528 533
subst 497 495 494 534 532
+ 457 13
+ 5 17
+ 463 537
= 538 1
+ 1 475
+ 5 485
= 541 8
refl 540
law 543
subst 542 475 493 530 544
+ 463 8
+ 5 464
= 546 547
v n6
+ 549 8
+ 549 1
+ 5 551
= 550 552
all 553
spec 34 457 141
spec 554 1 555
spec 548 5 556
subst 539 540 494 545 557
= 472 464
refl 469
law 560
subst 559 8 13 239 561
subst 473 536 494 558 562
subst 473 494 495 535 563
subst 483 475 94 492 564
subst 473 95 17 482 565
mp 470 471 566
intro 567
mp 468 141 568
intro 569
gen 570
mp 98 141 571
intro 572
dne 573
mp 462 141 574
intro 575
gen 576
mp 98 141 577
intro 578
dne 579
intro 580
intro 581
gen 582
gen 583
gen 584
mp 112 456 585
intro 586
spec 90 1 141
spec 3 1 141
mp 3 588 589
intro 590
gen 591
mp 93 587 592
intro 593
* 69 140
* 5 140
* 17 596
= 595 597
imp 84 598
all 599
* 59 0
* 1 0
* 5 602
= 601 603
ind 84
* 69 0
= 606 1
= 0 1
* 5 0
* 17 0
= 610 70
= 1 609
mul0 1
law 613
refl 602
law 615
subst 612 602 0 614 616
refl 609
law 618
subst 611 0 602 617 619
= 1 610
mul0 5
law 622
subst 621 609 0 623 619
subst 608 609 603 620 624
mul0 59
law 626
subst 607 0 603 625 627
mp 604 605 628
* 94 17
* 630 6
= 631 1
+ 82 69
* 630 5
+ 634 630
= 635 1
+ 83 69
* 94 69
+ 638 630
= 639 1
+ 59 5
* 17 641
+ 69 17
* 94 643
* 94 1
= 644 645
* 17 6
= 1 647
mulS 5 1
law 649
refl 596
law 651
subst 648 596 641 650 652
refl 642
law 654
subst 646 641 596 653 655
= 1 644
+ 69 1
* 94 658
+ 638 645
= 659 660
* 457 8
* 457 5
* 457 1
+ 663 664
= 662 665
all 666
spec 74 17 141
spec 667 59 668
spec 661 5 669
subst 657 642 637 670 655
subst 640 642 597 656 671
+ 1 630
= 635 673
refl 633
law 675
subst 674 82 83 141 676
subst 636 637 597 672 677
mulS 69 1
law 679
subst 632 633 597 678 680
intro 681
gen 682
mp 600 629 683
gen 684
gen 685
mp 87 594 686
intro 687
+ 94 17
* 689 5
= 690 1
* 1 18
* 5 689
= 693 1
* 1 17
+ 695 64
* 5 94
* 5 17
+ 697 698
= 699 1
+ 70 64
* 94 5
+ 702 698
+ 702 1
= 703 704
spec 66 1 141
spec 65 5 706
refl 701
law 708
subst 705 64 59 707 709
+ 1 698
= 699 711
spec 65 17 706
refl 696
law 714
subst 712 695 70 713 715
subst 700 701 77 710 716
* 5 95
+ 697 59
= 718 719
spec 74 1 141
spec 73 17 721
spec 720 5 722
subst 694 696 77 717 723
* 689 1
* 1 689
= 725 726
spec 66 18 141
spec 727 1 728
subst 691 692 77 724 729
gen 730
gen 731
gen 732
mp 81 688 733
intro 734
* 17 199
* 17 140
+ 69 737
= 736 738
imp 72 739
all 740
* 5 203
+ 59 609
= 742 743
ind 72
* 17 200
= 746 1
= 69 1
+ 59 0
+ 69 0
= 750 658
refl 749
law 752
subst 751 0 609 624 753
= 1 750
add0 59
law 756
subst 755 749 59 757 753
subst 748 749 743 754 758
= 746 70
refl 742
law 761
subst 760 203 1 300 762
subst 747 59 743 759 763
mp 744 745 764
* 94 215
= 766 1
* 17 9
s 18
* 94 769
= 770 1
+ 68 17
* 94 18
+ 773 94
= 774 1
+ 71 17
+ 630 702
+ 777 94
= 778 1
+ 70 17
+ 69 780
+ 702 94
+ 630 782
+ 630 1
= 783 784
* 94 6
= 1 786
mulS 17 1
law 788
refl 737
law 790
subst 787 737 780 789 791
refl 781
law 793
subst 785 780 737 792 794
+ 777 1
+ 630 704
= 796 797
* 457 94
+ 799 5
+ 800 1
+ 799 8
= 801 802
all 803
spec 23 69 141
spec 804 70 805
spec 798 17 806
subst 779 781 738 795 807
= 774 365
refl 772
law 810
subst 809 68 71 141 811
subst 775 776 738 808 812
mulS 17 8
law 814
subst 771 772 738 813 815
= 766 645
addS 5 1
law 818
refl 736
law 820
subst 817 199 9 819 821
subst 767 768 738 816 822
intro 823
gen 824
mp 741 765 825
gen 826
gen 827
mp 75 735 828
intro 829
* 140 5
= 596 831
imp 65 832
all 833
= 602 48
ind 65
= 609 1
* 0 5
= 1 838
spec 49 1 141
refl 48
law 841
subst 839 48 0 840 842
subst 837 0 48 843 614
mp 835 836 844
= 647 1
= 643 1
+ 64 5
* 6 17
= 1 849
spec 62 1 141
spec 61 5 851
refl 831
law 853
subst 850 831 848 852 854
= 643 42
refl 641
law 857
subst 856 59 64 141 858
subst 847 848 831 855 859
subst 846 641 831 860 650
intro 861
gen 862
mp 834 845 863
gen 864
mp 67 830 865
intro 866
* 6 140
+ 596 140
= 868 869
imp 61 870
all 871
* 140 0
+ 602 0
= 873 874
ind 61
* 6 0
= 877 1
+ 609 0
= 1 879
add0 602
law 881
refl 874
law 883
subst 880 874 602 882 884
subst 608 602 874 885 617
mul0 140
law 887
subst 878 0 874 886 888
mp 875 876 889
* 113 6
= 891 1
+ 58 6
* 113 5
+ 894 113
= 895 1
+ 60 6
+ 69 5
+ 898 113
= 899 1
+ 60 5
s 901
+ 898 17
s 903
= 904 1
+ 641 1
s 906
+ 643 5
s 908
= 909 1
+ 641 140
+ 643 6
= 912 202
refl 911
law 914
subst 913 641 596 653 915
= 1 912
addS 641 1
law 918
subst 917 911 907 919 915
subst 910 911 869 916 920
= 904 140
+ 898 1
+ 658 5
= 923 924
+ 630 5
+ 926 1
+ 784 5
= 927 928
all 929
spec 29 59 141
spec 930 1 931
spec 925 5 932
refl 902
law 934
subst 922 901 906 933 935
subst 905 907 869 921 936
addS 60 5
law 938
subst 900 902 869 937 939
= 895 207
refl 893
law 942
subst 941 58 60 141 943
subst 896 897 869 940 944
mulS 6 1
law 946
subst 892 893 869 945 947
intro 948
gen 949
mp 872 890 950
gen 951
mp 63 867 952
intro 953
* 51 140
= 955 140
imp 56 956
all 957
* 51 0
= 959 0
ind 56
mul0 51
law 962
mp 960 961 963
* 51 6
= 965 1
+ 55 51
* 51 5
+ 968 51
= 969 1
+ 55 0
s 971
+ 968 0
s 973
= 974 1
s 55
s 968
= 977 140
refl 976
law 979
subst 978 55 1 141 980
= 974 140
add0 55
law 983
refl 972
law 985
subst 982 971 55 984 986
subst 975 976 140 981 987
addS 55 0
law 989
subst 970 972 140 988 990
mulS 51 1
law 992
subst 966 967 140 991 993
intro 994
gen 995
mp 958 964 996
mp 57 954 997
intro 998
* 5 51
= 1000 1
+ 602 1
+ 609 5
= 1003 1
= 1003 13
refl 1002
law 1006
subst 1005 602 0 614 1007
subst 1004 2 1 589 1008
mulS 1 0
law 1010
subst 1001 1002 1 1009 1011
gen 1012
mp 54 999 1013
intro 1014
* 0 140
= 1016 0
imp 49 1017
all 1018
* 0 0
= 1020 0
ind 49
mul0 0
law 1023
mp 1021 1022 1024
* 0 6
= 1026 1
+ 48 0
+ 838 0
= 1029 1
add0 48
law 1031
subst 1030 48 0 141 1032
mulS 0 1
law 1034
subst 1027 1028 0 1033 1035
intro 1036
gen 1037
mp 1019 1025 1038
mp 50 1015 1039
intro 1040
= 95 25
= 94 17
imp 1042 1043
= 458 8
= 457 5
imp 1045 1046
all 1047
spec 40 17 141
spec 1048 5 1049
spec 1044 1 1050
= 338 1
= 353 1
spec 14 5 293
subst 1053 13 8 1054 141
subst 1052 42 8 1055 398
mp 36 1051 1056
intro 1057
gen 1058
gen 1059
gen 1060
mp 47 1041 1061
intro 1062
+ 17 140
= 1064 199
imp 1065 37
imp 38 1066
all 1067
= 200 203
= 5 1
imp 1069 1070
ind 38
= 17 1
= 219 1
subst 1074 203 1 300 141
subst 1073 200 1 1075 225
intro 1076
mp 1071 1072 1077
= 348 9
inj 25 8
law 1080
+ 94 6
= 1082 1
subst 1083 199 9 819 141
= 1 1082
addS 17 1
law 1086
refl 1064
law 1088
subst 1085 1064 348 1087 1089
subst 351 1064 9 1084 1090
mp 1079 1081 1091
mp 36 141 1092
intro 1093
intro 1094
gen 1095
mp 1068 1078 1096
gen 1097
gen 1098
mp 41 1063 1099
intro 1100
+ 94 18
= 1102 1
+ 689 5
= 1104 1
+ 537 1
+ 17 94
+ 1107 1
+ 17 95
= 1108 1109
spec 523 17 524
spec 1110 1 1111
= 1104 13
spec 366 5 367
refl 19
law 1115
subst 1113 18 537 1114 1116
subst 1105 1106 31 1112 1117
= 1 1104
+ 689 1
+ 94 25
= 1120 1121
= 495 469
all 1123
spec 23 17 141
spec 1124 5 1125
spec 1122 1 1126
subst 1119 19 20 1127 1116
subst 1103 19 31 1118 1128
gen 1129
gen 1130
gen 1131
mp 35 1101 1132
intro 1133
+ 17 13
+ 338 17
= 1 1136
spec 1124 1 1125
spec 522 5 1138
refl 26
law 1140
subst 1137 26 1135 1139 1141
= 1102 95
refl 20
law 1144
subst 1143 8 13 239 1145
subst 1103 1135 26 1142 1146
subst 1105 20 26 1147 1127
gen 1148
gen 1149
gen 1150
mp 30 1134 1151
intro 1152
+ 18 140
+ 17 199
= 1154 1155
imp 21 1156
all 1157
+ 8 0
+ 5 203
= 1159 1160
ind 21
+ 18 0
= 1163 1
= 18 25
= 1 200
refl 203
law 1167
subst 1166 203 1 300 1168
refl 8
law 1170
subst 1165 1 203 1169 1171
add0 8
law 1173
subst 1164 8 1160 1172 1174
mp 1161 1162 1175
+ 689 6
= 1177 1
s 19
s 1104
= 1180 1
s 20
s 1102
= 1183 1
+ 17 9
+ 94 769
= 1186 95
= 1 215
subst 1188 199 9 819 312
refl 1185
law 1190
subst 1187 9 199 1189 1191
= 1 1186
addS 17 8
law 1194
subst 1193 1185 1182 1195 1191
subst 1184 1185 1155 1192 1196
= 1180 140
refl 1179
law 1199
subst 1198 19 20 141 1200
subst 1181 1182 1155 1197 1201
addS 18 1
law 1203
subst 1178 1179 1155 1202 1204
intro 1205
gen 1206
mp 1158 1176 1207
gen 1208
gen 1209
mp 24 1153 1210
intro 1211
+ 140 5
= 199 1213
imp 14 1214
all 1215
= 203 2
ind 14
= 200 1
+ 0 5
= 1 1220
refl 2
law 1222
subst 1221 2 1 589 1223
subst 1219 1 2 1224 300
mp 1217 1218 1225
= 769 1
s 13
+ 6 17
= 1 1229
spec 11 1 141
spec 10 5 1231
refl 1213
law 1233
subst 1230 1213 1228 1232 1234
= 769 140
refl 9
law 1237
subst 1236 8 13 141 1238
subst 1227 1228 1213 1235 1239
subst 216 9 1213 1240 819
intro 1241
gen 1242
mp 1216 1226 1243
gen 1244
mp 16 1212 1245
intro 1246
+ 6 140
s 199
= 1248 1249
imp 10 1250
all 1251
+ 140 0
= 1253 297
ind 10
+ 6 0
= 1256 1
= 6 140
refl 140
law 1259
subst 1258 1 203 1169 1260
add0 140
law 1262
subst 1257 140 297 1261 1263
mp 1254 1255 1264
+ 113 6
= 1266 1
s 7
s 217
= 1269 1
s 9
s 769
= 1272 140
refl 1271
law 1274
subst 1273 9 199 1189 1275
= 1269 140
refl 1268
law 1278
subst 1277 7 9 141 1279
subst 1270 1271 1249 1276 1280
addS 6 1
law 1282
subst 1267 1268 1249 1281 1283
intro 1284
gen 1285
mp 1252 1265 1286
gen 1287
mp 12 1247 1288
intro 1289
+ 0 140
= 1291 140
imp 3 1292
all 1293
+ 0 0
= 1295 0
ind 3
add0 0
law 1298
mp 1296 1297 1299
+ 0 6
= 1301 1
s 2
s 1220
= 1304 140
refl 1303
law 1306
subst 1305 2 1 141 1307
addS 0 1
law 1309
subst 1302 1303 140 1308 1310
intro 1311
gen 1312
mp 1294 1300 1313
mp 4 1290 1314"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ n0)) + n1) = (Nat.succ 0)) → False)) → False) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ n0)) + n1) = (Nat.succ 0))) → False)) :=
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
