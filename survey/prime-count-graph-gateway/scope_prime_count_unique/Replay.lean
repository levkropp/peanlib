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
v n1
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
s 12
+ 22 2
v n7
= 23 24
imp 25 8
all 26
imp 27 8
s 4
+ 29 2
v n3
* 22 31
s 32
= 30 33
imp 34 8
all 35
imp 36 8
v n4
* 2 33
+ 39 4
= 38 40
imp 41 8
all 42
imp 43 8
imp 44 8
imp 37 45
imp 46 8
s 1
+ 48 2
= 49 12
imp 50 8
all 51
imp 52 8
* 4 2
= 54 31
imp 55 8
all 56
imp 57 8
= 2 1
imp 59 8
= 2 12
imp 60 61
imp 58 62
all 63
imp 64 8
imp 53 65
imp 66 8
s 29
+ 68 2
s 22
* 70 31
s 71
= 69 72
imp 73 8
all 74
imp 75 8
* 2 72
+ 77 29
= 38 78
imp 79 8
all 80
imp 81 8
imp 82 8
imp 76 83
imp 84 8
imp 67 85
imp 67 8
= 30 72
imp 88 8
all 89
imp 90 8
+ 77 4
= 38 92
imp 93 8
all 94
imp 95 8
imp 96 8
imp 91 97
imp 98 8
imp 87 99
imp 100 8
imp 86 101
imp 102 8
imp 47 103
imp 28 104
all 105
all 106
s 38
+ 108 2
v n5
s 110
* 111 4
s 112
= 109 113
imp 114 8
all 115
imp 116 8
* 2 113
+ 118 38
= 12 119
imp 120 8
all 121
imp 122 8
imp 123 8
imp 117 124
imp 125 8
imp 126 8
imp 107 127
imp 128 8
imp 129 8
imp 21 130
imp 131 8
imp 132 8
all 133
imp 134 8
imp 135 8
all 136
imp 137 8
s 31
+ 139 2
= 140 113
imp 141 8
all 142
imp 143 8
+ 118 31
= 12 145
imp 146 8
all 147
imp 148 8
imp 149 8
imp 144 150
imp 151 8
imp 152 8
imp 107 153
imp 154 8
imp 155 8
imp 21 156
imp 157 8
imp 158 8
all 159
imp 160 8
imp 161 8
all 162
imp 163 8
= 4 2
imp 164 165
imp 138 166
all 167
all 168
all 169"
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
= 8 6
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
+ 127 17
+ 133 1
+ 112 5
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
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
s 17
+ 159 1
= 160 6
imp 161 89
all 162
imp 163 89
imp 108 164
all 165
all 166
= 7 5
imp 168 89
all 169
imp 170 89
imp 171 89
all 172
= 1 0
imp 174 89
s 1
= 5 176
imp 177 89
all 178
imp 179 89
imp 175 180
all 181
imp 108 89
= 8 17
imp 184 89
all 185
imp 186 89
imp 183 187
all 188
all 189
imp 104 89
= 160 5
imp 192 89
all 193
imp 194 89
imp 191 195
imp 108 196
all 197
all 198
imp 187 104
imp 108 200
all 201
all 202
= 7 17
imp 204 89
all 205
imp 206 89
imp 183 207
all 208
all 209
s 127
+ 211 1
v n5
s 213
= 212 214
imp 215 89
all 216
imp 217 89
* 211 5
+ 219 112
= 220 213
* 211 1
+ 222 17
= 223 213
imp 224 187
imp 221 225
imp 218 226
all 227
all 228
all 229
all 230
all 231
all 232
s 112
= 160 234
imp 235 89
all 236
imp 237 89
* 234 1
+ 239 17
= 240 127
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 7 234
imp 248 89
all 249
imp 250 89
+ 239 5
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 251 257
imp 258 89
imp 259 104
imp 247 260
all 261
all 262
all 263
all 264
* 159 112
s 266
= 7 267
imp 268 89
all 269
imp 270 89
* 1 267
+ 272 5
= 127 273
imp 274 89
all 275
imp 276 89
imp 277 89
imp 271 278
imp 279 89
* 267 1
+ 281 5
= 282 127
imp 283 89
all 284
imp 285 89
imp 286 89
imp 271 287
imp 288 89
imp 280 289
all 290
all 291
all 292
all 293
* 234 127
s 295
= 160 296
imp 297 89
all 298
imp 299 89
* 1 296
+ 301 17
= 213 302
imp 303 89
all 304
imp 305 89
imp 306 89
imp 300 307
imp 308 89
= 7 296
imp 310 89
all 311
imp 312 89
+ 301 5
= 213 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 313 319
imp 320 89
imp 321 104
imp 309 322
all 323
all 324
all 325
all 326
all 327
+ 51 1
* 51 5
s 330
= 329 331
imp 332 89
all 333
imp 334 89
* 1 331
+ 336 0
= 17 337
imp 338 89
all 339
imp 340 89
imp 341 89
imp 335 342
imp 343 89
= 160 0
imp 345 89
all 346
imp 347 89
s 51
+ 349 1
= 350 17
imp 351 89
all 352
imp 353 89
= 59 112
imp 355 89
all 356
imp 357 89
= 1 51
imp 359 89
= 1 17
imp 360 361
imp 358 362
all 363
imp 364 89
imp 354 365
imp 366 89
s 6
+ 368 1
s 159
* 370 112
s 371
= 369 372
imp 373 89
all 374
imp 375 89
* 1 372
+ 377 6
= 127 378
imp 379 89
all 380
imp 381 89
imp 382 89
imp 376 383
imp 384 89
imp 367 385
imp 367 89
= 7 372
imp 388 89
all 389
imp 390 89
+ 377 5
= 127 392
imp 393 89
all 394
imp 395 89
imp 396 89
imp 391 397
imp 398 89
imp 387 399
imp 400 89
imp 386 401
imp 402 89
imp 280 403
imp 348 404
all 405
all 406
+ 234 1
= 408 331
imp 409 89
all 410
imp 411 89
+ 336 112
= 17 413
imp 414 89
all 415
imp 416 89
imp 417 89
imp 412 418
imp 419 89
imp 420 89
imp 407 421
imp 422 89
imp 423 89
imp 344 424
imp 425 89
imp 426 89
all 427
imp 428 89
imp 429 89
all 430
imp 431 89
imp 432 174
all 433
= 329 6
imp 435 89
all 436
imp 437 89
all 438
= 252 17
imp 440 89
all 441
imp 442 89
imp 443 89
imp 251 444
imp 445 89
imp 446 89
all 447
imp 448 89
all 449
all 450
imp 289 280
all 452
all 453
all 454
all 455
imp 280 89
all 457
imp 458 89
all 459
all 460
all 461
v n6
s 463
= 160 464
imp 465 89
all 466
imp 467 89
imp 468 404
all 469
all 470
s 211
* 472 5
s 473
= 408 474
imp 475 89
all 476
imp 477 89
* 1 474
+ 479 112
= 17 480
imp 481 89
all 482
imp 483 89
imp 484 89
imp 478 485
imp 486 89
imp 487 89
imp 471 488
imp 489 89
imp 490 89
imp 344 491
imp 492 89
imp 493 89
all 494
imp 495 89
imp 496 89
all 497
imp 498 89
v n7
= 160 500
imp 501 89
all 502
imp 503 89
imp 504 404
all 505
all 506
* 214 5
s 508
= 408 509
imp 510 89
all 511
imp 512 89
* 1 509
+ 514 112
= 17 515
imp 516 89
all 517
imp 518 89
imp 519 89
imp 513 520
imp 521 89
imp 522 89
imp 507 523
imp 524 89
imp 525 89
imp 344 526
imp 527 89
imp 528 89
all 529
imp 530 89
imp 531 89
all 532
imp 533 89
= 350 112
imp 535 89
all 536
imp 537 89
= 59 127
imp 539 89
all 540
imp 541 89
= 1 112
imp 360 543
imp 542 544
all 545
imp 546 89
imp 538 547
imp 548 89
imp 549 177
imp 549 89
imp 551 104
imp 552 89
imp 550 553
imp 554 89
imp 555 89
imp 534 556
imp 557 89
imp 558 89
all 559
imp 560 89
imp 499 561
all 562
all 563
= 212 509
imp 565 89
all 566
imp 567 89
+ 514 127
= 17 569
imp 570 89
all 571
imp 572 89
imp 573 89
imp 568 574
imp 575 89
imp 576 89
imp 507 577
imp 578 89
imp 579 89
imp 344 580
imp 581 89
imp 582 89
all 583
imp 584 89
imp 585 89
all 586
imp 587 89
imp 534 104
imp 588 589
all 590
all 591
s 500
= 160 593
imp 594 89
all 595
imp 596 89
imp 597 404
all 598
all 599
s 214
* 601 5
s 602
= 212 603
imp 604 89
all 605
imp 606 89
* 1 603
+ 608 127
= 17 609
imp 610 89
all 611
imp 612 89
imp 613 89
imp 607 614
imp 615 89
imp 616 89
imp 600 617
imp 618 89
imp 619 89
imp 344 620
imp 621 89
imp 622 89
all 623
imp 624 89
imp 625 89
all 626
imp 627 89
= 408 603
imp 629 89
all 630
imp 631 89
+ 608 112
= 17 633
imp 634 89
all 635
imp 636 89
imp 637 89
imp 632 638
imp 639 89
imp 640 89
imp 600 641
imp 642 89
imp 643 89
imp 344 644
imp 645 89
imp 646 89
all 647
imp 648 89
imp 649 89
all 650
imp 651 89
imp 652 104
imp 628 653
all 654
all 655
imp 592 656
all 657
= 212 331
imp 659 89
all 660
imp 661 89
+ 336 127
= 17 663
imp 664 89
all 665
imp 666 89
imp 667 89
imp 662 668
imp 669 89
imp 670 89
imp 407 671
imp 672 89
imp 673 89
imp 344 674
imp 675 89
imp 676 89
all 677
imp 678 89
imp 679 89
all 680
imp 681 89
imp 432 104
imp 682 683
all 684
all 685
ind 592
= 17 1
= 1 5
hyp
spec 433 1 690
mp 432 691 690
refl 1
law 693
subst 689 1 0 692 694
spec 433 5 690
mp 682 696 690
subst 688 0 1 695 697
intro 698
intro 699
gen 700
gen 701
mp 686 687 702
v n8
= 160 704
imp 705 89
all 706
imp 707 89
imp 708 404
all 709
all 710
* 464 5
s 712
= 408 713
imp 714 89
all 715
imp 716 89
* 1 713
+ 718 112
= 17 719
imp 720 89
all 721
imp 722 89
imp 723 89
imp 717 724
imp 725 89
imp 726 89
imp 711 727
imp 728 89
imp 729 89
imp 344 730
imp 731 89
imp 732 89
all 733
imp 734 89
imp 735 89
all 736
imp 737 89
= 350 127
imp 739 89
all 740
imp 741 89
= 59 213
imp 743 89
all 744
imp 745 89
= 1 127
imp 360 747
imp 746 748
all 749
imp 750 89
imp 742 751
imp 752 89
= 17 176
imp 753 754
imp 753 89
imp 756 688
imp 757 89
imp 755 758
imp 759 89
imp 760 89
imp 738 761
imp 762 89
imp 763 89
all 764
s 704
= 160 766
imp 767 89
all 768
imp 769 89
imp 770 404
all 771
all 772
s 464
* 774 5
s 775
= 408 776
imp 777 89
all 778
imp 779 89
* 1 776
+ 781 112
= 17 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 780 787
imp 788 89
imp 789 89
imp 773 790
imp 791 89
imp 792 89
imp 344 793
imp 794 89
imp 795 89
all 796
imp 797 89
imp 798 89
all 799
imp 800 89
v n9
= 160 802
imp 803 89
all 804
imp 805 89
imp 806 404
all 807
all 808
* 593 5
s 810
= 408 811
imp 812 89
all 813
imp 814 89
* 1 811
+ 816 112
= 17 817
imp 818 89
all 819
imp 820 89
imp 821 89
imp 815 822
imp 823 89
imp 824 89
imp 809 825
imp 826 89
imp 827 89
imp 344 828
imp 829 89
imp 830 89
all 831
imp 832 89
imp 833 89
all 834
imp 835 89
= 350 213
imp 837 89
all 838
imp 839 89
= 59 463
imp 841 89
all 842
imp 843 89
= 1 213
imp 360 845
imp 844 846
all 847
imp 848 89
imp 840 849
imp 850 89
imp 851 177
imp 851 89
imp 853 104
imp 854 89
imp 852 855
imp 856 89
imp 857 89
imp 836 858
imp 859 89
imp 860 89
all 861
imp 862 89
imp 801 863
spec 563 17 690
spec 864 5 865
mp 628 866 690
imp 851 754
imp 853 688
imp 869 89
imp 868 870
imp 871 89
imp 872 89
imp 836 873
imp 874 89
imp 875 89
all 876
= 212 776
imp 878 89
all 879
imp 880 89
+ 781 127
= 17 882
imp 883 89
all 884
imp 885 89
imp 886 89
imp 881 887
imp 888 89
imp 889 89
imp 773 890
imp 891 89
imp 892 89
imp 344 893
imp 894 89
imp 895 89
all 896
imp 897 89
imp 898 89
all 899
imp 900 89
s 802
= 160 902
imp 903 89
all 904
imp 905 89
imp 906 404
all 907
all 908
s 593
* 910 5
s 911
= 408 912
imp 913 89
all 914
imp 915 89
* 1 912
+ 917 112
= 17 918
imp 919 89
all 920
imp 921 89
imp 922 89
imp 916 923
imp 924 89
imp 925 89
imp 909 926
imp 927 89
imp 928 89
imp 344 929
imp 930 89
imp 931 89
all 932
imp 933 89
imp 934 89
all 935
imp 936 89
v n10
= 160 938
imp 939 89
all 940
imp 941 89
imp 942 404
all 943
all 944
* 766 5
s 946
= 408 947
imp 948 89
all 949
imp 950 89
* 1 947
+ 952 112
= 17 953
imp 954 89
all 955
imp 956 89
imp 957 89
imp 951 958
imp 959 89
imp 960 89
imp 945 961
imp 962 89
imp 963 89
imp 344 964
imp 965 89
imp 966 89
all 967
imp 968 89
imp 969 89
all 970
imp 971 89
= 350 463
imp 973 89
all 974
imp 975 89
= 59 500
imp 977 89
all 978
imp 979 89
= 1 463
imp 360 981
imp 980 982
all 983
imp 984 89
imp 976 985
imp 986 89
imp 987 177
imp 987 89
imp 989 104
imp 990 89
imp 988 991
imp 992 89
imp 993 89
imp 972 994
imp 995 89
imp 996 89
all 997
imp 998 89
imp 937 999
spec 563 112 690
spec 1000 5 1001
mp 901 1002 690
= 112 17
= 127 1
mp 869 690 690
intro 1006
intro 1007
mp 871 690 1008
intro 1009
dne 1010
mp 853 1011 690
refl 17
law 1013
subst 543 17 1 1012 1014
= 212 811
imp 1016 89
all 1017
imp 1018 89
+ 816 127
= 17 1020
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
imp 1019 1025
imp 1026 89
imp 1027 89
imp 809 1028
imp 1029 89
imp 1030 89
imp 344 1031
imp 1032 89
imp 1033 89
all 1034
imp 1035 89
imp 1036 89
all 1037
imp 1038 89
+ 214 1
= 1040 947
imp 1041 89
all 1042
imp 1043 89
+ 952 213
= 17 1045
imp 1046 89
all 1047
imp 1048 89
imp 1049 89
imp 1044 1050
imp 1051 89
imp 1052 89
imp 945 1053
imp 1054 89
imp 1055 89
imp 344 1056
imp 1057 89
imp 1058 89
all 1059
imp 1060 89
imp 1061 89
all 1062
imp 1063 89
imp 972 688
imp 1064 1065
v n11
= 160 1067
imp 1068 89
all 1069
imp 1070 89
imp 1071 404
all 1072
all 1073
* 902 5
s 1075
= 212 1076
imp 1077 89
all 1078
imp 1079 89
* 1 1076
+ 1081 127
= 17 1082
imp 1083 89
all 1084
imp 1085 89
imp 1086 89
imp 1080 1087
imp 1088 89
imp 1089 89
imp 1074 1090
imp 1091 89
imp 1092 89
imp 344 1093
imp 1094 89
imp 1095 89
all 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
= 408 1076
imp 1102 89
all 1103
imp 1104 89
+ 1081 112
= 17 1106
imp 1107 89
all 1108
imp 1109 89
imp 1110 89
imp 1105 1111
imp 1112 89
imp 1113 89
imp 1074 1114
imp 1115 89
imp 1116 89
imp 344 1117
imp 1118 89
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
all 1123
imp 1124 89
imp 1125 104
imp 1101 1126
all 1127
spec 1128 5 690
spec 1066 1 1129
mp 1039 1130 690
mp 836 1131 690
subst 688 1 17 1015 1132
= 112 6
imp 851 1134
= 112 5
imp 853 1136
imp 1137 89
imp 1135 1138
mp 1137 690 690
intro 1140
intro 1141
mp 1139 690 1142
intro 1143
dne 1144
mp 853 1145 690
subst 1005 5 17 1133 1146
mp 1004 690 1147
intro 1148
= 159 1
mp 868 690 690
intro 1151
intro 1152
mp 871 690 1153
intro 1154
dne 1155
mp 851 1156 690
subst 543 17 176 1157 1014
= 159 176
refl 6
law 1160
subst 1159 5 1 1132 1161
subst 1150 176 17 1158 1162
mp 1135 690 690
intro 1164
intro 1165
mp 1139 690 1166
intro 1167
dne 1168
mp 851 1169 690
subst 1005 6 17 1163 1170
mp 1004 690 1171
intro 1172
mp 853 1149 1173
intro 1174
dne 1175
intro 1176
mp 872 690 690
intro 1178
intro 1179
mp 874 690 1180
intro 1181
dne 1182
mp 872 1177 1183
intro 1184
mp 836 690 690
intro 1186
intro 1187
mp 874 690 1188
intro 1189
dne 1190
mp 836 1185 1191
intro 1192
mp 875 1193 690
mp 1004 690 1194
intro 1195
gen 1196
mp 877 1003 1197
intro 1198
dne 1199
intro 1200
mp 760 690 690
intro 1202
intro 1203
mp 762 690 1204
intro 1205
dne 1206
mp 760 1201 1207
intro 1208
mp 738 690 690
intro 1210
intro 1211
mp 762 690 1212
intro 1213
dne 1214
mp 738 1209 1215
intro 1216
mp 763 1217 690
mp 37 690 1218
intro 1219
gen 1220
mp 765 867 1221
intro 1222
dne 1223
intro 1224
intro 1225
gen 1226
gen 1227
intro 1228
gen 1229
mp 658 703 1230
intro 1231
imp 765 89
= 112 176
imp 851 1234
= 112 1
imp 853 1236
imp 1237 89
imp 1235 1238
imp 1239 89
imp 1240 89
imp 836 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
* 214 17
s 1247
= 7 1248
imp 1249 89
all 1250
imp 1251 89
* 1 1248
+ 1253 5
= 112 1254
imp 1255 89
all 1256
imp 1257 89
imp 1258 89
imp 1252 1259
imp 1260 89
imp 1261 89
all 1262
= 213 273
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
imp 271 1268
imp 1269 89
imp 1270 89
all 1271
imp 1272 89
all 1273
spec 461 5 690
spec 1274 1 1275
spec 459 112 1276
= 127 176
imp 987 1278
imp 989 1005
imp 1280 89
imp 1279 1281
imp 1282 89
imp 1283 89
imp 972 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
spec 1287 1 690
= 127 337
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
imp 335 1295
imp 1296 89
= 463 273
imp 1298 89
all 1299
imp 1300 89
imp 1301 89
imp 271 1302
imp 1303 89
= 463 378
imp 1305 89
all 1306
imp 1307 89
imp 1308 89
imp 376 1309
imp 1310 89
imp 367 1311
= 463 392
imp 1313 89
all 1314
imp 1315 89
imp 1316 89
imp 391 1317
imp 1318 89
imp 387 1319
imp 1320 89
imp 1312 1321
imp 1322 89
imp 1304 1323
imp 708 1324
all 1325
all 1326
= 160 713
imp 1328 89
all 1329
imp 1330 89
+ 718 17
= 127 1332
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
imp 1331 1337
imp 1338 89
imp 1339 89
imp 1327 1340
imp 1341 89
imp 1342 89
imp 1297 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
spec 834 17 690
* 51 17
s 1350
= 329 1351
imp 1352 89
all 1353
imp 1354 89
* 1 1351
+ 1356 0
= 112 1357
imp 1358 89
all 1359
imp 1360 89
imp 1361 89
imp 1355 1362
imp 1363 89
* 159 127
s 1365
= 7 1366
imp 1367 89
all 1368
imp 1369 89
* 1 1366
+ 1371 5
= 213 1372
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
imp 1370 1377
imp 1378 89
* 370 127
s 1380
= 369 1381
imp 1382 89
all 1383
imp 1384 89
* 1 1381
+ 1386 6
= 213 1387
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
imp 1385 1392
imp 1393 89
imp 367 1394
= 7 1381
imp 1396 89
all 1397
imp 1398 89
+ 1386 5
= 213 1400
imp 1401 89
all 1402
imp 1403 89
imp 1404 89
imp 1399 1405
imp 1406 89
imp 387 1407
imp 1408 89
imp 1395 1409
imp 1410 89
imp 1379 1411
imp 504 1412
all 1413
all 1414
imp 1415 1262
imp 1416 89
imp 1417 89
imp 1364 1418
imp 1419 89
spec 1346 5 690
mp 1364 690 690
= 408 766
imp 1423 89
all 1424
imp 1425 89
* 234 213
s 1427
= 7 1428
imp 1429 89
all 1430
imp 1431 89
* 1 1428
+ 1433 5
= 463 1434
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
imp 1432 1439
imp 1440 89
s 234
* 1442 213
s 1443
= 369 1444
imp 1445 89
all 1446
imp 1447 89
* 1 1444
+ 1449 6
= 463 1450
imp 1451 89
all 1452
imp 1453 89
imp 1454 89
imp 1448 1455
imp 1456 89
imp 549 1457
= 7 1444
imp 1459 89
all 1460
imp 1461 89
+ 1449 5
= 463 1463
imp 1464 89
all 1465
imp 1466 89
imp 1467 89
imp 1462 1468
imp 1469 89
imp 551 1470
imp 1471 89
imp 1458 1472
imp 1473 89
imp 1441 1474
imp 1426 1475
* 159 463
s 1477
= 7 1478
imp 1479 89
all 1480
imp 1481 89
* 1 1478
+ 1483 5
= 500 1484
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
imp 1482 1489
imp 1490 89
* 370 463
s 1492
= 369 1493
imp 1494 89
all 1495
imp 1496 89
* 1 1493
+ 1498 6
= 500 1499
imp 1500 89
all 1501
imp 1502 89
imp 1503 89
imp 1497 1504
imp 1505 89
imp 367 1506
= 7 1493
imp 1508 89
all 1509
imp 1510 89
+ 1498 5
= 500 1512
imp 1513 89
all 1514
imp 1515 89
imp 1516 89
imp 1511 1517
imp 1518 89
imp 387 1519
imp 1520 89
imp 1507 1521
imp 1522 89
imp 1491 1523
imp 906 1524
all 1525
spec 1526 5 690
spec 1476 1 1527
+ 500 1
= 1529 593
imp 1530 89
all 1531
imp 1532 89
= 408 704
imp 1534 89
all 1535
imp 1536 89
+ 704 1
= 1538 5
imp 1539 89
all 1540
imp 1541 89
= 408 5
imp 1543 89
all 1544
imp 1545 89
imp 1542 1546
imp 1537 1547
= 212 17
imp 1549 89
all 1550
imp 1551 89
= 212 5
imp 1553 89
all 1554
imp 1555 89
imp 108 1556
imp 1552 1557
all 1558
spec 125 6 690
spec 1559 463 1560
spec 1548 464 1561
mp 504 1562 690
spec 102 463 690
mp 1533 1563 1564
mp 597 1528 1565
mp 1379 1566 690
intro 1567
intro 1568
gen 1569
gen 1570
mp 1415 690 1571
mp 1261 1572 690
intro 1573
mp 1417 1422 1574
intro 1575
mp 1420 1421 1576
intro 1577
mp 1348 1349 1578
intro 1579
mp 836 690 1580
* 601 17
s 1582
= 369 1583
imp 1584 89
all 1585
imp 1586 89
* 1 1583
+ 1588 6
= 112 1589
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
imp 1587 1594
imp 1595 89
= 212 1583
imp 1597 89
all 1598
imp 1599 89
+ 1588 127
= 112 1601
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
imp 1600 1606
imp 1607 89
* 774 112
s 1609
= 1040 1610
imp 1611 89
all 1612
imp 1613 89
* 1 1610
+ 1615 213
= 127 1616
imp 1617 89
all 1618
imp 1619 89
imp 1620 89
imp 1614 1621
imp 1622 89
= 7 1610
imp 1624 89
all 1625
imp 1626 89
+ 1615 5
= 127 1628
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
imp 1627 1633
imp 1634 89
imp 1635 1005
imp 1623 1636
* 910 127
s 1638
= 160 1639
imp 1640 89
all 1641
imp 1642 89
* 1 1639
+ 1644 17
= 213 1645
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
imp 1643 1650
imp 1651 89
= 7 1639
imp 1653 89
all 1654
imp 1655 89
+ 1644 5
= 213 1657
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
imp 1656 1662
imp 1663 89
imp 1664 104
imp 1652 1665
all 1666
= 160 1428
imp 1668 89
all 1669
imp 1670 89
+ 1433 17
= 463 1672
imp 1673 89
all 1674
imp 1675 89
imp 1676 89
imp 1671 1677
imp 1678 89
imp 1441 104
imp 1679 1680
all 1681
all 1682
= 500 302
imp 1684 89
all 1685
imp 1686 89
imp 1687 89
imp 300 1688
imp 1689 89
= 500 314
imp 1691 89
all 1692
imp 1693 89
imp 1694 89
imp 313 1695
imp 1696 89
imp 1697 104
imp 1690 1698
all 1699
all 1700
all 1701
spec 327 17 690
spec 1702 5 1703
spec 1683 211 1704
spec 1667 112 1705
spec 1637 176 1706
mp 1608 1707 690
imp 851 1596
= 7 1583
imp 1710 89
all 1711
imp 1712 89
+ 1588 5
= 112 1714
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
imp 1713 1719
imp 1720 89
imp 853 1721
imp 1722 89
imp 1709 1723
= 1040 214
imp 1725 89
all 1726
imp 1727 89
+ 464 1
= 1729 464
imp 1730 89
all 1731
imp 1732 89
* 464 112
s 1734
= 7 1735
imp 1736 89
all 1737
imp 1738 89
* 1 1735
+ 1740 5
= 127 1741
imp 1742 89
all 1743
imp 1744 89
imp 1745 89
imp 1739 1746
imp 1747 89
= 369 1610
imp 1749 89
all 1750
imp 1751 89
+ 1615 6
= 127 1753
imp 1754 89
all 1755
imp 1756 89
imp 1757 89
imp 1752 1758
imp 1759 89
imp 987 1760
imp 989 1635
imp 1762 89
imp 1761 1763
imp 1764 89
imp 1748 1765
imp 1733 1766
imp 597 1412
all 1768
spec 1769 127 690
spec 1767 1 1770
spec 92 211 690
mp 1728 1771 1772
mp 1261 1773 690
mp 1709 690 690
intro 1775
intro 1776
mp 1724 1774 1777
intro 1778
dne 1779
mp 851 1780 690
mp 1596 1708 1781
intro 1782
mp 1235 690 1783
spec 1637 1 1706
mp 1608 1785 690
mp 1722 690 690
intro 1787
intro 1788
mp 1724 1774 1789
intro 1790
dne 1791
mp 853 1792 690
mp 1721 1786 1793
intro 1794
mp 1237 1784 1795
intro 1796
mp 1240 1581 1797
intro 1798
mp 1243 1290 1799
intro 1800
mp 1289 690 1801
intro 1802
gen 1803
mp 1263 1277 1804
intro 1805
dne 1806
intro 1807
mp 487 690 690
intro 1809
intro 1810
mp 489 690 1811
intro 1812
dne 1813
mp 487 1808 1814
intro 1815
mp 471 690 690
intro 1817
intro 1818
mp 489 690 1819
intro 1820
dne 1821
mp 471 1816 1822
intro 1823
mp 490 690 690
intro 1825
intro 1826
mp 492 690 1827
intro 1828
dne 1829
mp 490 1824 1830
intro 1831
mp 344 690 690
intro 1833
intro 1834
mp 492 690 1835
intro 1836
dne 1837
mp 344 1832 1838
intro 1839
mp 493 1840 690
mp 1246 690 1841
intro 1842
gen 1843
mp 495 690 1844
intro 1845
dne 1846
mp 1233 690 1847
intro 1848
gen 1849
mp 498 690 1850
intro 1851
dne 1852
intro 1853
gen 1854
gen 1855
mp 564 1232 1856
intro 1857
imp 289 89
all 1859
* 296 1
+ 1861 5
= 1862 17
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
imp 313 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
* 176 5
spec 450 1873 690
spec 1872 17 1874
imp 321 89
all 1876
imp 1877 89
spec 1876 1 690
= 1862 213
imp 1880 89
all 1881
imp 1882 89
imp 1883 89
imp 313 1884
imp 1885 89
imp 1886 321
* 159 213
s 1888
= 7 1889
imp 1890 89
all 1891
imp 1892 89
* 1889 1
+ 1894 5
= 1895 463
imp 1896 89
all 1897
imp 1898 89
imp 1899 89
imp 1893 1900
imp 1901 89
* 1 1889
+ 1903 5
= 463 1904
imp 1905 89
all 1906
imp 1907 89
imp 1908 89
imp 1893 1909
imp 1910 89
imp 1902 1911
all 1912
= 282 500
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
imp 271 1918
imp 1919 89
= 500 273
imp 1921 89
all 1922
imp 1923 89
imp 1924 89
imp 271 1925
imp 1926 89
imp 1920 1927
all 1928
all 1929
spec 455 112 690
spec 1930 17 1931
spec 1913 5 1932
spec 1887 1 1933
mp 289 1934 690
mp 280 1879 1935
intro 1936
mp 1878 690 1937
intro 1938
gen 1939
mp 1860 1875 1940
intro 1941
dne 1942
gen 1943
gen 1944
gen 1945
mp 462 1858 1946
intro 1947
mp 271 690 690
intro 1949
intro 1950
mp 288 690 1951
intro 1952
dne 1953
mp 271 690 1954
mp 286 690 690
intro 1956
intro 1957
mp 288 690 1958
intro 1959
dne 1960
spec 304 1 690
= 213 1
* 296 5
+ 1964 17
= 1965 42
= 1861 301
spec 66 267 690
spec 1967 1 1968
refl 282
law 1970
subst 1966 281 272 1969 1971
= 1 1965
subst 1973 282 127 690 1971
subst 1963 282 273 1972 1974
mp 274 1962 1975
intro 1976
mp 306 690 1977
intro 1978
gen 1979
mp 285 1961 1980
intro 1981
dne 1982
mp 277 1955 1983
intro 1984
intro 1985
gen 1986
gen 1987
gen 1988
gen 1989
mp 456 1948 1990
intro 1991
= 252 159
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
imp 251 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
imp 449 2002
all 2003
= 7 159
imp 2005 89
all 2006
imp 2007 89
* 159 1
+ 2009 5
= 2010 0
imp 2011 89
all 2012
imp 2013 89
imp 2014 89
imp 2008 2015
imp 2016 89
imp 2017 89
all 2018
imp 2019 89
ind 449
+ 58 0
= 2022 0
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
imp 438 2027
imp 2028 89
spec 2018 0 690
spec 438 1 690
mp 438 690 2031
* 176 0
+ 2033 0
= 2034 0
spec 2024 0 690
* 6 0
+ 2037 0
= 2038 1
mul0 176
law 2040
add0 2033
law 2042
subst 2039 2033 0 2041 2043
mp 2035 2036 2044
intro 2045
mp 2026 2032 2046
intro 2047
mp 2029 2030 2048
intro 2049
mp 2020 2021 2050
= 7 211
imp 2052 89
all 2053
imp 2054 89
+ 222 5
= 2056 234
imp 2057 89
all 2058
imp 2059 89
imp 2060 89
imp 2055 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
mp 443 690 690
intro 2067
intro 2068
mp 445 690 2069
intro 2070
dne 2071
= 7 214
imp 2073 89
all 2074
imp 2075 89
* 214 1
+ 2077 5
= 2078 211
imp 2079 89
all 2080
imp 2081 89
imp 2082 89
imp 2076 2083
imp 2084 89
imp 2085 89
all 2086
imp 2087 89
= 6 234
imp 2089 89
+ 370 1
= 2091 211
imp 2092 89
all 2093
imp 2094 89
+ 222 159
= 2096 234
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
imp 2095 2101
imp 2102 89
spec 2086 6 690
= 160 211
imp 2105 89
all 2106
imp 2107 89
imp 1150 89
+ 1442 1
= 2110 5
imp 2111 89
all 2112
imp 2113 89
imp 2109 2114
imp 1546 2115
spec 198 6 690
spec 2116 234 2117
mp 2108 2118 690
mp 2090 2119 690
mp 2095 690 2120
+ 239 6
= 2122 159
spec 2098 1 690
+ 219 159
= 2125 1
s 252
+ 219 17
s 2128
= 2129 176
refl 2127
law 2131
subst 2130 252 17 690 2132
addS 239 5
law 2134
subst 2126 2127 159 2133 2135
mp 2123 2124 2136
intro 2137
mp 2100 2121 2138
intro 2139
mp 2103 2104 2140
intro 2141
mp 2088 690 2142
intro 2143
= 329 211
imp 2145 89
all 2146
imp 2147 89
+ 222 0
= 2149 234
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
imp 2148 2154
imp 2155 89
spec 2086 0 690
spec 438 112 690
mp 2148 690 2158
* 234 176
+ 2160 0
= 2161 159
spec 2151 176 690
* 211 6
+ 2164 0
= 2165 1
+ 239 234
+ 219 211
= 2168 1
+ 64 1
+ 64 159
= 2170 2171
= 1 211
= 1 159
subst 2174 6 234 690 1161
refl 234
law 2176
subst 2173 234 6 2175 2177
+ 58 6
refl 2179
law 2180
subst 2172 6 234 2178 2181
subst 2169 2122 159 2136 2182
mulS 234 1
law 2184
add0 2160
law 2186
subst 2166 2160 2167 2185 2187
subst 2166 2167 159 2183 2188
mp 2162 2163 2189
intro 2190
mp 2153 2159 2191
intro 2192
mp 2156 2157 2193
intro 2194
mp 2088 690 2195
intro 2196
mp 2090 2144 2197
intro 2198
dne 2199
mp 2088 690 2200
intro 2201
gen 2202
mp 442 2072 2203
intro 2204
dne 2205
intro 2206
mp 251 690 690
intro 2208
intro 2209
mp 445 690 2210
intro 2211
dne 2212
mp 251 2207 2213
mp 2066 690 2214
intro 2215
gen 2216
mp 448 690 2217
intro 2218
dne 2219
intro 2220
gen 2221
mp 2004 2051 2222
gen 2223
mp 451 1992 2224
intro 2225
imp 97 438
spec 166 0 690
spec 2227 1 2228
spec 97 1 690
mp 97 2229 2230
gen 2231
mp 439 2226 2232
intro 2233
= 5 0
= 17 0
= 212 1351
imp 2237 89
all 2238
imp 2239 89
+ 1356 127
= 112 2241
imp 2242 89
all 2243
imp 2244 89
imp 2245 89
imp 2240 2246
imp 2247 89
= 7 1351
imp 2249 89
all 2250
imp 2251 89
+ 1356 5
= 112 2253
imp 2254 89
all 2255
imp 2256 89
imp 2257 89
imp 2252 2258
imp 2259 89
imp 2260 1236
imp 2248 2261
* 51 112
s 2263
= 160 2264
imp 2265 89
all 2266
imp 2267 89
* 1 2264
+ 2269 17
= 127 2270
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
imp 2268 2275
imp 2276 89
= 7 2264
imp 2278 89
all 2279
imp 2280 89
+ 2269 5
= 127 2282
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
imp 2281 2287
imp 2288 89
imp 2289 104
imp 2277 2290
all 2291
= 463 302
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
imp 300 2297
imp 2298 89
= 463 314
imp 2300 89
all 2301
imp 2302 89
imp 2303 89
imp 313 2304
imp 2305 89
imp 2306 104
imp 2299 2307
all 2308
all 2309
all 2310
spec 327 5 690
spec 2311 1 2312
spec 325 0 2313
spec 2292 17 2314
spec 2262 0 2315
mp 420 2316 690
mp 344 2317 690
intro 2318
mp 420 690 690
intro 2320
intro 2321
mp 422 690 2322
intro 2323
dne 2324
mp 420 2319 2325
intro 2326
mp 407 690 690
intro 2328
intro 2329
mp 422 690 2330
intro 2331
dne 2332
mp 407 2327 2333
intro 2334
mp 423 690 690
intro 2336
intro 2337
mp 425 690 2338
intro 2339
dne 2340
mp 423 2335 2341
intro 2342
mp 425 690 1835
intro 2344
dne 2345
mp 344 2343 2346
intro 2347
mp 426 2348 690
mp 2236 690 2349
intro 2350
gen 2351
mp 428 690 2352
intro 2353
dne 2354
mp 2235 690 2355
intro 2356
gen 2357
mp 431 690 2358
intro 2359
dne 2360
intro 2361
gen 2362
mp 434 2234 2363
intro 2364
+ 1861 17
= 2366 213
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
imp 300 2371
imp 2372 89
* 211 213
s 2374
= 408 2375
imp 2376 89
all 2377
imp 2378 89
* 2375 1
+ 2380 112
= 2381 463
imp 2382 89
all 2383
imp 2384 89
imp 2385 89
imp 2379 2386
imp 2387 89
= 7 2375
imp 2389 89
all 2390
imp 2391 89
+ 2380 5
= 2393 463
imp 2394 89
all 2395
imp 2396 89
imp 2397 89
imp 2392 2398
imp 2399 89
imp 2400 688
imp 2388 2401
* 214 463
s 2403
= 160 2404
imp 2405 89
all 2406
imp 2407 89
* 2404 1
+ 2409 17
= 2410 500
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
imp 2408 2415
imp 2416 89
= 7 2404
imp 2418 89
all 2419
imp 2420 89
+ 2409 5
= 2422 500
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
imp 2421 2427
imp 2428 89
imp 2429 104
imp 2417 2430
all 2431
= 240 704
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
imp 238 2437
imp 2438 89
= 252 704
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
imp 251 2444
imp 2445 89
imp 2446 104
imp 2439 2447
all 2448
all 2449
spec 264 127 690
spec 2450 266 2451
spec 2432 5 2452
spec 2402 1 2453
* 1 2375
+ 2455 5
= 463 2456
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
imp 2392 2461
imp 2462 89
imp 2463 2400
* 1478 1
+ 2465 5
= 2466 500
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
imp 1482 2471
imp 2472 89
imp 1491 2473
all 2474
= 704 273
imp 2476 89
all 2477
imp 2478 89
imp 2479 89
imp 271 2480
imp 2481 89
= 282 704
imp 2483 89
all 2484
imp 2485 89
imp 2486 89
imp 271 2487
imp 2488 89
imp 2482 2489
all 2490
all 2491
spec 293 127 690
spec 2492 112 2493
spec 2475 17 2494
spec 2464 5 2495
mp 309 2496 690
mp 2373 2454 2497
spec 2464 1 2495
mp 321 2499 690
mp 1886 2498 2500
intro 2501
intro 2502
gen 2503
gen 2504
gen 2505
gen 2506
gen 2507
mp 328 2365 2508
intro 2509
mp 279 690 1951
intro 2511
dne 2512
mp 271 690 2513
mp 277 690 690
intro 2515
intro 2516
mp 279 690 2517
intro 2518
dne 2519
spec 2368 1 690
= 1965 1
refl 127
law 2523
subst 845 127 273 690 2524
subst 2522 273 127 2525 1972
mp 283 2521 2526
intro 2527
mp 2370 690 2528
intro 2529
gen 2530
mp 276 2520 2531
intro 2532
dne 2533
mp 286 2514 2534
intro 2535
intro 2536
gen 2537
gen 2538
gen 2539
gen 2540
mp 294 2510 2541
intro 2542
imp 224 89
all 2544
= 220 2128
+ 1 127
+ 1 112
= 2547 2548
= 127 112
imp 2549 2550
+ 1 213
= 2552 13
= 213 5
imp 2553 2554
all 2555
spec 46 112 690
spec 2556 17 2557
spec 2551 219 2558
+ 1247 127
= 2560 1
= 463 1
+ 2077 112
+ 1247 112
= 2563 2564
= 8 112
imp 2566 89
all 2567
imp 2568 89
imp 2569 688
imp 121 2570
spec 202 5 690
spec 2571 1 2572
= 408 214
imp 2574 89
all 2575
imp 2576 89
= 212 464
imp 2578 89
all 2579
imp 2580 89
+ 508 112
= 2582 463
+ 2077 127
= 2584 463
imp 2585 187
imp 2583 2586
imp 2581 2587
= 1040 593
imp 2589 89
all 2590
imp 2591 89
+ 712 127
= 2593 500
* 464 1
+ 2595 213
= 2596 500
imp 2597 187
imp 2594 2598
imp 2592 2599
all 2600
= 1729 766
imp 2602 89
all 2603
imp 2604 89
+ 810 213
= 2606 704
* 593 1
+ 2608 17
= 2609 704
imp 2610 187
imp 2607 2611
imp 2605 2612
all 2613
all 2614
= 212 902
imp 2616 89
all 2617
imp 2618 89
+ 946 112
= 2620 802
* 766 1
+ 2622 17
= 2623 802
imp 2624 187
imp 2621 2625
imp 2619 2626
all 2627
all 2628
all 2629
= 220 938
= 223 938
imp 2632 187
imp 2631 2633
imp 218 2634
all 2635
all 2636
all 2637
all 2638
spec 232 213 690
spec 2639 127 2640
spec 2630 17 2641
spec 2615 112 2642
spec 2601 1 2643
spec 2588 5 2644
mp 2577 2645 690
mp 224 2646 690
mp 221 2647 690
mp 108 2573 2648
= 1040 464
imp 2650 89
all 2651
imp 2652 89
= 2560 463
= 2563 463
imp 2655 2569
imp 2654 2656
imp 2653 2657
= 1729 593
imp 2659 89
all 2660
imp 2661 89
+ 712 213
= 2663 500
+ 2595 127
= 2665 500
imp 2666 187
imp 2664 2667
imp 2662 2668
all 2669
+ 593 1
= 2671 766
imp 2672 89
all 2673
imp 2674 89
+ 810 463
= 2676 704
imp 2677 2611
imp 2675 2678
all 2679
all 2680
spec 2630 112 2641
spec 2681 17 2682
spec 2670 5 2683
spec 2658 1 2684
mp 218 2685 690
mp 221 2686 690
mp 224 2687 690
mp 187 2649 2688
refl 5
law 2690
subst 361 5 1 2689 2691
subst 689 1 5 2692 694
refl 2128
law 2694
subst 2565 5 1 2693 2695
= 1 2582
refl 223
law 2698
subst 2697 223 213 690 2699
subst 2562 223 2128 2696 2700
subst 2561 213 2128 2701 690
mp 2546 2559 2702
mp 1004 690 2703
intro 2704
gen 2705
mp 2545 690 2706
intro 2707
dne 2708
mp 37 690 2709
intro 2710
gen 2711
mp 243 690 2712
intro 2713
dne 2714
intro 2715
mp 256 690 690
intro 2717
intro 2718
mp 258 690 2719
intro 2720
dne 2721
mp 256 2716 2722
intro 2723
mp 258 690 2210
intro 2725
dne 2726
mp 251 2724 2727
intro 2728
mp 259 2729 690
intro 2730
mp 244 690 690
intro 2732
intro 2733
mp 246 690 2734
intro 2735
dne 2736
mp 244 2731 2737
intro 2738
mp 238 690 690
intro 2740
intro 2741
mp 246 690 2742
intro 2743
dne 2744
mp 238 2739 2745
intro 2746
mp 247 2747 690
intro 2748
intro 2749
gen 2750
gen 2751
gen 2752
gen 2753
mp 265 2543 2754
intro 2755
s 2560
+ 2757 1
= 2758 2560
imp 2759 89
all 2760
imp 2761 89
spec 172 220 690
+ 2582 1
= 2764 2560
imp 2765 89
all 2766
imp 2767 89
= 2758 2582
imp 2769 89
all 2770
imp 2771 89
+ 1734 213
s 2773
+ 2774 1
* 464 17
+ 2776 127
= 2775 2777
imp 2778 89
all 2779
imp 2780 89
+ 2777 1
= 2782 5
imp 2783 89
all 2784
imp 2785 89
= 2775 5
imp 2787 89
all 2788
imp 2789 89
imp 2786 2790
imp 2781 2791
* 593 127
+ 2793 463
s 2794
+ 2795 1
= 2796 17
imp 2797 89
all 2798
imp 2799 89
= 2796 5
imp 2801 89
all 2802
imp 2803 89
imp 108 2804
imp 2800 2805
all 2806
s 220
spec 125 2808 690
spec 2807 223 2809
spec 2792 220 2810
+ 1247 214
+ 2812 1
= 2813 2582
imp 2814 89
all 2815
imp 2816 89
= 2758 2812
imp 2818 89
all 2819
imp 2820 89
+ 1734 464
= 2775 2822
imp 2823 89
all 2824
imp 2825 89
+ 2822 1
= 2827 5
imp 2828 89
all 2829
imp 2830 89
imp 2831 2790
imp 2826 2832
spec 2807 2168 2809
spec 2833 223 2834
+ 1247 211
+ 2836 1
= 2837 2812
imp 2838 89
all 2839
imp 2840 89
= 2758 2836
imp 2842 89
all 2843
imp 2844 89
+ 1734 214
= 2775 2846
imp 2847 89
all 2848
imp 2849 89
+ 2846 1
= 2851 5
imp 2852 89
all 2853
imp 2854 89
imp 2855 2790
imp 2850 2856
+ 219 234
spec 2807 2858 2809
spec 2857 2168 2859
= 2808 2858
= 2757 1
imp 2862 2790
spec 110 2808 690
spec 2863 2858 2864
= 1 2836
addS 219 112
law 2867
refl 2858
law 2869
subst 2866 2858 2808 2868 2870
mp 2861 2865 2871
mp 2845 2860 2872
+ 1247 1
= 2874 1247
imp 2875 89
all 2876
imp 2877 89
+ 1734 1
= 2879 1734
imp 2880 89
all 2881
imp 2882 89
= 1040 5
imp 2884 89
all 2885
imp 2886 89
+ 1734 5
= 2851 2888
imp 2889 89
all 2890
imp 2891 89
imp 2887 2892
imp 2883 2893
+ 2793 1
= 2895 2793
imp 2896 89
all 2897
imp 2898 89
+ 2793 17
+ 2900 1
+ 2793 5
= 2901 2902
imp 2903 89
all 2904
imp 2905 89
imp 108 2906
imp 2899 2907
all 2908
* 766 213
+ 2910 1
= 2911 112
imp 2912 89
all 2913
imp 2914 89
+ 2910 17
+ 2916 1
= 2917 135
imp 2918 89
all 2919
imp 2920 89
imp 108 2921
imp 2915 2922
all 2923
all 2924
spec 144 219 690
spec 2925 219 2926
spec 2909 234 2927
spec 2894 211 2928
spec 92 219 690
mp 2878 2929 2930
mp 218 2931 690
mp 2841 2873 2932
mp 2821 2835 2933
+ 508 1
= 2935 2582
imp 2936 89
all 2937
imp 2938 89
= 2813 508
imp 2940 89
all 2941
imp 2942 89
= 2827 2776
imp 2944 89
all 2945
imp 2946 89
+ 2776 1
= 2948 5
imp 2949 89
all 2950
imp 2951 89
imp 2952 2831
imp 2947 2953
+ 2793 593
+ 2955 1
= 2956 17
imp 2957 89
all 2958
imp 2959 89
= 2956 5
imp 2961 89
all 2962
imp 2963 89
imp 108 2964
imp 2960 2965
all 2966
spec 125 2168 690
spec 2967 222 2968
spec 2954 223 2969
* 214 159
+ 2971 1
= 2972 508
imp 2973 89
all 2974
imp 2975 89
= 2813 2971
imp 2977 89
all 2978
imp 2979 89
* 464 234
= 2827 2981
imp 2982 89
all 2983
imp 2984 89
+ 2981 1
= 2986 5
imp 2987 89
all 2988
imp 2989 89
imp 2990 2831
imp 2985 2991
spec 2967 2164 2968
spec 2992 222 2993
= 2168 2164
= 2812 1
imp 2996 2831
spec 110 2168 690
spec 2997 2164 2998
= 1 2971
mulS 211 5
law 3001
refl 2164
law 3003
subst 3000 2164 2168 3002 3004
mp 2995 2999 3005
mp 2980 2994 3006
= 2986 712
imp 3008 89
all 3009
imp 3010 89
imp 1546 3011
imp 1733 3012
= 2671 593
imp 3014 89
all 3015
imp 3016 89
* 593 17
+ 3018 1
= 3019 810
imp 3020 89
all 3021
imp 3022 89
imp 108 3023
imp 3017 3024
all 3025
+ 766 1
= 3027 112
imp 3028 89
all 3029
imp 3030 89
* 766 17
+ 3032 1
= 3033 148
imp 3034 89
all 3035
imp 3036 89
imp 108 3037
imp 3031 3038
all 3039
all 3040
spec 157 211 690
spec 3041 211 3042
spec 3026 6 3043
spec 3013 1 3044
mp 1728 3045 1772
mp 195 3046 690
mp 2976 3007 3047
mp 2943 2970 3048
= 223 223
spec 2937 17 690
mp 3050 3051 2699
intro 3052
mp 2939 3049 3053
mp 2817 2934 3054
mp 2772 2811 3055
= 223 220
= 2582 1
imp 3058 2786
spec 110 223 690
spec 3059 220 3060
= 1 2560
refl 220
law 3063
subst 3062 220 213 690 3064
subst 3058 213 220 3065 690
mp 3057 3061 3066
mp 2768 3056 3067
mp 2762 2763 3068
intro 3069
imp 187 89
spec 209 1 690
spec 208 5 3072
mp 3071 3073 690
mp 195 3070 3074
intro 3075
dne 3076
intro 3077
intro 3078
intro 3079
gen 3080
gen 3081
gen 3082
gen 3083
gen 3084
gen 3085
mp 233 2756 3086
intro 3087
imp 689 89
spec 198 1 690
spec 197 5 3090
imp 121 89
imp 3092 2569
spec 189 5 690
spec 3093 1 3094
mp 183 3095 690
mp 187 3091 3096
imp 688 121
spec 110 5 690
spec 3098 1 3099
subst 689 1 5 690 694
mp 104 3100 3101
mp 108 690 3102
intro 3103
mp 3089 3097 3104
intro 3105
gen 3106
gen 3107
mp 210 3088 3108
intro 3109
= 160 17
imp 3111 89
all 3112
imp 3113 89
spec 172 5 690
= 408 17
imp 3116 89
all 3117
imp 3118 89
imp 108 1546
imp 3119 3120
spec 1559 1 1560
spec 3121 5 3122
imp 688 89
imp 3124 1546
imp 121 3125
spec 198 5 690
spec 3126 1 3127
mp 108 3128 690
mp 191 3129 690
mp 195 3123 3130
mp 187 3131 690
mp 3114 3115 3132
intro 3133
dne 3134
intro 3135
intro 3136
gen 3137
gen 3138
mp 203 3110 3139
intro 3140
spec 181 1 690
mp 175 3142 690
= 212 112
imp 3144 89
all 3145
imp 3146 89
spec 3145 1 690
+ 211 5
= 3149 1
= 1 133
refl 135
law 3152
subst 3151 135 17 690 3153
subst 543 17 135 3154 1014
= 3149 128
subst 361 5 176 690 2691
+ 51 2548
+ 112 176
+ 127 6
= 1 3160
= 3160 1
+ 112 329
+ 51 5
+ 127 3164
= 3165 1
+ 51 113
+ 127 5
+ 51 3168
= 3169 329
= 128 2547
spec 15 112 690
spec 3171 1 3172
refl 3167
law 3174
subst 3170 113 2548 3173 3175
+ 127 329
+ 51 128
= 3177 3178
+ 213 8
+ 213 1
+ 5 3181
= 3180 3182
all 3183
spec 34 112 690
spec 3184 51 3185
spec 3179 1 3186
subst 3166 3167 3158 3176 3187
= 3160 128
= 6 1
+ 1 51
spec 15 1 690
spec 14 51 3192
+ 5 51
= 1 3194
= 3194 1
+ 1 0
s 3197
+ 5 0
s 3199
= 3200 176
add0 1
law 3202
refl 3198
law 3204
subst 3201 3197 1 3203 3205
addS 1 0
law 3207
subst 3196 3198 176 3206 3208
refl 3191
law 3210
subst 3195 3191 176 3209 3211
subst 3190 3191 329 3193 3212
refl 3159
law 3214
subst 3189 176 329 3213 3215
subst 3162 3163 3158 3188 3216
subst 3161 3159 3158 3217 3215
+ 51 112
+ 3219 1
+ 51 127
+ 3221 5
= 3222 1
+ 3221 1
= 3224 3178
+ 3164 1
+ 51 8
= 3226 3227
all 3228
spec 23 51 690
spec 3229 112 3230
spec 3225 1 3231
subst 3223 3167 3158 3176 3232
= 3149 13
= 211 1
+ 112 51
spec 3171 51 3172
+ 127 51
= 1 3238
= 3238 1
+ 112 0
s 3241
+ 127 0
s 3243
= 3244 176
add0 112
law 3246
refl 3242
law 3248
subst 3245 3241 112 3247 3249
addS 112 0
law 3251
subst 3240 3242 234 3250 3252
refl 3236
law 3254
subst 3239 3236 234 3253 3255
subst 3235 3236 3219 3237 3256
refl 408
law 3258
subst 3234 234 3219 3257 3259
subst 3150 3220 3158 3233 3260
subst 3150 3158 3159 3218 3261
subst 3156 176 5 3157 3262
subst 3150 135 17 3155 3263
mp 3116 3148 3264
intro 3265
mp 3147 690 3266
intro 3267
gen 3268
mp 179 3143 3269
intro 3270
dne 3271
mp 3119 690 3272
intro 3273
= 112 113
subst 689 1 0 690 694
= 1 3241
+ 17 0
add0 17
law 3279
refl 3278
law 3281
subst 3277 3278 17 3280 3282
subst 3275 0 1 3276 3283
subst 1236 25 5 690 3284
mp 37 690 3285
intro 3286
dne 3287
mp 3119 690 3288
intro 3289
mp 175 3274 3290
intro 3291
dne 3292
mp 3119 690 3293
intro 3294
gen 3295
mp 107 690 3296
intro 3297
dne 3298
intro 3299
intro 3300
gen 3301
gen 3302
mp 199 3141 3303
intro 3304
imp 195 89
= 8 159
imp 3307 89
all 3308
imp 3309 89
imp 3306 3310
all 3311
imp 189 3312
all 3313
imp 97 89
= 8 0
imp 3316 89
all 3317
imp 3318 89
imp 3315 3319
all 3320
ind 189
mp 97 690 2230
intro 3323
dne 3324
intro 3325
gen 3326
mp 3321 3322 3327
= 25 234
imp 3329 89
all 3330
imp 3331 89
= 8 211
imp 3333 89
all 3334
imp 3335 89
spec 166 1 690
spec 165 17 3337
= 128 5
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
= 8 127
imp 3344 89
all 3345
imp 3346 89
imp 3343 3347
spec 3348 1 690
= 212 6
imp 3350 89
all 3351
imp 3352 89
imp 3342 3353
spec 166 17 690
spec 3354 1 3355
mp 121 3356 690
subst 1556 176 5 3157 3357
mp 3119 690 3358
intro 3359
mp 3092 3349 3360
mp 2569 3338 3361
subst 3336 176 5 3157 3362
mp 3332 690 3363
intro 3364
gen 3365
mp 179 3143 3366
intro 3367
dne 3368
mp 3310 690 3369
intro 3370
= 8 234
imp 3372 89
all 3373
imp 3374 89
spec 97 6 690
subst 3375 0 1 3276 3376
mp 3310 690 3377
intro 3378
mp 175 3371 3379
intro 3380
dne 3381
intro 3382
gen 3383
intro 3384
gen 3385
mp 3314 3328 3386
mp 190 3305 3387
intro 3388
= 176 0
imp 3390 89
= 6 176
imp 3392 89
all 3393
imp 3394 89
imp 3391 3395
imp 181 3396
all 3397
= 0 0
imp 3399 89
= 0 176
imp 3401 89
all 3402
imp 3403 89
imp 3400 3404
ind 181
refl 0
law 3407
mp 3399 690 3408
intro 3409
dne 3410
intro 3411
mp 3405 3406 3412
= 176 176
spec 3393 1 690
refl 176
law 3416
mp 3414 3415 3417
intro 3418
intro 3419
intro 3420
gen 3421
mp 3398 3413 3422
mp 182 3389 3423
intro 3424
nz 1
law 3426
+ 5 176
= 3428 3199
+ 1 6
= 3430 3197
= 6 0
imp 3431 3432
+ 1 159
= 3434 13
= 159 5
imp 3435 3436
all 3437
spec 46 176 690
spec 3438 0 3439
spec 3433 5 3440
+ 17 6
= 3442 1
+ 159 5
= 3444 1
= 1 3278
add0 5
law 3447
refl 3199
law 3449
subst 3446 3199 5 3448 3450
subst 3445 5 3199 3451 690
+ 51 13
= 1 3444
+ 51 17
+ 3455 5
= 3456 1
+ 51 18
= 3458 329
= 25 42
spec 15 5 690
spec 3460 1 3461
refl 3227
law 3463
subst 3459 8 13 3462 3464
+ 3455 1
+ 51 25
= 3466 3467
spec 3229 5 3230
spec 3468 1 3469
subst 3457 3227 3453 3465 3470
= 3444 13
spec 3460 51 3461
+ 17 51
= 1 3474
= 3474 1
s 3278
= 3477 176
refl 3200
law 3479
subst 3478 3199 5 3448 3480
addS 5 0
law 3482
subst 3476 3200 6 3481 3483
refl 3194
law 3485
subst 3475 3194 6 3484 3486
subst 1150 3194 3164 3473 3487
refl 7
law 3489
subst 3472 6 3164 3488 3490
subst 3445 3226 3453 3471 3491
subst 3454 7 3453 3492 3490
+ 5 329
+ 17 3164
= 3495 1
+ 17 329
= 3497 3467
+ 112 8
+ 5 113
= 3499 3500
all 3501
spec 34 5 690
spec 3502 51 3503
spec 3498 1 3504
subst 3496 3227 3453 3465 3505
= 3442 25
refl 3428
law 3508
subst 3507 176 329 3213 3509
subst 3443 3494 3453 3506 3510
subst 3443 3453 7 3493 3511
subst 3443 7 3199 3452 3512
mp 3429 3441 3513
mp 3390 3427 3514
mp 89 690 3515
intro 3516
gen 3517
mp 170 690 3518
intro 3519
dne 3520
intro 3521
gen 3522
mp 173 3425 3523
intro 3524
= 408 159
imp 3526 89
all 3527
imp 3528 89
spec 3527 1 690
+ 234 5
= 3531 176
= 1 135
refl 25
law 3534
subst 3533 25 5 690 3535
subst 361 5 25 3536 2691
= 3531 1
+ 51 42
s 25
s 135
= 1 3541
= 3541 1
+ 42 51
+ 5 112
+ 3545 51
= 3546 1
+ 1 3455
= 3494 3227
spec 34 1 690
spec 33 51 3550
spec 3549 17 3551
+ 1 3474
+ 5 3236
= 3554 8
= 113 2548
spec 15 17 690
spec 3556 51 3557
refl 3553
law 3559
subst 3555 3474 3455 3558 3560
+ 3545 1
= 3562 3500
spec 23 1 690
spec 22 17 3564
spec 3563 51 3565
subst 3547 3553 3548 3561 3566
subst 3547 3548 3539 3552 3567
s 42
= 1 3546
+ 42 0
s 3571
+ 3545 0
s 3573
= 3574 176
add0 42
law 3576
refl 3572
law 3578
subst 3575 3571 42 3577 3579
addS 42 0
law 3581
subst 3547 3572 3569 3580 3582
refl 3544
law 3584
subst 3570 3544 3569 3583 3585
= 3541 176
spec 3556 1 3557
refl 3540
law 3589
subst 3587 25 42 3588 3590
subst 3543 3569 3544 3586 3591
subst 3543 3544 3539 3568 3592
subst 3542 3540 3539 3593 3590
+ 3219 5
= 3595 1
+ 51 135
= 3597 329
refl 3467
law 3599
subst 3598 25 42 3588 3600
= 3220 3167
spec 3229 17 3230
spec 3602 1 3603
subst 3596 3467 3539 3601 3604
= 3531 13
= 234 1
= 1 3236
= 3236 1
= 3242 176
refl 3477
law 3611
subst 3610 3278 17 3280 3612
addS 17 0
law 3614
subst 3609 3477 159 3613 3615
refl 3474
law 3617
subst 3608 3474 159 3616 3618
subst 3607 3474 3455 3558 3619
refl 160
law 3621
subst 3606 159 3455 3620 3622
subst 3538 3466 3539 3605 3623
subst 3538 3539 3540 3594 3624
subst 3532 25 5 3537 3625
mp 161 3530 3626
intro 3627
mp 3529 690 3628
intro 3629
gen 3630
mp 107 690 3631
intro 3632
dne 3633
intro 3634
gen 3635
gen 3636
mp 167 3525 3637
intro 3638
* 213 112
+ 3640 1
= 3641 146
imp 3642 89
all 3643
imp 3644 89
* 463 127
+ 3646 1
= 3647 3640
imp 3648 89
all 3649
imp 3650 89
* 5 112
* 127 1
+ 3652 3653
+ 3640 3654
= 3655 146
spec 3649 3654 690
* 17 127
+ 3658 64
+ 3646 3659
* 1 112
= 3660 3661
+ 213 5
+ 463 17
= 1 3664
refl 3663
law 3666
subst 3665 3663 127 690 3667
subst 845 127 3663 3668 2524
* 3664 5
+ 3658 3670
+ 3646 3671
* 3664 1
= 3672 3673
= 1 3168
refl 113
law 3676
subst 3675 113 17 690 3677
subst 543 17 113 3678 1014
= 3672 1
* 1 213
* 112 213
+ 3652 3682
+ 3681 3683
+ 64 3684
* 3663 113
* 3664 3168
= 1 3687
= 3687 1
+ 5 213
* 3690 2548
+ 17 463
+ 5 127
* 3692 3693
= 3694 1
+ 64 3652
+ 3681 3682
+ 3696 3697
* 5 17
+ 3699 3658
* 5 463
* 127 463
+ 3701 3702
+ 3700 3703
= 3704 1
+ 3652 3697
+ 64 3706
+ 3658 3703
+ 3699 3708
+ 3699 1
= 3709 3710
+ 3701 1
+ 3658 3712
+ 3658 1
+ 3701 3714
= 3713 3715
+ 3682 8
+ 3682 1
+ 5 3718
= 3717 3719
all 3720
spec 34 3652 690
spec 3721 3681 3722
spec 3716 3682 3723
refl 3707
law 3725
subst 3711 3706 3684 3724 3726
+ 3700 1
+ 3699 3714
= 3728 3729
* 17 112
+ 3731 5
+ 3732 1
+ 3731 8
= 3733 3734
all 3735
spec 23 64 690
spec 3736 3652 3737
spec 3730 3697 3738
subst 3705 3707 3685 3727 3739
* 5 2548
* 213 2548
+ 3741 3742
* 17 3693
* 463 3693
+ 3744 3745
= 3746 1
+ 3696 3742
+ 3700 3745
= 3749 3728
= 3745 1
* 213 1
+ 3752 3640
* 463 5
+ 3754 3646
= 3755 1
+ 3681 3640
+ 3701 3646
= 3758 3712
* 463 1
* 1 463
= 3760 3761
spec 66 213 690
spec 3762 112 3763
refl 3757
law 3765
subst 3759 3640 3682 3764 3766
+ 1 3646
= 3755 3768
spec 3762 1 3763
refl 3753
law 3771
subst 3769 3752 3681 3770 3772
subst 3756 3757 3697 3767 3773
* 463 8
+ 3754 3760
= 3775 3776
* 500 8
* 500 5
* 500 1
+ 3779 3780
= 3778 3781
all 3782
spec 74 213 690
spec 3783 1 3784
spec 3777 112 3785
subst 3751 3753 3697 3774 3786
refl 3748
law 3788
subst 3750 3742 3697 3787 3789
+ 1 3745
= 3746 3791
= 3744 1
+ 59 3652
+ 69 3658
+ 1 3658
= 3795 3796
* 1 17
= 70 3798
spec 66 5 690
spec 3799 1 3800
refl 3794
law 3802
subst 3797 59 64 3801 3803
* 112 8
* 112 1
+ 148 3806
= 3805 3807
all 3808
spec 74 5 690
spec 3809 1 3810
spec 72 112 3811
subst 3793 3794 3696 3804 3812
refl 3743
law 3814
subst 3792 3741 3696 3813 3815
subst 3747 3748 3698 3790 3816
* 3692 1
+ 70 3760
= 3818 3819
* 135 1
+ 3806 59
= 3821 3822
all 3823
spec 80 5 690
spec 3824 213 3825
spec 3820 2548 3826
subst 3695 3743 3698 3817 3827
subst 3695 3698 3685 3740 3828
* 3690 113
* 3692 3168
= 3831 3818
refl 3830
law 3833
subst 3832 113 2548 3173 3834
* 1 3168
= 3687 3836
+ 463 1
+ 1 463
= 3838 3839
spec 15 213 690
spec 3840 5 3841
refl 3686
law 3843
subst 3837 3663 3690 3842 3844
subst 3689 3830 3691 3835 3845
subst 3689 3691 3685 3829 3846
subst 3688 3686 3685 3847 3844
+ 3681 3652
+ 64 3849
+ 3682 3850
+ 3701 3658
+ 3699 3852
+ 3702 3853
= 3854 1
+ 3682 3849
+ 64 3856
+ 3702 3852
+ 3699 3858
= 3859 3710
= 3858 1
+ 3682 3652
+ 3681 3862
+ 3702 3658
+ 3701 3864
= 3865 3712
+ 3702 1
+ 1 3702
= 3867 3868
spec 15 3682 690
spec 3869 3652 3870
refl 3863
law 3872
subst 3866 3862 3683 3871 3873
+ 3702 3712
+ 3701 3867
= 3875 3876
* 213 500
+ 3878 8
+ 3878 1
+ 5 3880
= 3879 3881
all 3882
spec 34 3682 690
spec 3883 3681 3884
spec 3877 3652 3885
subst 3861 3863 3684 3874 3886
refl 3857
law 3888
subst 3860 3856 3684 3887 3889
+ 3702 3710
+ 3699 3867
= 3891 3892
spec 3883 64 3884
spec 3893 3849 3894
subst 3855 3857 3685 3890 3895
* 3663 1
+ 3652 3897
+ 3682 3898
+ 3702 3671
= 3900 3867
= 3671 1
+ 64 3681
+ 3652 3903
+ 3699 3701
+ 3658 3905
= 3906 1
+ 3652 3681
+ 64 3908
+ 3658 3701
+ 3699 3910
= 3911 3710
= 3714 3796
spec 15 3652 690
spec 3913 3681 3914
refl 3909
law 3916
subst 3912 3908 3849 3915 3917
+ 3658 3710
= 3919 3729
spec 3721 64 3722
spec 3920 3681 3921
subst 3907 3909 3850 3918 3922
= 3671 3714
= 3670 1
* 3690 1
* 3692 5
= 3927 1
+ 59 3752
+ 69 3754
= 3930 1
+ 64 3752
+ 3699 3754
= 3933 3710
refl 3932
law 3935
subst 3934 3752 3681 3770 3936
+ 1 3754
= 3930 3938
refl 3929
law 3940
subst 3939 59 64 3801 3941
subst 3931 3932 3903 3937 3942
spec 3820 1 3826
subst 3928 3929 3903 3943 3944
= 3670 64
refl 3897
law 3947
subst 3946 3663 3690 3842 3948
subst 3925 3926 3903 3945 3949
refl 3898
law 3951
subst 3924 3897 3903 3950 3952
subst 3902 3904 3850 3923 3953
refl 3899
law 3955
subst 3901 3898 3850 3954 3956
+ 1 3671
= 3672 3958
+ 3640 3898
refl 3960
law 3961
subst 3959 3640 3682 3764 3962
subst 3680 3899 3851 3957 3963
subst 3680 3851 3685 3896 3964
subst 3680 3685 3686 3848 3965
subst 3674 113 17 3679 3966
subst 3662 3663 127 3669 3967
mp 3656 3657 3968
intro 3969
mp 3651 690 3970
intro 3971
gen 3972
mp 116 690 3973
intro 3974
dne 3975
mp 3645 690 3976
intro 3977
gen 3978
mp 131 690 3979
intro 3980
dne 3981
intro 3982
intro 3983
gen 3984
gen 3985
gen 3986
gen 3987
mp 158 3639 3988
intro 3989
+ 213 112
+ 3991 1
= 3992 133
imp 3993 89
all 3994
imp 3995 89
+ 463 127
+ 3997 1
= 3998 3991
imp 3999 89
all 4000
imp 4001 89
+ 3991 8
= 4003 133
spec 4000 8 690
+ 3997 18
= 4006 2548
+ 3664 1
= 4006 4008
= 4006 1
+ 112 213
+ 5 4011
+ 1 4012
+ 3663 113
+ 3664 3168
= 1 4015
= 4015 1
+ 3690 2548
+ 3692 3693
= 4019 1
+ 1 4011
+ 5 4021
spec 3502 1 3503
spec 32 4011 4023
+ 213 2548
+ 5 4025
+ 463 3693
+ 17 4027
= 4028 25
= 4027 1
+ 1 3991
+ 5 3997
= 4032 8
spec 3840 112 3841
refl 4031
law 4035
subst 4033 3991 4011 4034 4036
+ 463 8
+ 5 3838
= 4038 4039
+ 500 8
+ 5 1529
= 4041 4042
all 4043
spec 34 213 690
spec 4044 1 4045
spec 4040 112 4046
subst 4030 4031 4021 4037 4047
refl 4026
law 4049
subst 4029 4025 4021 4048 4050
+ 3692 1
+ 17 3838
= 4052 4053
+ 135 1
= 4055 3499
all 4056
spec 23 5 690
spec 4057 213 4058
spec 4054 2548 4059
subst 4020 4026 4022 4051 4060
subst 4020 4022 4013 4024 4061
+ 3690 113
+ 3692 3168
= 4064 4052
refl 4063
law 4066
subst 4065 113 2548 3173 4067
+ 1 3168
= 4015 4069
refl 4014
law 4071
subst 4070 3663 3690 3842 4072
subst 4017 4063 4018 4068 4073
subst 4017 4018 4013 4062 4074
subst 4016 4014 4013 4075 4072
+ 4011 13
+ 127 463
+ 5 17
+ 4078 4079
= 4080 1
+ 1 3690
+ 112 4082
+ 5 3692
+ 127 4084
= 4085 1
+ 112 3690
+ 1 4087
+ 127 3692
+ 5 4089
= 4090 8
+ 127 25
+ 17 128
= 4092 4093
spec 3184 5 3185
spec 4094 213 4095
refl 4088
law 4097
subst 4091 4087 4012 4096 4098
+ 127 8
+ 5 128
= 4100 4101
spec 3184 1 3185
spec 4102 3690 4103
subst 4086 4088 4013 4099 4104
+ 213 13
+ 112 4106
+ 463 4079
+ 127 4108
= 4109 128
= 4108 1
+ 1 3663
+ 5 3664
= 4113 8
refl 4112
law 4115
subst 4114 3663 3690 3842 4116
spec 4040 5 4046
subst 4111 4112 4082 4117 4118
refl 4107
law 4120
subst 4110 4106 4082 4119 4121
+ 4078 1
+ 127 3838
= 4123 4124
+ 3663 1
= 4126 3180
all 4127
spec 23 112 690
spec 4128 213 4129
spec 4125 13 4130
subst 4081 4107 4083 4122 4131
subst 4081 4083 4013 4105 4132
+ 4011 8
+ 4078 18
= 4135 4123
refl 4134
law 4137
subst 4136 8 13 3462 4138
+ 1 18
= 4006 4140
refl 4003
law 4142
subst 4141 3991 4011 4034 4143
subst 4010 4134 4077 4139 4144
subst 4010 4077 4013 4133 4145
subst 4010 4013 4014 4076 4146
subst 4009 113 17 3679 4147
subst 4007 3663 127 3669 4148
mp 4004 4005 4149
intro 4150
mp 4002 690 4151
intro 4152
gen 4153
mp 116 690 4154
intro 4155
dne 4156
mp 3996 690 4157
intro 4158
gen 4159
mp 131 690 4160
intro 4161
dne 4162
intro 4163
intro 4164
gen 4165
gen 4166
gen 4167
gen 4168
mp 145 3990 4169
intro 4170
= 128 17
imp 4172 89
all 4173
imp 4174 89
= 3181 112
imp 4176 89
all 4177
imp 4178 89
= 4100 17
spec 4177 8 690
+ 213 18
= 4182 1
= 4182 13
+ 213 17
= 1 4185
refl 3168
law 4187
subst 4186 3168 112 690 4188
refl 112
law 4190
subst 747 112 3168 4189 4191
+ 1 3693
+ 3168 1
+ 4185 5
= 1 4195
= 4195 1
+ 3693 1
+ 17 213
+ 4199 5
= 4200 1
+ 5 2547
spec 32 127 4023
+ 17 3663
= 4204 25
= 3181 2552
spec 15 127 690
spec 4206 1 4207
refl 4101
law 4209
subst 4205 128 2547 4208 4210
+ 4199 1
+ 17 3181
= 4212 4213
spec 4057 127 4058
spec 4214 1 4215
subst 4201 4101 4202 4211 4216
subst 4201 4202 4193 4203 4217
= 4195 13
spec 4206 5 4207
refl 4194
law 4221
subst 4219 3168 3693 4220 4222
subst 4197 4198 4193 4218 4223
subst 4196 4194 4193 4224 4222
+ 127 13
+ 213 4079
= 4227 1
+ 5 4185
= 4229 8
refl 4069
law 4231
subst 4230 3168 3693 4220 4232
all 4040
spec 34 127 690
spec 4234 1 4235
spec 3183 5 4236
subst 4228 4069 4193 4233 4237
= 4182 3181
refl 4100
law 4240
subst 4239 8 13 3462 4241
subst 4183 4226 4193 4238 4242
subst 4183 4193 4194 4225 4243
subst 4184 3168 112 4192 4244
subst 4183 113 17 3679 4245
mp 4180 4181 4246
intro 4247
mp 4179 690 4248
intro 4249
gen 4250
mp 116 690 4251
intro 4252
dne 4253
mp 4175 690 4254
intro 4255
gen 4256
mp 116 690 4257
intro 4258
dne 4259
intro 4260
intro 4261
gen 4262
gen 4263
gen 4264
mp 126 4171 4265
intro 4266
= 3199 1
spec 106 0 690
= 3278 1
subst 4270 5 1 690 3448
mp 4268 4269 4271
intro 4272
intro 4273
gen 4274
gen 4275
mp 111 4267 4276
intro 4277
= 3191 176
spec 100 51 690
= 1 6
subst 4281 176 329 3213 3417
subst 3196 329 176 4282 3193
mp 4279 4280 4283
intro 4284
gen 4285
mp 103 4278 4286
intro 4287
spec 95 1 690
spec 3 1 690
mp 3 4289 4290
intro 4291
gen 4292
mp 98 4288 4293
intro 4294
= 3197 1
spec 90 0 690
mp 4296 4297 3203
intro 4298
gen 4299
mp 93 4295 4300
intro 4301
* 69 176
* 5 176
* 17 4304
= 4303 4305
imp 84 4306
all 4307
* 59 0
* 1 0
* 5 4310
= 4309 4311
ind 84
* 69 0
= 4314 1
= 0 1
* 5 0
* 17 0
= 4318 70
= 1 4317
mul0 1
law 4321
refl 4310
law 4323
subst 4320 4310 0 4322 4324
refl 4317
law 4326
subst 4319 0 4310 4325 4327
= 1 4318
mul0 5
law 4330
subst 4329 4317 0 4331 4327
subst 4316 4317 4311 4328 4332
mul0 59
law 4334
subst 4315 0 4311 4333 4335
mp 4312 4313 4336
* 112 17
* 4338 6
= 4339 1
+ 82 69
* 4338 5
+ 4342 4338
= 4343 1
+ 83 69
* 112 69
+ 4346 4338
= 4347 1
+ 59 5
* 17 4349
+ 69 17
* 112 4351
= 4352 3806
* 17 6
= 1 4354
mulS 5 1
law 4356
refl 4304
law 4358
subst 4355 4304 4349 4357 4359
refl 4350
law 4361
subst 4353 4349 4304 4360 4362
= 1 4352
+ 69 1
* 112 4365
+ 4346 3806
= 4366 4367
* 127 8
* 127 5
+ 4370 3653
= 4369 4371
all 4372
spec 74 17 690
spec 4373 59 4374
spec 4368 5 4375
subst 4364 4350 4345 4376 4362
subst 4348 4350 4305 4363 4377
+ 1 4338
= 4343 4379
refl 4341
law 4381
subst 4380 82 83 690 4382
subst 4344 4345 4305 4378 4383
mulS 69 1
law 4385
subst 4340 4341 4305 4384 4386
intro 4387
gen 4388
mp 4308 4337 4389
gen 4390
gen 4391
mp 87 4302 4392
intro 4393
+ 112 17
* 4395 5
= 4396 1
* 1 18
* 5 4395
= 4399 1
+ 3798 64
+ 3652 3699
= 4402 1
+ 70 64
+ 148 3699
+ 148 1
= 4405 4406
spec 66 1 690
spec 65 5 4408
refl 4404
law 4410
subst 4407 64 59 4409 4411
+ 1 3699
= 4402 4413
spec 65 17 4408
refl 4401
law 4416
subst 4414 3798 70 4415 4417
subst 4403 4404 77 4412 4418
* 5 113
+ 3652 59
= 4420 4421
spec 74 1 690
spec 73 17 4423
spec 4422 5 4424
subst 4400 4401 77 4419 4425
* 4395 1
* 1 4395
= 4427 4428
spec 66 18 690
spec 4429 1 4430
subst 4397 4398 77 4426 4431
gen 4432
gen 4433
gen 4434
mp 81 4394 4435
intro 4436
* 17 3428
* 17 176
+ 69 4439
= 4438 4440
imp 72 4441
all 4442
* 5 3197
+ 59 4317
= 4444 4445
ind 72
* 17 3199
= 4448 1
= 69 1
+ 59 0
+ 69 0
= 4452 4365
refl 4451
law 4454
subst 4453 0 4317 4332 4455
= 1 4452
add0 59
law 4458
subst 4457 4451 59 4459 4455
subst 4450 4451 4445 4456 4460
= 4448 70
refl 4444
law 4463
subst 4462 3197 1 3203 4464
subst 4449 59 4445 4461 4465
mp 4446 4447 4466
* 112 3442
= 4468 1
* 17 9
s 18
* 112 4471
= 4472 1
+ 68 17
* 112 18
+ 4475 112
= 4476 1
+ 71 17
+ 4338 148
+ 4479 112
= 4480 1
+ 70 17
+ 69 4482
+ 148 112
+ 4338 4484
+ 4338 1
= 4485 4486
* 112 6
= 1 4488
mulS 17 1
law 4490
refl 4439
law 4492
subst 4489 4439 4482 4491 4493
refl 4483
law 4495
subst 4487 4482 4439 4494 4496
+ 4479 1
+ 4338 4406
= 4498 4499
* 127 112
+ 4501 5
+ 4502 1
+ 4501 8
= 4503 4504
all 4505
spec 23 69 690
spec 4506 70 4507
spec 4500 17 4508
subst 4481 4483 4440 4497 4509
= 4476 2548
refl 4474
law 4512
subst 4511 68 71 690 4513
subst 4477 4478 4440 4510 4514
mulS 17 8
law 4516
subst 4473 4474 4440 4515 4517
= 4468 3806
addS 5 1
law 4520
refl 4438
law 4522
subst 4519 3428 9 4521 4523
subst 4469 4470 4440 4518 4524
intro 4525
gen 4526
mp 4443 4467 4527
gen 4528
gen 4529
mp 75 4437 4530
intro 4531
= 4304 1873
imp 65 4533
all 4534
= 4310 48
ind 65
= 4317 1
* 0 5
= 1 4539
spec 49 1 690
refl 48
law 4542
subst 4540 48 0 4541 4543
subst 4538 0 48 4544 4322
mp 4536 4537 4545
= 4354 1
= 4351 1
+ 64 5
* 6 17
= 1 4550
spec 62 1 690
spec 61 5 4552
refl 1873
law 4554
subst 4551 1873 4549 4553 4555
= 4351 42
refl 4349
law 4558
subst 4557 59 64 690 4559
subst 4548 4549 1873 4556 4560
subst 4547 4349 1873 4561 4357
intro 4562
gen 4563
mp 4535 4546 4564
gen 4565
mp 67 4532 4566
intro 4567
* 6 176
+ 4304 176
= 4569 4570
imp 61 4571
all 4572
+ 4310 0
= 2033 4574
ind 61
= 2037 1
+ 4317 0
= 1 4578
add0 4310
law 4580
refl 4574
law 4582
subst 4579 4574 4310 4581 4583
subst 4316 4310 4574 4584 4325
subst 4577 0 4574 4585 2041
mp 4575 4576 4586
* 159 6
= 4588 1
* 159 5
+ 4590 159
= 4591 1
+ 60 6
+ 69 5
+ 4594 159
= 4595 1
+ 60 5
s 4597
+ 4594 17
s 4599
= 4600 1
+ 4349 1
s 4602
+ 4351 5
s 4604
= 4605 1
+ 4349 176
+ 4351 6
= 4608 3430
refl 4607
law 4610
subst 4609 4349 4304 4360 4611
= 1 4608
addS 4349 1
law 4614
subst 4613 4607 4603 4615 4611
subst 4606 4607 4570 4612 4616
= 4600 176
+ 4594 1
+ 4365 5
= 4619 4620
+ 4338 5
+ 4622 1
+ 4486 5
= 4623 4624
all 4625
spec 29 59 690
spec 4626 1 4627
spec 4621 5 4628
refl 4598
law 4630
subst 4618 4597 4602 4629 4631
subst 4601 4603 4570 4617 4632
addS 60 5
law 4634
subst 4596 4598 4570 4633 4635
= 4591 3434
subst 4637 58 60 690 2181
subst 4592 4593 4570 4636 4638
mulS 6 1
law 4640
subst 4589 2179 4570 4639 4641
intro 4642
gen 4643
mp 4573 4587 4644
gen 4645
mp 63 4568 4646
intro 4647
* 51 176
= 4649 176
imp 56 4650
all 4651
* 51 0
= 4653 0
ind 56
mul0 51
law 4656
mp 4654 4655 4657
* 51 6
= 4659 1
+ 55 51
+ 330 51
= 4662 1
+ 55 0
s 4664
+ 330 0
s 4666
= 4667 1
s 55
= 331 176
refl 4669
law 4671
subst 4670 55 1 690 4672
= 4667 176
add0 55
law 4675
refl 4665
law 4677
subst 4674 4664 55 4676 4678
subst 4668 4669 176 4673 4679
addS 55 0
law 4681
subst 4663 4665 176 4680 4682
mulS 51 1
law 4684
subst 4660 4661 176 4683 4685
intro 4686
gen 4687
mp 4652 4658 4688
mp 57 4648 4689
intro 4690
* 5 51
= 4692 1
+ 4310 1
+ 4317 5
= 4695 1
= 4695 13
refl 4694
law 4698
subst 4697 4310 0 4322 4699
subst 4696 2 1 4290 4700
mulS 1 0
law 4702
subst 4693 4694 1 4701 4703
gen 4704
mp 54 4691 4705
intro 4706
* 0 176
= 4708 0
imp 49 4709
all 4710
* 0 0
= 4712 0
ind 49
mul0 0
law 4715
mp 4713 4714 4716
* 0 6
= 4718 1
+ 48 0
+ 4539 0
= 4721 1
add0 48
law 4723
subst 4722 48 0 690 4724
mulS 0 1
law 4726
subst 4719 4720 0 4725 4727
intro 4728
gen 4729
mp 4711 4717 4730
mp 50 4707 4731
intro 4732
= 113 25
imp 4734 1004
= 128 8
= 127 5
imp 4736 4737
all 4738
spec 40 17 690
spec 4739 5 4740
spec 4735 1 4741
= 135 1
= 3545 1
spec 14 5 3192
subst 4744 13 8 4745 690
subst 4743 42 8 4746 3588
mp 36 4742 4747
intro 4748
gen 4749
gen 4750
gen 4751
mp 47 4733 4752
intro 4753
+ 17 176
= 4755 3428
imp 4756 37
imp 38 4757
all 4758
= 3199 3197
imp 4760 104
ind 38
subst 4270 3197 1 3203 690
subst 688 3199 1 4763 3451
intro 4764
mp 4761 4762 4765
= 3540 9
inj 25 8
law 4768
+ 112 6
= 4770 1
subst 4771 3428 9 4521 690
= 1 4770
addS 17 1
law 4774
refl 4755
law 4776
subst 4773 4755 3540 4775 4777
subst 3543 4755 9 4772 4778
mp 4767 4769 4779
mp 36 690 4780
intro 4781
intro 4782
gen 4783
mp 4759 4766 4784
gen 4785
gen 4786
mp 41 4754 4787
intro 4788
+ 112 18
= 4790 1
+ 4395 5
= 4792 1
+ 4079 1
+ 17 112
+ 4795 1
+ 17 113
= 4796 4797
spec 4057 17 4058
spec 4798 1 4799
= 4792 13
spec 3556 5 3557
refl 19
law 4803
subst 4801 18 4079 4802 4804
subst 4793 4794 31 4800 4805
= 1 4792
+ 4395 1
+ 112 25
= 4808 4809
= 4194 4100
all 4811
spec 23 17 690
spec 4812 5 4813
spec 4810 1 4814
subst 4807 19 20 4815 4804
subst 4791 19 31 4806 4816
gen 4817
gen 4818
gen 4819
mp 35 4789 4820
intro 4821
+ 17 13
+ 135 17
= 1 4824
spec 4812 1 4813
spec 4056 5 4826
refl 26
law 4828
subst 4825 26 4823 4827 4829
= 4790 113
refl 20
law 4832
subst 4831 8 13 3462 4833
subst 4791 4823 26 4830 4834
subst 4793 20 26 4835 4815
gen 4836
gen 4837
gen 4838
mp 30 4822 4839
intro 4840
+ 18 176
+ 17 3428
= 4842 4843
imp 21 4844
all 4845
+ 8 0
+ 5 3197
= 4847 4848
ind 21
+ 18 0
= 4851 1
= 18 25
= 1 3199
refl 3197
law 4855
subst 4854 3197 1 3203 4856
refl 8
law 4858
subst 4853 1 3197 4857 4859
add0 8
law 4861
subst 4852 8 4848 4860 4862
mp 4849 4850 4863
+ 4395 6
= 4865 1
s 19
s 4792
= 4868 1
s 20
s 4790
= 4871 1
+ 17 9
+ 112 4471
= 4874 113
= 1 3442
subst 4876 3428 9 4521 3509
refl 4873
law 4878
subst 4875 9 3428 4877 4879
= 1 4874
addS 17 8
law 4882
subst 4881 4873 4870 4883 4879
subst 4872 4873 4843 4880 4884
= 4868 176
refl 4867
law 4887
subst 4886 19 20 690 4888
subst 4869 4870 4843 4885 4889
addS 18 1
law 4891
subst 4866 4867 4843 4890 4892
intro 4893
gen 4894
mp 4846 4864 4895
gen 4896
gen 4897
mp 24 4841 4898
intro 4899
+ 176 5
= 3428 4901
imp 14 4902
all 4903
= 3197 2
ind 14
+ 0 5
= 1 4907
refl 2
law 4909
subst 4908 2 1 4290 4910
subst 4268 1 2 4911 3203
mp 4905 4906 4912
= 4471 1
s 13
+ 6 17
= 1 4916
spec 11 1 690
spec 10 5 4918
refl 4901
law 4920
subst 4917 4901 4915 4919 4921
= 4471 176
refl 9
law 4924
subst 4923 8 13 690 4925
subst 4914 4915 4901 4922 4926
subst 3443 9 4901 4927 4521
intro 4928
gen 4929
mp 4904 4913 4930
gen 4931
mp 16 4900 4932
intro 4933
+ 6 176
s 3428
= 4935 4936
imp 10 4937
all 4938
+ 176 0
= 4940 3198
ind 10
+ 6 0
= 4943 1
subst 3392 1 3197 4857 3417
add0 176
law 4946
subst 4944 176 3198 4945 4947
mp 4941 4942 4948
+ 159 6
= 4950 1
s 7
s 3444
= 4953 1
s 9
s 4471
= 4956 176
refl 4955
law 4958
subst 4957 9 3428 4877 4959
= 4953 176
refl 4952
law 4962
subst 4961 7 9 690 4963
subst 4954 4955 4936 4960 4964
addS 6 1
law 4966
subst 4951 4952 4936 4965 4967
intro 4968
gen 4969
mp 4939 4949 4970
gen 4971
mp 12 4934 4972
intro 4973
+ 0 176
= 4975 176
imp 3 4976
all 4977
+ 0 0
= 4979 0
ind 3
add0 0
law 4982
mp 4980 4981 4983
+ 0 6
= 4985 1
s 2
s 4907
= 4988 176
refl 4987
law 4990
subst 4989 2 1 690 4991
addS 0 1
law 4993
subst 4986 4987 176 4992 4994
intro 4995
gen 4996
mp 4978 4984 4997
mp 4 4974 4998"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 4
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 4 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5)))) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6))) → False)) → False) → False)) → False)) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5)))) → False)) → False) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5)))) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6))) → False)) → False) → False)) → False)) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5)))) → False)) → False) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = n2)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n5)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5))))) → ((∃ n7 : Nat, (((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6)))))) ∧ ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n5)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5))))) → False) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)))))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n5)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5))))) → ((∃ n7 : Nat, (((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6)))))) ∧ ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n5)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5))))) → False) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)))))))) → (n1 = n2)))))) :=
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
