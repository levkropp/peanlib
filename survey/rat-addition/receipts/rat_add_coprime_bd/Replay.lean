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
  peanis_table% "v n10
v n9
* 0 1
z
= 2 3
v n8
v n7
* 5 6
= 7 3
v n6
v n5
* 9 10
= 11 3
v n0
* 0 13
v n1
* 5 15
+ 14 16
+ 17 10
* 1 13
* 6 15
+ 19 20
+ 21 9
= 18 22
* 15 13
v n12
v n11
+ 25 26
= 24 27
bot
imp 28 29
all 30
imp 31 29
= 24 9
imp 33 29
all 34
imp 35 29
s 3
= 13 37
imp 36 38
imp 32 39
all 40
+ 0 1
= 24 42
imp 43 29
all 44
imp 45 29
= 24 10
imp 47 29
all 48
imp 49 29
imp 50 38
imp 46 51
all 52
v n3
* 54 13
= 55 10
imp 56 29
all 57
imp 58 29
v n4
= 55 60
imp 61 29
all 62
imp 63 29
= 24 60
imp 65 29
all 66
imp 67 29
imp 50 68
imp 36 69
all 70
imp 71 29
imp 64 72
imp 73 29
imp 74 29
imp 59 75
imp 76 29
+ 37 13
= 78 54
imp 79 29
all 80
imp 81 29
v n2
* 83 15
= 84 60
* 83 13
= 86 54
+ 5 6
= 24 88
imp 89 29
all 90
imp 91 29
= 24 83
imp 93 29
all 94
imp 95 29
imp 96 38
imp 92 97
all 98
imp 87 99
imp 85 100
imp 82 101
imp 77 102
imp 53 103
imp 41 104
imp 23 105
imp 12 106
imp 8 107
imp 4 108
all 109
all 110
all 111
all 112
all 113
all 114
all 115
all 116
all 117
all 118
all 119"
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
imp 226 89
all 241
imp 242 89
imp 243 201
all 244
= 59 17
imp 246 89
all 247
imp 248 89
imp 249 249
imp 102 250
all 251
imp 252 89
imp 92 253
imp 254 89
imp 255 89
imp 102 256
imp 257 89
all 258
+ 51 1
= 260 5
imp 261 89
all 262
imp 263 89
imp 264 207
all 265
= 260 6
imp 267 89
all 268
imp 269 89
all 270
s 122
= 7 272
imp 273 89
all 274
imp 275 89
* 272 1
+ 277 5
= 278 17
imp 279 89
all 280
imp 281 89
imp 282 89
imp 276 283
imp 284 89
imp 285 89
all 286
imp 287 89
all 288
all 289
= 7 122
imp 291 89
all 292
imp 293 89
+ 69 1
= 295 122
imp 296 89
imp 294 297
imp 298 89
imp 299 89
all 300
imp 301 89
imp 302 89
all 303
imp 304 89
imp 264 305
all 306
all 307
= 17 0
= 1 122
imp 309 310
= 260 122
imp 312 89
all 313
imp 314 89
* 122 1
+ 316 5
= 317 137
imp 318 89
all 319
imp 320 89
imp 321 89
imp 294 322
imp 323 89
imp 315 324
imp 325 89
imp 311 326
imp 327 89
imp 299 328
all 329
all 330
all 331
all 332
= 5 0
= 1 17
imp 334 335
= 260 17
imp 337 89
all 338
imp 339 89
= 7 17
imp 341 89
all 342
imp 343 89
+ 70 5
= 345 122
imp 346 89
all 347
imp 348 89
imp 349 89
imp 344 350
imp 351 89
imp 340 352
imp 353 89
imp 336 354
imp 355 89
imp 356 89
all 357
imp 358 89
all 359
all 360
imp 183 118
all 362
all 363
= 59 122
imp 365 89
all 366
imp 367 89
= 59 137
imp 369 89
all 370
imp 371 89
imp 368 249
imp 372 373
all 374
imp 375 89
imp 249 376
imp 377 89
imp 378 89
imp 368 379
imp 380 89
imp 372 249
imp 368 382
all 383
imp 384 89
imp 368 385
imp 386 89
imp 387 89
imp 249 388
imp 389 89
imp 381 390
all 391
all 392
all 393
= 316 17
imp 395 89
all 396
imp 397 89
= 316 18
imp 399 89
all 400
imp 401 89
= 316 5
imp 403 89
all 404
imp 405 89
imp 402 406
imp 398 407
all 408
all 409
all 410
imp 402 398
imp 406 412
all 413
all 414
all 415
+ 17 158
+ 0 316
= 417 418
imp 419 89
all 420
imp 421 89
imp 422 89
all 423
imp 424 89
= 70 5
imp 426 89
all 427
imp 428 89
imp 425 429
all 430
all 431
v n5
* 433 5
+ 137 434
* 433 1
+ 122 436
= 435 437
imp 438 89
all 439
imp 440 89
imp 441 89
all 442
imp 443 89
+ 122 434
+ 17 436
= 445 446
imp 447 89
all 448
imp 449 89
imp 450 89
all 451
imp 452 89
= 435 446
imp 454 89
all 455
imp 456 89
imp 457 89
all 458
imp 459 89
imp 453 460
imp 444 461
all 462
all 463
all 464
all 465
* 137 5
+ 122 467
* 137 1
+ 17 469
= 468 470
imp 471 89
all 472
imp 473 89
imp 474 89
all 475
imp 476 89
+ 17 467
+ 122 469
= 478 479
imp 480 89
all 481
imp 482 89
imp 483 89
all 484
imp 485 89
imp 477 486
all 487
all 488
all 489
= 469 122
imp 491 89
all 492
imp 493 89
imp 477 453
imp 494 495
all 496
all 497
all 498
all 499
imp 429 425
all 501
all 502
= 59 433
imp 504 89
all 505
imp 506 89
imp 507 249
imp 372 508
all 509
imp 510 89
imp 372 511
imp 512 89
imp 513 89
imp 368 514
imp 515 89
imp 368 508
all 517
imp 518 89
imp 372 519
imp 520 89
imp 521 89
imp 249 522
imp 523 89
imp 516 524
imp 444 525
all 526
all 527
all 528
all 529
imp 309 334
= 7 137
imp 532 89
all 533
imp 534 89
* 122 17
+ 536 1
= 537 137
imp 538 89
imp 535 539
imp 540 89
imp 541 89
all 542
imp 543 89
imp 315 544
imp 545 89
imp 531 546
imp 547 89
imp 299 548
all 549
all 550
all 551
all 552
imp 334 201
imp 340 302
imp 555 89
imp 554 556
imp 557 89
imp 558 89
all 559
imp 560 89
all 561
all 562
imp 210 344
all 564
all 565
s 137
+ 567 1
s 433
= 568 569
imp 570 89
all 571
imp 572 89
* 567 5
+ 574 122
= 575 433
* 567 1
+ 577 17
= 578 433
imp 579 214
imp 576 580
imp 573 581
all 582
all 583
all 584
all 585
all 586
all 587
+ 272 1
= 589 433
imp 590 89
all 591
imp 592 89
* 137 122
+ 594 17
= 595 433
imp 596 89
imp 593 597
imp 598 89
= 7 433
imp 600 89
all 601
imp 602 89
+ 467 1
= 604 433
imp 605 89
imp 603 606
imp 607 89
= 122 5
= 17 1
imp 610 89
imp 609 611
imp 612 89
imp 608 613
imp 599 614
all 615
all 616
all 617
all 618
all 619
all 620
imp 328 299
imp 548 622
imp 315 623
all 624
all 625
all 626
all 627
imp 328 296
imp 548 629
all 630
all 631
all 632
all 633
+ 137 316
= 417 635
imp 636 89
all 637
imp 638 89
imp 639 89
all 640
imp 641 89
imp 356 642
all 643
all 644
all 645
= 122 0
= 5 17
imp 647 648
= 260 137
imp 650 89
all 651
imp 652 89
= 179 137
imp 654 89
all 655
imp 656 89
+ 469 17
= 658 122
imp 659 89
all 660
imp 661 89
imp 662 89
imp 657 663
imp 664 89
imp 653 665
imp 666 89
imp 649 667
imp 668 89
imp 507 382
all 670
imp 671 89
imp 368 672
imp 673 89
imp 674 89
imp 372 675
imp 676 89
imp 524 677
imp 669 678
all 679
all 680
all 681
all 682
= 25 122
imp 684 89
all 685
imp 686 89
imp 381 89
all 688
imp 689 89
imp 687 690
all 691
all 692
all 693
all 690
all 695
imp 429 406
imp 398 697
all 698
all 699
all 700
* 536 1
= 702 158
imp 703 89
all 704
imp 705 89
imp 429 706
all 707
all 708
all 709
imp 309 89
imp 706 429
imp 711 712
all 713
all 714
all 715
= 316 433
imp 717 89
all 718
imp 719 89
= 316 137
imp 721 89
all 722
imp 723 89
v n6
= 59 725
imp 726 89
all 727
imp 728 89
imp 507 372
imp 729 730
all 731
imp 732 89
imp 724 733
imp 734 89
imp 735 89
imp 720 736
imp 737 89
* 17 433
= 59 739
imp 740 89
all 741
imp 742 89
* 17 137
= 59 744
imp 745 89
all 746
imp 747 89
* 17 122
= 59 749
imp 750 89
all 751
imp 752 89
imp 748 753
imp 743 754
imp 738 755
all 756
all 757
all 758
all 759
all 760
imp 114 429
all 762
all 763
= 1 51
imp 249 765
imp 368 766
all 767
= 55 17
imp 769 89
all 770
imp 771 89
= 59 51
imp 773 89
all 774
imp 775 89
imp 249 776
imp 368 777
all 778
imp 779 89
imp 97 780
imp 781 89
imp 782 89
imp 772 783
imp 784 89
imp 768 785
all 786
all 787
= 316 69
imp 789 89
all 790
imp 791 89
imp 398 792
all 793
all 794
all 795
imp 368 765
imp 249 797
all 798
= 59 536
imp 800 89
all 801
imp 802 89
imp 803 368
imp 368 803
imp 805 89
imp 804 806
imp 807 89
imp 799 808
all 809
all 810
all 811
imp 372 766
all 813
imp 768 814
imp 398 815
all 816
all 817
all 818
imp 768 799
all 820
all 821
= 25 69
imp 823 89
all 824
imp 825 89
imp 264 826
all 827
all 828
imp 202 118
imp 429 830
all 831
all 832
= 48 5
imp 834 89
all 835
imp 836 89
imp 837 201
all 838
imp 249 114
imp 429 840
all 841
all 842
imp 776 765
all 844
= 69 137
= 70 122
imp 847 768
imp 846 848
imp 315 849
imp 738 850
all 851
all 852
all 853
all 854
all 855
= 260 69
imp 857 89
all 858
imp 859 89
imp 264 860
imp 340 861
all 862
all 863
imp 334 89
imp 865 201
imp 99 866
all 867
all 868
imp 406 402
imp 398 870
all 871
all 872
all 873
= 69 0
+ 122 17
= 59 876
imp 877 89
all 878
imp 879 89
imp 249 89
imp 368 881
imp 882 89
imp 880 883
imp 875 884
all 885
all 886
all 887
* 725 433
= 889 0
= 594 0
+ 725 137
+ 892 5
+ 433 122
+ 894 17
= 893 895
+ 433 137
= 59 897
imp 898 89
all 899
imp 900 89
v n7
+ 902 725
= 59 903
imp 904 89
all 905
imp 906 89
imp 880 907
imp 901 908
imp 896 909
imp 875 910
imp 891 911
imp 890 912
all 913
all 914
all 915
all 916
all 917
all 918
all 919
v n8
* 921 902
= 922 0
* 921 5
* 725 17
+ 924 925
+ 926 122
* 902 5
* 433 17
+ 928 929
+ 930 137
= 927 931
v n9
+ 933 921
* 934 17
= 59 935
imp 936 89
all 937
imp 938 89
* 903 122
= 59 940
imp 941 89
all 942
imp 943 89
imp 901 944
imp 939 945
imp 932 946
imp 891 947
imp 890 948
imp 923 949
all 950
all 951
all 952
all 953
all 954
all 955
all 956
all 957
all 958
v n10
+ 960 933
= 59 961
imp 962 89
all 963
imp 964 89
v n11
+ 966 960
= 59 967
imp 968 89
all 969
imp 970 89
imp 729 765
imp 971 972
hyp
spec 973 1 974
* 961 122
= 59 976
imp 977 89
all 978
imp 979 89
imp 980 965
imp 965 980
imp 982 89
imp 981 983
imp 372 765
imp 249 985
all 986
imp 507 765
imp 249 988
all 989
* 967 137
= 59 991
imp 992 89
all 993
imp 994 89
imp 995 971
imp 971 995
imp 997 89
imp 996 998
imp 999 89
imp 990 1000
v n12
+ 1002 966
* 1003 17
= 59 1004
imp 1005 89
all 1006
imp 1007 89
= 59 1003
imp 1009 89
all 1010
imp 1011 89
imp 1008 1012
imp 1012 1008
imp 1014 89
imp 1013 1015
imp 1016 89
imp 799 1017
all 1018
spec 811 934 974
spec 1019 17 1020
spec 1001 1 1021
imp 368 985
all 1023
imp 847 89
all 1025
imp 1026 89
imp 814 768
imp 1027 1028
spec 818 1 974
spec 817 5 1030
spec 1029 17 1031
mp 249 1032 974
imp 372 797
all 1034
imp 507 766
all 1036
imp 1037 990
spec 821 17 974
spec 1038 5 1039
= 158 137
= 536 433
= 469 725
imp 1043 89
all 1044
imp 1045 89
= 469 433
imp 1047 89
all 1048
imp 1049 89
= 59 902
imp 1051 89
all 1052
imp 1053 89
imp 729 507
imp 1054 1055
all 1056
imp 1057 89
imp 1050 1058
imp 1059 89
imp 1060 89
imp 1046 1061
imp 1062 89
= 436 902
imp 1064 89
all 1065
imp 1066 89
= 436 725
imp 1068 89
all 1069
imp 1070 89
= 59 921
imp 1072 89
all 1073
imp 1074 89
imp 1054 729
imp 1075 1076
all 1077
imp 1078 89
imp 1071 1079
imp 1080 89
imp 1081 89
imp 1067 1082
imp 1083 89
= 260 433
imp 1085 89
all 1086
imp 1087 89
= 594 725
imp 1047 1037
imp 1089 1090
imp 1088 1091
imp 1084 1092
* 725 1
= 1094 921
imp 1095 89
all 1096
imp 1097 89
= 1094 902
imp 1099 89
all 1100
imp 1101 89
= 59 933
imp 1103 89
all 1104
imp 1105 89
imp 1075 1054
imp 1106 1107
all 1108
imp 1109 89
imp 1102 1110
imp 1111 89
imp 1112 89
imp 1098 1113
imp 1114 89
= 260 725
imp 1116 89
all 1117
imp 1118 89
= 434 902
imp 1068 768
imp 1120 1121
imp 1119 1122
imp 1115 1123
all 1124
= 316 933
imp 1126 89
all 1127
imp 1128 89
= 316 921
imp 1130 89
all 1131
imp 1132 89
= 59 960
imp 1134 89
all 1135
imp 1136 89
imp 1106 372
imp 1137 1138
all 1139
imp 1140 89
imp 1133 1141
imp 1142 89
imp 1143 89
imp 1129 1144
imp 1145 89
= 69 921
= 70 902
imp 1148 768
imp 1147 1149
imp 315 1150
imp 1146 1151
all 1152
all 1153
= 316 960
imp 1155 89
all 1156
imp 1157 89
= 59 966
imp 1159 89
all 1160
imp 1161 89
imp 1162 730
all 1163
imp 1164 89
imp 724 1165
imp 1166 89
imp 1167 89
imp 1158 1168
imp 1169 89
= 69 933
imp 1171 848
imp 315 1172
imp 1170 1173
all 1174
all 1175
all 1176
spec 855 433 974
spec 1177 137 1178
spec 1154 122 1179
spec 1125 17 1180
spec 1093 5 1181
mp 1063 1182 974
mp 653 1183 974
mp 1042 1184 974
mp 1041 1185 974
mp 1035 1040 1186
mp 1024 1033 1187
mp 987 1022 1188
mp 981 974 974
intro 1190
intro 1191
mp 984 1189 1192
intro 1193
dne 1194
+ 921 902
= 59 1196
imp 1197 89
all 1198
imp 1199 89
* 966 5
* 933 17
+ 1201 1202
+ 1203 725
* 960 5
* 921 17
+ 1205 1206
+ 1207 902
= 1204 1208
* 902 725
= 1210 0
* 933 921
= 1212 0
* 966 960
= 1214 0
* 1002 966
= 1216 0
* 960 933
= 1218 0
* 1002 17
* 960 122
+ 1220 1221
+ 1222 902
* 966 17
* 933 122
+ 1224 1225
+ 1226 921
= 1223 1227
v n13
+ 1229 1002
* 1230 122
= 59 1231
imp 1232 89
all 1233
imp 1234 89
= 59 934
imp 1236 89
all 1237
imp 1238 89
imp 1239 995
imp 1235 1240
imp 1228 1241
imp 923 1242
imp 1219 1243
imp 1217 1244
* 1229 1002
= 1246 0
* 1229 5
* 966 137
+ 1248 1249
+ 1250 921
* 1002 5
* 960 137
+ 1252 1253
+ 1254 933
= 1251 1255
v n14
+ 1257 1229
* 1258 17
= 59 1259
imp 1260 89
all 1261
imp 1262 89
* 1003 433
= 59 1264
imp 1265 89
all 1266
imp 1267 89
imp 965 1268
imp 1263 1269
imp 1256 1270
imp 1213 1271
imp 1215 1272
imp 1247 1273
all 1274
* 1257 1229
= 1276 0
* 1257 5
+ 1278 1220
+ 1279 933
+ 1248 1224
+ 1281 960
= 1280 1282
v n15
+ 1284 1257
* 1285 17
= 59 1286
imp 1287 89
all 1288
imp 1289 89
imp 971 1235
imp 1290 1291
imp 1283 1292
imp 1219 1293
imp 1217 1294
imp 1277 1295
all 1296
all 1297
* 1284 1257
= 1299 0
* 966 122
= 1301 0
* 1284 5
* 1229 17
+ 1303 1304
+ 1305 122
+ 1279 966
= 1306 1307
v n16
+ 1309 1284
* 1310 17
= 59 1311
imp 1312 89
all 1313
imp 1314 89
+ 1002 137
= 59 1316
imp 1317 89
all 1318
imp 1319 89
* 1258 122
= 59 1321
imp 1322 89
all 1323
imp 1324 89
imp 1320 1325
imp 1315 1326
imp 1308 1327
imp 1302 1328
imp 1247 1329
imp 1300 1330
all 1331
all 1332
all 1333
* 1309 1284
= 1335 0
* 1309 5
* 1257 17
+ 1337 1338
+ 1339 122
+ 1305 137
= 1340 1341
v n17
+ 1343 1309
* 1344 17
= 59 1345
imp 1346 89
all 1347
imp 1348 89
* 1285 122
= 59 1350
imp 1351 89
all 1352
imp 1353 89
imp 901 1354
imp 1349 1355
imp 1342 1356
imp 891 1357
imp 1277 1358
imp 1336 1359
all 1360
all 1361
all 1362
all 1363
* 1343 1309
= 1365 0
* 1284 433
= 1367 0
* 1343 5
* 1284 17
+ 1369 1370
+ 1371 122
+ 1337 929
+ 1373 137
= 1372 1374
v n18
+ 1376 1343
* 1377 17
= 59 1378
imp 1379 89
all 1380
imp 1381 89
+ 1309 725
* 1383 122
= 59 1384
imp 1385 89
all 1386
imp 1387 89
imp 901 1388
imp 1382 1389
imp 1375 1390
imp 891 1391
imp 1368 1392
imp 1366 1393
all 1394
all 1395
all 1396
all 1397
all 1398
* 1376 1343
= 1400 0
* 1376 5
+ 1402 925
+ 1403 122
+ 1369 929
+ 1405 137
= 1404 1406
v n19
+ 1408 1376
* 1409 17
= 59 1410
imp 1411 89
all 1412
imp 1413 89
imp 1414 945
imp 1407 1415
imp 891 1416
imp 890 1417
imp 1401 1418
all 1419
all 1420
all 1421
all 1422
all 1423
all 1424
* 1408 902
= 1426 0
* 1408 5
+ 1428 925
+ 1429 122
= 1430 931
v n20
+ 1432 921
* 1433 17
= 59 1434
imp 1435 89
all 1436
imp 1437 89
imp 1438 945
imp 1431 1439
imp 891 1440
imp 890 1441
imp 1427 1442
all 1443
all 1444
all 1445
all 1446
all 1447
all 1448
all 1449
spec 958 966 974
spec 1450 960 1451
spec 1425 933 1452
spec 1399 921 1453
spec 1364 902 1454
spec 1334 725 1455
spec 1298 17 1456
spec 1275 5 1457
spec 1245 1 1458
mp 1215 1459 974
mp 1213 1460 974
mp 1211 1461 974
mp 1209 1462 974
* 5 967
* 967 5
* 17 1003
= 1466 1
* 5 960
* 5 966
+ 1468 1469
= 1 1004
= 1004 1
+ 960 966
* 1473 5
+ 966 1002
* 1475 17
= 1476 1
+ 1205 1201
+ 1224 1220
= 1479 1
+ 1468 1201
* 17 966
+ 1482 1220
+ 1482 1
= 1483 1484
* 1002 1
* 1 1002
= 1486 1487
spec 66 966 974
spec 1488 5 1489
refl 1481
law 1491
subst 1485 1201 1469 1490 1492
+ 1 1220
= 1479 1494
* 966 1
* 1 966
= 1496 1497
spec 66 960 974
spec 1498 5 1499
refl 1478
law 1501
subst 1495 1205 1468 1500 1502
subst 1480 1481 1470 1493 1503
* 1475 1
+ 1496 1486
= 1505 1506
+ 1002 5
* 1508 1
+ 1486 59
= 1509 1510
all 1511
spec 80 960 974
spec 1512 966 1513
spec 1507 5 1514
subst 1477 1478 1470 1504 1515
* 1 17
= 1004 1517
+ 1002 1
+ 1 1002
= 1519 1520
spec 15 966 974
spec 1521 960 1522
refl 1465
law 1524
subst 1518 967 1473 1523 1525
subst 1472 1474 1470 1516 1526
subst 1471 1465 1470 1527 1525
* 5 1473
+ 966 1
* 17 1530
+ 1482 70
= 1531 1532
* 122 8
+ 158 316
= 1534 1535
all 1536
spec 74 5 974
spec 1537 960 1538
spec 1533 966 1539
= 1466 70
refl 1464
law 1542
subst 1541 967 1473 1523 1543
subst 1467 1529 1470 1540 1544
subst 1467 1470 1465 1528 1545
= 70 158
imp 1547 89
all 1548
imp 1549 89
imp 1027 1550
spec 795 1 974
spec 794 5 1552
spec 1551 967 1553
mp 249 1554 974
subst 429 1464 1465 1546 1555
mp 1008 1463 1556
mp 1200 1557 974
mp 980 1195 1558
mp 965 975 1559
* 5 122
= 1 156
* 1 137
= 469 1563
spec 66 122 974
spec 1564 5 1565
refl 158
law 1567
subst 1562 158 1561 1566 1568
spec 1551 122 1553
mp 249 1570 974
subst 429 1561 158 1569 1571
subst 429 158 137 974 1572
mp 507 1560 1573
intro 1574
intro 1575
gen 1576
intro 1577
intro 1578
intro 1579
intro 1580
intro 1581
intro 1582
intro 1583
intro 1584
intro 1585
intro 1586
gen 1587
gen 1588
gen 1589
gen 1590
gen 1591
gen 1592
gen 1593
gen 1594
gen 1595
gen 1596
gen 1597
intro 1598
+ 925 929
+ 725 433
* 1601 17
* 902 122
* 725 122
+ 1603 1604
= 1605 1
* 17 725
+ 739 1607
= 1 940
= 940 1
+ 433 725
* 1611 17
+ 725 902
* 1613 122
= 1614 1
+ 929 925
+ 1604 1603
= 1617 1
+ 739 925
* 122 725
+ 1620 1603
+ 1620 1
= 1621 1622
* 902 1
* 1 902
= 1624 1625
spec 66 725 974
spec 1626 17 1627
refl 1619
law 1629
subst 1623 925 1607 1628 1630
+ 1 1603
= 1617 1632
* 1 725
= 1094 1634
spec 66 433 974
spec 1635 17 1636
refl 1616
law 1638
subst 1633 929 739 1637 1639
subst 1618 1619 1608 1631 1640
* 1613 1
+ 1094 1624
= 1642 1643
+ 902 5
* 1645 1
+ 1624 59
= 1646 1647
all 1648
spec 80 433 974
spec 1649 725 1650
spec 1644 17 1651
subst 1615 1616 1608 1641 1652
* 1 122
= 940 1654
+ 902 1
+ 1 902
= 1656 1657
spec 15 725 974
spec 1658 433 1659
refl 1602
law 1661
subst 1655 1601 1611 1660 1662
subst 1610 1612 1608 1653 1663
subst 1609 1602 1608 1664 1662
+ 1607 739
* 122 902
+ 1667 1
+ 1 1667
= 1668 1669
spec 15 1607 974
spec 1670 739 1671
+ 1607 929
+ 1667 1604
= 1674 1668
refl 1673
law 1676
subst 1675 929 739 1637 1677
+ 1 1604
= 1605 1679
refl 1600
law 1681
subst 1680 925 1607 1628 1682
subst 1606 1673 1666 1678 1683
subst 1606 1666 1608 1672 1684
subst 1606 1608 1602 1665 1685
+ 1202 1206
= 59 1687
imp 1688 89
all 1689
imp 1690 89
+ 925 924
+ 1692 122
+ 929 928
+ 1694 137
= 1693 1695
* 924 928
= 1697 0
* 925 929
= 1699 0
* 1603 1604
= 1701 0
* 1202 1206
= 1703 0
* 433 137
= 1705 0
+ 1603 1202
+ 1707 137
+ 1604 1206
+ 1709 433
= 1708 1710
+ 1221 1225
= 59 1712
imp 1713 89
all 1714
imp 1715 89
= 59 1601
imp 1717 89
all 1718
imp 1719 89
* 921 137
* 902 137
+ 1721 1722
= 59 1723
imp 1724 89
all 1725
imp 1726 89
imp 1720 1727
imp 1716 1728
imp 1711 1729
imp 1706 1730
imp 1704 1731
imp 1702 1732
* 1721 1722
= 1734 0
* 1221 1225
= 1736 0
* 725 5
= 1738 0
+ 1721 1221
+ 1740 5
+ 1722 1225
+ 1742 725
= 1741 1743
+ 1249 1253
= 59 1745
imp 1746 89
all 1747
imp 1748 89
+ 902 17
= 59 1750
imp 1751 89
all 1752
imp 1753 89
* 933 433
* 921 433
+ 1755 1756
= 59 1757
imp 1758 89
all 1759
imp 1760 89
imp 1754 1761
imp 1749 1762
imp 1744 1763
imp 1739 1764
imp 1737 1765
imp 1735 1766
all 1767
* 1755 1756
= 1769 0
* 1249 1253
= 1771 0
+ 1755 1249
+ 1773 5
+ 1756 1253
+ 1775 17
= 1774 1776
* 1002 433
* 966 433
+ 1778 1779
= 59 1780
imp 1781 89
all 1782
imp 1783 89
* 960 725
* 933 725
+ 1785 1786
= 59 1787
imp 1788 89
all 1789
imp 1790 89
imp 880 1791
imp 1784 1792
imp 1777 1793
imp 875 1794
imp 1772 1795
imp 1770 1796
all 1797
all 1798
* 1785 1786
= 1800 0
* 1778 122
= 1802 0
+ 1785 1778
+ 1804 5
+ 1786 122
+ 1806 17
= 1805 1807
* 1229 725
+ 1809 137
= 59 1810
imp 1811 89
all 1812
imp 1813 89
* 966 902
* 960 902
+ 1815 1816
= 59 1817
imp 1818 89
all 1819
imp 1820 89
imp 880 1821
imp 1814 1822
imp 1808 1823
imp 875 1824
imp 1803 1825
imp 1801 1826
all 1827
all 1828
all 1829
* 1815 1816
= 1831 0
+ 1815 137
+ 1833 5
+ 1816 122
+ 1835 17
= 1834 1836
* 1002 921
* 966 921
+ 1838 1839
= 59 1840
imp 1841 89
all 1842
imp 1843 89
imp 880 1844
imp 901 1845
imp 1837 1846
imp 875 1847
imp 891 1848
imp 1832 1849
all 1850
all 1851
all 1852
all 1853
* 1838 433
= 1855 0
+ 1838 137
+ 1857 5
= 1858 895
* 1229 933
+ 1860 725
= 59 1861
imp 1862 89
all 1863
imp 1864 89
imp 880 1865
imp 901 1866
imp 1859 1867
imp 875 1868
imp 891 1869
imp 1856 1870
all 1871
all 1872
all 1873
all 1874
all 1875
spec 919 925 974
spec 1876 929 1877
spec 1854 924 1878
spec 1830 928 1879
spec 1799 137 1880
spec 1768 122 1881
spec 1733 1 1882
= 1701 1
* 17 17
* 889 1885
* 122 122
* 1210 1887
= 1888 1
* 0 1885
spec 49 1885 974
* 1 1887
= 1888 1892
refl 1886
law 1894
subst 1893 889 0 974 1895
subst 1889 1890 0 1891 1896
* 433 725
* 17 1898
* 17 1899
= 1 1888
* 1898 1885
* 725 902
* 1903 1887
= 1904 1
* 17 1607
* 433 1906
* 122 1667
* 725 1908
= 1909 1
* 433 1607
* 17 1911
* 725 1667
* 122 1913
= 1914 316
= 1913 1
* 739 725
* 1620 1
* 122 1094
= 1918 1919
* 467 1
* 137 59
= 1921 1922
all 1923
spec 86 17 974
spec 1924 433 1925
spec 1920 725 1926
* 929 725
* 1604 902
= 1929 1625
refl 1928
law 1931
subst 1930 929 739 1637 1932
= 1 1929
* 1604 1
* 725 316
= 1935 1936
* 928 1
* 902 59
= 1938 1939
all 1940
spec 86 433 974
spec 1941 17 1942
spec 1937 725 1943
subst 1934 1928 1911 1944 1932
subst 1916 1928 1917 1933 1945
subst 1916 1917 1899 1927 1946
refl 1912
law 1948
subst 1915 1911 1899 1947 1949
* 739 1607
spec 1920 1607 1926
* 929 1607
* 1604 1667
* 1 1667
= 1954 1955
refl 1953
law 1957
subst 1956 929 739 1637 1958
= 1 1954
spec 1937 1607 1943
subst 1960 1953 1907 1961 1958
subst 1910 1953 1951 1959 1962
subst 1910 1951 1912 1952 1963
subst 1910 1912 1900 1950 1964
* 725 1885
* 433 1966
* 902 1887
* 725 1968
= 1969 1094
= 1968 1
* 17 925
* 122 1603
= 1973 316
refl 1972
law 1975
subst 1974 925 1607 1628 1976
* 1607 17
* 1667 1
* 122 1624
= 1979 1980
spec 1924 725 1925
spec 1981 17 1982
* 925 17
* 1603 122
= 1985 1654
refl 1984
law 1987
subst 1986 925 1607 1628 1988
= 1 1985
* 1603 1
* 902 316
= 1991 1992
* 924 1
* 921 59
= 1994 1995
all 1996
spec 86 725 974
spec 1997 17 1998
spec 1993 17 1999
subst 1990 1984 1966 2000 1988
subst 1971 1984 1978 1989 2001
subst 1971 1978 1972 1983 2002
subst 1971 1972 1906 1977 2003
refl 1967
law 2005
subst 1970 1966 1906 2004 2006
* 1903 1
* 725 1624
= 2008 2009
spec 1941 725 1942
spec 2010 1885 2011
subst 1905 1967 1907 2007 2012
subst 1905 1907 1900 1965 2013
spec 1626 433 1627
subst 1893 889 1898 2015 1895
subst 1889 1902 1900 2014 2016
subst 1901 1886 1900 2017 1895
* 1607 739
* 1667 1620
= 2020 1
* 725 739
* 17 2022
* 902 1620
* 122 2024
= 2025 316
= 2024 1
* 17 889
* 122 1210
= 2029 316
refl 2028
law 2031
subst 2030 889 1898 2015 2032
* 1607 433
spec 1981 433 1982
* 925 433
* 1603 725
= 2037 1634
refl 2036
law 2039
subst 2038 925 1607 1628 2040
= 1 2037
spec 1993 433 1999
subst 2042 2036 2022 2043 2040
subst 2027 2036 2034 2041 2044
subst 2027 2034 2028 2035 2045
subst 2027 2028 1899 2033 2046
refl 2023
law 2048
subst 2026 2022 1899 2047 2049
spec 1981 739 1982
subst 2021 2023 1900 2050 2051
* 1607 929
* 1667 1604
= 2054 1979
refl 2053
law 2056
subst 2055 929 739 1637 2057
* 1 1604
= 1701 2059
refl 1699
law 2061
subst 2060 925 1607 1628 2062
subst 1884 2053 2019 2058 2063
subst 1884 2019 1900 2052 2064
subst 1884 1900 1886 2018 2065
subst 1884 1886 0 1897 2066
mp 1700 1883 2067
= 1703 1
* 5 5
* 922 2070
* 1212 1885
= 2072 1
* 0 2070
spec 49 2070 974
* 1 1885
= 2072 2076
refl 2071
law 2078
subst 2077 922 0 974 2079
subst 2073 2074 0 2075 2080
* 902 921
* 5 2082
* 5 2083
= 1 2072
* 2082 2070
* 921 933
* 2087 1885
= 2088 1
* 5 921
* 5 2090
* 902 2091
* 17 933
* 17 2093
* 921 2094
= 2095 1
* 902 2090
* 5 2097
* 921 2093
* 17 2099
= 2100 70
= 2099 1
* 5 902
* 2103 921
* 17 921
* 2105 1
* 921 1
* 17 2107
= 2106 2108
* 158 1
* 122 59
= 2110 2111
all 2112
spec 86 5 974
spec 2113 902 2114
spec 2109 921 2115
* 928 921
* 1206 933
* 1 933
= 2118 2119
* 1 921
= 2107 2121
spec 66 902 974
spec 2122 5 2123
refl 2117
law 2125
subst 2120 928 2103 2124 2126
= 1 2118
* 1206 1
* 921 70
= 2129 2130
* 933 5
* 2132 1
* 933 59
= 2133 2134
all 2135
spec 86 902 974
spec 2136 5 2137
spec 2131 921 2138
subst 2128 2117 2097 2139 2126
subst 2102 2117 2104 2127 2140
subst 2102 2104 2083 2116 2141
refl 2098
law 2143
subst 2101 2097 2083 2142 2144
* 2103 2090
spec 2109 2090 2115
* 928 2090
* 1206 2093
* 1 2093
= 2149 2150
refl 2148
law 2152
subst 2151 928 2103 2124 2153
= 1 2149
spec 2131 2090 2138
subst 2155 2148 2092 2156 2153
subst 2096 2148 2146 2154 2157
subst 2096 2146 2098 2147 2158
subst 2096 2098 2084 2145 2159
* 921 2070
* 902 2161
* 933 1885
* 921 2163
= 2164 2107
= 2163 1
* 5 924
* 17 1202
= 2168 70
* 933 1
= 2170 2119
spec 66 921 974
spec 2171 5 2172
refl 2167
law 2174
subst 2169 924 2090 2173 2175
* 2090 5
* 2093 1
* 17 2170
= 2178 2179
spec 2113 921 2114
spec 2180 5 2181
* 924 5
* 1202 17
= 2184 1517
refl 2183
law 2186
subst 2185 924 2090 2173 2187
= 1 2184
* 1202 1
* 933 70
= 2190 2191
* 1205 1
* 960 59
= 2193 2194
all 2195
spec 86 921 974
spec 2196 5 2197
spec 2192 5 2198
subst 2189 2183 2161 2199 2187
subst 2166 2183 2177 2188 2200
subst 2166 2177 2167 2182 2201
subst 2166 2167 2091 2176 2202
refl 2162
law 2204
subst 2165 2161 2091 2203 2205
* 2087 1
* 921 2170
= 2207 2208
spec 2136 921 2137
spec 2209 2070 2210
subst 2089 2162 2092 2206 2211
subst 2089 2092 2084 2160 2212
spec 2171 902 2172
subst 2077 922 2082 2214 2079
subst 2073 2086 2084 2213 2215
subst 2085 2071 2084 2216 2079
* 2090 2103
* 2093 2105
= 2219 1
* 921 2103
* 5 2221
* 933 2105
* 17 2223
= 2224 70
= 2223 1
* 5 922
* 17 1212
= 2228 70
refl 2227
law 2230
subst 2229 922 2082 2214 2231
* 2090 902
spec 2180 902 2181
* 924 902
* 1202 921
= 2236 2121
refl 2235
law 2238
subst 2237 924 2090 2173 2239
= 1 2236
spec 2192 902 2198
subst 2241 2235 2221 2242 2239
subst 2226 2235 2233 2240 2243
subst 2226 2233 2227 2234 2244
subst 2226 2227 2083 2232 2245
refl 2222
law 2247
subst 2225 2221 2083 2246 2248
spec 2180 2103 2181
subst 2220 2222 2084 2249 2250
* 2090 928
* 2093 1206
= 2253 2178
refl 2252
law 2255
subst 2254 928 2103 2124 2256
* 1 1206
= 1703 2258
refl 1697
law 2260
subst 2259 924 2090 2173 2261
subst 2069 2252 2218 2257 2262
subst 2069 2218 2084 2251 2263
subst 2069 2084 2071 2217 2264
subst 2069 2071 0 2081 2265
mp 1698 2068 2266
mp 891 2267 974
= 1708 1
+ 1202 1603
+ 2270 137
= 2271 1
+ 1206 1604
+ 2273 433
= 2274 1
+ 739 137
+ 2103 2276
= 1 1710
= 1710 1
+ 2103 739
+ 2280 137
+ 2105 1620
+ 2282 1
+ 2105 1622
= 2283 2284
* 122 933
+ 2286 5
+ 2287 1
+ 2286 8
= 2288 2289
all 2290
spec 23 2103 974
spec 2291 739 2292
spec 2285 137 2293
+ 1 433
= 1710 2295
= 1709 1
+ 739 2103
+ 1 1620
= 1622 2299
spec 15 739 974
spec 2300 2103 2301
+ 739 928
+ 1620 1206
= 2304 1622
refl 2303
law 2306
subst 2305 928 2103 2124 2307
+ 1 1206
= 1709 2309
refl 1694
law 2311
subst 2310 929 739 1637 2312
subst 2297 2303 2298 2308 2313
subst 2297 2298 2280 2302 2314
refl 1695
law 2316
subst 2296 1694 2280 2315 2317
subst 2279 2281 2277 2294 2318
subst 2278 1695 2277 2319 2317
= 2274 2295
= 2273 1
+ 2103 929
+ 2105 1604
+ 2105 1
= 2324 2325
refl 2323
law 2327
subst 2326 929 739 1637 2328
= 2273 1679
refl 930
law 2331
subst 2330 928 2103 2124 2332
subst 2322 2323 2280 2329 2333
refl 931
law 2335
subst 2321 930 2280 2334 2336
subst 2275 2281 2277 2294 2337
subst 2275 2277 1695 2320 2338
subst 2272 931 1695 2339 974
+ 1607 122
+ 2090 2341
= 1 2271
+ 2090 1607
+ 2344 122
+ 2093 1667
+ 2346 1
+ 2093 1668
= 2347 2348
* 122 960
+ 2350 5
+ 2351 1
+ 2350 8
= 2352 2353
all 2354
spec 23 2090 974
spec 2355 1607 2356
spec 2349 122 2357
+ 1 137
= 2271 2359
= 2270 1
+ 2090 925
+ 2093 1603
+ 2093 1
= 2363 2364
refl 2362
law 2366
subst 2365 925 1607 1628 2367
= 2270 1632
refl 926
law 2370
subst 2369 924 2090 2173 2371
subst 2361 2362 2344 2368 2372
refl 927
law 2374
subst 2360 926 2344 2373 2375
subst 2272 2345 2342 2358 2376
subst 2343 927 2342 2377 2375
= 1708 2359
= 1707 1
+ 1607 2090
spec 1670 2090 1671
+ 1607 924
+ 1667 1202
= 2384 1668
refl 2383
law 2386
subst 2385 924 2090 2173 2387
+ 1 1202
= 1707 2389
refl 1692
law 2391
subst 2390 925 1607 1628 2392
subst 2380 2383 2381 2388 2393
subst 2380 2381 2344 2382 2394
refl 1693
law 2396
subst 2379 1692 2344 2395 2397
subst 2269 2345 2342 2358 2398
subst 2269 2342 927 2378 2399
subst 2269 927 1695 2340 2400
mp 1696 2268 2401
* 1196 5
+ 924 928
= 935 1
+ 2103 2090
= 1 1687
= 1687 1
+ 2090 2103
+ 1 2093
= 2364 2410
spec 15 2090 974
spec 2411 2103 2412
+ 2090 928
+ 2093 1206
= 2415 2364
refl 2414
law 2417
subst 2416 928 2103 2124 2418
= 1687 2309
refl 2404
law 2421
subst 2420 924 2090 2173 2422
subst 2408 2414 2409 2419 2423
subst 2408 2409 2406 2413 2424
subst 2407 2404 2406 2425 2422
+ 902 921
* 2427 5
+ 921 933
* 2429 17
= 2430 1
+ 928 924
+ 1206 1202
= 2433 1
+ 2103 924
+ 2105 1202
= 2436 2325
refl 2435
law 2438
subst 2437 924 2090 2173 2439
= 2433 2389
refl 2432
law 2442
subst 2441 928 2103 2124 2443
subst 2434 2435 2406 2440 2444
* 2429 1
+ 2107 2170
= 2446 2447
+ 933 5
* 2449 1
+ 2170 59
= 2450 2451
all 2452
spec 80 902 974
spec 2453 921 2454
spec 2448 5 2455
subst 2431 2432 2406 2445 2456
= 935 1517
+ 933 1
+ 1 933
= 2459 2460
spec 15 921 974
spec 2461 902 2462
refl 2403
law 2464
subst 2458 1196 2427 2463 2465
subst 2405 2428 2406 2457 2466
subst 2405 2406 2404 2426 2467
subst 429 2403 2404 2468 974
mp 1691 2402 2469
mp 901 2470 974
subst 429 1600 1602 1686 2471
intro 2472
intro 2473
intro 2474
intro 2475
intro 2476
intro 2477
gen 2478
gen 2479
gen 2480
gen 2481
gen 2482
gen 2483
gen 2484
gen 2485
gen 2486
mp 959 1599 2487
intro 2488
= 725 0
imp 2490 89
= 433 0
+ 892 122
= 59 2493
imp 2494 89
all 2495
imp 2496 89
+ 902 433
+ 2498 17
= 59 2499
imp 2500 89
all 2501
imp 2502 89
= 70 921
imp 2504 89
all 2505
imp 2506 89
+ 921 5
= 70 2508
imp 2509 89
all 2510
imp 2511 89
imp 429 2512
imp 2507 2513
spec 873 1 974
spec 872 725 2515
spec 2514 433 2516
= 59 2498
imp 2518 89
all 2519
imp 2520 89
imp 2512 2507
imp 429 2522
spec 415 1 974
spec 414 725 2524
spec 2523 137 2525
imp 372 89
imp 507 2527
imp 507 89
imp 729 2529
imp 2530 89
imp 1720 2531
imp 1706 2532
imp 1054 881
imp 2534 89
imp 1754 2535
imp 1739 2536
all 2537
spec 887 137 974
spec 2538 122 2539
spec 2533 1 2540
mp 891 2541 974
mp 901 2542 974
mp 507 974 974
intro 2544
intro 2545
mp 2528 2543 2546
intro 2547
dne 2548
mp 507 2526 2549
+ 921 725
+ 2551 5
= 70 2552
imp 2553 89
all 2554
imp 2555 89
= 70 2551
imp 2557 89
all 2558
imp 2559 89
imp 2556 2560
imp 429 2561
spec 414 892 2524
spec 2562 5 2563
= 536 0
+ 137 122
= 59 2566
imp 2567 89
all 2568
imp 2569 89
imp 368 89
imp 372 2571
imp 2572 89
imp 2570 2573
imp 2565 2574
= 467 0
+ 433 17
= 59 2577
imp 2578 89
all 2579
imp 2580 89
imp 507 881
imp 2582 89
imp 2581 2583
imp 2576 2584
all 2585
spec 887 17 974
spec 2586 5 2587
spec 2575 1 2588
mp 875 2589 974
mp 880 2590 974
mp 249 974 974
intro 2592
intro 2593
mp 882 2591 2594
intro 2595
dne 2596
mp 249 2564 2597
mp 2503 2598 974
mp 2521 2550 2599
mp 1054 2517 2600
mp 729 2601 974
intro 2602
= 1 2499
refl 893
law 2605
subst 2604 893 895 974 2606
subst 429 895 893 2607 974
mp 2503 2603 2608
intro 2609
= 59 892
imp 2611 89
all 2612
imp 2613 89
= 70 2498
imp 2615 89
all 2616
imp 2617 89
+ 2498 5
= 70 2619
imp 2620 89
all 2621
imp 2622 89
imp 429 2623
imp 2618 2624
spec 872 894 2515
spec 2625 17 2626
imp 1148 89
all 2628
imp 2629 89
= 70 1645
imp 2631 89
all 2632
imp 2633 89
imp 429 2634
imp 2630 2635
spec 872 433 2515
spec 2636 122 2637
mp 729 2638 974
mp 372 974 974
intro 2640
intro 2641
mp 2528 2543 2642
intro 2643
dne 2644
mp 372 2639 2645
mp 2614 2627 2646
mp 368 974 974
intro 2648
intro 2649
mp 882 2591 2650
intro 2651
dne 2652
mp 368 2647 2653
mp 2497 2610 2654
intro 2655
= 1 725
refl 433
law 2658
subst 2657 433 0 974 2659
spec 102 1 974
subst 429 0 433 2660 2661
mp 729 2656 2662
intro 2663
= 1624 0
= 902 0
imp 2666 89
imp 2667 201
imp 2665 2668
spec 868 725 974
spec 2669 433 2670
mp 890 2671 974
mp 2491 2672 974
mp 2492 2664 2673
mp 907 974 2674
intro 2675
mp 1054 2517 974
imp 2634 2630
imp 429 2678
spec 414 433 2524
spec 2679 122 2680
mp 372 2681 2645
imp 2623 2618
imp 429 2683
spec 414 894 2524
spec 2684 17 2685
mp 368 2686 2653
mp 2497 2687 974
mp 2614 2682 2688
mp 729 2677 2689
intro 2690
subst 429 893 895 974 974
mp 2497 2691 2692
intro 2693
imp 429 2556
imp 2560 2695
spec 872 892 2515
spec 2696 5 2697
spec 2514 137 2516
mp 1054 2699 974
mp 507 2700 2549
mp 2521 2698 2701
mp 249 2702 2597
mp 2503 2694 2703
intro 2704
= 1 902
refl 725
law 2707
subst 2706 725 0 974 2708
subst 429 0 725 2709 2661
mp 1054 2705 2710
mp 907 974 2711
intro 2712
mp 2491 2676 2713
intro 2714
dne 2715
intro 2716
intro 2717
intro 2718
intro 2719
intro 2720
intro 2721
gen 2722
gen 2723
gen 2724
gen 2725
gen 2726
gen 2727
gen 2728
mp 920 2489 2729
intro 2730
= 876 1
+ 17 0
add0 17
law 2734
= 876 123
refl 18
law 2737
subst 2736 5 0 974 2738
subst 2732 2733 17 2735 2739
subst 429 18 17 2740 974
mp 368 974 2741
refl 5
law 2743
subst 335 5 0 974 2744
subst 429 0 5 2745 2661
mp 249 2742 2746
intro 2747
intro 2748
= 316 0
imp 647 89
imp 2751 201
imp 2750 2752
spec 868 17 974
spec 2753 5 2754
mp 875 2755 974
mp 711 2756 974
mp 334 2749 2757
mp 883 974 2758
intro 2759
refl 17
law 2761
subst 310 17 0 974 2762
subst 429 0 17 2763 2661
mp 368 974 2764
+ 0 5
spec 3 5 974
= 876 42
subst 2768 17 0 974 2738
subst 2732 2766 5 2767 2769
subst 429 18 5 2770 974
mp 249 2765 2771
intro 2772
mp 883 974 2773
intro 2774
mp 711 2760 2775
intro 2776
dne 2777
intro 2778
intro 2779
gen 2780
gen 2781
gen 2782
mp 888 2731 2783
intro 2784
= 469 876
imp 2786 89
all 2787
imp 2788 89
= 469 17
imp 2790 89
all 2791
= 436 2566
imp 2793 89
all 2794
imp 2795 89
* 137 8
= 2797 876
spec 2794 8 974
* 433 18
= 2800 1
+ 467 469
+ 929 434
= 2803 1
= 435 138
refl 479
law 2806
subst 2805 469 17 974 2807
+ 1 434
= 2803 2809
refl 2802
law 2811
subst 2810 467 122 974 2812
subst 2804 479 876 2808 2813
* 433 25
+ 929 436
= 2815 2816
* 725 8
+ 1738 1094
= 2818 2819
all 2820
spec 74 137 974
spec 2821 5 2822
spec 2817 1 2823
subst 2801 2802 876 2814 2824
mp 2798 2799 2825
intro 2826
mp 2796 974 2827
intro 2828
gen 2829
mp 2792 974 2830
intro 2831
dne 2832
mp 2789 974 2833
intro 2834
gen 2835
mp 397 974 2836
intro 2837
dne 2838
intro 2839
intro 2840
gen 2841
gen 2842
gen 2843
mp 874 2785 2844
intro 2845
= 0 59
= 0 1
imp 2848 89
imp 264 2849
spec 199 0 974
spec 2850 59 2851
= 260 158
imp 2853 89
all 2854
imp 2855 89
imp 264 2856
imp 315 2857
spec 863 5 974
spec 2858 1 2859
= 0 5
imp 2861 89
= 2 17
imp 2863 89
all 2864
imp 2865 89
imp 2849 264
imp 112 2867
spec 220 0 974
spec 2868 5 2869
spec 112 5 974
mp 2866 2870 2871
refl 0
law 2873
subst 201 0 5 974 2874
mp 334 974 2875
intro 2876
mp 2862 2872 2877
mp 340 2860 2878
spec 2868 1 2869
spec 112 1 974
mp 112 2880 2881
subst 201 0 1 974 2874
mp 201 974 2883
intro 2884
mp 2849 2882 2885
mp 264 2879 2886
mp 860 2852 2887
= 1 69
refl 59
law 2890
subst 2889 59 0 974 2891
mp 2847 2888 2892
intro 2893
dne 2894
mp 201 974 2895
intro 2896
mp 201 974 974
intro 2898
mp 202 2897 2899
intro 2900
dne 2901
intro 2902
intro 2903
gen 2904
gen 2905
mp 869 2846 2906
intro 2907
* 51 51
+ 2909 1
= 2910 69
imp 2911 89
all 2912
imp 2913 89
= 260 2909
imp 2915 89
all 2916
imp 2917 89
= 2910 5
imp 2919 89
all 2920
imp 2921 89
imp 2922 264
imp 2918 2923
imp 118 264
imp 340 2925
all 2926
spec 135 51 974
spec 2927 2909 2928
spec 2924 59 2929
= 51 2909
= 51 1
imp 2932 264
spec 120 51 974
spec 2933 2909 2934
= 1 2909
spec 56 51 974
refl 2909
law 2938
subst 2936 2909 51 2937 2939
mp 2931 2935 2940
mp 2918 2930 2941
= 2910 158
imp 2943 89
all 2944
imp 2945 89
imp 264 2946
imp 315 2947
* 51 17
+ 2949 1
= 2950 467
imp 2951 89
all 2952
imp 2953 89
imp 118 2954
imp 653 2955
all 2956
= 2950 158
imp 2958 89
all 2959
imp 2960 89
imp 118 2961
imp 315 2962
all 2963
all 2964
spec 167 51 974
spec 2965 5 2966
spec 2957 51 2967
spec 2948 1 2968
mp 340 2969 974
mp 264 2970 974
mp 2914 2942 2971
intro 2972
intro 2973
gen 2974
gen 2975
mp 864 2908 2976
intro 2977
spec 844 1 974
* 137 51
= 1921 2980
imp 2981 89
all 2982
imp 2983 89
= 137 0
imp 2985 89
* 929 1
= 2987 434
imp 2988 89
all 2989
imp 2990 89
imp 2991 429
imp 2986 2992
imp 2492 89
* 925 1
= 2995 1738
imp 2996 89
all 2997
imp 2998 89
imp 2999 429
imp 2994 3000
all 3001
spec 715 122 974
spec 3002 1 3003
spec 2993 51 3004
= 0 122
spec 2850 122 2851
mp 653 3007 974
= 1 137
refl 122
law 3010
subst 3009 122 0 974 3011
mp 3006 3008 3012
intro 3013
mp 2751 3005 3014
= 2987 5
imp 3016 89
all 3017
imp 3018 89
* 122 51
= 1 2980
spec 53 122 974
refl 3020
law 3023
subst 3021 3020 122 3022 3024
= 1921 433
imp 3026 89
all 3027
imp 3028 89
= 1921 725
imp 3030 89
all 3031
imp 3032 89
mp 1060 974 974
intro 3034
intro 3035
mp 1062 974 3036
intro 3037
dne 3038
mp 1057 974 974
intro 3040
intro 3041
mp 1059 3039 3042
intro 3043
dne 3044
spec 1056 316 3045
imp 429 2991
imp 429 2999
all 3048
spec 709 122 974
spec 3049 1 3050
spec 3047 17 3051
mp 368 3052 974
subst 3019 536 433 974 3053
mp 3033 3046 3054
spec 3047 5 3051
mp 249 3056 974
subst 3019 158 137 974 3057
mp 3029 3055 3058
subst 3019 122 3020 3025 3059
mp 2984 3015 3060
mp 776 2979 3061
intro 3062
intro 3063
gen 3064
intro 3065
intro 3066
intro 3067
intro 3068
gen 3069
gen 3070
gen 3071
gen 3072
gen 3073
mp 856 2978 3074
intro 3075
spec 842 1 974
spec 841 51 3077
mp 776 3078 974
spec 97 1 974
mp 97 3079 3080
intro 3081
gen 3082
mp 845 3076 3083
intro 3084
= 8 122
imp 3086 89
all 3087
imp 3088 89
imp 3089 610
imp 131 3090
spec 224 5 974
spec 3091 1 3092
imp 202 131
imp 406 3094
spec 832 5 974
spec 3095 1 3096
mp 429 3097 974
mp 202 3098 974
mp 118 3093 3099
spec 832 1 974
spec 831 5 3101
mp 249 3102 974
mp 865 3103 974
mp 214 3100 3104
mp 114 974 3105
intro 3106
= 1 5
subst 114 0 5 2745 974
intro 3109
= 48 17
imp 3111 89
all 3112
imp 3113 89
spec 838 5 974
subst 368 1 0 974 974
mp 3114 3115 3116
mp 334 3110 3117
refl 1
law 3119
subst 3108 1 5 3118 3120
mp 114 974 3121
intro 3122
mp 202 3107 3123
intro 3124
dne 3125
mp 114 974 3126
intro 3127
subst 3108 1 0 974 3120
subst 610 0 1 3129 974
intro 3130
spec 838 1 974
subst 249 5 0 974 974
mp 837 3132 3133
mp 201 3131 3134
mp 114 974 3135
intro 3136
mp 865 3128 3137
intro 3138
dne 3139
intro 3140
intro 3141
gen 3142
gen 3143
mp 843 3085 3144
intro 3145
spec 49 1 974
* 0 5
= 1 3148
refl 48
law 3150
subst 3149 48 5 974 3151
subst 610 48 0 3147 3152
mp 334 974 3153
intro 3154
gen 3155
mp 836 974 3156
intro 3157
dne 3158
intro 3159
gen 3160
mp 839 3146 3161
intro 3162
+ 158 1
= 3164 17
imp 3165 89
all 3166
imp 3167 89
= 123 158
imp 3169 89
all 3170
imp 3171 89
= 138 156
imp 3173 89
all 3174
imp 3175 89
= 157 5
imp 3177 89
all 3178
imp 3179 89
= 138 5
imp 3181 89
all 3182
imp 3183 89
imp 3180 3184
imp 3176 3185
+ 433 1
= 3187 17
imp 3188 89
all 3189
imp 3190 89
= 3187 5
imp 3192 89
all 3193
imp 3194 89
imp 118 3195
imp 3191 3196
all 3197
spec 135 17 974
spec 3198 70 3199
spec 3186 5 3200
= 138 467
imp 3202 89
all 3203
imp 3204 89
imp 264 3205
spec 828 17 974
spec 3206 1 3207
mp 264 3208 2886
mp 3172 3201 3209
= 158 1
imp 3211 3180
spec 120 70 974
spec 3212 5 3213
mp 426 3214 974
mp 3168 3210 3215
intro 3216
* 17 0
mul0 17
law 3219
= 158 316
refl 70
law 3222
subst 3221 1 0 974 3223
subst 3211 3218 0 3220 3224
= 1 158
subst 3226 70 5 974 3223
subst 610 70 0 3225 3227
mp 334 974 3228
intro 3229
mp 202 3217 3230
mp 127 974 3231
intro 3232
gen 3233
mp 428 974 3234
intro 3235
dne 3236
intro 3237
intro 3238
gen 3239
gen 3240
mp 833 3163 3241
intro 3242
* 17 51
+ 3244 1
= 3245 69
imp 3246 89
all 3247
imp 3248 89
= 25 3244
imp 3250 89
all 3251
imp 3252 89
= 123 3020
imp 3254 89
all 3255
imp 3256 89
+ 3020 1
= 3258 5
imp 3259 89
all 3260
imp 3261 89
imp 3262 131
imp 3257 3263
= 138 17
imp 3265 89
all 3266
imp 3267 89
imp 118 3184
imp 3268 3269
all 3270
* 5 51
spec 135 5 974
spec 3271 3272 3273
spec 3264 59 3274
= 5 3272
imp 610 131
spec 120 5 974
spec 3277 3272 3278
= 1 3244
spec 53 5 974
refl 3272
law 3282
subst 3280 3272 5 3281 3283
mp 3276 3279 3284
mp 3253 3275 3285
= 25 17
imp 3287 89
all 3288
imp 3289 89
= 123 122
imp 3291 89
all 3292
imp 3293 89
= 3258 158
imp 3295 89
all 3296
imp 3297 89
imp 264 3298
imp 3294 3299
= 138 137
imp 3301 89
all 3302
imp 3303 89
= 157 467
imp 3305 89
all 3306
imp 3307 89
imp 118 3308
imp 3304 3309
all 3310
= 3187 122
imp 3312 89
all 3313
imp 3314 89
+ 929 1
= 3316 158
imp 3317 89
all 3318
imp 3319 89
imp 118 3320
imp 3315 3321
all 3322
all 3323
spec 167 5 974
spec 3324 5 3325
spec 3311 51 3326
spec 3300 1 3327
spec 107 5 974
mp 3290 3328 3329
mp 264 3330 974
mp 3249 3286 3331
intro 3332
gen 3333
gen 3334
mp 829 3243 3335
intro 3336
spec 1034 1 974
mp 368 3338 974
mp 249 3339 974
intro 3340
intro 3341
gen 3342
intro 3343
gen 3344
gen 3345
mp 822 3337 3346
intro 3347
= 70 433
imp 3349 89
all 3350
imp 3351 89
= 436 5
imp 3353 89
all 3354
imp 3355 89
imp 3356 429
imp 3352 3357
spec 700 1 974
spec 699 122 3359
spec 3358 17 3360
mp 372 3361 974
mp 494 3362 974
mp 368 3338 3363
mp 249 3364 974
intro 3365
intro 3366
gen 3367
intro 3368
intro 3369
gen 3370
gen 3371
gen 3372
mp 819 3348 3373
intro 3374
spec 53 17 974
= 59 158
imp 3377 89
all 3378
imp 3379 89
imp 368 776
imp 249 3381
all 3382
imp 3383 89
imp 772 3384
imp 3385 89
imp 3386 89
imp 97 3387
imp 3388 89
= 55 122
imp 3390 89
all 3391
imp 3392 89
imp 372 776
imp 368 3394
all 3395
imp 3396 89
imp 3393 3397
imp 3398 89
imp 3399 89
imp 772 3400
imp 3401 89
= 59 156
imp 3403 89
all 3404
imp 3405 89
= 59 594
imp 3407 89
all 3408
imp 3409 89
= 59 2980
imp 3411 89
all 3412
imp 3413 89
imp 3410 3414
imp 3406 3415
imp 3402 3416
= 55 137
imp 3418 89
all 3419
imp 3420 89
imp 507 776
imp 372 3422
all 3423
imp 3424 89
imp 3421 3425
imp 3426 89
imp 3427 89
imp 3393 3428
imp 3429 89
= 59 3244
imp 3431 89
all 3432
imp 3433 89
imp 748 3434
imp 753 3435
imp 3430 3436
all 3437
imp 729 372
imp 507 3439
all 3440
imp 3441 89
imp 720 3442
imp 3443 89
imp 3444 89
imp 724 3445
imp 3446 89
imp 743 753
imp 748 3448
imp 3447 3449
all 3450
all 3451
spec 760 1 974
spec 759 5 3453
spec 3452 51 3454
spec 3438 17 3455
spec 3417 1 3456
spec 787 1 974
spec 786 5 3458
mp 799 3459 974
mp 3389 3457 3460
= 1517 70
spec 3378 17 974
= 316 1654
spec 66 17 974
spec 3464 1 3465
subst 3226 70 1517 3466 3223
mp 3462 3463 3467
intro 3468
mp 3380 3461 3469
mp 803 3470 974
subst 429 3244 17 3376 3471
intro 3472
mp 804 974 3473
= 70 137
imp 3475 89
all 3476
imp 3477 89
= 70 467
imp 3479 89
all 3480
imp 3481 89
imp 3478 3482
spec 794 17 1552
spec 3483 5 3484
mp 368 3485 974
intro 3486
mp 805 3474 3487
intro 3488
intro 3489
gen 3490
gen 3491
gen 3492
mp 812 3375 3493
intro 3494
= 469 536
imp 3496 89
all 3497
imp 3498 89
* 122 64
= 3500 69
spec 3497 64 974
* 5 17
* 137 3503
= 3504 1
* 316 5
* 467 17
= 3507 1517
refl 3506
law 3509
subst 3508 316 17 974 3510
= 1 3507
* 434 1
* 433 59
= 3513 3514
all 3515
spec 86 122 974
spec 3516 1 3517
spec 1923 5 3518
subst 3512 3506 3500 3519 3510
subst 3505 3506 69 3511 3520
mp 3501 3502 3521
intro 3522
mp 3499 974 3523
intro 3524
gen 3525
mp 397 974 3526
intro 3527
dne 3528
intro 3529
gen 3530
gen 3531
gen 3532
mp 796 3495 3533
intro 3534
spec 97 5 974
mp 772 974 3536
mp 97 974 3080
spec 763 1 974
spec 762 51 3539
mp 765 3540 3340
intro 3541
intro 3542
gen 3543
mp 779 3538 3544
intro 3545
mp 782 3537 3546
intro 3547
intro 3548
gen 3549
gen 3550
mp 788 3535 3551
intro 3552
spec 92 5 974
subst 406 5 1 974 3554
intro 3555
gen 3556
gen 3557
mp 764 3553 3558
intro 3559
= 59 1620
imp 3561 89
all 3562
imp 3563 89
* 122 433
= 59 3565
imp 3566 89
all 3567
imp 3568 89
* 137 902
= 59 3570
imp 3571 89
all 3572
imp 3573 89
* 137 725
= 59 3575
imp 3576 89
all 3577
imp 3578 89
imp 3579 249
imp 3574 3580
all 3581
imp 3582 89
imp 3569 3583
imp 3584 89
imp 3585 89
imp 3564 3586
imp 3587 89
imp 3588 89
all 3589
* 433 921
= 59 3591
imp 3592 89
all 3593
imp 3594 89
imp 3595 373
all 3596
imp 3597 89
imp 249 3598
imp 3599 89
imp 3600 89
imp 3574 3601
imp 3602 89
imp 3603 89
all 3604
imp 3605 89
* 5 137
spec 695 3607 974
spec 3606 1561 3608
* 122 137
= 70 3610
imp 3611 89
all 3612
imp 3613 89
= 316 3565
imp 3615 89
all 3616
imp 3617 89
= 316 1620
imp 3619 89
all 3620
imp 3621 89
mp 3585 974 974
intro 3623
intro 3624
mp 3587 974 3625
intro 3626
dne 3627
mp 3582 974 974
intro 3629
intro 3630
mp 3584 3628 3631
intro 3632
dne 3633
spec 3581 17 3634
= 739 739
spec 3620 433 974
refl 739
law 3638
mp 3636 3637 3639
intro 3640
mp 3622 3635 3641
= 744 744
spec 3616 137 974
refl 744
law 3645
mp 3643 3644 3646
intro 3647
mp 3618 3642 3648
* 137 433
= 316 3650
imp 3651 89
all 3652
imp 3653 89
= 70 3650
imp 3655 89
all 3656
imp 3657 89
= 469 5
imp 3659 89
all 3660
imp 3661 89
imp 406 3662
imp 494 3663
= 436 17
imp 3665 89
all 3666
imp 3667 89
imp 429 3356
imp 3668 3669
all 3670
spec 700 17 974
spec 3671 5 3672
spec 3664 3610 3673
= 316 3575
imp 3675 89
all 3676
imp 3677 89
= 316 3570
imp 3679 89
all 3680
imp 3681 89
* 433 902
= 59 3683
imp 3684 89
all 3685
imp 3686 89
imp 3687 368
imp 3595 3688
= 70 3575
imp 3690 89
all 3691
imp 3692 89
all 3689
imp 3694 89
imp 3693 3695
= 70 3570
imp 3697 89
all 3698
imp 3699 89
imp 3696 89
imp 3701 89
imp 3700 3702
mp 3701 974 974
intro 3704
intro 3705
mp 3703 974 3706
intro 3707
dne 3708
mp 3694 974 974
intro 3710
intro 3711
mp 3696 3709 3712
intro 3713
dne 3714
spec 3689 17 3715
mp 3682 3716 974
mp 3678 3717 974
mp 398 3674 3718
= 59 1898
imp 3720 89
all 3721
imp 3722 89
spec 3047 137 3051
mp 1081 974 974
intro 3725
intro 3726
mp 1083 974 3727
intro 3728
dne 3729
mp 1078 974 974
intro 3731
intro 3732
mp 1080 3730 3733
intro 3734
dne 3735
spec 1077 1 3736
= 1921 3570
imp 3738 89
all 3739
imp 3740 89
spec 2993 725 3004
mp 2751 3742 974
= 1 467
refl 316
law 3745
subst 3744 316 5 974 3746
mp 3700 974 974
intro 3748
intro 3749
mp 3703 974 3750
intro 3751
dne 3752
subst 3595 5 316 3747 3753
mp 3741 3743 3754
mp 1054 3737 3755
= 1921 3575
imp 3757 89
all 3758
imp 3759 89
spec 2993 433 3004
mp 2751 3761 974
mp 3693 974 974
intro 3763
intro 3764
mp 3696 3709 3765
intro 3766
dne 3767
subst 3687 5 316 3747 3768
mp 3760 3762 3769
mp 729 3756 3770
mp 507 3724 3771
subst 3723 316 5 974 3772
mp 3658 3719 3773
mp 3654 974 3774
intro 3775
gen 3776
mp 405 3649 3777
intro 3778
dne 3779
mp 3614 974 3780
intro 3781
gen 3782
mp 3590 3609 3783
intro 3784
dne 3785
mp 753 974 3786
intro 3787
= 1 749
= 1654 0
spec 49 17 974
subst 3790 0 5 2745 3791
refl 3503
law 3793
subst 3789 3503 0 3792 3794
subst 429 0 3503 3795 2661
mp 753 974 3796
intro 3797
mp 865 3788 3798
intro 3799
dne 3800
intro 3801
intro 3802
intro 3803
gen 3804
gen 3805
gen 3806
gen 3807
gen 3808
mp 761 3560 3809
intro 3810
spec 396 1 974
= 137 203
imp 3813 89
all 3814
spec 208 122 974
mp 2751 3816 974
= 158 17
* 158 203
= 3819 230
* 156 203
* 122 203
= 3821 3822
= 156 122
imp 3823 3824
* 433 122
* 3826 203
= 3827 231
= 3826 5
imp 3828 3829
all 3830
spec 239 158 974
spec 3831 17 3832
spec 3825 1 3833
* 156 1
= 3835 316
* 156 433
= 3837 1
* 594 5
* 1705 17
= 3840 1
* 1 433
= 436 3842
spec 66 137 974
spec 3843 17 3844
subst 3841 156 744 3845 974
* 5 3610
= 1 3840
* 3610 5
* 3650 17
= 3850 1
* 122 3607
* 137 739
= 3853 1
* 1561 137
* 744 1
* 17 469
= 3856 3857
spec 2113 122 2114
spec 3858 137 3859
* 158 137
= 3837 3842
refl 3861
law 3863
subst 3862 158 1561 1566 3864
= 1 3837
* 137 70
= 3835 3867
spec 3516 5 3517
spec 3868 137 3869
subst 3866 3861 3852 3870 3864
subst 3854 3861 3855 3865 3871
subst 3854 3855 3847 3860 3872
* 122 467
* 137 929
= 3875 469
spec 3843 5 3844
refl 3874
law 3878
subst 3876 467 3607 3877 3879
* 3650 1
* 137 436
= 3881 3882
spec 3516 137 3517
spec 3883 5 3884
subst 3851 3874 3852 3880 3885
subst 3851 3852 3847 3873 3886
= 3840 1517
spec 3843 122 3844
refl 3839
law 3890
subst 3888 594 3610 3889 3891
subst 3841 3849 3847 3887 3892
subst 3848 3839 3847 3893 3891
subst 3838 3855 3847 3860 3865
subst 3838 3847 3839 3894 3895
subst 3838 3839 744 3846 3896
subst 3836 137 203 974 3897
mp 3820 3834 3898
mp 3818 974 3899
intro 3900
gen 3901
mp 3815 3817 3902
intro 3903
dne 3904
mp 426 3812 3905
intro 3906
mp 398 974 3907
intro 3908
gen 3909
mp 705 974 3910
intro 3911
dne 3912
intro 3913
intro 3914
gen 3915
gen 3916
gen 3917
mp 716 3811 3918
intro 3919
* 594 1
= 3921 156
imp 3922 89
all 3923
imp 3924 89
spec 3923 1 974
= 3839 1
* 122 70
* 137 158
= 3929 469
refl 3928
law 3931
subst 3930 70 5 974 3932
* 1 749
= 1 3929
= 3929 1
* 122 1517
* 137 1561
= 3938 1
* 1 536
* 5 594
= 3941 59
spec 1564 17 1565
refl 3940
law 3944
subst 3942 536 749 3943 3945
* 1654 17
* 3607 1
* 5 469
= 3948 3949
spec 86 1 974
spec 85 122 3951
spec 3950 17 3952
* 316 17
* 467 122
= 3955 1654
spec 1564 1 1565
refl 3954
law 3958
subst 3956 316 1654 3957 3959
= 1 3955
spec 1923 17 3518
subst 3961 3954 3937 3962 3959
subst 3939 3954 3947 3960 3963
subst 3939 3947 3940 3953 3964
subst 3939 3940 3934 3946 3965
subst 3930 70 1517 3466 3932
subst 3936 3937 3934 3966 3967
subst 3935 3928 3934 3968 3932
* 749 1
= 3849 1
* 17 1654
= 3852 1
* 1517 122
* 1561 1
* 5 316
= 3975 3976
spec 85 17 3951
spec 3977 122 3978
* 70 122
= 3861 1563
refl 3980
law 3982
subst 3981 70 1517 3466 3983
= 1 3861
spec 1924 1 1925
spec 2112 122 3986
subst 3985 3980 3972 3987 3983
subst 3973 3980 3974 3984 3988
subst 3973 3974 3934 3979 3989
* 17 316
= 3874 316
refl 3991
law 3993
subst 3992 316 1654 3957 3994
* 3610 1
* 122 469
= 3996 3997
spec 1924 122 1925
spec 3998 1 3999
subst 3971 3991 3972 3995 4000
subst 3971 3972 3934 3990 4001
= 3839 64
refl 702
law 4004
subst 4003 536 749 3943 4005
subst 3927 3970 3934 4002 4006
subst 3927 3934 3928 3969 4007
subst 3927 3928 158 3933 4008
mp 703 3926 4009
intro 4010
mp 3925 974 4011
intro 4012
gen 4013
mp 428 974 4014
intro 4015
dne 4016
intro 4017
gen 4018
gen 4019
gen 4020
mp 710 3920 4021
intro 4022
imp 2792 89
= 436 122
imp 4025 89
all 4026
imp 4027 89
= 1922 17
spec 4026 59 974
* 433 69
= 4031 1
* 929 5
= 4033 1
= 4033 64
refl 1921
law 4036
subst 4035 467 122 974 4037
subst 4034 316 17 974 4038
= 1 4033
* 433 70
= 2987 4041
* 1738 1
* 725 59
= 4043 4044
all 4045
spec 86 137 974
spec 4046 5 4047
spec 4042 1 4048
subst 4040 1921 1922 4049 4037
subst 4032 1921 17 4039 4050
mp 4029 4030 4051
intro 4052
mp 4028 974 4053
intro 4054
gen 4055
mp 397 974 4056
intro 4057
dne 4058
mp 4024 974 4059
intro 4060
gen 4061
mp 397 974 4062
intro 4063
dne 4064
intro 4065
intro 4066
gen 4067
gen 4068
gen 4069
mp 701 4023 4070
intro 4071
imp 507 373
all 4073
imp 4074 89
imp 249 4075
imp 4076 89
imp 4077 89
imp 372 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 3294 4083
= 25 137
imp 4085 89
all 4086
imp 4087 89
imp 4088 690
all 4089
spec 693 5 974
spec 4090 5 4091
spec 4084 1 4092
mp 3290 4093 3329
gen 4094
gen 4095
mp 696 4072 4096
intro 4097
= 25 272
imp 4099 89
all 4100
imp 4101 89
imp 4102 690
all 4103
all 4104
imp 693 4105
all 4106
= 25 0
imp 4108 89
all 4109
imp 4110 89
imp 4111 690
all 4112
all 4113
ind 693
imp 368 250
all 4116
imp 4117 89
imp 92 4118
imp 4119 89
imp 4120 89
imp 249 4121
imp 4122 89
spec 688 1 974
= 70 17
imp 4125 89
all 4126
imp 4127 89
imp 368 368
imp 249 4129
all 4130
imp 4131 89
imp 4128 4132
imp 4133 89
imp 4134 89
imp 429 4135
imp 4136 89
spec 244 5 974
mp 4111 4138 974
subst 335 5 0 4139 2744
spec 258 1 974
subst 4137 0 5 4140 4141
mp 4123 4124 4142
intro 4143
intro 4144
gen 4145
gen 4146
mp 4114 4115 4147
imp 309 3108
= 317 17
imp 4150 89
all 4151
imp 4152 89
imp 4153 89
imp 294 4154
imp 4155 89
imp 315 4156
imp 4157 89
imp 4149 4158
imp 4159 89
imp 4160 89
all 4161
spec 360 1 974
spec 359 5 4163
imp 677 89
all 4165
imp 4166 89
imp 524 89
all 4168
= 8 137
imp 4170 89
all 4171
imp 4172 89
= 25 433
imp 4174 89
all 4175
imp 4176 89
imp 4177 690
= 25 725
imp 4179 89
all 4180
imp 4181 89
imp 4182 690
all 4183
spec 4184 1 974
spec 4178 17 4185
= 7 567
imp 4187 89
all 4188
imp 4189 89
spec 363 1 974
spec 362 122 4191
= 123 567
imp 4193 89
all 4194
imp 4195 89
imp 3184 196
imp 657 4197
= 589 17
imp 4199 89
all 4200
imp 4201 89
= 589 5
imp 4203 89
all 4204
imp 4205 89
imp 118 4206
imp 4202 4207
all 4208
spec 135 203 974
spec 4209 17 4210
spec 4198 272 4211
mp 4157 974 974
intro 4213
intro 4214
mp 4159 974 4215
intro 4216
dne 4217
= 0 17
imp 4219 89
= 2 122
imp 4221 89
all 4222
imp 4223 89
spec 2868 17 2869
spec 112 17 974
mp 4224 4225 4226
subst 201 0 17 974 2874
mp 309 974 4228
intro 4229
mp 4220 4227 4230
mp 315 4218 4231
mp 294 974 974
intro 4233
intro 4234
mp 4155 4232 4235
intro 4236
dne 4237
mp 294 4212 4238
mp 4196 4239 974
mp 4190 4192 4240
mp 4173 4186 4241
imp 729 508
all 4243
imp 4244 89
imp 372 4245
imp 4246 89
imp 4247 89
imp 507 4248
imp 4249 89
imp 4250 89
all 4251
imp 4252 89
spec 4251 1 974
= 17 122
imp 2985 4255
+ 436 122
= 4257 137
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
imp 593 4262
imp 4263 89
imp 1088 4264
imp 4265 89
imp 4256 4266
imp 4267 89
imp 729 249
imp 372 4269
all 4270
imp 4271 89
imp 507 4272
imp 4273 89
imp 4274 89
imp 368 4275
imp 4276 89
imp 4277 4250
imp 4268 4278
= 5 137
imp 2492 4280
= 179 725
imp 4282 89
all 4283
imp 4284 89
+ 1094 17
= 4286 433
imp 4287 89
all 4288
imp 4289 89
imp 4290 89
imp 4285 4291
imp 4292 89
imp 1119 4293
imp 4294 89
imp 4281 4295
imp 4296 89
imp 1054 249
imp 368 4298
all 4299
imp 4300 89
imp 729 4301
imp 4302 89
imp 4303 89
imp 249 4304
imp 4305 89
imp 1054 4269
all 4307
imp 4308 89
imp 507 4309
imp 4310 89
imp 4311 89
imp 729 4312
imp 4313 89
imp 4306 4314
imp 4297 4315
all 4316
imp 2490 648
= 260 902
imp 4319 89
all 4320
imp 4321 89
= 179 902
imp 4323 89
all 4324
imp 4325 89
+ 1624 17
= 4327 122
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
imp 4326 4332
imp 4333 89
imp 4322 4334
imp 4335 89
imp 4318 4336
imp 4337 89
imp 1075 249
imp 368 4339
all 4340
imp 4341 89
imp 1054 4342
imp 4343 89
imp 4344 89
imp 249 4345
imp 4346 89
imp 1075 382
all 4348
imp 4349 89
imp 368 4350
imp 4351 89
imp 4352 89
imp 1054 4353
imp 4354 89
imp 4347 4355
imp 4338 4356
all 4357
all 4358
spec 682 122 974
spec 4359 17 4360
spec 4317 5 4361
spec 4279 1 4362
mp 669 4363 974
mp 524 4364 974
mp 677 4254 4365
intro 4366
mp 4253 974 4367
intro 4368
gen 4369
mp 4169 4242 4370
intro 4371
dne 4372
mp 4167 974 4373
intro 4374
gen 4375
mp 4162 4164 4376
intro 4377
dne 4378
mp 690 974 4379
intro 4380
subst 4137 0 5 2745 4141
mp 4123 4124 4382
intro 4383
mp 690 974 4384
intro 4385
mp 865 4381 4386
intro 4387
dne 4388
intro 4389
gen 4390
gen 4391
intro 4392
gen 4393
mp 4107 4148 4394
mp 694 4098 4395
intro 4396
imp 507 4269
all 4398
imp 4399 89
imp 507 4400
imp 4401 89
imp 4402 89
imp 372 4403
imp 4404 89
imp 4405 4250
imp 729 373
all 4407
imp 4408 89
imp 249 4409
imp 4410 89
imp 4411 89
imp 507 4412
imp 4413 89
imp 368 4269
all 4415
imp 4416 89
imp 507 4417
imp 4418 89
imp 4419 89
imp 249 4420
imp 4421 89
imp 4414 4422
all 4423
spec 393 17 974
spec 4424 122 4425
spec 4406 1 4426
+ 137 436
= 445 4428
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
+ 137 1738
+ 433 1094
= 4436 4437
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 4277 4405
imp 4444 4445
+ 433 928
+ 122 1624
= 4447 4448
imp 4449 89
all 4450
imp 4451 89
imp 4452 89
all 4453
imp 4454 89
imp 507 4298
all 4456
imp 4457 89
imp 729 4458
imp 4459 89
imp 4460 89
imp 372 4461
imp 4462 89
imp 4463 4306
imp 4455 4464
all 4465
+ 137 924
+ 122 2107
= 4467 4468
imp 4469 89
all 4470
imp 4471 89
imp 4472 89
all 4473
imp 4474 89
imp 372 4339
all 4476
imp 4477 89
imp 1054 4478
imp 4479 89
imp 4480 89
imp 368 4481
imp 4482 89
imp 4483 4347
imp 4475 4484
all 4485
all 4486
spec 529 122 974
spec 4487 5 4488
spec 4466 17 4489
spec 4446 1 4490
imp 2985 310
+ 436 5
= 4493 137
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
imp 603 4498
imp 4499 89
imp 1088 4500
imp 4501 89
imp 4492 4502
imp 4503 89
+ 17 1738
= 4505 4437
imp 4506 89
all 4507
imp 4508 89
imp 4509 89
all 4510
imp 4511 89
imp 4504 4512
imp 334 3009
= 345 433
imp 4515 89
all 4516
imp 4517 89
imp 4518 89
imp 344 4519
imp 4520 89
imp 340 4521
imp 4522 89
imp 4514 4523
imp 4524 89
+ 725 316
= 417 4526
imp 4527 89
all 4528
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
imp 4525 4533
all 4534
spec 645 17 974
spec 4535 122 4536
spec 4513 5 4537
mp 669 4538 974
mp 4435 4491 4539
mp 524 4540 974
mp 516 4427 4541
intro 4542
intro 4543
gen 4544
gen 4545
gen 4546
gen 4547
mp 683 4397 4548
intro 4549
imp 309 201
= 3164 137
imp 4552 89
imp 535 4553
imp 4554 89
imp 4555 89
all 4556
imp 4557 89
imp 315 4558
imp 4559 89
imp 4551 4560
imp 4561 89
imp 4562 89
all 4563
= 295 433
imp 4565 89
imp 294 4566
imp 4567 89
imp 4568 89
all 4569
imp 4570 89
imp 340 4571
imp 4572 89
imp 554 4573
imp 4574 89
imp 4575 89
all 4576
imp 4577 89
spec 562 17 974
spec 4578 5 4579
+ 433 469
= 468 4581
imp 4582 89
all 4583
imp 4584 89
imp 4585 89
all 4586
imp 4587 89
spec 4586 1 974
+ 5 70
+ 122 3218
= 4590 4591
spec 637 0 974
= 417 1
+ 158 17
= 4595 1
* 122 0
+ 137 4597
= 1 4598
= 4598 1
+ 122 0
add0 122
law 4602
= 4598 138
refl 4591
law 4605
subst 4604 3218 0 3220 4606
subst 4600 4601 122 4603 4607
subst 4599 4591 122 4608 4606
= 5 122
imp 309 4610
= 179 122
imp 4612 89
all 4613
imp 4614 89
+ 316 17
= 4616 137
imp 4617 89
all 4618
imp 4619 89
imp 4620 89
imp 4615 4621
imp 4622 89
imp 315 4623
imp 4624 89
imp 4611 4625
imp 4626 89
imp 647 334
= 157 433
imp 4629 89
imp 603 4630
imp 4631 89
imp 4632 89
all 4633
imp 4634 89
imp 653 4635
imp 4636 89
imp 4628 4637
imp 4638 89
imp 647 3009
+ 469 5
= 4641 433
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
imp 535 4646
imp 4647 89
imp 653 4648
imp 4649 89
imp 4640 4650
imp 4651 89
imp 4652 4552
imp 4639 4653
imp 2985 334
= 7 725
imp 4656 89
all 4657
imp 4658 89
= 3316 725
imp 4660 89
imp 4659 4661
imp 4662 89
imp 4663 89
all 4664
imp 4665 89
imp 1088 4666
imp 4667 89
imp 4655 4668
imp 4669 89
= 1 433
imp 2985 4671
= 4493 725
imp 4673 89
all 4674
imp 4675 89
imp 4676 89
imp 603 4677
imp 4678 89
imp 1088 4679
imp 4680 89
imp 4672 4681
imp 4682 89
imp 4683 605
imp 4670 4684
all 4685
= 537 902
imp 4687 89
imp 535 4688
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
imp 315 4693
imp 4694 89
imp 531 4695
imp 4696 89
imp 309 2657
= 317 902
imp 4699 89
all 4700
imp 4701 89
imp 4702 89
imp 294 4703
imp 4704 89
imp 315 4705
imp 4706 89
imp 4698 4707
imp 4708 89
= 295 725
imp 4709 4710
imp 4697 4711
all 4712
all 4713
spec 633 122 974
spec 4714 17 4715
spec 4686 1 4716
spec 4654 5 4717
mp 4562 4718 974
mp 4627 4719 974
subst 4596 122 4591 4609 4720
+ 1517 5
= 1 4595
= 4595 42
refl 345
law 4725
subst 4724 70 1517 3466 4726
subst 4723 345 4722 4727 4726
+ 5 1517
= 25 42
spec 15 5 974
spec 4730 1517 4731
= 417 25
refl 4590
law 4734
subst 4733 70 1517 3466 4735
subst 4594 4729 4722 4732 4736
subst 4594 4722 345 4728 4737
subst 4594 345 4591 4721 4738
mp 4592 4593 4739
intro 4740
mp 639 4589 4741
intro 4742
mp 4588 974 4743
intro 4744
gen 4745
mp 4564 4580 4746
intro 4747
dne 4748
intro 4749
gen 4750
gen 4751
gen 4752
mp 646 4550 4753
intro 4754
imp 647 309
+ 594 1
= 4757 433
imp 4758 89
imp 603 4759
imp 4760 89
imp 4761 89
all 4762
imp 4763 89
imp 653 4764
imp 4765 89
imp 4756 4766
imp 4767 89
imp 4652 541
imp 4768 4769
imp 653 4770
imp 4683 608
imp 4670 4772
imp 1088 4773
all 4774
imp 4710 89
imp 294 4776
imp 4777 89
imp 4709 4778
imp 4697 4779
imp 315 4780
all 4781
all 4782
spec 627 122 974
spec 4783 17 4784
spec 4775 5 4785
spec 4771 1 4786
mp 315 4787 4231
mp 548 4788 974
mp 328 4789 974
mp 296 974 974
intro 4791
intro 4792
mp 298 4790 4793
intro 4794
dne 4795
mp 296 974 4796
intro 4797
+ 536 5
= 4799 1
mp 311 974 974
intro 4801
intro 4802
mp 327 974 4803
intro 4804
dne 4805
mp 309 4806 974
spec 3 1 974
= 4799 13
= 536 1
spec 49 5 974
= 536 1517
refl 69
law 4813
subst 4812 17 0 974 4814
subst 4810 3148 0 4811 4815
refl 295
law 4817
subst 4809 69 0 4816 4818
subst 4800 2 1 4808 4819
subst 4800 1 122 4807 4820
mp 296 974 4821
intro 4822
mp 711 4798 4823
intro 4824
dne 4825
intro 4826
intro 4827
gen 4828
gen 4829
gen 4830
gen 4831
mp 634 4755 4832
intro 4833
mp 545 974 974
intro 4835
intro 4836
mp 547 974 4837
intro 4838
dne 4839
mp 315 4840 974
= 4799 137
imp 4842 89
imp 657 4843
imp 4844 89
= 658 433
imp 4846 89
all 4847
imp 4848 89
imp 4849 89
imp 657 4850
imp 4851 89
imp 593 4847
imp 4853 89
+ 1705 1
= 4855 725
imp 4856 89
imp 4659 4857
imp 4858 89
= 122 1
imp 648 89
imp 4860 4861
= 179 433
imp 4863 89
all 4864
imp 4865 89
+ 594 5
= 4867 433
imp 4868 89
imp 4866 4869
imp 4870 89
= 589 725
imp 4872 89
all 4873
imp 4874 89
+ 1705 17
= 4876 725
imp 4877 89
imp 4875 4878
imp 4879 89
+ 434 1
= 4881 725
imp 4882 89
imp 4659 4883
imp 4884 89
= 137 5
imp 4886 611
imp 4887 89
imp 4885 4888
imp 4880 4889
= 568 902
imp 4891 89
all 4892
imp 4893 89
+ 889 122
= 4895 902
imp 4896 89
imp 4894 4897
imp 4898 89
= 7 902
imp 4900 89
all 4901
imp 4902 89
+ 1738 1
= 4904 902
imp 4905 89
imp 4903 4906
imp 4907 89
= 433 5
imp 4860 89
imp 4909 4910
imp 4911 89
imp 4908 4912
imp 4899 4913
all 4914
= 589 921
imp 4916 89
all 4917
imp 4918 89
+ 1210 17
= 4920 921
imp 4921 89
imp 4919 4922
imp 4923 89
= 7 921
imp 4925 89
all 4926
imp 4927 89
+ 928 1
= 4929 921
imp 4930 89
imp 4928 4931
imp 4932 89
= 725 5
imp 4934 611
imp 4935 89
imp 4933 4936
imp 4924 4937
all 4938
all 4939
= 589 933
imp 4941 89
all 4942
imp 4943 89
* 921 122
+ 4945 17
= 4946 933
imp 4947 89
imp 4944 4948
imp 4949 89
= 7 933
imp 4951 89
all 4952
imp 4953 89
+ 924 1
= 4955 933
imp 4956 89
imp 4954 4957
imp 4958 89
imp 4959 613
imp 4950 4960
all 4961
all 4962
all 4963
= 595 960
imp 4965 89
imp 593 4966
imp 4967 89
= 604 960
imp 4969 89
imp 603 4970
imp 4971 89
imp 4972 613
imp 4968 4973
all 4974
all 4975
all 4976
all 4977
spec 620 433 974
spec 4978 137 4979
spec 4964 122 4980
spec 4940 5 4981
spec 4915 1 4982
spec 4890 17 4983
mp 4871 4984 974
mp 4854 4985 974
mp 648 974 974
intro 4987
intro 4988
mp 4862 4986 4989
intro 4990
dne 4991
subst 4859 5 17 4992 974
intro 4993
mp 593 974 974
mp 4846 4995 974
intro 4996
mp 4854 4994 4997
mp 599 974 4998
intro 4999
gen 5000
mp 4848 974 5001
intro 5002
dne 5003
intro 5004
mp 4849 974 974
intro 5006
intro 5007
mp 4851 974 5008
intro 5009
dne 5010
mp 4849 5005 5011
intro 5012
mp 657 974 974
intro 5014
intro 5015
mp 4851 974 5016
intro 5017
dne 5018
mp 657 5013 5019
intro 5020
imp 647 4280
imp 653 4852
imp 5023 89
imp 5022 5024
mp 5023 974 974
intro 5026
intro 5027
mp 5025 974 5028
intro 5029
dne 5030
mp 653 5031 974
mp 4852 5021 5032
intro 5033
mp 538 974 974
intro 5035
intro 5036
mp 540 974 5037
intro 5038
dne 5039
mp 538 5034 5040
intro 5041
mp 535 974 974
intro 5043
intro 5044
mp 540 974 5045
intro 5046
dne 5047
mp 535 5042 5048
intro 5049
mp 541 5050 974
mp 4845 974 5051
intro 5052
gen 5053
mp 543 4841 5054
intro 5055
dne 5056
intro 5057
intro 5058
intro 5059
gen 5060
gen 5061
gen 5062
gen 5063
mp 628 4834 5064
intro 5065
= 433 203
imp 5067 89
all 5068
spec 265 137 974
= 260 272
imp 5071 89
all 5072
imp 5073 89
= 260 567
imp 5075 89
all 5076
imp 5077 89
= 568 5
imp 5079 89
all 5080
imp 5081 89
imp 5082 264
imp 5078 5083
spec 2927 178 2928
spec 5084 137 5085
imp 112 270
spec 185 0 974
spec 5087 17 5088
mp 4224 5089 4226
mp 5074 5086 5090
intro 4995
intro 5092
mp 598 974 5093
intro 5094
dne 5095
mp 593 5091 5096
mp 1088 5070 5097
= 137 17
imp 609 89
imp 5099 5100
imp 5101 89
= 568 6
imp 5103 89
all 5104
imp 5105 89
* 203 137
+ 5107 122
= 5108 725
imp 5109 89
imp 5106 5110
imp 5111 89
* 203 17
+ 5113 5
= 5114 725
imp 5115 89
imp 183 5116
imp 5117 89
= 123 433
imp 5119 89
all 5120
imp 5121 89
+ 725 1
= 5123 5
imp 5124 89
all 5125
imp 5126 89
= 8 725
imp 5128 89
all 5129
imp 5130 89
= 433 1
imp 5131 5132
imp 5127 5133
spec 224 137 974
spec 5134 17 5135
= 589 178
imp 5137 89
all 5138
imp 5139 89
* 6 122
+ 5141 17
= 5142 902
+ 58 137
= 5144 902
imp 5145 4173
imp 5143 5146
imp 5140 5147
= 568 272
imp 5149 89
all 5150
imp 5151 89
* 178 5
+ 5153 122
= 5154 921
* 178 1
+ 5156 433
= 5157 921
imp 5158 214
imp 5155 5159
imp 5152 5160
all 5161
+ 569 1
= 5163 567
imp 5164 89
all 5165
imp 5166 89
* 272 5
+ 5168 137
= 5169 933
+ 277 17
= 5171 933
imp 5172 214
imp 5170 5173
imp 5167 5174
all 5175
all 5176
= 575 960
= 578 960
imp 5179 214
imp 5178 5180
imp 573 5181
all 5182
all 5183
all 5184
= 575 966
= 578 966
imp 5187 214
imp 5186 5188
imp 573 5189
all 5190
all 5191
all 5192
all 5193
spec 587 725 974
spec 5194 1 5195
spec 5185 5 5196
spec 5177 122 5197
spec 5162 17 5198
spec 5148 137 5199
mp 183 5200 974
mp 5115 5201 974
mp 5109 5202 974
mp 3315 5136 5203
= 5163 178
imp 5205 89
all 5206
imp 5207 89
* 6 433
+ 5209 137
= 5210 902
+ 58 17
= 5212 902
imp 5213 5131
imp 5211 5214
imp 5208 5215
s 725
+ 5217 1
= 5218 272
imp 5219 89
all 5220
imp 5221 89
+ 5153 433
= 5223 921
+ 5156 122
= 5225 921
imp 5226 214
imp 5224 5227
imp 5222 5228
all 5229
s 902
+ 5231 1
= 5232 567
imp 5233 89
all 5234
imp 5235 89
+ 5168 725
= 5237 933
imp 5238 5173
imp 5236 5239
all 5240
all 5241
spec 5185 122 5196
spec 5242 5 5243
spec 5230 137 5244
spec 5216 17 5245
mp 5106 5246 974
mp 5109 5247 974
mp 5115 5248 974
mp 5122 5204 5249
mp 5099 974 5250
+ 5107 5
= 5108 5252
= 2359 42
imp 5254 5099
= 2295 13
imp 5256 4909
all 5257
spec 46 122 974
spec 5258 5 5259
spec 5255 5107 5260
= 5210 1
= 902 1
= 5142 5212
refl 137
law 5265
subst 4671 137 17 5250 5266
refl 5114
law 5268
subst 5264 17 137 5267 5269
= 1 5142
subst 5271 5114 725 974 5269
subst 5263 5114 5252 5270 5272
subst 5262 725 5252 5273 974
mp 5253 5261 5274
mp 609 5251 5275
intro 5276
intro 5277
mp 5115 974 974
intro 5279
intro 5280
mp 5117 974 5281
intro 5282
dne 5283
mp 5115 5278 5284
intro 5285
mp 183 974 974
intro 5287
intro 5288
mp 5117 974 5289
intro 5290
dne 5291
mp 183 5286 5292
intro 5293
+ 1654 17
= 5295 902
imp 5296 89
imp 4206 5297
imp 5298 89
subst 5299 433 203 974 974
mp 5118 5294 5300
intro 5301
mp 5109 974 974
intro 5303
intro 5304
mp 5111 974 5305
intro 5306
dne 5307
mp 5109 5302 5308
intro 5309
mp 5106 974 974
intro 5311
intro 5312
mp 5111 974 5313
intro 5314
dne 5315
mp 5106 5310 5316
intro 5317
= 5163 5
imp 5319 89
all 5320
imp 5321 89
+ 3842 137
= 5323 902
imp 5324 89
imp 5322 5325
imp 5326 89
subst 5327 433 203 974 974
mp 5112 5318 5328
mp 5102 974 5329
intro 5330
gen 5331
mp 5069 5098 5332
intro 5333
dne 5334
intro 5335
intro 5336
gen 5337
gen 5338
gen 5339
gen 5340
gen 5341
gen 5342
mp 621 5066 5343
intro 5344
* 569 17
+ 5346 137
s 5347
+ 5348 1
= 5349 5347
imp 5350 89
all 5351
imp 5352 89
spec 191 575 974
* 569 5
+ 5355 122
+ 5356 1
= 5357 5347
imp 5358 89
all 5359
imp 5360 89
= 5349 5356
imp 5362 89
all 5363
imp 5364 89
* 5217 122
+ 5366 433
s 5367
+ 5368 1
* 5217 17
+ 5370 137
= 5369 5371
imp 5372 89
all 5373
imp 5374 89
+ 5371 1
= 5376 5
imp 5377 89
all 5378
imp 5379 89
= 5369 5
imp 5381 89
all 5382
imp 5383 89
imp 5380 5384
imp 5375 5385
* 5231 137
+ 5387 725
s 5388
+ 5389 1
= 5390 17
imp 5391 89
all 5392
imp 5393 89
= 5390 5
imp 5395 89
all 5396
imp 5397 89
imp 118 5398
imp 5394 5399
all 5400
s 575
spec 135 5402 974
spec 5401 578 5403
spec 5386 575 5404
+ 5346 569
+ 5406 1
= 5407 5356
imp 5408 89
all 5409
imp 5410 89
= 5349 5406
imp 5412 89
all 5413
imp 5414 89
+ 5366 5217
= 5369 5416
imp 5417 89
all 5418
imp 5419 89
+ 5416 1
= 5421 5
imp 5422 89
all 5423
imp 5424 89
imp 5425 5384
imp 5420 5426
+ 574 567
spec 5401 5428 5403
spec 5427 578 5429
+ 5346 567
+ 5431 1
= 5432 5406
imp 5433 89
all 5434
imp 5435 89
= 5349 5431
imp 5437 89
all 5438
imp 5439 89
+ 5366 569
= 5369 5441
imp 5442 89
all 5443
imp 5444 89
+ 5441 1
= 5446 5
imp 5447 89
all 5448
imp 5449 89
imp 5450 5384
imp 5445 5451
+ 574 272
spec 5401 5453 5403
spec 5452 5428 5454
= 5402 5453
= 5348 1
imp 5457 5384
spec 120 5402 974
spec 5458 5453 5459
= 1 5431
addS 574 122
law 5462
refl 5453
law 5464
subst 5461 5453 5402 5463 5465
mp 5456 5460 5466
mp 5440 5455 5467
+ 5346 1
= 5469 5346
imp 5470 89
all 5471
imp 5472 89
+ 5366 1
= 5474 5366
imp 5475 89
all 5476
imp 5477 89
+ 5366 5
= 5446 5479
imp 5480 89
all 5481
imp 5482 89
imp 5322 5483
imp 5478 5484
+ 5387 1
= 5486 5387
imp 5487 89
all 5488
imp 5489 89
+ 5387 17
+ 5491 1
+ 5387 5
= 5492 5493
imp 5494 89
all 5495
imp 5496 89
imp 118 5497
imp 5490 5498
all 5499
s 921
* 5501 433
+ 5502 1
= 5503 122
imp 5504 89
all 5505
imp 5506 89
+ 5502 17
+ 5508 1
= 5509 145
imp 5510 89
all 5511
imp 5512 89
imp 118 5513
imp 5507 5514
all 5515
all 5516
spec 154 574 974
spec 5517 574 5518
spec 5500 272 5519
spec 5485 567 5520
spec 107 574 974
mp 5473 5521 5522
mp 573 5523 974
mp 5436 5468 5524
mp 5415 5430 5525
+ 5355 1
= 5527 5356
imp 5528 89
all 5529
imp 5530 89
= 5407 5355
imp 5532 89
all 5533
imp 5534 89
= 5421 5370
imp 5536 89
all 5537
imp 5538 89
+ 5370 1
= 5540 5
imp 5541 89
all 5542
imp 5543 89
imp 5544 5425
imp 5539 5545
+ 5387 5231
+ 5547 1
= 5548 17
imp 5549 89
all 5550
imp 5551 89
= 5548 5
imp 5553 89
all 5554
imp 5555 89
imp 118 5556
imp 5552 5557
all 5558
spec 135 5428 974
spec 5559 577 5560
spec 5546 578 5561
* 569 178
+ 5563 1
= 5564 5355
imp 5565 89
all 5566
imp 5567 89
= 5407 5563
imp 5569 89
all 5570
imp 5571 89
* 5217 272
= 5421 5573
imp 5574 89
all 5575
imp 5576 89
+ 5573 1
= 5578 5
imp 5579 89
all 5580
imp 5581 89
imp 5582 5425
imp 5577 5583
* 567 6
spec 5559 5585 5560
spec 5584 577 5586
= 5428 5585
= 5406 1
imp 5589 5425
spec 120 5428 974
spec 5590 5585 5591
= 1 5563
mulS 567 5
law 5594
refl 5585
law 5596
subst 5593 5585 5428 5595 5597
mp 5588 5592 5598
mp 5572 5587 5599
= 5163 569
imp 5601 89
all 5602
imp 5603 89
= 5218 5217
imp 5605 89
all 5606
imp 5607 89
* 5217 5
= 5578 5609
imp 5610 89
all 5611
imp 5612 89
imp 4206 5613
imp 5608 5614
= 5232 5231
imp 5616 89
all 5617
imp 5618 89
* 5231 17
+ 5620 1
* 5231 5
= 5621 5622
imp 5623 89
all 5624
imp 5625 89
imp 118 5626
imp 5619 5627
all 5628
+ 5501 1
= 5630 122
imp 5631 89
all 5632
imp 5633 89
* 5501 17
+ 5635 1
= 5636 158
imp 5637 89
all 5638
imp 5639 89
imp 118 5640
imp 5634 5641
all 5642
all 5643
spec 167 567 974
spec 5644 567 5645
spec 5629 6 5646
spec 5615 1 5647
spec 107 567 974
mp 5604 5648 5649
mp 196 5650 974
mp 5568 5600 5651
mp 5535 5562 5652
= 578 578
spec 5529 17 974
refl 578
law 5656
mp 5654 5655 5657
intro 5658
mp 5531 5653 5659
mp 5411 5526 5660
mp 5365 5405 5661
= 578 575
= 5356 1
imp 5664 5380
spec 120 578 974
spec 5665 575 5666
= 1 5347
refl 575
law 5669
subst 5668 575 433 974 5670
subst 5664 433 575 5671 974
mp 5663 5667 5672
mp 5361 5662 5673
mp 5353 5354 5674
intro 5675
imp 214 89
spec 565 1 974
spec 564 5 5678
mp 5677 5679 974
mp 196 5676 5680
intro 5681
dne 5682
intro 5683
intro 5684
intro 5685
gen 5686
gen 5687
gen 5688
gen 5689
gen 5690
gen 5691
mp 588 5345 5692
intro 5693
imp 3108 89
spec 220 1 974
spec 219 5 5696
imp 131 89
imp 5698 3089
spec 216 5 974
spec 5699 1 5700
mp 210 5701 974
mp 214 5697 5702
spec 3277 1 3278
subst 3108 1 5 974 3120
mp 114 5704 5705
mp 118 974 5706
intro 5707
mp 5695 5703 5708
intro 5709
gen 5710
gen 5711
mp 566 5694 5712
intro 5713
= 295 137
imp 5715 89
imp 294 5716
imp 5717 89
imp 5718 89
all 5719
imp 5720 89
imp 5721 89
all 5722
imp 5723 89
imp 264 5724
spec 307 5 974
spec 5725 1 5726
mp 264 5727 2886
imp 4564 89
imp 647 201
imp 608 89
all 5731
imp 5732 89
imp 653 5733
imp 5734 89
imp 5730 5735
imp 5736 89
imp 5737 89
all 5738
imp 5739 89
spec 5738 5 974
imp 541 4768
imp 608 4670
all 5743
imp 4778 4697
all 5745
all 5746
spec 552 122 974
spec 5747 17 5748
spec 5744 5 5749
spec 5742 1 5750
mp 299 5751 974
mp 548 5741 5752
intro 5753
mp 5740 974 5754
intro 5755
gen 5756
mp 301 974 5757
intro 5758
dne 5759
mp 5729 974 5760
intro 5761
gen 5762
mp 304 5728 5763
intro 5764
dne 5765
mp 561 974 5766
intro 5767
= 0 0
imp 201 5769
* 5 0
+ 5771 1
= 5772 17
imp 5773 89
imp 344 5774
imp 5775 89
imp 5776 89
all 5777
imp 5778 89
imp 264 5779
imp 5780 89
imp 5770 5781
imp 5782 89
spec 559 0 974
intro 2874
mp 5770 974 5785
spec 2850 1 2851
mp 264 5787 974
mp 2848 5788 3129
intro 5789
dne 5790
intro 5791
mp 5780 5786 5792
intro 5793
mp 5783 5784 5794
intro 5795
mp 561 974 5796
intro 5797
mp 202 5768 5798
intro 5799
dne 5800
gen 5801
gen 5802
mp 563 5714 5803
intro 5804
spec 2850 17 2851
= 260 178
imp 5807 89
all 5808
imp 5809 89
imp 196 264
imp 5810 5811
spec 2927 203 2928
spec 5812 17 5813
spec 5087 1 5088
mp 112 5815 2881
mp 270 5814 5816
mp 298 974 4235
intro 5818
dne 5819
mp 294 5817 5820
mp 315 5806 5821
mp 4219 5822 2763
intro 5823
dne 5824
intro 5825
mp 531 974 5826
spec 542 1 974
mp 299 5828 974
intro 5829
intro 5830
mp 545 5827 5831
intro 5832
intro 5833
gen 5834
gen 5835
gen 5836
gen 5837
mp 553 5805 5838
intro 5839
+ 122 69
+ 0 70
= 5841 5842
imp 5843 89
all 5844
imp 5845 89
imp 5846 89
all 5847
imp 5848 89
spec 431 1 974
spec 430 5 5850
+ 137 69
= 5852 5842
imp 5853 89
all 5854
imp 5855 89
imp 5856 89
all 5857
imp 5858 89
+ 137 70
= 5841 5860
imp 5861 89
all 5862
imp 5863 89
imp 5864 89
all 5865
imp 5866 89
+ 137 158
+ 433 316
= 5868 5869
imp 5870 89
all 5871
imp 5872 89
imp 5873 89
all 5874
imp 5875 89
+ 433 158
+ 17 316
= 5877 5878
imp 5879 89
all 5880
imp 5881 89
imp 5882 89
all 5883
imp 5884 89
= 5868 5878
imp 5886 89
all 5887
imp 5888 89
imp 5889 89
all 5890
imp 5891 89
imp 5885 5892
imp 5876 5893
+ 433 467
= 5895 479
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
all 5900
imp 5901 89
= 5895 470
imp 5903 89
all 5904
imp 5905 89
imp 5906 89
all 5907
imp 5908 89
imp 477 5909
imp 5902 5910
all 5911
spec 465 1 974
spec 464 5 5913
spec 5912 17 5914
spec 5894 0 5915
+ 122 70
= 5852 5917
imp 5918 89
all 5919
imp 5920 89
imp 5921 89
all 5922
imp 5923 89
= 417 5869
imp 5925 89
all 5926
imp 5927 89
imp 5928 89
all 5929
imp 5930 89
imp 5885 5931
spec 489 1 974
spec 488 17 5933
spec 5932 5 5934
+ 433 1738
+ 17 1094
= 5936 5937
imp 5938 89
all 5939
imp 5940 89
imp 5941 89
all 5942
imp 5943 89
imp 5944 5885
imp 3352 5945
= 316 725
imp 5947 89
all 5948
imp 5949 89
+ 122 928
+ 17 1624
= 5951 5952
imp 5953 89
all 5954
imp 5955 89
imp 5956 89
all 5957
imp 5958 89
imp 5959 477
imp 5950 5960
all 5961
spec 499 1 974
spec 498 122 5963
spec 5962 17 5964
spec 5946 5 5965
mp 513 974 974
intro 5967
intro 5968
mp 515 974 5969
intro 5970
dne 5971
mp 512 5972 2642
intro 5973
dne 5974
mp 372 5966 5975
mp 444 5976 974
mp 5924 5935 5977
mp 5867 5916 5978
spec 502 1 974
spec 501 17 5980
mp 515 974 2650
intro 5982
dne 5983
mp 368 5981 5984
mp 5859 5979 5985
mp 5849 5851 5986
mp 249 974 5987
mp 372 974 5975
imp 729 368
imp 507 5990
all 5991
imp 5992 89
imp 3352 5993
imp 5994 89
imp 5995 89
imp 3478 5996
mp 5995 974 974
intro 5998
intro 5999
mp 5997 974 6000
intro 6001
dne 6002
mp 5992 974 974
intro 6004
intro 6005
mp 5994 6003 6006
intro 6007
dne 6008
spec 5991 1 6009
+ 433 69
= 6011 5842
imp 6012 89
all 6013
imp 6014 89
imp 6015 89
all 6016
imp 6017 89
spec 430 122 5850
= 6011 5860
imp 6020 89
all 6021
imp 6022 89
imp 6023 89
all 6024
imp 6025 89
+ 725 158
= 6027 5869
imp 6028 89
all 6029
imp 6030 89
imp 6031 89
all 6032
imp 6033 89
= 6027 5878
imp 6035 89
all 6036
imp 6037 89
imp 6038 89
all 6039
imp 6040 89
imp 5885 6041
imp 6034 6042
+ 902 467
= 6044 479
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
all 6049
imp 6050 89
= 6044 470
imp 6052 89
all 6053
imp 6054 89
imp 6055 89
all 6056
imp 6057 89
imp 477 6058
imp 6051 6059
all 6060
spec 464 122 5913
spec 6061 17 6062
spec 6043 0 6063
+ 433 70
= 5852 6065
imp 6066 89
all 6067
imp 6068 89
imp 6069 89
all 6070
imp 6071 89
spec 5932 122 5934
= 70 725
imp 6074 89
all 6075
imp 6076 89
= 4447 5952
imp 6078 89
all 6079
imp 6080 89
imp 6081 89
all 6082
imp 6083 89
imp 6084 5885
imp 6077 6085
= 316 902
imp 6087 89
all 6088
imp 6089 89
+ 122 924
+ 17 2107
= 6091 6092
imp 6093 89
all 6094
imp 6095 89
imp 6096 89
all 6097
imp 6098 89
imp 6099 477
imp 6090 6100
all 6101
spec 498 137 5963
spec 6102 17 6103
spec 6086 122 6104
mp 507 6105 974
+ 137 1094
= 5936 6107
imp 6108 89
all 6109
imp 6110 89
imp 6111 89
all 6112
imp 6113 89
+ 725 928
= 6115 5952
imp 6116 89
all 6117
imp 6118 89
imp 6119 89
all 6120
imp 6121 89
+ 17 928
+ 725 1624
= 6123 6124
imp 6125 89
all 6126
imp 6127 89
imp 6128 89
all 6129
imp 6130 89
imp 6122 6131
+ 17 924
= 6133 4468
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
all 6138
imp 6139 89
imp 6099 6140
all 6141
spec 489 137 974
spec 6142 122 6143
spec 6132 17 6144
mp 6114 6145 974
mp 4444 6106 6146
mp 6072 6073 6147
mp 6026 6064 6148
mp 368 5981 974
mp 5859 6149 6150
mp 6018 6019 6151
mp 372 6010 6152
mp 507 6153 974
intro 6154
intro 6155
gen 6156
mp 518 5989 6157
intro 6158
mp 521 5988 6159
intro 6160
intro 6161
intro 6162
gen 6163
gen 6164
gen 6165
gen 6166
mp 530 5840 6167
intro 6168
+ 0 469
= 468 6170
imp 6171 89
all 6172
imp 6173 89
imp 6174 89
all 6175
imp 6176 89
+ 17 4597
= 6178 418
imp 6179 89
all 6180
imp 6181 89
spec 6175 0 974
+ 5 3218
= 6184 5842
spec 6180 1 974
= 6178 1
+ 0 158
= 1 6188
= 6188 1
+ 0 1517
spec 3 1517 974
= 6188 2
refl 5842
law 6194
subst 6193 70 1517 3466 6195
subst 6190 6191 1517 6192 6196
subst 6189 5842 1517 6197 6195
subst 3211 1517 5842 6198 3466
subst 610 70 5842 6199 3227
+ 5 0
add0 5
law 6202
= 6178 25
refl 6184
law 6205
subst 6204 3218 0 3220 6206
subst 6187 6201 5 6203 6207
subst 6187 5 5842 6200 6208
mp 6185 6186 6209
intro 6210
mp 6182 6183 6211
intro 6212
mp 6177 974 6213
intro 6214
gen 6215
mp 428 974 6216
intro 6217
dne 6218
intro 6219
gen 6220
gen 6221
mp 503 6169 6222
intro 6223
+ 122 1094
= 4436 6225
imp 6226 89
all 6227
imp 6228 89
imp 6229 89
all 6230
imp 6231 89
+ 137 1624
= 4447 6233
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
all 6238
imp 6239 89
+ 725 924
+ 433 2107
= 6241 6242
imp 6243 89
all 6244
imp 6245 89
imp 6246 89
all 6247
imp 6248 89
* 902 536
+ 433 6250
= 6251 6233
imp 6252 89
all 6253
imp 6254 89
spec 6247 69 974
* 725 69
+ 137 6257
* 725 70
+ 122 6259
= 6258 6260
spec 6253 70 974
= 6251 1
* 925 5
+ 137 6264
* 1603 17
+ 433 6266
= 6267 1
+ 433 925
= 6269 1
= 4436 1
+ 122 2995
* 1603 5
+ 137 6273
= 6274 1
* 1 1607
+ 6276 122
* 902 158
+ 137 6278
= 1 6279
= 6279 1
+ 122 6276
= 138 2359
spec 15 122 974
spec 6283 6276 6284
= 6279 138
= 6278 1
* 725 1517
* 902 1561
= 6289 1
* 1 925
* 5 1603
= 6292 59
refl 6291
law 6294
subst 6293 925 1607 1628 6295
* 1634 17
* 2103 1
* 5 1624
= 6298 6299
spec 85 725 3951
spec 6300 17 6301
* 1094 17
* 928 122
= 6304 1654
spec 1626 1 1627
refl 6303
law 6307
subst 6305 1094 1634 6306 6308
= 1 6304
spec 1997 1 1998
spec 1940 17 6311
subst 6310 6303 6288 6312 6308
subst 6290 6303 6297 6309 6313
subst 6290 6297 6291 6302 6314
subst 6290 6291 6276 6296 6315
= 6278 1624
refl 6259
law 6318
subst 6317 70 1517 3466 6319
subst 6287 6288 6276 6316 6320
refl 6260
law 6322
subst 6286 6259 6276 6321 6323
subst 6281 6282 6277 6285 6324
subst 6280 6260 6277 6325 6323
= 6274 138
= 6273 1
* 1607 1
* 1667 5
= 6330 1
* 17 1634
* 122 2103
= 6333 1
* 1517 725
spec 3977 725 3978
* 70 725
* 158 902
= 6338 1625
refl 6337
law 6340
subst 6339 70 1517 3466 6341
= 1 6338
spec 2112 725 3986
subst 6343 6337 6332 6344 6341
subst 6334 6337 6335 6342 6345
subst 6334 6335 6276 6336 6346
* 17 1094
* 122 928
= 6349 316
refl 6348
law 6351
subst 6350 1094 1634 6306 6352
spec 1981 1 1982
subst 6331 6348 6332 6353 6354
subst 6331 6332 6276 6347 6355
= 6273 64
refl 2995
law 6358
subst 6357 925 1607 1628 6359
subst 6328 6329 6276 6356 6360
refl 6272
law 6362
subst 6327 2995 6276 6361 6363
subst 6275 6282 6277 6285 6364
subst 6275 6277 6260 6326 6365
+ 137 64
= 4436 6367
= 1 1603
refl 925
law 6370
subst 6369 925 433 974 6371
refl 437
law 6373
subst 6368 433 925 6372 6374
subst 6271 6272 6260 6366 6375
subst 6270 437 6260 6376 974
+ 433 1517
= 6267 6378
refl 6265
law 6380
subst 6379 925 433 974 6381
subst 6268 435 6260 6377 6382
* 5 1607
+ 6384 137
= 1 6267
+ 137 6384
= 3187 2295
spec 15 137 974
spec 6388 6384 6389
= 6267 3187
= 6266 1
* 1607 5
* 1667 17
= 6394 1
* 5 725
* 17 6396
* 17 902
* 122 6398
= 6399 1
* 3503 725
= 3970 3991
spec 2113 17 2114
spec 6402 725 6403
* 69 725
* 536 902
= 6406 1625
spec 3464 5 3465
refl 6405
law 6409
subst 6407 69 3503 6408 6410
= 1 6406
= 702 3928
spec 1924 5 1925
spec 6413 725 6414
subst 6412 6405 6397 6415 6410
subst 6400 6405 6401 6411 6416
subst 6400 6401 6384 6404 6417
* 17 1738
* 902 17
* 122 6420
= 6421 316
spec 1626 5 1627
refl 6419
law 6424
subst 6422 1738 6396 6423 6425
spec 1981 5 1982
subst 6395 6419 6397 6426 6427
subst 6395 6397 6384 6418 6428
= 6266 1517
refl 6264
law 6431
subst 6430 925 1607 1628 6432
subst 6392 6393 6384 6429 6433
subst 6391 6264 6384 6434 6381
subst 6268 6387 6385 6390 6435
subst 6386 6265 6385 6436 6381
= 6251 3187
= 6250 1
* 725 3503
* 902 749
= 6441 1
* 5 925
* 17 1603
= 6444 70
refl 6443
law 6446
subst 6445 925 1607 1628 6447
* 6396 17
* 6398 1
* 17 1624
= 6450 6451
spec 2113 725 2114
spec 6452 17 6453
* 1738 17
* 6420 122
= 6456 1654
refl 6455
law 6458
subst 6457 1738 6396 6423 6459
= 1 6456
* 6420 1
* 902 70
= 6462 6463
spec 1997 5 1998
spec 6464 17 6465
subst 6461 6455 6440 6466 6459
subst 6442 6455 6449 6460 6467
subst 6442 6449 6443 6454 6468
subst 6442 6443 6384 6448 6469
= 6250 1624
refl 6257
law 6472
subst 6471 69 3503 6408 6473
subst 6439 6440 6384 6470 6474
refl 6258
law 6476
subst 6438 6257 6384 6475 6477
subst 6263 6387 6385 6390 6478
subst 6263 6385 6265 6437 6479
subst 6263 6265 6260 6383 6480
mp 6261 6262 6481
intro 6482
mp 6255 6256 6483
intro 6484
mp 6249 974 6485
intro 6486
gen 6487
mp 440 974 6488
intro 6489
dne 6490
mp 6240 974 6491
intro 6492
gen 6493
mp 443 974 6494
intro 6495
dne 6496
mp 6232 974 6497
intro 6498
gen 6499
mp 493 974 6500
intro 6501
dne 6502
intro 6503
intro 6504
gen 6505
gen 6506
gen 6507
gen 6508
mp 500 6224 6509
intro 6510
spec 4442 1 974
= 470 468
spec 4430 5 974
+ 137 929
= 1 6515
refl 468
law 6517
subst 6516 468 470 974 6518
mp 6513 6514 6519
intro 6520
mp 4432 6512 6521
intro 6522
mp 4444 974 6523
intro 6524
gen 6525
mp 473 974 6526
intro 6527
dne 6528
mp 4435 974 6529
intro 6530
gen 6531
mp 476 974 6532
intro 6533
dne 6534
intro 6535
gen 6536
gen 6537
gen 6538
mp 490 6511 6539
intro 6540
= 5936 6225
imp 6542 89
all 6543
imp 6544 89
imp 6545 89
all 6546
imp 6547 89
= 6115 6233
imp 6549 89
all 6550
imp 6551 89
imp 6552 89
all 6553
imp 6554 89
+ 902 924
= 6556 6242
imp 6557 89
all 6558
imp 6559 89
imp 6560 89
all 6561
imp 6562 89
+ 921 2132
+ 725 2170
= 6564 6565
imp 6566 89
all 6567
imp 6568 89
imp 6569 89
all 6570
imp 6571 89
* 921 143
+ 902 6573
= 6574 6242
imp 6575 89
all 6576
imp 6577 89
spec 6570 145 974
* 902 145
+ 725 6580
* 902 25
+ 137 6582
= 6581 6583
spec 6576 25 974
= 6574 1
+ 725 1603
+ 6587 928
+ 902 1721
+ 6589 1206
= 6590 1
+ 433 6420
+ 6592 928
+ 725 4945
+ 6594 1206
= 6595 1
+ 4447 6420
+ 725 1206
+ 6598 4945
= 6599 1
+ 6233 6420
+ 433 924
+ 6602 4945
= 6603 1
+ 6398 137
+ 1625 6605
* 921 145
+ 433 6607
= 1 6608
= 6608 1
+ 1625 6398
+ 137 6611
* 122 921
+ 2090 6613
+ 433 6614
= 6615 1
+ 137 6398
+ 1625 6617
+ 433 6613
+ 2090 6619
+ 2090 1
= 6620 6621
spec 6388 6398 6389
refl 6618
law 6624
subst 6622 6617 6605 6623 6625
+ 433 6621
+ 2090 3187
= 6627 6628
+ 725 8
+ 5 5123
= 6630 6631
all 6632
spec 34 137 974
spec 6633 1625 6634
spec 6629 6398 6635
subst 6616 6618 6606 6626 6636
= 6608 3187
= 6607 1
* 902 42
+ 5 122
* 921 6641
= 6642 1
+ 1624 6420
+ 924 4945
= 6645 1
+ 1625 6420
+ 2090 4945
= 6648 6621
spec 2122 17 2123
refl 6647
law 6651
subst 6649 6420 6398 6650 6652
+ 1 4945
= 6645 6654
spec 2122 1 2123
refl 6644
law 6657
subst 6655 1624 1625 6656 6658
subst 6646 6647 6611 6653 6659
* 921 8
+ 924 2107
= 6661 6662
* 933 8
+ 2132 2170
= 6664 6665
all 6666
spec 74 902 974
spec 6667 1 6668
spec 6663 17 6669
subst 6643 6644 6611 6660 6670
= 6607 2107
+ 1 122
= 123 6673
spec 15 17 974
spec 6674 1 6675
refl 6582
law 6677
subst 6672 25 42 6676 6678
subst 6639 6640 6611 6671 6679
refl 6583
law 6681
subst 6638 6582 6611 6680 6682
subst 6610 6612 6606 6637 6683
subst 6609 6583 6606 6684 6682
+ 1625 137
+ 6686 6398
+ 2090 433
+ 6688 6613
= 6689 1
+ 6688 1
= 6691 6628
+ 2093 5
+ 6693 1
+ 2093 8
= 6694 6695
all 6696
spec 23 1625 974
spec 6697 137 6698
spec 6692 6398 6699
subst 6690 6618 6606 6626 6700
+ 6686 6420
+ 6688 4945
= 6703 6691
refl 6702
law 6705
subst 6704 6420 6398 6650 6706
= 6603 6654
= 6602 1
+ 137 1625
spec 6388 1625 6389
= 6602 3187
refl 6233
law 6713
subst 6712 1624 1625 6656 6714
subst 6709 6710 6686 6711 6715
refl 6601
law 6717
subst 6708 6233 6686 6716 6718
subst 6604 6702 6687 6707 6719
subst 6604 6687 6606 6701 6720
subst 6604 6606 6583 6685 6721
= 6599 6654
refl 6597
law 6724
subst 6723 4447 6233 974 6725
subst 6600 6601 6583 6722 6726
+ 6398 433
+ 2103 6728
= 1 6599
+ 2103 433
+ 6731 6398
+ 2105 725
+ 6733 6613
= 6734 1
+ 433 6398
+ 2103 6736
+ 725 6613
+ 2105 6738
= 6739 2325
+ 1 725
= 5123 6741
spec 15 433 974
spec 6742 6398 6743
refl 6737
law 6745
subst 6740 6736 6728 6744 6746
+ 6733 1
+ 2105 5123
= 6748 6749
spec 2291 433 2292
spec 6750 6398 6751
subst 6735 6737 6729 6747 6752
+ 6731 6420
+ 6733 4945
= 6755 6748
refl 6754
law 6757
subst 6756 6420 6398 6650 6758
= 6598 1
+ 433 2103
spec 6742 2103 6743
= 6598 5123
refl 4447
law 6764
subst 6763 928 2103 2124 6765
subst 6760 6761 6731 6762 6766
subst 6723 4447 6731 6767 6725
subst 6600 6754 6732 6759 6768
subst 6600 6732 6729 6753 6769
subst 6730 6597 6729 6770 6725
+ 6728 2103
+ 6613 725
+ 6773 2105
= 6774 1
+ 6398 6731
+ 6613 2325
+ 6613 1
+ 2105 6778
= 6777 6779
* 137 933
+ 6781 8
+ 6781 1
+ 5 6783
= 6782 6784
all 6785
spec 34 6398 974
spec 6786 2103 6787
spec 6780 433 6788
+ 6398 6761
+ 725 2105
+ 6613 6791
= 6792 6778
refl 6790
law 6794
subst 6793 6761 6731 6762 6795
+ 6773 1
+ 6613 5123
= 6797 6798
+ 6781 5
+ 6800 1
= 6801 6782
all 6802
spec 23 6398 974
spec 6803 433 6804
spec 6799 2103 6805
subst 6775 6790 6776 6796 6806
subst 6775 6776 6729 6789 6807
+ 6728 928
+ 6773 1206
= 6810 6797
refl 6809
law 6812
subst 6811 928 2103 2124 6813
= 6595 2309
= 6594 1
= 6594 5123
refl 6592
law 6818
subst 6817 6420 6398 6650 6819
subst 6816 6736 6728 6744 6820
refl 6593
law 6822
subst 6815 6592 6728 6821 6823
subst 6596 6809 6772 6814 6824
subst 6596 6772 6729 6808 6825
subst 6596 6729 6597 6771 6826
subst 6596 6597 6583 6727 6827
= 6590 2309
refl 6588
law 6830
subst 6829 6587 6592 974 6831
subst 6591 6593 6583 6828 6832
+ 1667 725
+ 2103 6834
= 1 6590
+ 6834 2103
* 137 921
+ 6838 902
+ 6839 2105
= 6840 1
+ 2103 725
+ 1667 6842
+ 6838 2325
+ 6838 1
+ 2105 6845
= 6844 6846
* 433 933
+ 6848 8
+ 6848 1
+ 5 6850
= 6849 6851
all 6852
spec 34 1667 974
spec 6853 2103 6854
spec 6847 725 6855
+ 725 2103
+ 1667 6857
+ 902 2105
+ 6838 6859
= 6860 6845
spec 1658 2103 1659
refl 6858
law 6863
subst 6861 6857 6842 6862 6864
+ 6839 1
+ 6838 1656
= 6866 6867
+ 6848 5
+ 6869 1
= 6870 6849
all 6871
spec 23 1667 974
spec 6872 725 6873
spec 6868 2103 6874
subst 6841 6858 6843 6865 6875
subst 6841 6843 6835 6856 6876
+ 6834 928
+ 6839 1206
= 6879 6866
refl 6878
law 6881
subst 6880 928 2103 2124 6882
= 6589 1
+ 725 1667
spec 1658 1667 1659
= 6589 1656
spec 2122 122 2123
refl 6587
law 6889
subst 6887 1603 1667 6888 6890
subst 6884 6885 6834 6886 6891
subst 6829 6587 6834 6892 6831
subst 6591 6878 6837 6883 6893
subst 6591 6837 6835 6877 6894
subst 6836 6588 6835 6895 6831
+ 2103 1667
+ 725 6897
+ 2105 6838
+ 902 6899
= 6900 1
+ 2103 6885
+ 902 6838
+ 2105 6903
= 6904 2325
refl 6902
law 6906
subst 6905 6885 6834 6886 6907
+ 902 2325
+ 2105 1656
= 6909 6910
+ 921 8
+ 921 1
+ 5 6913
= 6912 6914
all 6915
spec 34 725 974
spec 6916 2103 6917
spec 6911 1667 6918
subst 6901 6902 6835 6908 6919
= 6574 1656
= 6573 1
* 902 6641
+ 17 137
* 921 6924
= 6925 1
+ 928 1603
+ 1206 1721
= 6928 1
+ 2103 1603
+ 2105 1721
= 6931 2325
refl 6930
law 6933
subst 6932 1603 1667 6888 6934
+ 1 1721
= 6928 6936
refl 6927
law 6938
subst 6937 928 2103 2124 6939
subst 6929 6930 6897 6935 6940
* 921 25
+ 1206 2107
= 6942 6943
spec 6667 5 6668
spec 6944 122 6945
subst 6926 6927 6897 6941 6946
= 6573 2107
spec 6283 5 6284
refl 6580
law 6950
subst 6948 145 6641 6949 6951
subst 6922 6923 6897 6947 6952
refl 6581
law 6954
subst 6921 6580 6897 6953 6955
subst 6586 6898 6835 6920 6956
subst 6586 6835 6588 6896 6957
subst 6586 6588 6583 6833 6958
mp 6584 6585 6959
intro 6960
mp 6578 6579 6961
intro 6962
mp 6572 974 6963
intro 6964
gen 6965
mp 6236 974 6966
intro 6967
dne 6968
mp 6563 974 6969
intro 6970
gen 6971
mp 6239 974 6972
intro 6973
dne 6974
mp 6555 974 6975
intro 6976
gen 6977
mp 440 974 6978
intro 6979
dne 6980
mp 6548 974 6981
intro 6982
gen 6983
mp 443 974 6984
intro 6985
dne 6986
intro 6987
intro 6988
gen 6989
gen 6990
gen 6991
gen 6992
mp 466 6541 6993
intro 6994
+ 122 156
= 469 6996
imp 6997 89
all 6998
imp 6999 89
= 469 156
imp 7001 89
all 7002
imp 7003 89
+ 137 5
= 436 7005
imp 7006 89
all 7007
imp 7008 89
= 436 137
imp 7010 89
all 7011
imp 7012 89
imp 7009 7013
imp 3356 7014
= 1094 5
imp 7016 89
all 7017
imp 7018 89
= 1094 18
imp 7020 89
all 7021
imp 7022 89
= 1094 17
imp 7024 89
all 7025
imp 7026 89
imp 7023 7027
imp 7019 7028
all 7029
spec 415 122 974
spec 7030 17 7031
spec 7015 158 7032
= 158 158
spec 7002 5 974
mp 7034 7035 1568
intro 7036
mp 7004 7033 7037
= 316 417
spec 6998 1 974
= 467 1
= 1 6996
refl 417
law 7043
subst 7042 417 418 974 7044
+ 0 467
= 1 7046
= 7046 1
+ 0 1654
spec 3 1654 974
= 7046 2
refl 418
law 7052
subst 7051 316 1654 3957 7053
subst 7048 7049 1654 7050 7054
subst 7047 418 1654 7055 7053
subst 7041 1654 418 7056 3957
subst 7041 418 417 7045 7057
mp 7039 7040 7058
intro 7059
mp 7000 7038 7060
mp 494 974 7061
intro 7062
gen 7063
mp 421 974 7064
intro 7065
dne 7066
mp 398 974 7067
intro 7068
gen 7069
mp 424 974 7070
intro 7071
dne 7072
intro 7073
gen 7074
gen 7075
mp 432 6995 7076
intro 7077
+ 5 17
= 316 7079
imp 7080 89
all 7081
imp 7082 89
= 469 18
imp 7084 89
all 7085
imp 7086 89
imp 7087 3662
imp 4024 7088
= 436 18
imp 7090 89
all 7091
imp 7092 89
imp 7093 3356
imp 3668 7094
all 7095
spec 410 17 974
spec 7096 1 7097
spec 7089 5 7098
mp 406 7099 974
spec 4730 1 4731
subst 3662 8 13 7101 974
mp 7083 7100 7102
intro 7103
intro 7104
gen 7105
gen 7106
gen 7107
mp 416 7078 7108
intro 7109
+ 2566 1
= 7111 137
imp 7112 89
all 7113
imp 7114 89
spec 102 137 974
subst 7019 0 17 2763 7116
intro 7117
= 123 0
imp 7119 89
all 7120
imp 7121 89
spec 244 17 974
+ 122 137
+ 7124 1
+ 0 137
= 7125 7126
imp 7127 89
all 7128
imp 7129 89
+ 7005 1
= 7131 2766
imp 7132 89
all 7133
imp 7134 89
= 138 0
imp 7136 89
all 7137
imp 7138 89
imp 7135 7139
+ 433 5
+ 7141 1
= 7142 18
imp 7143 89
all 7144
imp 7145 89
imp 7146 3191
all 7147
spec 176 17 974
spec 7148 0 7149
spec 7140 122 7150
= 7111 7126
imp 7152 89
all 7153
imp 7154 89
= 7125 2566
imp 7156 89
all 7157
imp 7158 89
+ 137 433
+ 7160 1
= 7161 897
imp 7162 89
all 7163
imp 7164 89
+ 897 1
= 7166 5
imp 7167 89
all 7168
imp 7169 89
= 7161 5
imp 7171 89
all 7172
imp 7173 89
imp 7170 7174
imp 7165 7175
+ 0 122
+ 1611 1
= 7178 17
imp 7179 89
all 7180
imp 7181 89
= 7178 5
imp 7183 89
all 7184
imp 7185 89
imp 118 7186
imp 7182 7187
all 7188
+ 17 122
spec 135 7190 974
spec 7189 876 7191
spec 7176 7177 7192
= 7190 876
= 7124 1
imp 7195 7174
spec 120 7190 974
spec 7196 876 7197
= 1 2566
spec 6283 17 6284
refl 876
law 7201
subst 7199 876 7190 7200 7202
mp 7194 7198 7203
mp 7159 7193 7204
= 138 7126
imp 7206 89
all 7207
imp 7208 89
= 7166 433
imp 7210 89
all 7211
imp 7212 89
imp 3195 7170
imp 7213 7214
+ 1601 1
= 7216 17
imp 7217 89
all 7218
imp 7219 89
= 7216 5
imp 7221 89
all 7222
imp 7223 89
imp 118 7224
imp 7220 7225
all 7226
spec 135 876 974
spec 7227 122 7228
spec 7215 7177 7229
mp 7115 7230 974
= 122 7177
= 137 1
imp 7233 3195
spec 120 122 974
spec 7234 7177 7235
= 1 7126
spec 3 122 974
refl 7177
law 7239
subst 7237 7177 122 7238 7240
mp 7232 7236 7241
mp 7209 7231 7242
mp 7155 7205 7243
mp 7130 7151 7244
mp 7122 7123 7245
mp 309 7118 7246
intro 7247
= 4881 137
imp 7249 89
all 7250
imp 7251 89
= 7111 434
imp 7253 89
all 7254
imp 7255 89
= 7166 925
imp 7257 89
all 7258
imp 7259 89
+ 925 1
= 7261 5
imp 7262 89
all 7263
imp 7264 89
imp 7265 7170
imp 7260 7266
spec 7227 469 7228
spec 7267 122 7268
= 876 469
= 2566 1
imp 7271 7170
spec 120 876 974
spec 7272 469 7273
= 1 434
refl 469
law 7276
subst 7275 469 876 974 7277
mp 7270 7274 7278
mp 7256 7269 7279
= 3316 137
imp 7281 89
all 7282
imp 7283 89
= 4881 929
imp 7285 89
all 7286
imp 7287 89
= 7261 1604
imp 7289 89
all 7290
imp 7291 89
+ 1604 1
= 7293 5
imp 7294 89
all 7295
imp 7296 89
imp 7297 7265
imp 7292 7298
+ 1603 1
= 7300 17
imp 7301 89
all 7302
imp 7303 89
= 7300 5
imp 7305 89
all 7306
imp 7307 89
imp 118 7308
imp 7304 7309
all 7310
spec 135 469 974
spec 7311 467 7312
spec 7299 122 7313
= 3187 433
imp 7315 89
all 7316
imp 7317 89
= 5123 725
imp 7319 89
all 7320
imp 7321 89
= 7261 1738
imp 7323 89
all 7324
imp 7325 89
imp 118 7326
imp 7322 7327
= 1656 902
imp 7329 89
all 7330
imp 7331 89
+ 6420 1
= 7333 928
imp 7334 89
all 7335
imp 7336 89
imp 118 7337
imp 7332 7338
all 7339
= 6913 122
imp 7341 89
all 7342
imp 7343 89
+ 1206 1
= 7345 158
imp 7346 89
all 7347
imp 7348 89
imp 118 7349
imp 7344 7350
all 7351
all 7352
spec 167 137 974
spec 7353 137 7354
spec 7340 1 7355
spec 7328 5 7356
spec 107 137 974
mp 7318 7357 7358
mp 214 7359 5702
mp 7288 7314 7360
= 467 122
= 929 1
imp 7363 7297
spec 120 467 974
spec 7364 122 7365
mp 7362 7366 974
mp 7284 7361 7367
mp 7252 7280 7368
mp 7115 7248 7369
mp 4028 974 7370
intro 7371
= 1094 137
imp 7373 89
all 7374
imp 7375 89
spec 7374 1 974
= 4428 2566
+ 1 1738
= 7379 2359
= 1738 137
imp 7380 7381
+ 1 6420
= 7383 13
= 6420 5
imp 7384 7385
all 7386
spec 46 436 974
spec 7387 122 7388
spec 7382 137 7389
= 5936 1
+ 1604 1738
= 7392 1
* 725 145
= 7394 1
= 7394 1094
refl 2815
law 7397
subst 7396 25 5 974 7398
subst 7395 434 2566 974 7399
= 1 7394
* 725 123
+ 1604 1094
= 7402 7403
* 902 8
+ 928 1624
= 7405 7406
all 7407
spec 74 433 974
spec 7408 17 7409
spec 7404 1 7410
subst 7401 2815 2816 7411 7398
subst 7393 2815 2566 7400 7412
= 5936 7379
= 1 1604
refl 929
law 7416
subst 7415 929 137 974 7417
refl 4428
law 7419
subst 7414 137 929 7418 7420
subst 7391 2816 2566 7413 7421
mp 7378 7390 7422
mp 4025 7377 7423
intro 7424
mp 7376 974 7425
intro 7426
gen 7427
mp 117 974 7428
intro 7429
dne 7430
mp 4028 974 7431
intro 7432
mp 210 7372 7433
intro 7434
dne 7435
mp 4028 974 7436
intro 7437
gen 7438
mp 2788 974 7439
intro 7440
dne 7441
mp 4024 974 7442
intro 7443
gen 7444
mp 397 974 7445
intro 7446
dne 7447
intro 7448
intro 7449
gen 7450
gen 7451
gen 7452
mp 411 7110 7453
intro 7454
mp 378 974 974
intro 7456
intro 7457
mp 380 974 7458
intro 7459
dne 7460
mp 377 7461 2594
intro 7462
dne 7463
mp 249 974 7464
mp 380 974 2650
intro 7466
dne 7467
mp 368 974 7468
imp 372 368
imp 507 7470
all 7471
imp 7472 89
imp 1027 7473
imp 7474 89
imp 7475 89
imp 3478 7476
mp 7475 974 974
intro 7478
intro 7479
mp 7477 974 7480
intro 7481
dne 7482
mp 7472 974 974
intro 7484
intro 7485
mp 7474 7483 7486
intro 7487
dne 7488
spec 7471 1 7489
mp 372 7490 974
mp 368 7491 974
intro 7492
intro 7493
gen 7494
mp 384 7469 7495
intro 7496
mp 387 7465 7497
intro 7498
intro 7499
gen 7500
gen 7501
gen 7502
mp 394 7455 7503
intro 7504
+ 17 51
+ 7506 1
+ 5 51
= 7507 7508
imp 7509 89
all 7510
imp 7511 89
= 7131 18
imp 7513 89
all 7514
imp 7515 89
imp 7516 3268
all 7517
spec 176 5 974
spec 7518 1 7519
spec 174 51 7520
= 179 7508
imp 7522 89
all 7523
imp 7524 89
= 7507 178
imp 7526 89
all 7527
imp 7528 89
+ 122 51
+ 7530 1
= 7531 272
imp 7532 89
all 7533
imp 7534 89
= 7531 5
imp 7536 89
all 7537
imp 7538 89
imp 4206 7539
imp 7535 7540
+ 1 51
+ 137 51
+ 7543 1
= 7544 17
imp 7545 89
all 7546
imp 7547 89
= 7544 5
imp 7549 89
all 7550
imp 7551 89
imp 118 7552
imp 7548 7553
all 7554
spec 135 7508 974
spec 7555 6 7556
spec 7541 7542 7557
= 7508 6
= 7506 1
imp 7560 7539
spec 120 7508 974
spec 7561 6 7562
+ 51 5
= 1 178
= 178 1
spec 4730 51 4731
= 1 7506
s 6201
s 2733
= 7570 203
refl 7569
law 7572
subst 7571 6201 5 6203 7573
addS 5 0
law 7575
subst 7560 7569 6 7574 7576
refl 7508
law 7578
subst 7568 7508 6 7577 7579
subst 7566 7508 7564 7567 7580
refl 6
law 7582
subst 7565 6 7564 7581 7583
subst 7560 7564 6 7584 7567
mp 7559 7563 7585
mp 7529 7558 7586
= 7 7508
imp 7588 89
all 7589
imp 7590 89
imp 196 4206
imp 5140 7592
= 568 17
imp 7594 89
all 7595
imp 7596 89
imp 118 5082
imp 7597 7598
all 7599
spec 135 6 974
spec 7600 203 7601
spec 7593 7542 7602
mp 183 7603 974
= 203 7542
= 6 1
imp 7606 196
spec 120 203 974
spec 7607 7542 7608
= 1 7508
spec 15 1 974
spec 14 51 7611
refl 7542
law 7613
subst 7610 7542 260 7612 7614
= 7508 1
+ 1 0
s 7617
= 7569 203
add0 1
law 7620
refl 7618
law 7622
subst 7619 7617 1 7621 7623
addS 1 0
law 7625
subst 7616 7618 203 7624 7626
subst 7610 7542 203 7627 7614
subst 7606 7542 260 7612 7628
subst 7606 260 7542 7615 7629
mp 7605 7609 7630
mp 7591 7604 7631
mp 7525 7587 7632
mp 7512 7521 7633
intro 7634
gen 7635
gen 7636
mp 364 7505 7637
intro 7638
imp 328 89
all 7640
imp 7641 89
imp 4652 89
all 7643
imp 7644 89
spec 7643 1 974
imp 541 4652
imp 608 4683
all 7648
imp 4778 4709
all 7650
all 7651
spec 332 122 974
spec 7652 17 7653
spec 7649 5 7654
spec 7647 1 7655
mp 299 7656 974
mp 328 7646 7657
intro 7658
mp 7645 974 7659
intro 7660
gen 7661
mp 301 974 7662
intro 7663
dne 7664
mp 7642 974 7665
intro 7666
gen 7667
mp 304 5728 7668
intro 7669
dne 7670
mp 359 974 7671
intro 7672
= 5 5
imp 201 7674
+ 59 17
= 7676 17
imp 7677 89
all 7678
imp 7679 89
imp 7680 89
imp 196 7681
imp 7682 89
imp 264 7683
imp 7684 89
imp 7675 7685
imp 7686 89
spec 357 5 974
intro 2744
mp 7675 974 7689
mp 7684 7690 5792
intro 7691
mp 7687 7688 7692
intro 7693
mp 359 974 7694
intro 7695
mp 202 7673 7696
intro 7697
dne 7698
gen 7699
gen 7700
mp 361 7639 7701
intro 7702
mp 311 974 5826
mp 294 974 5820
spec 319 5 974
mp 298 974 4793
intro 7707
dne 7708
mp 296 7706 7709
intro 7710
mp 321 7705 7711
intro 7712
intro 7713
mp 325 7704 7714
intro 7715
intro 7716
gen 7717
gen 7718
gen 7719
gen 7720
mp 333 7703 7721
intro 7722
spec 265 1 974
mp 264 7724 974
imp 4558 89
all 7726
imp 7727 89
imp 4571 89
all 7729
imp 7730 89
subst 335 5 203 974 2744
= 7 178
imp 7733 89
all 7734
imp 7735 89
+ 5156 5
= 7737 137
imp 7738 89
all 7739
imp 7740 89
imp 7741 89
imp 7736 7742
imp 7743 89
imp 7744 89
all 7745
spec 289 1 974
spec 288 17 7747
+ 5168 1
= 7749 433
imp 7750 89
imp 4190 7751
imp 7752 89
imp 7753 89
all 7754
imp 7755 89
imp 7756 89
all 7757
imp 7758 89
= 7 569
imp 7760 89
all 7761
imp 7762 89
+ 574 1
= 7764 725
imp 7765 89
imp 7763 7766
imp 7767 89
imp 7768 89
all 7769
imp 7770 89
imp 7771 89
all 7772
imp 7773 89
spec 7772 1 974
= 179 272
imp 7776 89
all 7777
imp 7778 89
imp 7779 7739
imp 7780 89
spec 7754 5 974
mp 7779 974 974
mp 7738 7783 974
intro 7784
mp 7781 7782 7785
intro 7786
mp 7756 7775 7787
intro 7788
mp 7774 974 7789
intro 7790
gen 7791
mp 7740 974 7792
intro 7793
dne 7794
intro 7795
mp 7741 974 974
intro 7797
intro 7798
mp 7743 974 7799
intro 7800
dne 7801
mp 7741 7796 7802
intro 7803
mp 7736 974 974
intro 7805
intro 7806
mp 7743 974 7807
intro 7808
dne 7809
mp 7736 7804 7810
intro 7811
mp 7744 7812 974
mp 7759 974 7813
intro 7814
gen 7815
mp 7746 7748 7816
intro 7817
dne 7818
subst 7731 203 5 7732 7819
mp 7728 974 7820
intro 7821
gen 7822
mp 206 7725 7823
intro 7824
dne 7825
intro 7826
gen 7827
gen 7828
mp 308 7723 7829
intro 7830
= 278 178
imp 7832 89
all 7833
imp 7834 89
imp 7835 89
imp 276 7836
imp 7837 89
imp 7838 89
all 7839
imp 7840 89
imp 288 7841
all 7842
= 7737 0
imp 7844 89
all 7845
imp 7846 89
imp 7847 89
imp 7736 7848
imp 7849 89
imp 7850 89
all 7851
imp 7852 89
ind 288
+ 58 0
= 7855 0
imp 7856 89
all 7857
imp 7858 89
imp 7859 89
imp 270 7860
imp 7861 89
spec 7851 0 974
spec 270 1 974
mp 270 974 7864
* 203 0
+ 7866 0
= 7867 0
spec 7857 0 974
* 6 0
+ 7870 0
= 7871 1
mul0 203
law 7873
add0 7866
law 7875
subst 7872 7866 0 7874 7876
mp 7868 7869 7877
intro 7878
mp 7859 7865 7879
intro 7880
mp 7862 7863 7881
intro 7882
mp 7853 7854 7883
+ 577 5
= 7885 272
imp 7886 89
all 7887
imp 7888 89
imp 7889 89
imp 4190 7890
imp 7891 89
imp 7892 89
all 7893
imp 7894 89
mp 282 974 974
intro 7896
intro 7897
mp 284 974 7898
intro 7899
dne 7900
* 569 1
+ 7902 5
= 7903 567
imp 7904 89
all 7905
imp 7906 89
imp 7907 89
imp 7763 7908
imp 7909 89
imp 7910 89
all 7911
imp 7912 89
= 6 272
imp 7914 89
s 178
+ 7916 1
= 7917 567
imp 7918 89
all 7919
imp 7920 89
+ 577 178
= 7922 272
imp 7923 89
all 7924
imp 7925 89
imp 7926 89
imp 7921 7927
imp 7928 89
spec 7911 6 974
= 179 567
imp 7931 89
all 7932
imp 7933 89
imp 7566 89
s 272
+ 7936 1
= 7937 5
imp 7938 89
all 7939
imp 7940 89
imp 7935 7941
imp 4206 7942
spec 220 6 974
spec 7943 272 7944
mp 7934 7945 974
mp 7915 7946 974
mp 7921 974 7947
+ 277 6
= 7949 178
spec 7924 1 974
+ 574 178
= 7952 1
s 278
+ 574 17
s 7955
= 7956 203
refl 7954
law 7958
subst 7957 278 17 974 7959
addS 277 5
law 7961
subst 7953 7954 178 7960 7962
mp 7950 7951 7963
intro 7964
mp 7926 7948 7965
intro 7966
mp 7929 7930 7967
intro 7968
mp 7913 974 7969
intro 7970
+ 577 0
= 7972 272
imp 7973 89
all 7974
imp 7975 89
imp 7976 89
imp 5078 7977
imp 7978 89
spec 7911 0 974
spec 270 122 974
mp 5078 974 7981
* 272 203
+ 7983 0
= 7984 178
spec 7974 203 974
+ 5585 0
= 7987 1
+ 277 272
= 5428 1
+ 64 1
+ 64 178
= 7991 7992
= 1 567
subst 7565 6 272 974 7583
refl 272
law 7996
subst 7994 272 6 7995 7997
+ 58 6
refl 7999
law 8000
subst 7993 6 272 7998 8001
subst 7990 7949 178 7963 8002
mulS 272 1
law 8004
add0 7983
law 8006
subst 7988 7983 7989 8005 8007
subst 7988 7989 178 8003 8008
mp 7985 7986 8009
intro 8010
mp 7976 7982 8011
intro 8012
mp 7979 7980 8013
intro 8014
mp 7913 974 8015
intro 8016
mp 7915 7971 8017
intro 8018
dne 8019
mp 7913 974 8020
intro 8021
gen 8022
mp 281 7901 8023
intro 8024
dne 8025
intro 8026
mp 276 974 974
intro 8028
intro 8029
mp 284 974 8030
intro 8031
dne 8032
mp 276 8027 8033
mp 7895 974 8034
intro 8035
gen 8036
mp 287 974 8037
intro 8038
dne 8039
intro 8040
gen 8041
mp 7843 7884 8042
gen 8043
mp 290 7831 8044
intro 8045
gen 5816
mp 271 8046 8047
intro 8048
spec 208 1 974
mp 202 8050 5790
intro 8051
gen 8052
mp 266 8049 8053
intro 8054
mp 102 974 2661
spec 92 1 974
mp 92 974 8057
intro 974
intro 8059
gen 8060
mp 252 8058 8061
intro 8062
mp 255 8056 8063
intro 8064
gen 8065
mp 259 8055 8066
intro 8067
spec 224 1 974
spec 223 0 8069
mp 243 8070 974
mp 112 8071 2881
intro 8072
gen 8073
mp 245 8068 8074
intro 8075
imp 127 89
= 231 230
= 123 137
imp 8079 89
all 8080
imp 8081 89
= 230 3822
imp 8083 4255
imp 8082 8084
= 3822 231
imp 8086 609
imp 3268 8087
all 8088
spec 236 5 974
spec 8089 17 8090
spec 8085 1 8091
imp 3184 89
imp 8093 4173
spec 216 17 974
spec 8094 5 8095
mp 8077 8096 974
mp 687 8092 8097
* 122 6
= 1 8099
refl 230
law 8101
subst 8100 230 231 974 8102
mp 8078 8098 8103
subst 335 5 17 8104 2744
mp 37 974 8105
intro 8106
= 3822 230
= 122 17
imp 8108 8109
imp 142 8110
* 137 203
= 8112 231
imp 8113 4886
imp 3191 8114
all 8115
spec 236 17 974
spec 8116 5 8117
spec 8111 1 8118
mp 127 8119 974
mp 232 8120 974
mp 37 974 8121
intro 8122
mp 8077 8107 8123
intro 8124
dne 8125
intro 8126
gen 8127
gen 8128
gen 8129
mp 240 8076 8130
intro 8131
* 1 6
= 8133 0
= 137 138
+ 137 0
= 1 8136
refl 4601
law 8138
subst 8137 4601 122 4603 8139
subst 8135 0 1 3129 8140
subst 7233 123 17 974 8141
intro 8142
= 7991 0
+ 3503 1
= 8145 0
imp 8146 201
spec 228 64 974
spec 8147 1 8148
+ 3503 5
= 8150 1
* 5 178
= 1 8152
mulS 1 5
law 8154
refl 8133
law 8156
subst 8153 8133 7991 8155 8157
subst 8151 8133 0 974 8158
mp 8144 8149 8159
mp 201 8143 8160
intro 8161
+ 8099 8133
+ 8099 0
= 8163 8164
+ 1 8152
= 8166 7617
= 8152 0
imp 8167 8168
* 17 272
+ 1 8170
= 8171 13
= 8170 5
imp 8172 8173
all 8174
spec 46 8133 974
spec 8175 0 8176
spec 8169 8099 8177
* 137 178
+ 8179 8152
= 8180 1
* 123 6
* 7005 178
= 8183 1
* 17 6
* 122 178
= 8186 1
+ 8179 0
= 1 8188
add0 8099
law 8190
refl 8164
law 8192
subst 8189 8164 8099 8191 8193
= 1 8179
refl 8099
law 8196
subst 8195 8099 8185 974 8197
subst 8187 8099 8164 8194 8198
* 1 178
= 8183 8200
refl 8182
law 8202
subst 8201 123 17 974 8203
subst 8184 8185 8164 8199 8204
+ 1561 122
+ 64 8206
+ 1 8207
= 1 8183
* 6673 7564
+ 5 137
+ 51 17
* 8211 8212
= 8213 1
+ 1 64
+ 8215 8206
+ 5 3503
+ 8217 1
+ 5 8145
= 8218 8219
spec 23 1 974
spec 22 64 8221
spec 8220 8206 8222
* 1 7564
* 122 7564
+ 8224 8225
* 5 8212
* 137 8212
+ 8227 8228
= 8229 1
+ 8215 8225
+ 8217 8228
= 8232 8218
= 8228 1
+ 122 1561
spec 6283 1561 6284
+ 3020 158
+ 2980 156
= 8238 1
+ 122 158
+ 137 156
= 8241 138
refl 8240
law 8243
subst 8242 158 1561 1566 8244
+ 1 156
= 8238 8246
refl 8237
law 8248
subst 8247 3020 122 3022 8249
subst 8239 8240 8235 8245 8250
* 137 260
+ 2980 469
= 8252 8253
* 433 8
+ 434 436
= 8255 8256
all 8257
spec 74 122 974
spec 8258 51 8259
spec 8254 5 8260
subst 8234 8237 8235 8251 8261
subst 8234 8235 8206 8236 8262
refl 8231
law 8264
subst 8233 8225 8206 8263 8265
+ 1 8228
= 8229 8267
= 8227 1
+ 52 64
+ 3272 3503
+ 1 3503
= 8271 8272
spec 53 1 974
refl 8270
law 8275
subst 8273 52 1 8274 8276
* 5 260
+ 3272 59
= 8278 8279
spec 74 1 974
spec 73 51 8281
spec 8280 5 8282
subst 8269 8270 8215 8277 8283
refl 8226
law 8285
subst 8268 8224 8215 8284 8286
subst 8230 8231 8216 8266 8287
* 8211 1
+ 59 469
= 8289 8290
spec 80 1 974
spec 79 122 8292
spec 8291 7564 8293
subst 8214 8226 8216 8288 8294
subst 8214 8216 8208 8223 8295
* 6673 6
* 8211 178
= 8298 8289
refl 8297
law 8300
subst 8299 6 7564 7581 8301
spec 6283 1 6284
subst 8201 123 6673 8303 8203
subst 8184 8297 8210 8302 8304
subst 8184 8210 8208 8296 8305
subst 8209 8182 8208 8306 8203
+ 8206 8215
+ 744 137
+ 8309 8217
= 8310 1
+ 64 122
+ 1 8312
+ 1561 8313
+ 3503 137
+ 5 8315
+ 744 8316
= 8317 1
+ 1561 8312
+ 1 8319
+ 744 8315
+ 5 8321
= 8322 8
+ 744 8145
+ 744 1
+ 3503 8325
= 8324 8326
+ 3565 8
+ 3565 1
+ 5 8329
= 8328 8330
all 8331
spec 34 1561 974
spec 8332 64 8333
spec 8327 122 8334
refl 8320
law 8336
subst 8323 8319 8207 8335 8337
+ 744 8
+ 5 8325
= 8339 8340
spec 8332 1 8333
spec 8341 8312 8342
subst 8318 8320 8208 8338 8343
+ 122 8215
+ 1561 8345
+ 137 8217
+ 744 8347
= 8348 8325
= 8347 1
+ 122 64
+ 1 8351
+ 137 3503
+ 5 8353
= 8354 8
spec 6283 64 6284
refl 8352
law 8357
subst 8355 8351 8312 8356 8358
+ 137 8
+ 5 138
= 8360 8361
+ 433 8
+ 5 3187
= 8363 8364
all 8365
spec 34 122 974
spec 8366 1 8367
spec 8362 64 8368
subst 8350 8352 8313 8359 8369
refl 8346
law 8371
subst 8349 8345 8313 8370 8372
+ 8309 1
+ 744 138
= 8374 8375
+ 3565 5
+ 8377 1
= 8378 8328
all 8379
spec 23 1561 974
spec 8380 122 8381
spec 8376 8215 8382
subst 8311 8346 8314 8373 8383
subst 8311 8314 8208 8344 8384
+ 8206 8133
+ 8309 8152
= 8387 8374
= 8152 1
= 8152 59
subst 8390 6 7564 7581 8157
subst 8389 8224 8215 8284 8391
refl 8386
law 8393
subst 8388 8133 8215 8392 8394
= 8180 8166
= 8179 1
= 8179 469
subst 8398 6 7564 7581 8197
subst 8397 8225 8206 8263 8399
refl 8163
law 8401
subst 8396 8099 8206 8400 8402
subst 8181 8386 8308 8395 8403
subst 8181 8308 8208 8385 8404
subst 8181 8208 8182 8307 8405
subst 8181 8182 8164 8205 8406
mp 8165 8178 8407
mp 8134 8162 8408
mp 8109 974 8409
intro 8410
gen 8411
mp 126 974 8412
intro 8413
dne 8414
intro 8415
intro 8416
gen 8417
gen 8418
gen 8419
mp 237 8132 8420
intro 8421
+ 5 203
= 8423 0
= 203 0
imp 8424 8425
imp 227 8426
all 8427
= 7617 0
imp 8429 5769
ind 227
mp 8430 8431 5785
= 9 0
nz 8
law 8434
s 18
= 8436 1
+ 17 6
= 1 8438
addS 5 1
law 8440
refl 8423
law 8442
subst 8439 8423 9 8441 8443
subst 8437 8423 0 974 8444
mp 8433 8435 8445
intro 8446
dne 8447
intro 8448
intro 8449
gen 8450
mp 8428 8432 8451
gen 8452
mp 229 8422 8453
intro 8454
= 179 17
imp 8456 89
all 8457
imp 8458 89
spec 191 5 974
spec 7600 1 7601
spec 4208 5 8461
imp 611 4206
imp 131 8463
spec 220 5 974
spec 8464 1 8465
mp 118 8466 974
mp 197 8467 974
mp 196 8462 8468
mp 214 8469 974
mp 8459 8460 8470
intro 8471
dne 8472
intro 8473
intro 8474
gen 8475
gen 8476
mp 225 8455 8477
intro 8478
mp 202 8050 974
= 568 122
imp 8481 89
all 8482
imp 8483 89
spec 8482 1 974
+ 567 5
= 8486 1
= 1 143
refl 145
law 8489
subst 8488 145 17 974 8490
subst 310 17 145 8491 2762
= 8486 138
+ 51 6673
+ 122 203
+ 137 6
= 1 8496
= 8496 1
+ 122 260
+ 137 7564
= 8500 1
+ 51 123
+ 51 7005
= 8503 260
refl 8502
law 8505
subst 8504 123 6673 8303 8506
+ 137 260
+ 51 138
= 8508 8509
spec 8366 51 8367
spec 8510 1 8511
subst 8501 8502 8494 8507 8512
= 8496 138
refl 8495
law 8515
subst 8514 203 260 7629 8516
subst 8498 8499 8494 8513 8517
subst 8497 8495 8494 8518 8516
+ 51 122
+ 8520 1
+ 51 137
+ 8522 5
= 8523 1
+ 8522 1
= 8525 8509
+ 7564 1
+ 51 8
= 8527 8528
all 8529
spec 23 51 974
spec 8530 122 8531
spec 8526 1 8532
subst 8524 8502 8494 8507 8533
= 8486 13
= 567 1
spec 6283 51 6284
= 1 7543
= 7543 1
s 4601
s 8136
= 8541 203
refl 8540
law 8543
subst 8542 4601 122 4603 8544
addS 122 0
law 8546
subst 8539 8540 272 8545 8547
refl 7530
law 8549
subst 8538 7530 272 8548 8550
subst 8536 7530 8520 8537 8551
refl 589
law 8553
subst 8535 272 8520 8552 8554
subst 8487 8521 8494 8534 8555
subst 8487 8494 8495 8519 8556
subst 8493 203 5 7732 8557
subst 8487 145 17 8492 8558
mp 4199 8485 8559
intro 8560
mp 8484 974 8561
intro 8562
gen 8563
mp 206 8480 8564
intro 8565
dne 8566
mp 4202 974 8567
intro 8568
= 122 123
= 1 4601
refl 2733
law 8572
subst 8571 2733 17 2735 8573
subst 8570 0 1 3129 8574
subst 4860 25 5 974 8575
mp 37 974 8576
intro 8577
dne 8578
mp 4202 974 8579
intro 8580
mp 202 8569 8581
intro 8582
dne 8583
mp 4202 974 8584
intro 8585
gen 8586
mp 117 974 8587
intro 8588
dne 8589
intro 8590
intro 8591
gen 8592
gen 8593
mp 221 8479 8594
intro 8595
imp 196 89
= 8 178
imp 8598 89
all 8599
imp 8600 89
imp 8597 8601
all 8602
imp 216 8603
all 8604
imp 112 89
imp 8606 243
all 8607
ind 216
mp 112 974 2881
intro 8610
dne 8611
intro 8612
gen 8613
mp 8608 8609 8614
= 8 567
imp 8616 89
all 8617
imp 8618 89
spec 185 1 974
spec 184 17 8620
spec 8094 1 974
imp 3184 5106
spec 185 17 974
spec 8623 1 8624
mp 131 8625 974
subst 5082 203 5 7732 8626
mp 4202 974 8627
intro 8628
mp 5698 8622 8629
mp 3089 8621 8630
subst 8619 203 5 7732 8631
mp 4102 974 8632
intro 8633
gen 8634
mp 206 8480 8635
intro 8636
dne 8637
mp 8601 974 8638
intro 8639
= 8 272
imp 8641 89
all 8642
imp 8643 89
spec 112 6 974
subst 8644 0 1 3129 8645
mp 8601 974 8646
intro 8647
mp 202 8640 8648
intro 8649
dne 8650
intro 8651
gen 8652
intro 8653
gen 8654
mp 8605 8615 8655
mp 217 8596 8656
intro 8657
imp 8425 89
= 6 203
imp 8660 89
all 8661
imp 8662 89
imp 8659 8663
imp 208 8664
all 8665
imp 5769 89
= 0 203
imp 8668 89
all 8669
imp 8670 89
imp 8667 8671
ind 208
mp 5769 974 2874
intro 8674
dne 8675
intro 8676
mp 8672 8673 8677
= 203 203
spec 8661 1 974
refl 203
law 8681
mp 8679 8680 8682
intro 8683
intro 8684
intro 8685
gen 8686
mp 8666 8678 8687
mp 209 8658 8688
intro 8689
mp 196 8462 974
spec 120 1 974
spec 119 5 8692
subst 335 5 1 974 2744
mp 3108 8693 8694
mp 214 8691 8695
mp 8459 8460 8696
intro 8697
intro 8698
gen 8699
gen 8700
mp 200 8690 8701
intro 8702
nz 1
law 8704
= 8423 6201
+ 1 6
= 8707 7617
= 6 0
imp 8708 8709
+ 1 178
= 8711 13
= 178 5
imp 8712 8713
all 8714
spec 46 203 974
spec 8715 0 8716
spec 8710 5 8717
= 8438 1
+ 178 5
= 8720 1
= 1 2733
refl 6201
law 8723
subst 8722 6201 5 6203 8724
subst 8721 5 6201 8725 974
+ 51 13
= 1 8720
+ 8212 5
= 8729 1
+ 51 18
= 8731 260
refl 8528
law 8733
subst 8732 8 13 7101 8734
+ 8212 1
+ 51 25
= 8736 8737
spec 8530 5 8531
spec 8738 1 8739
subst 8730 8528 8727 8735 8740
= 8720 13
refl 7
law 8743
subst 8742 6 7564 7581 8744
subst 8721 8527 8727 8741 8745
subst 8728 7 8727 8746 8744
+ 5 260
+ 17 7564
= 8749 1
+ 17 260
= 8751 8737
+ 122 8
+ 5 123
= 8753 8754
all 8755
spec 34 5 974
spec 8756 51 8757
spec 8752 1 8758
subst 8750 8528 8727 8735 8759
= 8438 25
subst 8761 203 260 7629 8443
subst 8719 8748 8727 8760 8762
subst 8719 8727 7 8747 8763
subst 8719 7 6201 8726 8764
mp 8706 8718 8765
mp 8425 8705 8766
mp 89 974 8767
intro 8768
gen 8769
mp 189 974 8770
intro 8771
dne 8772
intro 8773
gen 8774
mp 192 8703 8775
intro 8776
spec 5138 1 974
+ 272 5
= 8779 203
= 1 145
refl 25
law 8782
subst 8781 25 5 974 8783
subst 335 5 25 8784 2744
= 8779 1
+ 51 42
s 25
s 145
= 1 8789
= 8789 1
+ 42 51
+ 6641 51
= 8793 1
+ 1 8212
= 8748 8528
spec 34 1 974
spec 33 51 8797
spec 8796 17 8798
+ 1 7506
+ 5 7530
= 8801 8
spec 6674 51 6675
refl 8800
law 8804
subst 8802 7506 8212 8803 8805
+ 6641 1
= 8807 8754
spec 22 17 8221
spec 8808 51 8809
subst 8794 8800 8795 8806 8810
subst 8794 8795 8787 8799 8811
s 42
= 1 8793
+ 42 0
s 8815
+ 6641 0
s 8817
= 8818 203
add0 42
law 8820
refl 8816
law 8822
subst 8819 8815 42 8821 8823
addS 42 0
law 8825
subst 8794 8816 8813 8824 8826
refl 8792
law 8828
subst 8814 8792 8813 8827 8829
= 8789 203
refl 8788
law 8832
subst 8831 25 42 6676 8833
subst 8791 8813 8792 8830 8834
subst 8791 8792 8787 8812 8835
subst 8790 8788 8787 8836 8833
+ 8520 5
= 8838 1
+ 51 145
= 8840 260
refl 8737
law 8842
subst 8841 25 42 6676 8843
= 8521 8502
spec 8530 17 8531
spec 8845 1 8846
subst 8839 8737 8787 8844 8847
= 8779 13
= 272 1
= 1 7530
= 7530 1
= 8540 203
refl 7570
law 8854
subst 8853 2733 17 2735 8855
addS 17 0
law 8857
subst 8852 7570 178 8856 8858
refl 7506
law 8860
subst 8851 7506 178 8859 8861
subst 8850 7506 8212 8803 8862
refl 179
law 8864
subst 8849 178 8212 8863 8865
subst 8786 8736 8787 8848 8866
subst 8786 8787 8788 8837 8867
subst 8780 25 5 8785 8868
mp 180 8778 8869
intro 8870
mp 5140 974 8871
intro 8872
gen 8873
mp 117 974 8874
intro 8875
dne 8876
intro 8877
gen 8878
gen 8879
mp 186 8777 8880
intro 8881
spec 140 1 974
+ 123 5
= 8884 18
= 7131 123
= 7005 122
imp 8886 8887
+ 2577 1
= 8889 8
= 2577 5
imp 8890 8891
all 8892
spec 40 123 974
spec 8893 17 8894
spec 8888 5 8895
+ 7005 17
= 8897 1
+ 1 6641
+ 143 5
= 1 8900
= 8900 1
+ 6924 5
= 8903 1
+ 5 6673
spec 8756 1 8757
spec 32 122 8906
+ 17 7005
= 8908 25
refl 8754
law 8910
subst 8909 123 6673 8303 8911
+ 6924 1
+ 17 138
= 8913 8914
= 169 8753
all 8916
spec 23 5 974
spec 8917 122 8918
spec 8915 1 8919
subst 8904 8754 8905 8912 8920
subst 8904 8905 8899 8907 8921
= 8900 13
refl 169
law 8924
subst 8923 145 6641 6949 8925
subst 8902 8807 8899 8922 8926
subst 8901 169 8899 8927 8925
+ 6673 5
+ 8211 17
= 8930 1
+ 1 145
+ 5 143
= 8933 8
refl 8932
law 8935
subst 8934 145 6641 6949 8936
+ 8211 1
= 8938 8361
spec 22 122 8221
spec 8939 5 8940
subst 8931 8932 8899 8937 8941
= 8897 42
refl 8884
law 8944
subst 8943 123 6673 8303 8945
subst 8898 8929 8899 8942 8946
subst 8898 8899 169 8928 8947
subst 8898 169 18 974 8948
mp 8885 8896 8949
mp 124 8883 8950
intro 8951
mp 142 974 8952
intro 8953
gen 8954
mp 172 974 8955
intro 8956
dne 8957
intro 8958
gen 8959
gen 8960
gen 8961
mp 177 8882 8962
intro 8963
+ 3826 1
= 8965 156
imp 8966 89
all 8967
imp 8968 89
* 725 137
+ 8970 1
= 8971 3826
imp 8972 89
all 8973
imp 8974 89
+ 1561 469
+ 3826 8976
= 8977 156
spec 8973 8976 974
+ 744 64
+ 8970 8980
= 8981 1654
+ 725 17
= 1 8983
refl 7141
law 8985
subst 8984 7141 137 974 8986
subst 4671 137 7141 8987 5266
* 8983 5
+ 744 8989
+ 8970 8990
* 8983 1
= 8991 8992
= 1 7005
refl 123
law 8995
subst 8994 123 17 974 8996
subst 310 17 123 8997 2762
= 8991 1
+ 1561 3565
+ 3842 9000
+ 64 9001
* 7141 123
* 8983 7005
= 1 9004
= 9004 1
+ 5 433
* 9007 6673
+ 17 725
* 9009 8211
= 9010 1
+ 64 1561
+ 3842 3565
+ 9012 9013
+ 3503 744
+ 6396 3575
+ 9015 9016
= 9017 1
+ 1561 9013
+ 64 9019
+ 744 9016
+ 3503 9021
= 9022 8145
+ 6396 1
+ 744 9024
+ 6396 8325
= 9025 9026
spec 8332 3842 8333
spec 9027 3565 9028
refl 9020
law 9030
subst 9023 9019 9001 9029 9031
+ 9015 1
= 9033 8326
+ 749 5
+ 9035 1
+ 749 8
= 9036 9037
all 9038
spec 23 64 974
spec 9039 1561 9040
spec 9034 9013 9041
subst 9018 9020 9002 9032 9042
* 5 6673
* 433 6673
+ 9044 9045
* 17 8211
* 725 8211
+ 9047 9048
= 9049 1
+ 9012 9045
+ 9015 9048
= 9052 9033
= 9048 1
+ 436 3826
+ 1738 8970
= 9056 1
+ 3842 3826
+ 6396 8970
= 9059 9024
spec 1635 122 1636
refl 9058
law 9062
subst 9060 3826 3565 9061 9063
+ 1 8970
= 9056 9065
spec 1635 1 1636
refl 9055
law 9068
subst 9066 436 3842 9067 9069
subst 9057 9058 9013 9064 9070
spec 7408 1 7409
spec 2820 122 9072
subst 9054 9055 9013 9071 9073
refl 9051
law 9075
subst 9053 9045 9013 9074 9076
+ 1 9048
= 9049 9078
= 9047 1
+ 59 1561
+ 69 744
+ 1 744
= 9082 9083
= 70 1517
spec 66 5 974
spec 9085 1 9086
refl 9081
law 9088
subst 9084 59 64 9087 9089
spec 1537 1 1538
spec 72 122 9091
subst 9080 9081 9012 9090 9092
refl 9046
law 9094
subst 9079 9044 9012 9093 9095
subst 9050 9051 9014 9077 9096
* 9009 1
+ 70 1094
= 9098 9099
* 145 1
+ 316 59
= 9101 9102
all 9103
spec 80 5 974
spec 9104 433 9105
spec 9100 6673 9106
subst 9011 9046 9014 9097 9107
subst 9011 9014 9002 9043 9108
* 9007 123
* 9009 7005
= 9111 9098
refl 9110
law 9113
subst 9112 123 6673 8303 9114
* 1 7005
= 9004 9116
spec 6742 5 6743
refl 9003
law 9119
subst 9117 7141 9007 9118 9120
subst 9006 9110 9008 9115 9121
subst 9006 9008 9002 9109 9122
subst 9005 9003 9002 9123 9120
+ 3842 1561
+ 64 9125
+ 3565 9126
+ 6396 744
+ 3503 9128
+ 3575 9129
= 9130 1
+ 3565 9125
+ 64 9132
+ 3575 9128
+ 3503 9134
= 9135 8145
= 9134 1
+ 3565 1561
+ 3842 9138
+ 3575 744
+ 6396 9140
= 9141 9024
+ 3575 1
+ 1 3575
= 9143 9144
spec 15 3565 974
spec 9145 1561 9146
refl 9139
law 9148
subst 9142 9138 9000 9147 9149
+ 3575 9024
+ 6396 9143
= 9151 9152
+ 3683 8
+ 3683 1
+ 5 9155
= 9154 9156
all 9157
spec 34 3565 974
spec 9158 3842 9159
spec 9153 1561 9160
subst 9137 9139 9001 9150 9161
refl 9133
law 9163
subst 9136 9132 9001 9162 9164
+ 3575 8145
+ 3503 9143
= 9166 9167
spec 9158 64 9159
spec 9168 9125 9169
subst 9131 9133 9002 9165 9170
* 7141 1
+ 1561 9172
+ 3565 9173
+ 3575 8990
= 9175 9143
= 8990 1
+ 64 3842
+ 1561 9178
+ 3503 6396
+ 744 9180
= 9181 1
+ 1561 3842
+ 64 9183
+ 744 6396
+ 3503 9185
= 9186 8145
= 8325 9083
spec 15 1561 974
spec 9188 3842 9189
refl 9184
law 9191
subst 9187 9183 9125 9190 9192
spec 8327 3842 8334
subst 9182 9184 9126 9193 9194
= 8990 8325
= 8989 1
* 9007 1
* 9009 5
= 9199 1
+ 59 436
+ 69 1738
= 9202 1
+ 64 436
+ 3503 1738
= 9205 8145
refl 9204
law 9207
subst 9206 436 3842 9067 9208
= 9202 7379
refl 9201
law 9211
subst 9210 59 64 9087 9212
subst 9203 9204 9178 9209 9213
spec 9100 1 9106
subst 9200 9201 9178 9214 9215
= 8989 64
refl 9172
law 9218
subst 9217 7141 9007 9118 9219
subst 9197 9198 9178 9216 9220
refl 9173
law 9222
subst 9196 9172 9178 9221 9223
subst 9177 9179 9126 9195 9224
refl 9174
law 9226
subst 9176 9173 9126 9225 9227
+ 1 8990
= 8991 9229
+ 3826 9173
refl 9231
law 9232
subst 9230 3826 3565 9061 9233
subst 8999 9174 9127 9228 9234
subst 8999 9127 9002 9171 9235
subst 8999 9002 9003 9124 9236
subst 8993 123 17 8998 9237
subst 8982 7141 137 8988 9238
mp 8978 8979 9239
intro 9240
mp 8975 974 9241
intro 9242
gen 9243
mp 126 974 9244
intro 9245
dne 9246
mp 8969 974 9247
intro 9248
gen 9249
mp 141 974 9250
intro 9251
dne 9252
intro 9253
intro 9254
gen 9255
gen 9256
gen 9257
gen 9258
mp 168 8964 9259
intro 9260
+ 894 1
= 9262 143
imp 9263 89
all 9264
imp 9265 89
+ 892 1
= 9267 894
imp 9268 89
all 9269
imp 9270 89
+ 894 8
= 9272 143
spec 9269 8 974
+ 892 18
= 9275 6673
+ 8983 1
= 9275 9277
= 9275 1
+ 122 433
+ 5 9280
+ 1 9281
+ 7141 123
+ 8983 7005
= 1 9284
= 9284 1
+ 9007 6673
+ 9009 8211
= 9288 1
+ 1 9280
+ 5 9290
spec 32 9280 8906
+ 433 6673
+ 5 9293
+ 725 8211
+ 17 9295
= 9296 25
= 9295 1
+ 1 894
+ 5 892
= 9300 8
spec 6742 122 6743
refl 9299
law 9303
subst 9301 894 9280 9302 9304
+ 902 8
+ 5 1656
= 9306 9307
all 9308
spec 34 433 974
spec 9309 1 9310
spec 6632 122 9311
subst 9298 9299 9290 9305 9312
refl 9294
law 9314
subst 9297 9293 9290 9313 9315
+ 9009 1
+ 17 5123
= 9317 9318
spec 8917 433 8918
spec 9319 6673 9320
subst 9289 9294 9291 9316 9321
subst 9289 9291 9282 9292 9322
+ 9007 123
+ 9009 7005
= 9325 9317
refl 9324
law 9327
subst 9326 123 6673 8303 9328
+ 1 7005
= 9284 9330
refl 9283
law 9332
subst 9331 7141 9007 9118 9333
subst 9286 9324 9287 9329 9334
subst 9286 9287 9282 9323 9335
subst 9285 9283 9282 9336 9333
+ 9280 13
+ 137 725
+ 9339 7079
= 9340 1
+ 1 9007
+ 122 9342
+ 5 9009
+ 137 9344
= 9345 1
+ 122 9007
+ 1 9347
+ 137 9009
+ 5 9349
= 9350 8
+ 137 25
= 9352 8914
spec 8366 5 8367
spec 9353 433 9354
refl 9348
law 9356
subst 9351 9347 9281 9355 9357
spec 8362 9007 8368
subst 9346 9348 9282 9358 9359
+ 433 13
+ 122 9361
+ 725 7079
+ 137 9363
= 9364 138
= 9363 1
+ 1 7141
+ 5 8983
= 9368 8
refl 9367
law 9370
subst 9369 7141 9007 9118 9371
spec 6632 5 9311
subst 9366 9367 9342 9372 9373
refl 9362
law 9375
subst 9365 9361 9342 9374 9376
+ 9339 1
+ 137 5123
= 9378 9379
= 7142 8363
all 9381
spec 23 122 974
spec 9382 433 9383
spec 9380 13 9384
subst 9341 9362 9343 9377 9385
subst 9341 9343 9282 9360 9386
+ 9280 8
+ 9339 18
= 9389 9378
refl 9388
law 9391
subst 9390 8 13 7101 9392
+ 1 18
= 9275 9394
refl 9272
law 9396
subst 9395 894 9280 9302 9397
subst 9279 9388 9338 9393 9398
subst 9279 9338 9282 9387 9399
subst 9279 9282 9283 9337 9400
subst 9278 123 17 8998 9401
subst 9276 7141 137 8988 9402
mp 9273 9274 9403
intro 9404
mp 9271 974 9405
intro 9406
gen 9407
mp 126 974 9408
intro 9409
dne 9410
mp 9266 974 9411
intro 9412
gen 9413
mp 141 974 9414
intro 9415
dne 9416
intro 9417
intro 9418
gen 9419
gen 9420
gen 9421
gen 9422
mp 155 9261 9423
intro 9424
= 8360 17
spec 3313 8 974
+ 433 18
= 9428 1
= 9428 13
= 1 2577
refl 7005
law 9432
subst 9431 7005 122 974 9433
subst 3009 122 7005 9434 3011
+ 1 8211
+ 2577 5
= 1 9437
= 9437 1
+ 17 433
+ 9440 5
= 9441 1
+ 5 2359
spec 32 137 8906
+ 17 7141
= 9445 25
spec 6388 1 6389
refl 8361
law 9448
subst 9446 138 2359 9447 9449
+ 9440 1
+ 17 3187
= 9451 9452
spec 8917 137 8918
spec 9453 1 9454
subst 9442 8361 9443 9450 9455
subst 9442 9443 9436 9444 9456
= 9437 13
spec 6388 5 6389
refl 7131
law 9460
subst 9458 7005 8211 9459 9461
subst 9439 8938 9436 9457 9462
subst 9438 7131 9436 9463 9461
+ 137 13
+ 433 7079
= 9466 1
+ 5 2577
= 9468 8
refl 9330
law 9470
subst 9469 7005 8211 9459 9471
spec 6633 1 6634
spec 8365 5 9473
subst 9467 9330 9436 9472 9474
= 9428 3187
refl 8360
law 9477
subst 9476 8 13 7101 9478
subst 9429 9465 9436 9475 9479
subst 9429 9436 7131 9464 9480
subst 9430 7005 122 9435 9481
subst 9429 123 17 8998 9482
mp 9426 9427 9483
intro 9484
mp 3315 974 9485
intro 9486
gen 9487
mp 126 974 9488
intro 9489
dne 9490
mp 3268 974 9491
intro 9492
gen 9493
mp 126 974 9494
intro 9495
dne 9496
intro 9497
intro 9498
gen 9499
gen 9500
gen 9501
mp 136 9425 9502
intro 9503
= 6201 1
spec 116 0 974
= 2733 1
subst 9507 5 1 974 6203
mp 9505 9506 9508
intro 9509
intro 9510
gen 9511
gen 9512
mp 121 9504 9513
intro 9514
spec 110 1 974
mp 3 9516 4808
intro 9517
gen 9518
mp 113 9515 9519
intro 9520
= 7617 1
spec 105 0 974
mp 9522 9523 7621
intro 9524
gen 9525
mp 108 9521 9526
intro 9527
* 1 0
= 9529 0
spec 100 0 974
mul0 1
law 9532
mp 9530 9531 9533
intro 9534
gen 9535
mp 103 9528 9536
intro 9537
spec 95 1 974
spec 56 1 974
mp 56 9539 9540
intro 9541
gen 9542
mp 98 9538 9543
intro 9544
spec 90 51 974
mp 53 9546 8274
intro 9547
gen 9548
mp 93 9545 9549
intro 9550
* 69 203
* 17 231
= 9552 9553
imp 84 9554
all 9555
* 59 0
* 5 9529
= 9557 9558
ind 84
* 69 0
= 9561 1
= 3218 70
= 1 5771
refl 9529
law 9565
subst 9564 9529 0 9533 9566
refl 5771
law 9568
subst 9563 0 9529 9567 9569
= 1 3218
mul0 5
law 9572
subst 9571 5771 0 9573 9569
subst 2848 5771 9558 9570 9574
mul0 59
law 9576
subst 9562 0 9558 9575 9577
mp 9559 9560 9578
* 536 6
= 9580 1
+ 82 69
* 536 5
+ 9583 536
= 9584 1
+ 83 69
* 122 69
+ 9587 536
= 9588 1
+ 59 5
* 17 9590
+ 69 17
* 122 9592
= 9593 316
= 1 8185
mulS 5 1
law 9596
refl 231
law 9598
subst 9595 231 9590 9597 9599
refl 9591
law 9601
subst 9594 9590 231 9600 9602
= 1 9593
* 122 295
+ 9587 316
= 9605 9606
= 2797 2802
all 9608
spec 74 17 974
spec 9609 59 9610
spec 9607 5 9611
subst 9604 9591 9586 9612 9602
subst 9589 9591 9553 9603 9613
+ 1 536
= 9584 9615
refl 9582
law 9617
subst 9616 82 83 974 9618
subst 9585 9586 9553 9614 9619
mulS 69 1
law 9621
subst 9581 9582 9553 9620 9622
intro 9623
gen 9624
mp 9556 9579 9625
gen 9626
gen 9627
mp 87 9551 9628
intro 9629
* 876 5
= 9631 1
* 1 18
* 5 876
= 9634 1
+ 1517 64
+ 1561 3503
= 9637 1
+ 70 64
+ 158 3503
= 9640 3164
spec 66 1 974
spec 65 5 9642
refl 9639
law 9644
subst 9641 64 59 9643 9645
= 9637 8272
spec 65 17 9642
refl 9636
law 9649
subst 9647 1517 70 9648 9650
subst 9638 9639 77 9646 9651
* 5 123
+ 1561 59
= 9653 9654
spec 73 17 8281
spec 9655 5 9656
subst 9635 9636 77 9652 9657
* 876 1
* 1 876
= 9659 9660
spec 66 18 974
spec 9661 1 9662
subst 9632 9633 77 9658 9663
gen 9664
gen 9665
gen 9666
mp 81 9630 9667
intro 9668
* 17 8423
+ 69 230
= 9670 9671
imp 72 9672
all 9673
* 5 7617
+ 59 5771
= 9675 9676
ind 72
* 17 6201
= 9679 1
= 69 1
+ 59 0
+ 69 0
= 9683 295
refl 9682
law 9685
subst 9684 0 5771 9574 9686
= 1 9683
add0 59
law 9689
subst 9688 9682 59 9690 9686
subst 9681 9682 9676 9687 9691
= 9679 70
refl 9675
law 9694
subst 9693 7617 1 7621 9695
subst 9680 59 9676 9692 9696
mp 9677 9678 9697
* 122 8438
= 9699 1
* 17 9
* 122 8436
= 9702 1
+ 68 17
* 122 18
+ 9705 122
= 9706 1
+ 71 17
+ 536 158
+ 9709 122
= 9710 1
+ 70 17
+ 69 9712
+ 158 122
+ 536 9714
= 9715 537
mulS 17 1
law 9717
subst 8100 230 9712 9718 8102
refl 9713
law 9720
subst 9716 9712 230 9719 9721
+ 9709 1
+ 536 3164
= 9723 9724
+ 4867 1
+ 594 8
= 9726 9727
all 9728
spec 23 69 974
spec 9729 70 9730
spec 9725 17 9731
subst 9711 9713 9671 9722 9732
= 9706 6673
refl 9704
law 9735
subst 9734 68 71 974 9736
subst 9707 9708 9671 9733 9737
mulS 17 8
law 9739
subst 9703 9704 9671 9738 9740
= 9699 316
refl 9670
law 9743
subst 9742 8423 9 8441 9744
subst 9700 9701 9671 9741 9745
intro 9746
gen 9747
mp 9674 9698 9748
gen 9749
gen 9750
mp 75 9669 9751
intro 9752
* 203 5
= 231 9754
imp 65 9755
all 9756
= 9529 48
ind 65
= 5771 1
subst 3149 48 0 3147 3151
subst 9760 0 48 9761 9533
mp 9758 9759 9762
= 8185 1
= 9592 1
+ 64 5
* 6 17
= 1 9767
spec 62 1 974
spec 61 5 9769
refl 9754
law 9771
subst 9768 9754 9766 9770 9772
= 9592 42
refl 9590
law 9775
subst 9774 59 64 974 9776
subst 9765 9766 9754 9773 9777
subst 9764 9590 9754 9778 9597
intro 9779
gen 9780
mp 9757 9763 9781
gen 9782
mp 67 9753 9783
intro 9784
* 6 203
+ 231 203
= 9786 9787
imp 61 9788
all 9789
+ 9529 0
= 7866 9791
ind 61
= 7870 1
+ 5771 0
= 1 9795
add0 9529
law 9797
refl 9791
law 9799
subst 9796 9791 9529 9798 9800
subst 2848 9529 9791 9801 9567
subst 9794 0 9791 9802 7874
mp 9792 9793 9803
* 178 6
= 9805 1
+ 5153 178
= 9807 1
+ 60 6
+ 69 5
+ 9810 178
= 9811 1
+ 60 5
s 9813
+ 9810 17
s 9815
= 9816 1
+ 9590 1
s 9818
+ 9592 5
s 9820
= 9821 1
+ 9590 203
+ 9592 6
= 9824 8707
refl 9823
law 9826
subst 9825 9590 231 9600 9827
= 1 9824
addS 9590 1
law 9830
subst 9829 9823 9819 9831 9827
subst 9822 9823 9787 9828 9832
= 9816 203
+ 9810 1
+ 295 5
= 9835 9836
+ 4799 1
+ 537 5
= 9838 9839
all 9840
spec 29 59 974
spec 9841 1 9842
spec 9837 5 9843
refl 9814
law 9845
subst 9834 9813 9818 9844 9846
subst 9817 9819 9787 9833 9847
addS 60 5
law 9849
subst 9812 9814 9787 9848 9850
= 9807 8711
subst 9852 58 60 974 8001
subst 9808 9809 9787 9851 9853
mulS 6 1
law 9855
subst 9806 7999 9787 9854 9856
intro 9857
gen 9858
mp 9790 9804 9859
gen 9860
mp 63 9785 9861
intro 9862
* 51 203
= 9864 203
imp 56 9865
all 9866
* 51 0
= 9868 0
ind 56
mul0 51
law 9871
mp 9869 9870 9872
* 51 6
= 9874 1
+ 55 51
* 51 5
+ 9877 51
= 9878 1
+ 55 0
s 9880
+ 9877 0
s 9882
= 9883 1
s 55
s 9877
= 9886 203
refl 9885
law 9888
subst 9887 55 1 974 9889
= 9883 203
add0 55
law 9892
refl 9881
law 9894
subst 9891 9880 55 9893 9895
subst 9884 9885 203 9890 9896
addS 55 0
law 9898
subst 9879 9881 203 9897 9899
mulS 51 1
law 9901
subst 9875 9876 203 9900 9902
intro 9903
gen 9904
mp 9867 9873 9905
mp 57 9863 9906
intro 9907
= 3272 1
+ 9529 1
+ 5771 5
= 9911 1
= 9911 13
refl 9910
law 9914
subst 9913 9529 0 9533 9915
subst 9912 2 1 4808 9916
mulS 1 0
law 9918
subst 9909 9910 1 9917 9919
gen 9920
mp 54 9908 9921
intro 9922
* 0 203
= 9924 0
imp 49 9925
all 9926
* 0 0
= 9928 0
ind 49
mul0 0
law 9931
mp 9929 9930 9932
* 0 6
= 9934 1
+ 48 0
+ 3148 0
= 9937 1
add0 48
law 9939
subst 9938 48 0 974 9940
mulS 0 1
law 9942
subst 9935 9936 0 9941 9943
intro 9944
gen 9945
mp 9927 9933 9946
mp 50 9923 9947
intro 9948
= 123 25
imp 9950 8109
= 138 8
imp 9952 4886
all 9953
spec 40 17 974
spec 9954 5 9955
spec 9951 1 9956
= 145 1
= 6641 1
spec 14 5 7611
subst 9959 13 8 9960 974
subst 9958 42 8 9961 6676
mp 36 9957 9962
intro 9963
gen 9964
gen 9965
gen 9966
mp 47 9949 9967
intro 9968
+ 17 203
= 9970 8423
imp 9971 37
imp 38 9972
all 9973
= 6201 7617
imp 9975 114
ind 38
subst 9507 7617 1 7621 974
subst 610 6201 1 9978 8725
intro 9979
mp 9976 9977 9980
= 8788 9
inj 25 8
law 9983
+ 122 6
= 9985 1
subst 9986 8423 9 8441 974
= 1 9985
addS 17 1
law 9989
refl 9970
law 9991
subst 9988 9970 8788 9990 9992
subst 8791 9970 9 9987 9993
mp 9982 9984 9994
mp 36 974 9995
intro 9996
intro 9997
gen 9998
mp 9974 9981 9999
gen 10000
gen 10001
mp 41 9969 10002
intro 10003
+ 122 18
= 10005 1
+ 876 5
= 10007 1
+ 7079 1
+ 7190 1
+ 17 123
= 10010 10011
spec 8917 17 8918
spec 10012 1 10013
= 10007 13
spec 6674 5 6675
refl 19
law 10017
subst 10015 18 7079 10016 10018
subst 10008 10009 31 10014 10019
= 1 10007
+ 876 1
+ 122 25
= 10022 10023
= 7131 8360
all 10025
spec 23 17 974
spec 10026 5 10027
spec 10024 1 10028
subst 10021 19 20 10029 10018
subst 10006 19 31 10020 10030
gen 10031
gen 10032
gen 10033
mp 35 10004 10034
intro 10035
+ 17 13
+ 145 17
= 1 10038
spec 10026 1 10027
spec 8916 5 10040
refl 26
law 10042
subst 10039 26 10037 10041 10043
= 10005 123
refl 20
law 10046
subst 10045 8 13 7101 10047
subst 10006 10037 26 10044 10048
subst 10008 20 26 10049 10029
gen 10050
gen 10051
gen 10052
mp 30 10036 10053
intro 10054
+ 18 203
+ 17 8423
= 10056 10057
imp 21 10058
all 10059
+ 8 0
+ 5 7617
= 10061 10062
ind 21
+ 18 0
= 10065 1
= 18 25
= 1 6201
refl 7617
law 10069
subst 10068 7617 1 7621 10070
refl 8
law 10072
subst 10067 1 7617 10071 10073
add0 8
law 10075
subst 10066 8 10062 10074 10076
mp 10063 10064 10077
+ 876 6
= 10079 1
s 19
s 10007
= 10082 1
s 20
s 10005
= 10085 1
+ 17 9
+ 122 8436
= 10088 123
refl 10087
law 10090
subst 10089 9 8423 8444 10091
= 1 10088
addS 17 8
law 10094
subst 10093 10087 10084 10095 10091
subst 10086 10087 10057 10092 10096
= 10082 203
refl 10081
law 10099
subst 10098 19 20 974 10100
subst 10083 10084 10057 10097 10101
addS 18 1
law 10103
subst 10080 10081 10057 10102 10104
intro 10105
gen 10106
mp 10060 10078 10107
gen 10108
gen 10109
mp 24 10055 10110
intro 10111
+ 203 5
= 8423 10113
imp 14 10114
all 10115
= 7617 2
ind 14
= 1 2766
refl 2
law 10120
subst 10119 2 1 4808 10121
subst 9505 1 2 10122 7621
mp 10117 10118 10123
s 13
+ 6 17
= 1 10126
spec 11 1 974
spec 10 5 10128
refl 10113
law 10130
subst 10127 10113 10125 10129 10131
= 8436 203
refl 9
law 10134
subst 10133 8 13 974 10135
subst 8437 10125 10113 10132 10136
subst 8719 9 10113 10137 8441
intro 10138
gen 10139
mp 10116 10124 10140
gen 10141
mp 16 10112 10142
intro 10143
+ 6 203
s 8423
= 10145 10146
imp 10 10147
all 10148
+ 203 0
= 10150 7618
ind 10
+ 6 0
= 10153 1
subst 8660 1 7617 10071 8682
add0 203
law 10156
subst 10154 203 7618 10155 10157
mp 10151 10152 10158
+ 178 6
= 10160 1
s 7
s 8720
= 10163 1
s 9
s 8436
= 10166 203
refl 10165
law 10168
subst 10167 9 8423 8444 10169
= 10163 203
refl 10162
law 10172
subst 10171 7 9 974 10173
subst 10164 10165 10146 10170 10174
addS 6 1
law 10176
subst 10161 10162 10146 10175 10177
intro 10178
gen 10179
mp 10149 10159 10180
gen 10181
mp 12 10144 10182
intro 10183
+ 0 203
= 10185 203
imp 3 10186
all 10187
+ 0 0
= 10189 0
ind 3
add0 0
law 10192
mp 10190 10191 10193
+ 0 6
= 10195 1
s 2
s 2766
= 10198 203
refl 10197
law 10200
subst 10199 2 1 974 10201
addS 0 1
law 10203
subst 10196 10197 203 10202 10204
intro 10205
gen 10206
mp 10188 10194 10207
mp 4 10184 10208"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 8
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 15
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 10
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 1
theorem result7 : part7.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 15 result5
    (link Peanis.Theory.pa target part5.rest 10 result6
    (link Peanis.Theory.pa target part6.rest 1 result7 bodyOk))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((((n0 * n10) + (n2 * n9)) + n5) = (((n1 * n10) + (n3 * n9)) + n4)) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((n11 * n12) = (n0 + n1)) → False)) → False) → (((∀ n12 : Nat, (((n11 * n12) = n6) → False)) → False) → (n11 = (Nat.succ 0))))) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((n11 * n12) = (n2 + n3)) → False)) → False) → (((∀ n12 : Nat, (((n11 * n12) = n7) → False)) → False) → (n11 = (Nat.succ 0))))) → (((((∀ n11 : Nat, (((n8 * n11) = n6) → False)) → False) → (((((∀ n11 : Nat, (((n8 * n11) = n7) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((n11 * n12) = n6) → False)) → False) → (((∀ n12 : Nat, (((n11 * n12) = n7) → False)) → False) → ((∀ n12 : Nat, (((n11 * n12) = n8) → False)) → False)))) → False)) → False) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n8) → False)) → False) → (((n8 * n9) = n6) → (((n8 * n10) = n7) → (∀ n11 : Nat, (((∀ n12 : Nat, (((n11 * n12) = (n4 + n5)) → False)) → False) → (((∀ n12 : Nat, (((n11 * n12) = n10) → False)) → False) → (n11 = (Nat.succ 0)))))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((((n0 * n10) + (n2 * n9)) + n5) = (((n1 * n10) + (n3 * n9)) + n4)) → ((∀ n11 : Nat, ((∃ n12 : Nat, ((n11 * n12) = (n0 + n1))) → ((∃ n12 : Nat, ((n11 * n12) = n6)) → (n11 = (Nat.succ 0))))) → ((∀ n11 : Nat, ((∃ n12 : Nat, ((n11 * n12) = (n2 + n3))) → ((∃ n12 : Nat, ((n11 * n12) = n7)) → (n11 = (Nat.succ 0))))) → (((∃ n11 : Nat, ((n8 * n11) = n6)) ∧ ((∃ n11 : Nat, ((n8 * n11) = n7)) ∧ (∀ n11 : Nat, ((∃ n12 : Nat, ((n11 * n12) = n6)) → ((∃ n12 : Nat, ((n11 * n12) = n7)) → (∃ n12 : Nat, ((n11 * n12) = n8))))))) → ((∃ n11 : Nat, (((Nat.succ 0) + n11) = n8)) → (((n8 * n9) = n6) → (((n8 * n10) = n7) → (∀ n11 : Nat, ((∃ n12 : Nat, ((n11 * n12) = (n4 + n5))) → ((∃ n12 : Nat, ((n11 * n12) = n10)) → (n11 = (Nat.succ 0)))))))))))))))))))))))))) :=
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
