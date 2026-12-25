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
z
= 2 3
= 0 3
bot
imp 5 6
= 1 3
imp 7 8
imp 4 9
all 10
all 11"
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
= 5 1
= 25 5
imp 95 89
all 96
imp 97 89
imp 94 98
all 99
all 100
v n3
+ 102 1
= 103 17
imp 104 89
all 105
imp 106 89
= 103 5
imp 108 89
all 109
imp 110 89
imp 98 111
imp 107 112
all 113
all 114
all 115
v n4
+ 117 1
= 118 102
imp 119 89
all 120
imp 121 89
* 117 17
+ 123 1
* 102 5
= 124 125
imp 126 89
all 127
imp 128 89
imp 98 129
imp 122 130
all 131
all 132
all 133
all 134
= 7 5
imp 136 89
all 137
imp 138 89
imp 139 89
all 140
s 17
+ 142 1
= 143 5
imp 144 89
all 145
imp 146 89
imp 94 89
imp 147 148
all 149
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
imp 148 147
imp 98 161
all 162
all 163
+ 51 1
= 165 17
imp 166 89
all 167
imp 168 89
= 165 5
imp 170 89
all 171
imp 172 89
= 165 69
imp 174 89
all 175
imp 176 89
imp 173 177
imp 169 178
all 179
all 180
hyp
= 0 59
= 0 1
imp 184 89
imp 173 185
spec 150 0 182
spec 186 59 187
= 165 102
imp 189 89
all 190
imp 191 89
= 165 125
imp 193 89
all 194
imp 195 89
imp 173 196
imp 192 197
spec 180 5 182
spec 198 1 199
= 0 5
imp 201 89
= 2 17
imp 203 89
all 204
imp 205 89
imp 185 173
imp 92 207
spec 163 0 182
spec 208 5 209
spec 92 5 182
mp 206 210 211
= 5 0
refl 0
law 214
subst 152 0 5 182 215
mp 213 182 216
intro 217
mp 202 212 218
mp 169 200 219
spec 208 1 209
spec 92 1 182
mp 92 221 222
subst 152 0 1 182 215
mp 152 182 224
intro 225
mp 185 223 226
mp 173 220 227
mp 177 188 228
= 1 69
refl 59
law 231
subst 230 59 0 182 232
mp 183 229 233
intro 234
dne 235
mp 152 182 236
intro 237
mp 152 182 182
intro 239
mp 153 238 240
intro 241
dne 242
intro 243
intro 244
gen 245
gen 246
intro 247
* 51 51
+ 249 1
= 250 69
imp 251 89
all 252
imp 253 89
= 165 249
imp 255 89
all 256
imp 257 89
= 250 5
imp 259 89
all 260
imp 261 89
imp 262 173
imp 258 263
imp 98 173
imp 169 265
all 266
spec 115 51 182
spec 267 249 268
spec 264 59 269
= 51 249
= 51 1
imp 272 173
spec 100 51 182
spec 273 249 274
= 1 249
spec 56 51 182
refl 249
law 278
subst 276 249 51 277 279
mp 271 275 280
mp 258 270 281
= 250 125
imp 283 89
all 284
imp 285 89
imp 173 286
imp 192 287
= 165 117
imp 289 89
all 290
imp 291 89
* 51 17
+ 293 1
* 117 5
= 294 295
imp 296 89
all 297
imp 298 89
imp 98 299
imp 292 300
all 301
= 294 125
imp 303 89
all 304
imp 305 89
imp 98 306
imp 192 307
all 308
all 309
spec 134 51 182
spec 310 5 311
spec 302 51 312
spec 288 1 313
mp 169 314 182
mp 173 315 182
mp 254 282 316
intro 317
intro 318
gen 319
gen 320
mp 181 248 321
intro 322
s 102
+ 324 1
= 325 17
imp 326 89
all 327
imp 328 89
spec 159 1 182
mp 153 330 182
s 117
+ 332 1
= 333 102
imp 334 89
all 335
imp 336 89
spec 335 1 182
+ 332 5
= 339 1
+ 102 5
= 1 102
+ 117 17
= 1 343
refl 341
law 345
subst 344 341 17 182 346
refl 17
law 348
subst 342 17 341 347 349
= 339 118
= 1 17
refl 5
law 353
subst 352 5 154 182 354
+ 1 102
+ 51 356
+ 102 154
+ 117 6
= 1 359
= 359 1
+ 102 165
+ 51 5
+ 117 363
= 364 1
+ 51 103
+ 117 5
+ 51 367
= 368 165
+ 1 117
= 118 370
spec 15 102 182
spec 371 1 372
refl 366
law 374
subst 369 103 356 373 375
+ 117 165
+ 51 118
= 377 378
v n5
+ 380 8
+ 380 1
+ 5 382
= 381 383
all 384
spec 34 102 182
spec 385 51 386
spec 379 1 387
subst 365 366 357 376 388
= 359 118
= 6 1
+ 1 51
spec 15 1 182
spec 14 51 393
+ 5 51
= 1 395
= 395 1
+ 1 0
s 398
+ 5 0
s 400
= 401 154
add0 1
law 403
refl 399
law 405
subst 402 398 1 404 406
addS 1 0
law 408
subst 397 399 154 407 409
refl 392
law 411
subst 396 392 154 410 412
subst 391 392 165 394 413
refl 358
law 415
subst 390 154 165 414 416
subst 361 362 357 389 417
subst 360 358 357 418 416
+ 51 102
+ 420 1
+ 51 117
+ 422 5
= 423 1
+ 422 1
= 425 378
+ 363 1
+ 51 8
= 427 428
all 429
spec 23 51 182
spec 430 102 431
spec 426 1 432
subst 424 366 357 376 433
= 339 13
= 332 1
+ 102 51
spec 371 51 372
+ 117 51
= 1 439
= 439 1
+ 102 0
s 442
+ 117 0
s 444
= 445 154
add0 102
law 447
refl 443
law 449
subst 446 442 102 448 450
addS 102 0
law 452
subst 441 443 324 451 453
refl 437
law 455
subst 440 437 324 454 456
subst 436 437 420 438 457
refl 325
law 459
subst 435 324 420 458 460
subst 340 421 357 434 461
subst 340 357 358 419 462
subst 351 154 5 355 463
subst 340 341 17 350 464
mp 326 338 465
intro 466
mp 337 182 467
intro 468
gen 469
mp 157 331 470
intro 471
dne 472
mp 329 182 473
intro 474
= 102 1
= 102 103
= 1 5
refl 1
law 479
subst 478 1 0 182 480
= 1 442
+ 17 0
add0 17
law 484
refl 483
law 486
subst 482 483 17 485 487
subst 477 0 1 481 488
subst 476 25 5 182 489
mp 37 182 490
intro 491
dne 492
mp 329 182 493
intro 494
mp 153 475 495
intro 496
dne 497
mp 329 182 498
intro 499
gen 500
mp 97 182 501
intro 502
dne 503
intro 504
intro 505
gen 506
gen 507
mp 164 323 508
intro 509
= 154 0
imp 511 89
= 6 154
imp 513 89
all 514
imp 515 89
imp 512 516
imp 159 517
all 518
= 0 0
imp 520 89
= 0 154
imp 522 89
all 523
imp 524 89
imp 521 525
ind 159
mp 520 182 215
intro 528
dne 529
intro 530
mp 526 527 531
= 154 154
spec 514 1 182
refl 154
law 535
mp 533 534 536
intro 537
intro 538
intro 539
gen 540
mp 519 532 541
mp 160 510 542
intro 543
= 143 17
imp 545 89
all 546
imp 547 89
spec 140 5 182
= 8 17
imp 550 89
all 551
imp 552 89
= 325 5
imp 554 89
all 555
imp 556 89
imp 98 557
imp 329 558
= 333 17
imp 560 89
all 561
imp 562 89
= 333 5
imp 564 89
all 565
imp 566 89
imp 98 567
imp 563 568
all 569
spec 115 6 182
spec 570 1 571
spec 559 5 572
mp 147 573 182
spec 100 1 182
spec 99 5 575
subst 352 5 1 182 354
mp 478 576 577
mp 553 574 578
mp 548 549 579
intro 580
intro 581
gen 582
gen 583
mp 151 544 584
intro 585
nz 1
law 587
+ 5 154
= 589 400
+ 1 6
= 591 398
= 6 0
imp 592 593
+ 1 142
= 595 13
= 142 5
imp 596 597
all 598
spec 46 154 182
spec 599 0 600
spec 594 5 601
+ 17 6
= 603 1
+ 142 5
= 605 1
= 1 483
add0 5
law 608
refl 400
law 610
subst 607 400 5 609 611
subst 606 5 400 612 182
+ 51 13
= 1 605
+ 51 17
+ 616 5
= 617 1
+ 51 18
= 619 165
= 25 42
spec 15 5 182
spec 621 1 622
refl 428
law 624
subst 620 8 13 623 625
+ 616 1
+ 51 25
= 627 628
spec 430 5 431
spec 629 1 630
subst 618 428 614 626 631
= 605 13
= 142 1
spec 621 51 622
+ 17 51
= 1 636
= 636 1
s 483
= 639 154
refl 401
law 641
subst 640 400 5 609 642
addS 5 0
law 644
subst 638 401 6 643 645
refl 395
law 647
subst 637 395 6 646 648
subst 634 395 363 635 649
refl 7
law 651
subst 633 6 363 650 652
subst 606 427 614 632 653
subst 615 7 614 654 652
+ 5 165
+ 17 363
= 657 1
+ 17 165
= 659 628
+ 102 8
+ 5 103
= 661 662
all 663
spec 34 5 182
spec 664 51 665
spec 660 1 666
subst 658 428 614 626 667
= 603 25
refl 589
law 670
subst 669 154 165 414 671
subst 604 656 614 668 672
subst 604 614 7 655 673
subst 604 7 400 613 674
mp 590 602 675
mp 511 588 676
mp 89 182 677
intro 678
gen 679
mp 138 182 680
intro 681
dne 682
intro 683
gen 684
mp 141 586 685
intro 686
* 380 102
+ 688 1
= 689 123
imp 690 89
all 691
imp 692 89
v n6
* 694 117
+ 695 1
= 696 688
imp 697 89
all 698
imp 699 89
* 5 102
* 117 1
+ 701 702
+ 688 703
= 704 123
spec 698 703 182
* 17 117
+ 707 64
+ 695 708
* 1 102
= 709 710
+ 380 5
= 1 380
+ 694 17
= 1 714
refl 712
law 716
subst 715 712 117 182 717
refl 117
law 719
subst 713 117 712 718 720
* 714 5
+ 707 722
+ 695 723
* 714 1
= 724 725
= 1 367
refl 103
law 728
subst 727 103 17 182 729
subst 342 17 103 730 349
= 724 1
* 1 380
* 102 380
+ 701 734
+ 733 735
+ 64 736
* 712 103
* 714 367
= 1 739
= 739 1
+ 5 380
* 742 356
+ 17 694
+ 5 117
* 744 745
= 746 1
+ 64 701
+ 733 734
+ 748 749
* 5 17
+ 751 707
* 5 694
* 117 694
+ 753 754
+ 752 755
= 756 1
+ 701 749
+ 64 758
+ 707 755
+ 751 760
+ 751 1
= 761 762
+ 753 1
+ 707 764
+ 707 1
+ 753 766
= 765 767
+ 734 8
+ 734 1
+ 5 770
= 769 771
all 772
spec 34 701 182
spec 773 733 774
spec 768 734 775
refl 759
law 777
subst 763 758 736 776 778
+ 752 1
+ 751 766
= 780 781
* 17 102
+ 783 5
+ 784 1
+ 783 8
= 785 786
all 787
spec 23 64 182
spec 788 701 789
spec 782 749 790
subst 757 759 737 779 791
* 5 356
* 380 356
+ 793 794
* 17 745
* 694 745
+ 796 797
= 798 1
+ 748 794
+ 752 797
= 801 780
= 797 1
* 380 1
+ 804 688
* 694 5
+ 806 695
= 807 1
+ 733 688
+ 753 695
= 810 764
* 694 1
* 1 694
= 812 813
spec 66 380 182
spec 814 102 815
refl 809
law 817
subst 811 688 734 816 818
+ 1 695
= 807 820
spec 814 1 815
refl 805
law 823
subst 821 804 733 822 824
subst 808 809 749 819 825
* 694 8
+ 806 812
= 827 828
v n7
* 830 8
* 830 5
* 830 1
+ 832 833
= 831 834
all 835
spec 74 380 182
spec 836 1 837
spec 829 102 838
subst 803 805 749 826 839
refl 800
law 841
subst 802 794 749 840 842
+ 1 797
= 798 844
= 796 1
+ 59 701
+ 69 707
+ 1 707
= 848 849
* 1 17
= 70 851
spec 66 5 182
spec 852 1 853
refl 847
law 855
subst 850 59 64 854 856
* 102 8
* 102 1
+ 125 859
= 858 860
all 861
spec 74 5 182
spec 862 1 863
spec 72 102 864
subst 846 847 748 857 865
refl 795
law 867
subst 845 793 748 866 868
subst 799 800 750 843 869
* 744 1
+ 70 812
= 871 872
* 341 1
+ 859 59
= 874 875
all 876
spec 80 5 182
spec 877 380 878
spec 873 356 879
subst 747 795 750 870 880
subst 747 750 737 792 881
* 742 103
* 744 367
= 884 871
refl 883
law 886
subst 885 103 356 373 887
* 1 367
= 739 889
+ 694 1
+ 1 694
= 891 892
spec 15 380 182
spec 893 5 894
refl 738
law 896
subst 890 712 742 895 897
subst 741 883 743 888 898
subst 741 743 737 882 899
subst 740 738 737 900 897
+ 733 701
+ 64 902
+ 734 903
+ 753 707
+ 751 905
+ 754 906
= 907 1
+ 734 902
+ 64 909
+ 754 905
+ 751 911
= 912 762
= 911 1
+ 734 701
+ 733 915
+ 754 707
+ 753 917
= 918 764
+ 754 1
+ 1 754
= 920 921
spec 15 734 182
spec 922 701 923
refl 916
law 925
subst 919 915 735 924 926
+ 754 764
+ 753 920
= 928 929
* 380 830
+ 931 8
+ 931 1
+ 5 933
= 932 934
all 935
spec 34 734 182
spec 936 733 937
spec 930 701 938
subst 914 916 736 927 939
refl 910
law 941
subst 913 909 736 940 942
+ 754 762
+ 751 920
= 944 945
spec 936 64 937
spec 946 902 947
subst 908 910 737 943 948
* 712 1
+ 701 950
+ 734 951
+ 754 723
= 953 920
= 723 1
+ 64 733
+ 701 956
+ 751 753
+ 707 958
= 959 1
+ 701 733
+ 64 961
+ 707 753
+ 751 963
= 964 762
= 766 849
spec 15 701 182
spec 966 733 967
refl 962
law 969
subst 965 961 902 968 970
+ 707 762
= 972 781
spec 773 64 774
spec 973 733 974
subst 960 962 903 971 975
= 723 766
= 722 1
* 742 1
* 744 5
= 980 1
+ 59 804
+ 69 806
= 983 1
+ 64 804
+ 751 806
= 986 762
refl 985
law 988
subst 987 804 733 822 989
+ 1 806
= 983 991
refl 982
law 993
subst 992 59 64 854 994
subst 984 985 956 990 995
spec 873 1 879
subst 981 982 956 996 997
= 722 64
refl 950
law 1000
subst 999 712 742 895 1001
subst 978 979 956 998 1002
refl 951
law 1004
subst 977 950 956 1003 1005
subst 955 957 903 976 1006
refl 952
law 1008
subst 954 951 903 1007 1009
+ 1 723
= 724 1011
+ 688 951
refl 1013
law 1014
subst 1012 688 734 816 1015
subst 732 952 904 1010 1016
subst 732 904 737 949 1017
subst 732 737 738 901 1018
subst 726 103 17 731 1019
subst 711 712 117 721 1020
mp 705 706 1021
intro 1022
mp 700 182 1023
intro 1024
gen 1025
mp 106 182 1026
intro 1027
dne 1028
mp 693 182 1029
intro 1030
gen 1031
mp 121 182 1032
intro 1033
dne 1034
intro 1035
intro 1036
gen 1037
gen 1038
gen 1039
gen 1040
mp 135 687 1041
intro 1042
= 118 17
imp 1044 89
all 1045
imp 1046 89
= 382 102
imp 1048 89
all 1049
imp 1050 89
+ 117 8
= 1052 17
spec 1049 8 182
+ 380 18
= 1055 1
= 1055 13
= 1 117
+ 380 17
= 1 1059
refl 367
law 1061
subst 1060 367 102 182 1062
refl 102
law 1064
subst 1058 102 367 1063 1065
+ 1 745
+ 367 1
+ 1059 5
= 1 1069
= 1069 1
+ 745 1
+ 17 380
+ 1073 5
= 1074 1
+ 5 370
spec 664 1 665
spec 32 117 1077
+ 5 118
+ 17 712
= 1080 25
+ 1 380
= 382 1082
spec 15 117 182
spec 1083 1 1084
refl 1079
law 1086
subst 1081 118 370 1085 1087
+ 1073 1
+ 17 382
= 1089 1090
+ 341 1
= 1092 661
all 1093
spec 23 5 182
spec 1094 117 1095
spec 1091 1 1096
subst 1075 1079 1076 1088 1097
subst 1075 1076 1067 1078 1098
= 1069 13
spec 1083 5 1084
refl 1068
law 1102
subst 1100 367 745 1101 1103
subst 1071 1072 1067 1099 1104
subst 1070 1068 1067 1105 1103
+ 117 13
+ 5 17
+ 380 1108
= 1109 1
+ 1 367
+ 5 1059
= 1112 8
refl 1111
law 1114
subst 1113 367 745 1101 1115
+ 694 8
+ 5 891
= 1117 1118
all 1119
spec 34 117 182
spec 1120 1 1121
spec 384 5 1122
subst 1110 1111 1067 1116 1123
= 1055 382
refl 1052
law 1126
subst 1125 8 13 623 1127
subst 1056 1107 1067 1124 1128
subst 1056 1067 1068 1106 1129
subst 1057 367 102 1066 1130
subst 1056 103 17 731 1131
mp 1053 1054 1132
intro 1133
mp 1051 182 1134
intro 1135
gen 1136
mp 106 182 1137
intro 1138
dne 1139
mp 1047 182 1140
intro 1141
gen 1142
mp 106 182 1143
intro 1144
dne 1145
intro 1146
intro 1147
gen 1148
gen 1149
gen 1150
mp 116 1043 1151
intro 1152
= 400 1
spec 96 0 182
= 483 1
subst 1156 5 1 182 609
mp 1154 1155 1157
intro 1158
intro 1159
gen 1160
gen 1161
mp 101 1153 1162
intro 1163
spec 90 1 182
spec 3 1 182
mp 3 1165 1166
intro 1167
gen 1168
mp 93 1164 1169
intro 1170
* 69 154
* 5 154
* 17 1173
= 1172 1174
imp 84 1175
all 1176
* 59 0
* 1 0
* 5 1179
= 1178 1180
ind 84
* 69 0
= 1183 1
* 5 0
* 17 0
= 1186 70
= 1 1185
mul0 1
law 1189
refl 1179
law 1191
subst 1188 1179 0 1190 1192
refl 1185
law 1194
subst 1187 0 1179 1193 1195
= 1 1186
mul0 5
law 1198
subst 1197 1185 0 1199 1195
subst 184 1185 1180 1196 1200
mul0 59
law 1202
subst 1184 0 1180 1201 1203
mp 1181 1182 1204
* 102 17
* 1206 6
= 1207 1
+ 82 69
* 1206 5
+ 1210 1206
= 1211 1
+ 83 69
* 102 69
+ 1214 1206
= 1215 1
+ 59 5
* 17 1217
+ 69 17
* 102 1219
= 1220 859
* 17 6
= 1 1222
mulS 5 1
law 1224
refl 1173
law 1226
subst 1223 1173 1217 1225 1227
refl 1218
law 1229
subst 1221 1217 1173 1228 1230
= 1 1220
+ 69 1
* 102 1233
+ 1214 859
= 1234 1235
* 117 8
+ 295 702
= 1237 1238
all 1239
spec 74 17 182
spec 1240 59 1241
spec 1236 5 1242
subst 1232 1218 1213 1243 1230
subst 1216 1218 1174 1231 1244
+ 1 1206
= 1211 1246
refl 1209
law 1248
subst 1247 82 83 182 1249
subst 1212 1213 1174 1245 1250
mulS 69 1
law 1252
subst 1208 1209 1174 1251 1253
intro 1254
gen 1255
mp 1177 1205 1256
gen 1257
gen 1258
mp 87 1171 1259
intro 1260
+ 102 17
* 1262 5
= 1263 1
* 1 18
* 5 1262
= 1266 1
+ 851 64
+ 701 751
= 1269 1
+ 70 64
+ 125 751
+ 125 1
= 1272 1273
spec 66 1 182
spec 65 5 1275
refl 1271
law 1277
subst 1274 64 59 1276 1278
+ 1 751
= 1269 1280
spec 65 17 1275
refl 1268
law 1283
subst 1281 851 70 1282 1284
subst 1270 1271 77 1279 1285
* 5 103
+ 701 59
= 1287 1288
spec 74 1 182
spec 73 17 1290
spec 1289 5 1291
subst 1267 1268 77 1286 1292
* 1262 1
* 1 1262
= 1294 1295
spec 66 18 182
spec 1296 1 1297
subst 1264 1265 77 1293 1298
gen 1299
gen 1300
gen 1301
mp 81 1261 1302
intro 1303
* 17 589
* 17 154
+ 69 1306
= 1305 1307
imp 72 1308
all 1309
* 5 398
+ 59 1185
= 1311 1312
ind 72
* 17 400
= 1315 1
= 69 1
+ 59 0
+ 69 0
= 1319 1233
refl 1318
law 1321
subst 1320 0 1185 1200 1322
= 1 1319
add0 59
law 1325
subst 1324 1318 59 1326 1322
subst 1317 1318 1312 1323 1327
= 1315 70
refl 1311
law 1330
subst 1329 398 1 404 1331
subst 1316 59 1312 1328 1332
mp 1313 1314 1333
* 102 603
= 1335 1
* 17 9
s 18
* 102 1338
= 1339 1
+ 68 17
* 102 18
+ 1342 102
= 1343 1
+ 71 17
+ 1206 125
+ 1346 102
= 1347 1
+ 70 17
+ 69 1349
+ 125 102
+ 1206 1351
+ 1206 1
= 1352 1353
* 102 6
= 1 1355
mulS 17 1
law 1357
refl 1306
law 1359
subst 1356 1306 1349 1358 1360
refl 1350
law 1362
subst 1354 1349 1306 1361 1363
+ 1346 1
+ 1206 1273
= 1365 1366
* 117 102
+ 1368 5
+ 1369 1
+ 1368 8
= 1370 1371
all 1372
spec 23 69 182
spec 1373 70 1374
spec 1367 17 1375
subst 1348 1350 1307 1364 1376
= 1343 356
refl 1341
law 1379
subst 1378 68 71 182 1380
subst 1344 1345 1307 1377 1381
mulS 17 8
law 1383
subst 1340 1341 1307 1382 1384
= 1335 859
addS 5 1
law 1387
refl 1305
law 1389
subst 1386 589 9 1388 1390
subst 1336 1337 1307 1385 1391
intro 1392
gen 1393
mp 1310 1334 1394
gen 1395
gen 1396
mp 75 1304 1397
intro 1398
* 154 5
= 1173 1400
imp 65 1401
all 1402
= 1179 48
ind 65
= 1185 1
* 0 5
= 1 1407
spec 49 1 182
refl 48
law 1410
subst 1408 48 0 1409 1411
subst 1406 0 48 1412 1190
mp 1404 1405 1413
= 1222 1
= 1219 1
+ 64 5
* 6 17
= 1 1418
spec 62 1 182
spec 61 5 1420
refl 1400
law 1422
subst 1419 1400 1417 1421 1423
= 1219 42
refl 1217
law 1426
subst 1425 59 64 182 1427
subst 1416 1417 1400 1424 1428
subst 1415 1217 1400 1429 1225
intro 1430
gen 1431
mp 1403 1414 1432
gen 1433
mp 67 1399 1434
intro 1435
* 6 154
+ 1173 154
= 1437 1438
imp 61 1439
all 1440
* 154 0
+ 1179 0
= 1442 1443
ind 61
* 6 0
= 1446 1
+ 1185 0
= 1 1448
add0 1179
law 1450
refl 1443
law 1452
subst 1449 1443 1179 1451 1453
subst 184 1179 1443 1454 1193
mul0 154
law 1456
subst 1447 0 1443 1455 1457
mp 1444 1445 1458
* 142 6
= 1460 1
+ 58 6
* 142 5
+ 1463 142
= 1464 1
+ 60 6
+ 69 5
+ 1467 142
= 1468 1
+ 60 5
s 1470
+ 1467 17
s 1472
= 1473 1
+ 1217 1
s 1475
+ 1219 5
s 1477
= 1478 1
+ 1217 154
+ 1219 6
= 1481 591
refl 1480
law 1483
subst 1482 1217 1173 1228 1484
= 1 1481
addS 1217 1
law 1487
subst 1486 1480 1476 1488 1484
subst 1479 1480 1438 1485 1489
= 1473 154
+ 1467 1
+ 1233 5
= 1492 1493
+ 1206 5
+ 1495 1
+ 1353 5
= 1496 1497
all 1498
spec 29 59 182
spec 1499 1 1500
spec 1494 5 1501
refl 1471
law 1503
subst 1491 1470 1475 1502 1504
subst 1474 1476 1438 1490 1505
addS 60 5
law 1507
subst 1469 1471 1438 1506 1508
= 1464 595
refl 1462
law 1511
subst 1510 58 60 182 1512
subst 1465 1466 1438 1509 1513
mulS 6 1
law 1515
subst 1461 1462 1438 1514 1516
intro 1517
gen 1518
mp 1441 1459 1519
gen 1520
mp 63 1436 1521
intro 1522
* 51 154
= 1524 154
imp 56 1525
all 1526
* 51 0
= 1528 0
ind 56
mul0 51
law 1531
mp 1529 1530 1532
* 51 6
= 1534 1
+ 55 51
* 51 5
+ 1537 51
= 1538 1
+ 55 0
s 1540
+ 1537 0
s 1542
= 1543 1
s 55
s 1537
= 1546 154
refl 1545
law 1548
subst 1547 55 1 182 1549
= 1543 154
add0 55
law 1552
refl 1541
law 1554
subst 1551 1540 55 1553 1555
subst 1544 1545 154 1550 1556
addS 55 0
law 1558
subst 1539 1541 154 1557 1559
mulS 51 1
law 1561
subst 1535 1536 154 1560 1562
intro 1563
gen 1564
mp 1527 1533 1565
mp 57 1523 1566
intro 1567
* 5 51
= 1569 1
+ 1179 1
+ 1185 5
= 1572 1
= 1572 13
refl 1571
law 1575
subst 1574 1179 0 1190 1576
subst 1573 2 1 1166 1577
mulS 1 0
law 1579
subst 1570 1571 1 1578 1580
gen 1581
mp 54 1568 1582
intro 1583
* 0 154
= 1585 0
imp 49 1586
all 1587
* 0 0
= 1589 0
ind 49
mul0 0
law 1592
mp 1590 1591 1593
* 0 6
= 1595 1
+ 48 0
+ 1407 0
= 1598 1
add0 48
law 1600
subst 1599 48 0 182 1601
mulS 0 1
law 1603
subst 1596 1597 0 1602 1604
intro 1605
gen 1606
mp 1588 1594 1607
mp 50 1584 1608
intro 1609
= 103 25
= 102 17
imp 1611 1612
= 118 8
= 117 5
imp 1614 1615
all 1616
spec 40 17 182
spec 1617 5 1618
spec 1613 1 1619
= 341 1
+ 5 102
= 1622 1
spec 14 5 393
subst 1623 13 8 1624 182
= 103 356
spec 15 17 182
spec 1626 1 1627
subst 1621 42 8 1625 1628
mp 36 1620 1629
intro 1630
gen 1631
gen 1632
gen 1633
mp 47 1610 1634
intro 1635
+ 17 154
= 1637 589
imp 1638 37
imp 38 1639
all 1640
= 400 398
imp 1642 94
ind 38
= 17 1
subst 1156 398 1 404 182
subst 1645 400 1 1646 612
intro 1647
mp 1643 1644 1648
s 25
= 1650 9
inj 25 8
law 1652
s 341
= 1654 1
+ 102 6
= 1656 1
subst 1657 589 9 1388 182
= 1 1656
addS 17 1
law 1660
refl 1637
law 1662
subst 1659 1637 1650 1661 1663
subst 1655 1637 9 1658 1664
mp 1651 1653 1665
mp 36 182 1666
intro 1667
intro 1668
gen 1669
mp 1641 1649 1670
gen 1671
gen 1672
mp 41 1636 1673
intro 1674
+ 102 18
= 1676 1
+ 1262 5
= 1678 1
+ 1108 1
+ 17 102
+ 1681 1
+ 17 103
= 1682 1683
spec 1094 17 1095
spec 1684 1 1685
= 1678 13
spec 1626 5 1627
refl 19
law 1689
subst 1687 18 1108 1688 1690
subst 1679 1680 31 1686 1691
= 1 1678
+ 1262 1
+ 102 25
= 1694 1695
= 1068 1052
all 1697
spec 23 17 182
spec 1698 5 1699
spec 1696 1 1700
subst 1693 19 20 1701 1690
subst 1677 19 31 1692 1702
gen 1703
gen 1704
gen 1705
mp 35 1675 1706
intro 1707
+ 17 13
+ 341 17
= 1 1710
spec 1698 1 1699
spec 1093 5 1712
refl 26
law 1714
subst 1711 26 1709 1713 1715
= 1676 103
refl 20
law 1718
subst 1717 8 13 623 1719
subst 1677 1709 26 1716 1720
subst 1679 20 26 1721 1701
gen 1722
gen 1723
gen 1724
mp 30 1708 1725
intro 1726
+ 18 154
+ 17 589
= 1728 1729
imp 21 1730
all 1731
+ 8 0
+ 5 398
= 1733 1734
ind 21
+ 18 0
= 1737 1
= 18 25
= 1 400
refl 398
law 1741
subst 1740 398 1 404 1742
refl 8
law 1744
subst 1739 1 398 1743 1745
add0 8
law 1747
subst 1738 8 1734 1746 1748
mp 1735 1736 1749
+ 1262 6
= 1751 1
s 19
s 1678
= 1754 1
s 20
s 1676
= 1757 1
+ 17 9
+ 102 1338
= 1760 103
= 1 603
subst 1762 589 9 1388 671
refl 1759
law 1764
subst 1761 9 589 1763 1765
= 1 1760
addS 17 8
law 1768
subst 1767 1759 1756 1769 1765
subst 1758 1759 1729 1766 1770
= 1754 154
refl 1753
law 1773
subst 1772 19 20 182 1774
subst 1755 1756 1729 1771 1775
addS 18 1
law 1777
subst 1752 1753 1729 1776 1778
intro 1779
gen 1780
mp 1732 1750 1781
gen 1782
gen 1783
mp 24 1727 1784
intro 1785
+ 154 5
= 589 1787
imp 14 1788
all 1789
= 398 2
ind 14
+ 0 5
= 1 1793
refl 2
law 1795
subst 1794 2 1 1166 1796
subst 1154 1 2 1797 404
mp 1791 1792 1798
= 1338 1
s 13
+ 6 17
= 1 1802
spec 11 1 182
spec 10 5 1804
refl 1787
law 1806
subst 1803 1787 1801 1805 1807
= 1338 154
refl 9
law 1810
subst 1809 8 13 182 1811
subst 1800 1801 1787 1808 1812
subst 604 9 1787 1813 1388
intro 1814
gen 1815
mp 1790 1799 1816
gen 1817
mp 16 1786 1818
intro 1819
+ 6 154
s 589
= 1821 1822
imp 10 1823
all 1824
+ 154 0
= 1826 399
ind 10
+ 6 0
= 1829 1
subst 513 1 398 1743 536
add0 154
law 1832
subst 1830 154 399 1831 1833
mp 1827 1828 1834
+ 142 6
= 1836 1
s 7
s 605
= 1839 1
s 9
s 1338
= 1842 154
refl 1841
law 1844
subst 1843 9 589 1763 1845
= 1839 154
refl 1838
law 1848
subst 1847 7 9 182 1849
subst 1840 1841 1822 1846 1850
addS 6 1
law 1852
subst 1837 1838 1822 1851 1853
intro 1854
gen 1855
mp 1825 1835 1856
gen 1857
mp 12 1820 1858
intro 1859
+ 0 154
= 1861 154
imp 3 1862
all 1863
+ 0 0
= 1865 0
ind 3
add0 0
law 1868
mp 1866 1867 1869
+ 0 6
= 1871 1
s 2
s 1793
= 1874 154
refl 1873
law 1876
subst 1875 2 1 182 1877
addS 0 1
law 1879
subst 1872 1873 154 1878 1880
intro 1881
gen 1882
mp 1864 1870 1883
mp 4 1860 1884"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 2
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 2 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 * n1) = 0) → (((n0 = 0) → False) → (n1 = 0))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 * n1) = 0) → (((n0 = 0) → False) → (n1 = 0))))) :=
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
