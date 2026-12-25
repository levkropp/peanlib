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
  peanis_table% "v n6
v n5
* 0 1
z
= 2 3
v n4
v n3
* 5 6
= 7 3
v n2
v n1
* 9 10
= 11 3
+ 0 5
+ 13 10
+ 1 6
+ 15 9
= 14 16
v n0
* 10 18
+ 1 5
= 19 20
bot
imp 21 22
all 23
imp 24 22
+ 6 9
= 19 26
imp 27 22
all 28
imp 29 22
v n7
+ 31 0
= 19 32
imp 33 22
all 34
imp 35 22
imp 30 36
imp 25 37
imp 17 38
imp 12 39
imp 8 40
imp 4 41
all 42
all 43
all 44
all 45
all 46
all 47
all 48"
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
* 51 1
= 52 1
all 53
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 56 0
bot
imp 79 80
all 81
imp 82 80
all 83
= 8 5
imp 85 80
all 86
imp 87 80
all 88
= 2 5
imp 90 80
all 91
imp 92 80
all 93
= 5 1
= 25 5
imp 96 80
all 97
imp 98 80
imp 95 99
all 100
all 101
v n3
+ 103 1
= 104 17
imp 105 80
all 106
imp 107 80
= 104 5
imp 109 80
all 110
imp 111 80
imp 99 112
imp 108 113
all 114
all 115
all 116
v n4
+ 118 1
= 119 103
imp 120 80
all 121
imp 122 80
* 118 17
+ 124 1
* 103 5
= 125 126
imp 127 80
all 128
imp 129 80
imp 99 130
imp 123 131
all 132
all 133
all 134
all 135
+ 103 5
+ 137 1
= 138 18
imp 139 80
all 140
imp 141 80
imp 142 108
all 143
all 144
all 145
s 17
+ 147 1
= 148 6
imp 149 80
all 150
imp 151 80
imp 99 152
all 153
all 154
= 7 5
imp 156 80
all 157
imp 158 80
imp 159 80
all 160
= 148 5
imp 162 80
all 163
imp 164 80
imp 95 80
imp 165 166
all 167
all 168
= 1 0
imp 170 80
s 1
= 5 172
imp 173 80
all 174
imp 175 80
imp 171 176
all 177
imp 99 80
= 8 17
imp 180 80
all 181
imp 182 80
imp 179 183
all 184
all 185
imp 166 165
imp 99 187
all 188
all 189
imp 183 95
imp 99 191
all 192
all 193
+ 51 1
= 195 17
imp 196 80
all 197
imp 198 80
= 195 5
imp 200 80
all 201
imp 202 80
= 195 66
imp 204 80
all 205
imp 206 80
imp 203 207
imp 199 208
all 209
all 210
= 5 0
imp 212 80
imp 213 170
imp 79 214
all 215
all 216
* 103 1
= 218 17
imp 219 80
all 220
imp 221 80
= 218 5
imp 223 80
all 224
imp 225 80
= 218 18
imp 227 80
all 228
imp 229 80
imp 226 230
imp 222 231
all 232
all 233
all 234
= 66 0
+ 103 17
= 56 237
imp 238 80
all 239
imp 240 80
= 56 103
imp 242 80
all 243
imp 244 80
= 56 17
imp 246 80
all 247
imp 248 80
imp 249 80
imp 245 250
imp 251 80
imp 241 252
imp 236 253
all 254
all 255
all 256
= 8 0
imp 258 80
all 259
imp 260 80
imp 261 170
all 262
imp 230 226
imp 222 264
all 265
all 266
all 267
imp 230 222
imp 226 269
all 270
all 271
all 272
v n6
= 274 0
imp 275 80
v n7
+ 277 274
= 56 278
imp 279 80
all 280
imp 281 80
hyp
v n5
= 284 0
= 56 274
imp 286 80
all 287
imp 288 80
+ 274 118
+ 290 103
= 56 291
imp 292 80
all 293
imp 294 80
+ 277 284
+ 296 17
= 56 297
imp 298 80
all 299
imp 300 80
= 56 277
imp 302 80
all 303
imp 304 80
v n8
= 67 306
imp 307 80
all 308
imp 309 80
= 67 5
imp 311 80
all 312
imp 313 80
+ 306 5
= 67 315
imp 316 80
all 317
imp 318 80
imp 314 319
imp 310 320
spec 234 1 283
spec 233 274 322
spec 321 284 323
= 56 296
imp 325 80
all 326
imp 327 80
= 56 284
imp 329 80
all 330
imp 331 80
imp 319 310
imp 314 333
spec 272 1 283
spec 271 274 335
spec 334 118 336
= 56 118
imp 338 80
all 339
imp 340 80
imp 341 80
imp 332 342
+ 284 118
= 56 344
imp 345 80
all 346
imp 347 80
* 118 103
= 349 0
* 284 118
= 351 0
+ 274 284
= 56 353
imp 354 80
all 355
imp 356 80
imp 332 80
imp 289 358
imp 359 80
imp 357 360
imp 352 361
* 274 5
= 363 0
+ 277 17
= 56 365
imp 366 80
all 367
imp 368 80
imp 305 250
imp 370 80
imp 369 371
imp 364 372
all 373
spec 256 118 283
spec 374 103 375
spec 362 1 376
mp 350 377 283
mp 348 378 283
mp 332 283 283
intro 380
intro 381
mp 343 379 382
intro 383
dne 384
mp 332 337 385
+ 306 274
+ 387 5
= 67 388
imp 389 80
all 390
imp 391 80
= 67 387
imp 393 80
all 394
imp 395 80
imp 392 396
imp 314 397
spec 271 290 335
spec 398 5 399
* 103 17
= 401 0
+ 118 103
= 56 403
imp 404 80
all 405
imp 406 80
imp 245 80
imp 341 408
imp 409 80
imp 407 410
imp 402 411
* 118 5
= 413 0
+ 284 17
= 56 415
imp 416 80
all 417
imp 418 80
imp 332 250
imp 420 80
imp 419 421
imp 414 422
all 423
spec 256 17 283
spec 424 5 425
spec 412 1 426
mp 236 427 283
mp 241 428 283
mp 249 283 283
intro 430
intro 431
mp 251 429 432
intro 433
dne 434
mp 249 400 435
mp 301 436 283
mp 328 386 437
mp 305 324 438
mp 289 439 283
intro 440
+ 284 103
+ 442 17
+ 290 5
= 1 297
refl 444
law 446
subst 445 444 443 283 447
subst 314 443 444 448 283
mp 301 441 449
intro 450
= 56 290
imp 452 80
all 453
imp 454 80
= 67 296
imp 456 80
all 457
imp 458 80
+ 296 5
= 67 460
imp 461 80
all 462
imp 463 80
imp 314 464
imp 459 465
spec 233 442 322
spec 466 17 467
= 67 277
imp 469 80
all 470
imp 471 80
+ 277 5
= 67 473
imp 474 80
all 475
imp 476 80
imp 314 477
imp 472 478
spec 233 284 322
spec 479 103 480
mp 289 481 283
mp 341 283 283
intro 483
intro 484
mp 343 379 485
intro 486
dne 487
mp 341 482 488
mp 455 468 489
mp 245 283 283
intro 491
intro 492
mp 251 429 493
intro 494
dne 495
mp 245 490 496
mp 295 451 497
intro 498
= 1 274
refl 284
law 501
subst 500 284 0 283 502
spec 83 1 283
subst 314 0 284 503 504
mp 289 499 505
intro 506
* 274 284
= 508 0
* 277 1
= 510 0
= 277 0
imp 512 80
imp 513 170
imp 511 514
spec 216 274 283
spec 515 284 516
mp 509 517 283
mp 276 518 283
mp 285 507 519
mp 282 283 520
intro 521
mp 305 324 283
imp 477 472
imp 314 524
spec 271 284 335
spec 525 103 526
mp 341 527 488
imp 464 459
imp 314 529
spec 271 442 335
spec 530 17 531
mp 245 532 496
mp 295 533 283
mp 455 528 534
mp 289 523 535
intro 536
subst 314 444 443 283 283
mp 295 537 538
intro 539
imp 314 392
imp 396 541
spec 233 290 322
spec 542 5 543
spec 321 118 323
mp 305 545 283
mp 332 546 385
mp 328 544 547
mp 249 548 435
mp 301 540 549
intro 550
= 1 277
refl 274
law 553
subst 552 274 0 283 554
subst 314 0 274 555 504
mp 305 551 556
mp 282 283 557
intro 558
mp 276 522 559
intro 560
dne 561
intro 562
intro 563
intro 564
intro 565
intro 566
intro 567
gen 568
gen 569
gen 570
gen 571
gen 572
gen 573
gen 574
intro 575
+ 5 17
= 218 577
imp 578 80
all 579
imp 580 80
* 118 1
= 582 17
imp 583 80
all 584
imp 585 80
= 582 18
imp 587 80
all 588
imp 589 80
= 582 5
imp 591 80
all 592
imp 593 80
imp 590 594
imp 586 595
* 284 1
= 597 17
imp 598 80
all 599
imp 600 80
= 597 18
imp 602 80
all 603
imp 604 80
= 597 5
imp 606 80
all 607
imp 608 80
imp 605 609
imp 601 610
all 611
spec 267 17 283
spec 612 1 613
spec 596 5 614
mp 226 615 283
= 25 42
spec 15 5 283
spec 617 1 618
subst 594 8 13 619 283
mp 581 616 620
intro 621
intro 622
gen 623
gen 624
gen 625
mp 273 576 626
intro 627
= 582 237
imp 629 80
all 630
= 597 103
imp 632 80
all 633
imp 634 80
+ 403 1
= 636 118
imp 637 80
all 638
imp 639 80
= 17 0
* 274 1
= 642 5
imp 643 80
all 644
imp 645 80
= 1 103
refl 17
law 648
subst 647 17 0 283 649
spec 83 118 283
subst 646 0 17 650 651
intro 652
= 104 0
imp 654 80
all 655
imp 656 80
spec 262 17 283
+ 103 118
+ 659 1
+ 0 118
= 660 661
imp 662 80
all 663
imp 664 80
+ 118 5
+ 666 1
+ 0 5
= 667 668
imp 669 80
all 670
imp 671 80
= 119 0
imp 673 80
all 674
imp 675 80
imp 672 676
+ 284 5
+ 678 1
= 679 18
imp 680 80
all 681
imp 682 80
+ 284 1
= 684 17
imp 685 80
all 686
imp 687 80
imp 683 688
all 689
spec 145 17 283
spec 690 0 691
spec 677 103 692
= 636 661
imp 694 80
all 695
imp 696 80
= 660 403
imp 698 80
all 699
imp 700 80
+ 118 284
+ 702 1
= 703 344
imp 704 80
all 705
imp 706 80
+ 344 1
= 708 5
imp 709 80
all 710
imp 711 80
= 703 5
imp 713 80
all 714
imp 715 80
imp 712 716
imp 707 717
+ 0 103
+ 284 274
+ 720 1
= 721 17
imp 722 80
all 723
imp 724 80
= 721 5
imp 726 80
all 727
imp 728 80
imp 99 729
imp 725 730
all 731
+ 17 103
spec 116 733 283
spec 732 237 734
spec 718 719 735
= 733 237
= 659 1
imp 738 716
spec 101 733 283
spec 739 237 740
= 1 403
+ 1 118
= 119 743
spec 15 103 283
spec 744 17 745
refl 237
law 747
subst 742 237 733 746 748
mp 737 741 749
mp 701 736 750
= 119 661
imp 752 80
all 753
imp 754 80
= 708 284
imp 756 80
all 757
imp 758 80
= 684 5
imp 760 80
all 761
imp 762 80
imp 763 712
imp 759 764
+ 353 1
= 766 17
imp 767 80
all 768
imp 769 80
= 766 5
imp 771 80
all 772
imp 773 80
imp 99 774
imp 770 775
all 776
spec 116 237 283
spec 777 103 778
spec 765 719 779
mp 640 780 283
= 103 719
= 118 1
imp 783 763
spec 101 103 283
spec 784 719 785
= 1 661
spec 3 103 283
refl 719
law 789
subst 787 719 103 788 790
mp 782 786 791
mp 755 781 792
mp 697 751 793
mp 665 693 794
mp 657 658 795
mp 641 653 796
intro 797
* 284 5
+ 799 1
= 800 118
imp 801 80
all 802
imp 803 80
= 636 799
imp 805 80
all 806
imp 807 80
* 274 17
= 708 809
imp 810 80
all 811
imp 812 80
+ 809 1
= 814 5
imp 815 80
all 816
imp 817 80
imp 818 712
imp 813 819
spec 777 582 778
spec 820 103 821
= 237 582
= 403 1
imp 824 712
spec 101 237 283
spec 825 582 826
= 1 799
refl 582
law 829
subst 828 582 237 283 830
mp 823 827 831
mp 808 822 832
* 284 17
+ 834 1
= 835 118
imp 836 80
all 837
imp 838 80
= 800 834
imp 840 80
all 841
imp 842 80
* 274 103
= 814 844
imp 845 80
all 846
imp 847 80
+ 844 1
= 849 5
imp 850 80
all 851
imp 852 80
imp 853 818
imp 848 854
* 277 103
+ 856 1
= 857 17
imp 858 80
all 859
imp 860 80
= 857 5
imp 862 80
all 863
imp 864 80
imp 99 865
imp 861 866
all 867
spec 116 582 283
spec 868 413 869
spec 855 103 870
= 684 284
imp 872 80
all 873
imp 874 80
+ 274 1
= 876 274
imp 877 80
all 878
imp 879 80
= 814 363
imp 881 80
all 882
imp 883 80
imp 99 884
imp 880 885
+ 277 1
= 887 277
imp 888 80
all 889
imp 890 80
* 277 17
+ 892 1
* 277 5
= 893 894
imp 895 80
all 896
imp 897 80
imp 99 898
imp 891 899
all 900
+ 306 1
= 902 103
imp 903 80
all 904
imp 905 80
* 306 17
+ 907 1
= 908 126
imp 909 80
all 910
imp 911 80
imp 99 912
imp 906 913
all 914
all 915
spec 135 118 283
spec 916 118 917
spec 901 1 918
spec 886 5 919
spec 88 118 283
mp 875 920 921
imp 112 80
= 8 103
imp 924 80
all 925
imp 926 80
imp 923 927
spec 185 5 283
spec 928 1 929
mp 179 930 283
mp 183 922 931
mp 843 871 932
= 413 103
= 834 1
imp 935 853
spec 101 413 283
spec 936 103 937
mp 934 938 283
mp 839 933 939
mp 804 833 940
mp 640 798 941
mp 635 283 942
intro 943
= 642 118
imp 945 80
all 946
imp 947 80
spec 946 1 283
+ 118 597
= 950 403
+ 1 363
= 952 743
= 363 118
imp 953 954
+ 1 892
= 956 13
= 892 5
imp 957 958
all 959
spec 46 597 283
spec 960 103 961
spec 955 118 962
+ 284 363
= 964 1
+ 834 597
+ 844 363
= 967 1
* 284 25
* 274 137
= 970 1
= 970 642
refl 969
law 973
subst 972 25 5 283 974
subst 971 799 403 283 975
= 1 970
* 274 104
+ 844 642
= 978 979
* 277 8
+ 894 510
= 981 982
all 983
spec 71 284 283
spec 984 17 985
spec 980 1 986
subst 977 969 966 987 974
subst 968 969 403 976 988
= 964 952
= 1 844
refl 834
law 992
subst 991 834 118 283 993
refl 950
law 995
subst 990 118 834 994 996
subst 965 966 403 989 997
mp 951 963 998
mp 632 949 999
intro 1000
mp 948 283 1001
intro 1002
gen 1003
mp 98 283 1004
intro 1005
dne 1006
mp 635 283 1007
intro 1008
mp 179 944 1009
intro 1010
dne 1011
mp 635 283 1012
intro 1013
gen 1014
mp 631 283 1015
intro 1016
dne 1017
mp 586 283 1018
intro 1019
gen 1020
mp 221 283 1021
intro 1022
dne 1023
intro 1024
intro 1025
gen 1026
gen 1027
gen 1028
mp 268 628 1029
intro 1030
spec 193 1 283
spec 192 0 1032
mp 261 1033 283
spec 93 1 283
mp 93 1034 1035
intro 1036
gen 1037
mp 263 1031 1038
intro 1039
imp 641 80
= 237 1
+ 17 0
add0 17
law 1044
= 237 104
refl 18
law 1047
subst 1046 5 0 283 1048
subst 1042 1043 17 1045 1049
subst 314 18 17 1050 283
mp 245 283 1051
= 1 17
refl 5
law 1054
subst 1053 5 0 283 1055
subst 314 0 5 1056 504
mp 249 1052 1057
intro 1058
intro 1059
= 218 0
= 103 0
imp 1062 80
imp 1063 170
imp 1061 1064
spec 216 17 283
spec 1065 5 1066
mp 236 1067 283
mp 1041 1068 283
mp 212 1060 1069
mp 252 283 1070
intro 1071
subst 314 0 17 650 504
mp 245 283 1073
spec 3 5 283
= 237 42
subst 1076 17 0 283 1048
subst 1042 668 5 1075 1077
subst 314 18 5 1078 283
mp 249 1074 1079
intro 1080
mp 252 283 1081
intro 1082
mp 1041 1072 1083
intro 1084
dne 1085
intro 1086
intro 1087
gen 1088
gen 1089
gen 1090
mp 257 1040 1091
intro 1092
imp 631 80
= 597 403
imp 1095 80
all 1096
imp 1097 80
* 118 8
= 1099 237
spec 1096 8 283
* 284 18
= 1102 1
+ 413 582
+ 834 799
= 1105 1
+ 103 582
+ 118 799
= 1108 119
refl 1107
law 1110
subst 1109 582 17 283 1111
+ 1 799
= 1105 1113
refl 1104
law 1115
subst 1114 413 103 283 1116
subst 1106 1107 237 1112 1117
= 969 966
* 274 8
+ 363 642
= 1120 1121
all 1122
spec 71 118 283
spec 1123 5 1124
spec 1119 1 1125
subst 1103 1104 237 1118 1126
mp 1100 1101 1127
intro 1128
mp 1098 283 1129
intro 1130
gen 1131
mp 585 283 1132
intro 1133
dne 1134
mp 1094 283 1135
intro 1136
gen 1137
mp 221 283 1138
intro 1139
dne 1140
intro 1141
intro 1142
gen 1143
gen 1144
gen 1145
mp 235 1093 1146
intro 1147
= 0 56
= 0 1
imp 1150 80
imp 203 1151
spec 168 0 283
spec 1152 56 1153
= 195 103
imp 1155 80
all 1156
imp 1157 80
= 195 126
imp 1159 80
all 1160
imp 1161 80
imp 203 1162
imp 1158 1163
spec 210 5 283
spec 1164 1 1165
= 0 5
imp 1167 80
= 2 17
imp 1169 80
all 1170
imp 1171 80
imp 1151 203
imp 93 1173
spec 189 0 283
spec 1174 5 1175
spec 93 5 283
mp 1172 1176 1177
refl 0
law 1179
subst 170 0 5 283 1180
mp 212 283 1181
intro 1182
mp 1168 1178 1183
mp 199 1166 1184
spec 1174 1 1175
mp 93 1186 1035
subst 170 0 1 283 1180
mp 170 283 1188
intro 1189
mp 1151 1187 1190
mp 203 1185 1191
mp 207 1154 1192
= 1 66
refl 56
law 1195
subst 1194 56 0 283 1196
mp 1149 1193 1197
intro 1198
dne 1199
mp 170 283 1200
intro 1201
mp 170 283 283
intro 1203
mp 171 1202 1204
intro 1205
dne 1206
intro 1207
intro 1208
gen 1209
gen 1210
mp 217 1148 1211
intro 1212
* 51 51
+ 1214 1
= 1215 66
imp 1216 80
all 1217
imp 1218 80
= 195 1214
imp 1220 80
all 1221
imp 1222 80
= 1215 5
imp 1224 80
all 1225
imp 1226 80
imp 1227 203
imp 1223 1228
imp 99 203
imp 199 1230
all 1231
spec 116 51 283
spec 1232 1214 1233
spec 1229 56 1234
= 51 1214
= 51 1
imp 1237 203
spec 101 51 283
spec 1238 1214 1239
= 1 1214
spec 53 51 283
refl 1214
law 1243
subst 1241 1214 51 1242 1244
mp 1236 1240 1245
mp 1223 1235 1246
= 1215 126
imp 1248 80
all 1249
imp 1250 80
imp 203 1251
imp 1158 1252
= 195 118
imp 1254 80
all 1255
imp 1256 80
* 51 17
+ 1258 1
= 1259 413
imp 1260 80
all 1261
imp 1262 80
imp 99 1263
imp 1257 1264
all 1265
= 1259 126
imp 1267 80
all 1268
imp 1269 80
imp 99 1270
imp 1158 1271
all 1272
all 1273
spec 135 51 283
spec 1274 5 1275
spec 1266 51 1276
spec 1253 1 1277
mp 199 1278 283
mp 203 1279 283
mp 1219 1247 1280
intro 1281
intro 1282
gen 1283
gen 1284
mp 211 1213 1285
intro 1286
= 148 17
imp 1288 80
all 1289
imp 1290 80
spec 160 5 283
s 103
+ 1293 1
= 1294 17
imp 1295 80
all 1296
imp 1297 80
= 1294 5
imp 1299 80
all 1300
imp 1301 80
imp 99 1302
imp 1298 1303
s 118
+ 1305 1
= 1306 17
imp 1307 80
all 1308
imp 1309 80
= 1306 5
imp 1311 80
all 1312
imp 1313 80
imp 99 1314
imp 1310 1315
all 1316
spec 116 6 283
spec 1317 1 1318
spec 1304 5 1319
= 17 1
imp 1321 80
imp 1322 1302
imp 112 1323
spec 189 5 283
spec 1324 1 1325
mp 99 1326 283
mp 166 1327 283
mp 165 1320 1328
mp 183 1329 283
mp 1291 1292 1330
intro 1331
dne 1332
intro 1333
intro 1334
gen 1335
gen 1336
mp 194 1287 1337
intro 1338
spec 177 1 283
mp 171 1340 283
= 1306 103
imp 1342 80
all 1343
imp 1344 80
spec 1343 1 283
+ 1305 5
= 1347 1
+ 118 17
= 1 1349
refl 137
law 1351
subst 1350 137 17 283 1352
subst 647 17 137 1353 649
= 1347 119
subst 1053 5 172 283 1055
+ 1 103
+ 51 1357
+ 103 172
+ 118 6
= 1 1360
= 1360 1
+ 103 195
+ 51 5
+ 118 1364
= 1365 1
+ 51 104
+ 51 666
= 1368 195
spec 744 1 745
refl 1367
law 1371
subst 1369 104 1357 1370 1372
+ 118 195
+ 51 119
= 1374 1375
+ 284 8
+ 5 684
= 1377 1378
all 1379
spec 34 103 283
spec 1380 51 1381
spec 1376 1 1382
subst 1366 1367 1358 1373 1383
= 1360 119
= 6 1
+ 1 51
spec 15 1 283
spec 14 51 1388
+ 5 51
= 1 1390
= 1390 1
+ 1 0
s 1393
+ 5 0
s 1395
= 1396 172
add0 1
law 1398
refl 1394
law 1400
subst 1397 1393 1 1399 1401
addS 1 0
law 1403
subst 1392 1394 172 1402 1404
refl 1387
law 1406
subst 1391 1387 172 1405 1407
subst 1386 1387 195 1389 1408
refl 1359
law 1410
subst 1385 172 195 1409 1411
subst 1362 1363 1358 1384 1412
subst 1361 1359 1358 1413 1411
+ 51 103
+ 1415 1
+ 51 118
+ 1417 5
= 1418 1
+ 1417 1
= 1420 1375
+ 1364 1
+ 51 8
= 1422 1423
all 1424
spec 23 51 283
spec 1425 103 1426
spec 1421 1 1427
subst 1419 1367 1358 1373 1428
= 1347 13
= 1305 1
+ 103 51
spec 744 51 745
+ 118 51
= 1 1434
= 1434 1
+ 103 0
s 1437
+ 118 0
s 1439
= 1440 172
add0 103
law 1442
refl 1438
law 1444
subst 1441 1437 103 1443 1445
addS 103 0
law 1447
subst 1436 1438 1293 1446 1448
refl 1432
law 1450
subst 1435 1432 1293 1449 1451
subst 1431 1432 1415 1433 1452
refl 1294
law 1454
subst 1430 1293 1415 1453 1455
subst 1348 1416 1358 1429 1456
subst 1348 1358 1359 1414 1457
subst 1355 172 5 1356 1458
subst 1348 137 17 1354 1459
mp 1295 1346 1460
intro 1461
mp 1345 283 1462
intro 1463
gen 1464
mp 175 1341 1465
intro 1466
dne 1467
mp 1298 283 1468
intro 1469
= 103 1
= 103 104
= 1 5
refl 1
law 1474
subst 1473 1 0 283 1475
= 1 1437
refl 1043
law 1478
subst 1477 1043 17 1045 1479
subst 1472 0 1 1476 1480
subst 1471 25 5 283 1481
mp 37 283 1482
intro 1483
dne 1484
mp 1298 283 1485
intro 1486
mp 171 1470 1487
intro 1488
dne 1489
mp 1298 283 1490
intro 1491
gen 1492
mp 98 283 1493
intro 1494
dne 1495
intro 1496
intro 1497
gen 1498
gen 1499
mp 190 1339 1500
intro 1501
imp 165 80
= 8 147
imp 1504 80
all 1505
imp 1506 80
imp 1503 1507
all 1508
imp 185 1509
all 1510
imp 93 80
imp 1512 261
all 1513
ind 185
mp 93 283 1035
intro 1516
dne 1517
intro 1518
gen 1519
mp 1514 1515 1520
= 25 1293
imp 1522 80
all 1523
imp 1524 80
= 8 1305
imp 1526 80
all 1527
imp 1528 80
spec 154 1 283
spec 153 17 1530
= 119 5
imp 1532 80
all 1533
imp 1534 80
imp 1535 80
= 8 118
imp 1537 80
all 1538
imp 1539 80
imp 1536 1540
spec 1541 1 283
= 1306 6
imp 1543 80
all 1544
imp 1545 80
imp 1535 1546
spec 154 17 283
spec 1547 1 1548
mp 112 1549 283
subst 1314 172 5 1356 1550
mp 1298 283 1551
intro 1552
mp 923 1542 1553
mp 927 1531 1554
subst 1529 172 5 1356 1555
mp 1525 283 1556
intro 1557
gen 1558
mp 175 1341 1559
intro 1560
dne 1561
mp 1507 283 1562
intro 1563
= 8 1293
imp 1565 80
all 1566
imp 1567 80
spec 93 6 283
subst 1568 0 1 1476 1569
mp 1507 283 1570
intro 1571
mp 171 1564 1572
intro 1573
dne 1574
intro 1575
gen 1576
intro 1577
gen 1578
mp 1511 1521 1579
mp 186 1502 1580
intro 1581
= 172 0
imp 1583 80
= 6 172
imp 1585 80
all 1586
imp 1587 80
imp 1584 1588
imp 177 1589
all 1590
= 0 0
imp 1592 80
= 0 172
imp 1594 80
all 1595
imp 1596 80
imp 1593 1597
ind 177
mp 1592 283 1180
intro 1600
dne 1601
intro 1602
mp 1598 1599 1603
= 172 172
spec 1586 1 283
refl 172
law 1607
mp 1605 1606 1608
intro 1609
intro 1610
intro 1611
gen 1612
mp 1591 1604 1613
mp 178 1582 1614
intro 1615
mp 165 1320 283
spec 101 1 283
spec 100 5 1618
subst 1053 5 1 283 1055
mp 1473 1619 1620
mp 183 1617 1621
mp 1291 1292 1622
intro 1623
intro 1624
gen 1625
gen 1626
mp 169 1616 1627
intro 1628
nz 1
law 1630
+ 5 172
= 1632 1395
+ 1 6
= 1634 1393
= 6 0
imp 1635 1636
+ 1 147
= 1638 13
= 147 5
imp 1639 1640
all 1641
spec 46 172 283
spec 1642 0 1643
spec 1637 5 1644
+ 17 6
= 1646 1
+ 147 5
= 1648 1
= 1 1043
add0 5
law 1651
refl 1395
law 1653
subst 1650 1395 5 1652 1654
subst 1649 5 1395 1655 283
+ 51 13
= 1 1648
+ 51 17
+ 1659 5
= 1660 1
+ 51 18
= 1662 195
refl 1423
law 1664
subst 1663 8 13 619 1665
+ 1659 1
+ 51 25
= 1667 1668
spec 1425 5 1426
spec 1669 1 1670
subst 1661 1423 1657 1666 1671
= 1648 13
= 147 1
spec 617 51 618
+ 17 51
= 1 1676
= 1676 1
s 1043
= 1679 172
refl 1396
law 1681
subst 1680 1395 5 1652 1682
addS 5 0
law 1684
subst 1678 1396 6 1683 1685
refl 1390
law 1687
subst 1677 1390 6 1686 1688
subst 1674 1390 1364 1675 1689
refl 7
law 1691
subst 1673 6 1364 1690 1692
subst 1649 1422 1657 1672 1693
subst 1658 7 1657 1694 1692
+ 5 195
+ 17 1364
= 1697 1
+ 17 195
= 1699 1668
+ 103 8
+ 5 104
= 1701 1702
all 1703
spec 34 5 283
spec 1704 51 1705
spec 1700 1 1706
subst 1698 1423 1657 1666 1707
= 1646 25
refl 1632
law 1710
subst 1709 172 195 1409 1711
subst 1647 1696 1657 1708 1712
subst 1647 1657 7 1695 1713
subst 1647 7 1395 1656 1714
mp 1633 1645 1715
mp 1583 1631 1716
mp 80 283 1717
intro 1718
gen 1719
mp 158 283 1720
intro 1721
dne 1722
intro 1723
gen 1724
mp 161 1629 1725
intro 1726
= 1294 147
imp 1728 80
all 1729
imp 1730 80
spec 1729 1 283
+ 1293 5
= 1733 172
= 1 137
refl 25
law 1736
subst 1735 25 5 283 1737
subst 1053 5 25 1738 1055
= 1733 1
+ 51 42
s 25
s 137
= 1 1743
= 1743 1
+ 42 51
+ 5 103
+ 1747 51
= 1748 1
+ 1 1659
= 1696 1423
spec 34 1 283
spec 33 51 1752
spec 1751 17 1753
+ 1 1676
+ 5 1432
= 1756 8
= 104 1357
spec 15 17 283
spec 1758 51 1759
refl 1755
law 1761
subst 1757 1676 1659 1760 1762
+ 1747 1
= 1764 1702
spec 23 1 283
spec 22 17 1766
spec 1765 51 1767
subst 1749 1755 1750 1763 1768
subst 1749 1750 1741 1754 1769
s 42
= 1 1748
+ 42 0
s 1773
+ 1747 0
s 1775
= 1776 172
add0 42
law 1778
refl 1774
law 1780
subst 1777 1773 42 1779 1781
addS 42 0
law 1783
subst 1749 1774 1771 1782 1784
refl 1746
law 1786
subst 1772 1746 1771 1785 1787
= 1743 172
spec 1758 1 1759
refl 1742
law 1791
subst 1789 25 42 1790 1792
subst 1745 1771 1746 1788 1793
subst 1745 1746 1741 1770 1794
subst 1744 1742 1741 1795 1792
+ 1415 5
= 1797 1
+ 51 137
= 1799 195
refl 1668
law 1801
subst 1800 25 42 1790 1802
= 1416 1367
spec 1425 17 1426
spec 1804 1 1805
subst 1798 1668 1741 1803 1806
= 1733 13
= 1293 1
= 1 1432
= 1432 1
= 1438 172
refl 1679
law 1813
subst 1812 1043 17 1045 1814
addS 17 0
law 1816
subst 1811 1679 147 1815 1817
refl 1676
law 1819
subst 1810 1676 147 1818 1820
subst 1809 1676 1659 1760 1821
refl 148
law 1823
subst 1808 147 1659 1822 1824
subst 1740 1667 1741 1807 1825
subst 1740 1741 1742 1796 1826
subst 1734 25 5 1739 1827
mp 149 1732 1828
intro 1829
mp 1731 283 1830
intro 1831
gen 1832
mp 98 283 1833
intro 1834
dne 1835
intro 1836
gen 1837
gen 1838
mp 155 1727 1839
intro 1840
spec 121 1 283
+ 104 5
= 1843 18
= 667 104
= 666 103
imp 1845 1846
+ 415 1
= 1848 8
= 415 5
imp 1849 1850
all 1851
spec 40 104 283
spec 1852 17 1853
spec 1847 5 1854
+ 666 17
= 1856 1
+ 1 1747
+ 1349 5
= 1 1859
= 1859 1
+ 17 118
+ 1862 5
= 1863 1
+ 5 1357
spec 1704 1 1705
spec 32 103 1866
+ 17 666
= 1868 25
refl 1702
law 1870
subst 1869 104 1357 1370 1871
+ 1862 1
+ 17 119
= 1873 1874
= 138 1701
all 1876
spec 23 5 283
spec 1877 103 1878
spec 1875 1 1879
subst 1864 1702 1865 1872 1880
subst 1864 1865 1858 1867 1881
= 1859 13
spec 744 5 745
refl 138
law 1885
subst 1883 137 1747 1884 1886
subst 1861 1764 1858 1882 1887
subst 1860 138 1858 1888 1886
+ 1357 5
+ 5 118
+ 1891 17
= 1892 1
+ 1 137
+ 5 1349
= 1895 8
refl 1894
law 1897
subst 1896 137 1747 1884 1898
+ 1891 1
+ 5 119
= 1900 1901
spec 22 103 1766
spec 1902 5 1903
subst 1893 1894 1858 1899 1904
= 1856 42
refl 1843
law 1907
subst 1906 104 1357 1370 1908
subst 1857 1890 1858 1905 1909
subst 1857 1858 138 1889 1910
subst 1857 138 18 283 1911
mp 1844 1855 1912
mp 105 1842 1913
intro 1914
mp 123 283 1915
intro 1916
gen 1917
mp 141 283 1918
intro 1919
dne 1920
intro 1921
gen 1922
gen 1923
gen 1924
mp 146 1841 1925
intro 1926
* 284 103
+ 1928 1
= 1929 124
imp 1930 80
all 1931
imp 1932 80
* 274 118
+ 1934 1
= 1935 1928
imp 1936 80
all 1937
imp 1938 80
* 5 103
+ 1940 582
+ 1928 1941
= 1942 124
spec 1937 1941 283
* 17 118
+ 1945 61
+ 1934 1946
* 1 103
= 1947 1948
= 1 284
+ 274 17
= 1 1951
refl 678
law 1953
subst 1952 678 118 283 1954
refl 118
law 1956
subst 1950 118 678 1955 1957
* 1951 5
+ 1945 1959
+ 1934 1960
* 1951 1
= 1961 1962
= 1 666
refl 104
law 1965
subst 1964 104 17 283 1966
subst 647 17 104 1967 649
= 1961 1
* 1 284
* 103 284
+ 1940 1971
+ 1970 1972
+ 61 1973
* 678 104
* 1951 666
= 1 1976
= 1976 1
+ 5 284
* 1979 1357
+ 17 274
* 1981 1891
= 1982 1
+ 61 1940
+ 1970 1971
+ 1984 1985
* 5 17
+ 1987 1945
* 5 274
* 118 274
+ 1989 1990
+ 1988 1991
= 1992 1
+ 1940 1985
+ 61 1994
+ 1945 1991
+ 1987 1996
+ 1987 1
= 1997 1998
+ 1989 1
+ 1945 2000
+ 1945 1
+ 1989 2002
= 2001 2003
+ 1971 8
+ 1971 1
+ 5 2006
= 2005 2007
all 2008
spec 34 1940 283
spec 2009 1970 2010
spec 2004 1971 2011
refl 1995
law 2013
subst 1999 1994 1973 2012 2014
+ 1988 1
+ 1987 2002
= 2016 2017
* 17 103
+ 2019 5
+ 2020 1
+ 2019 8
= 2021 2022
all 2023
spec 23 61 283
spec 2024 1940 2025
spec 2018 1985 2026
subst 1993 1995 1974 2015 2027
* 5 1357
* 284 1357
+ 2029 2030
* 17 1891
* 274 1891
+ 2032 2033
= 2034 1
+ 1984 2030
+ 1988 2033
= 2037 2016
= 2033 1
+ 597 1928
+ 363 1934
= 2041 1
+ 1970 1928
+ 1989 1934
= 2044 2000
* 1 274
= 642 2046
spec 63 284 283
spec 2047 103 2048
refl 2043
law 2050
subst 2045 1928 1971 2049 2051
+ 1 1934
= 2041 2053
spec 2047 1 2048
refl 2040
law 2056
subst 2054 597 1970 2055 2057
subst 2042 2043 1985 2052 2058
spec 984 1 985
spec 1122 103 2060
subst 2039 2040 1985 2059 2061
refl 2036
law 2063
subst 2038 2030 1985 2062 2064
+ 1 2033
= 2034 2066
= 2032 1
+ 56 1940
+ 66 1945
+ 1 1945
= 2070 2071
* 1 17
= 67 2073
spec 63 5 283
spec 2074 1 2075
refl 2069
law 2077
subst 2072 56 61 2076 2078
* 103 8
+ 126 218
= 2080 2081
all 2082
spec 71 5 283
spec 2083 1 2084
spec 69 103 2085
subst 2068 2069 1984 2079 2086
refl 2031
law 2088
subst 2067 2029 1984 2087 2089
subst 2035 2036 1986 2065 2090
* 1981 1
+ 67 642
= 2092 2093
* 137 1
+ 218 56
= 2095 2096
all 2097
spec 77 5 283
spec 2098 284 2099
spec 2094 1357 2100
subst 1983 2031 1986 2091 2101
subst 1983 1986 1974 2028 2102
* 1979 104
* 1981 666
= 2105 2092
refl 2104
law 2107
subst 2106 104 1357 1370 2108
* 1 666
= 1976 2110
+ 1 274
= 876 2112
spec 15 284 283
spec 2113 5 2114
refl 1975
law 2116
subst 2111 678 1979 2115 2117
subst 1978 2104 1980 2109 2118
subst 1978 1980 1974 2103 2119
subst 1977 1975 1974 2120 2117
+ 1970 1940
+ 61 2122
+ 1971 2123
+ 1989 1945
+ 1987 2125
+ 1990 2126
= 2127 1
+ 1971 2122
+ 61 2129
+ 1990 2125
+ 1987 2131
= 2132 1998
= 2131 1
+ 1971 1940
+ 1970 2135
+ 1990 1945
+ 1989 2137
= 2138 2000
+ 1990 1
+ 1 1990
= 2140 2141
spec 15 1971 283
spec 2142 1940 2143
refl 2136
law 2145
subst 2139 2135 1972 2144 2146
+ 1990 2000
+ 1989 2140
= 2148 2149
* 284 277
+ 2151 8
+ 2151 1
+ 5 2153
= 2152 2154
all 2155
spec 34 1971 283
spec 2156 1970 2157
spec 2150 1940 2158
subst 2134 2136 1973 2147 2159
refl 2130
law 2161
subst 2133 2129 1973 2160 2162
+ 1990 1998
+ 1987 2140
= 2164 2165
spec 2156 61 2157
spec 2166 2122 2167
subst 2128 2130 1974 2163 2168
* 678 1
+ 1940 2170
+ 1971 2171
+ 1990 1960
= 2173 2140
= 1960 1
+ 61 1970
+ 1940 2176
+ 1987 1989
+ 1945 2178
= 2179 1
+ 1940 1970
+ 61 2181
+ 1945 1989
+ 1987 2183
= 2184 1998
= 2002 2071
spec 15 1940 283
spec 2186 1970 2187
refl 2182
law 2189
subst 2185 2181 2122 2188 2190
+ 1945 1998
= 2192 2017
spec 2009 61 2010
spec 2193 1970 2194
subst 2180 2182 2123 2191 2195
= 1960 2002
= 1959 1
* 1979 1
* 1981 5
= 2200 1
+ 56 597
+ 66 363
= 2203 1
+ 61 597
+ 1987 363
= 2206 1998
refl 2205
law 2208
subst 2207 597 1970 2055 2209
= 2203 952
refl 2202
law 2212
subst 2211 56 61 2076 2213
subst 2204 2205 2176 2210 2214
spec 2094 1 2100
subst 2201 2202 2176 2215 2216
= 1959 61
refl 2170
law 2219
subst 2218 678 1979 2115 2220
subst 2198 2199 2176 2217 2221
refl 2171
law 2223
subst 2197 2170 2176 2222 2224
subst 2175 2177 2123 2196 2225
refl 2172
law 2227
subst 2174 2171 2123 2226 2228
+ 1 1960
= 1961 2230
+ 1928 2171
refl 2232
law 2233
subst 2231 1928 1971 2049 2234
subst 1969 2172 2124 2229 2235
subst 1969 2124 1974 2169 2236
subst 1969 1974 1975 2121 2237
subst 1963 104 17 1968 2238
subst 1949 678 118 1958 2239
mp 1943 1944 2240
intro 2241
mp 1939 283 2242
intro 2243
gen 2244
mp 107 283 2245
intro 2246
dne 2247
mp 1933 283 2248
intro 2249
gen 2250
mp 122 283 2251
intro 2252
dne 2253
intro 2254
intro 2255
gen 2256
gen 2257
gen 2258
gen 2259
mp 136 1927 2260
intro 2261
= 119 17
imp 2263 80
all 2264
imp 2265 80
= 684 103
imp 2267 80
all 2268
imp 2269 80
+ 118 8
= 2271 17
spec 2268 8 283
+ 284 18
= 2274 1
= 2274 13
= 1 118
= 1 415
refl 666
law 2279
subst 2278 666 103 283 2280
refl 103
law 2282
subst 2277 103 666 2281 2283
+ 1 1891
+ 415 5
= 1 2286
= 2286 1
+ 17 284
+ 2289 5
= 2290 1
+ 5 743
spec 32 118 1866
+ 17 678
= 2294 25
+ 1 284
= 684 2296
spec 15 118 283
spec 2297 1 2298
refl 1901
law 2300
subst 2295 119 743 2299 2301
+ 2289 1
+ 17 684
= 2303 2304
spec 1877 118 1878
spec 2305 1 2306
subst 2291 1901 2292 2302 2307
subst 2291 2292 2285 2293 2308
= 2286 13
spec 2297 5 2298
refl 667
law 2312
subst 2310 666 1891 2311 2313
subst 2288 1900 2285 2309 2314
subst 2287 667 2285 2315 2313
+ 118 13
+ 284 577
= 2318 1
+ 1 666
+ 5 415
= 2321 8
refl 2320
law 2323
subst 2322 666 1891 2311 2324
+ 274 8
+ 5 876
= 2326 2327
all 2328
spec 34 118 283
spec 2329 1 2330
spec 1379 5 2331
subst 2319 2320 2285 2325 2332
= 2274 684
refl 2271
law 2335
subst 2334 8 13 619 2336
subst 2275 2317 2285 2333 2337
subst 2275 2285 667 2316 2338
subst 2276 666 103 2284 2339
subst 2275 104 17 1968 2340
mp 2272 2273 2341
intro 2342
mp 2270 283 2343
intro 2344
gen 2345
mp 107 283 2346
intro 2347
dne 2348
mp 2266 283 2349
intro 2350
gen 2351
mp 107 283 2352
intro 2353
dne 2354
intro 2355
intro 2356
gen 2357
gen 2358
gen 2359
mp 117 2262 2360
intro 2361
= 1395 1
spec 97 0 283
= 1043 1
subst 2365 5 1 283 1652
mp 2363 2364 2366
intro 2367
intro 2368
gen 2369
gen 2370
mp 102 2362 2371
intro 2372
spec 91 1 283
spec 3 1 283
mp 3 2374 2375
intro 2376
gen 2377
mp 94 2373 2378
intro 2379
= 1393 1
spec 86 0 283
mp 2381 2382 1399
intro 2383
gen 2384
mp 89 2380 2385
intro 2386
* 1 0
= 2388 0
spec 81 0 283
mul0 1
law 2391
mp 2389 2390 2392
intro 2393
gen 2394
mp 84 2387 2395
intro 2396
* 237 5
= 2398 1
* 1 18
* 5 237
= 2401 1
+ 2073 61
+ 1940 1987
= 2404 1
+ 67 61
+ 126 1987
+ 126 1
= 2407 2408
spec 63 1 283
spec 62 5 2410
refl 2406
law 2412
subst 2409 61 56 2411 2413
+ 1 1987
= 2404 2415
spec 62 17 2410
refl 2403
law 2418
subst 2416 2073 67 2417 2419
subst 2405 2406 74 2414 2420
* 5 104
+ 1940 56
= 2422 2423
spec 71 1 283
spec 70 17 2425
spec 2424 5 2426
subst 2402 2403 74 2421 2427
* 237 1
* 1 237
= 2429 2430
spec 63 18 283
spec 2431 1 2432
subst 2399 2400 74 2428 2433
gen 2434
gen 2435
gen 2436
mp 78 2397 2437
intro 2438
* 17 1632
* 17 172
+ 66 2441
= 2440 2442
imp 69 2443
all 2444
* 5 1393
* 5 0
+ 56 2447
= 2446 2448
ind 69
* 17 1395
= 2451 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 2455 2456
* 17 0
= 1 2458
mul0 5
law 2460
refl 2447
law 2462
subst 2459 2447 0 2461 2463
refl 2454
law 2465
subst 2457 0 2447 2464 2466
= 1 2455
add0 56
law 2469
subst 2468 2454 56 2470 2466
subst 2453 2454 2448 2467 2471
= 2451 67
refl 2446
law 2474
subst 2473 1393 1 1399 2475
subst 2452 56 2448 2472 2476
mp 2449 2450 2477
* 103 1646
= 2479 1
* 17 9
s 18
* 103 2482
= 2483 1
+ 65 17
* 103 18
+ 2486 103
= 2487 1
+ 68 17
+ 401 126
+ 2490 103
= 2491 1
+ 67 17
+ 66 2493
+ 126 103
+ 401 2495
+ 401 1
= 2496 2497
* 103 6
= 1 2499
mulS 17 1
law 2501
refl 2441
law 2503
subst 2500 2441 2493 2502 2504
refl 2494
law 2506
subst 2498 2493 2441 2505 2507
+ 2490 1
+ 401 2408
= 2509 2510
+ 349 5
+ 2512 1
+ 349 8
= 2513 2514
all 2515
spec 23 66 283
spec 2516 67 2517
spec 2511 17 2518
subst 2492 2494 2442 2508 2519
= 2487 1357
refl 2485
law 2522
subst 2521 65 68 283 2523
subst 2488 2489 2442 2520 2524
mulS 17 8
law 2526
subst 2484 2485 2442 2525 2527
= 2479 218
addS 5 1
law 2530
refl 2440
law 2532
subst 2529 1632 9 2531 2533
subst 2480 2481 2442 2528 2534
intro 2535
gen 2536
mp 2445 2478 2537
gen 2538
gen 2539
mp 72 2439 2540
intro 2541
* 5 172
* 172 5
= 2543 2544
imp 62 2545
all 2546
= 2388 48
ind 62
= 2447 1
* 0 5
= 1 2551
spec 49 1 283
refl 48
law 2554
subst 2552 48 0 2553 2555
subst 2550 0 48 2556 2392
mp 2548 2549 2557
* 17 6
= 2559 1
+ 56 5
+ 66 17
= 2562 1
+ 61 5
* 6 17
= 1 2565
spec 59 1 283
spec 58 5 2567
refl 2544
law 2569
subst 2566 2544 2564 2568 2570
= 2562 42
refl 2561
law 2573
subst 2572 56 61 283 2574
subst 2563 2564 2544 2571 2575
mulS 5 1
law 2577
subst 2560 2561 2544 2576 2578
intro 2579
gen 2580
mp 2547 2558 2581
gen 2582
mp 64 2542 2583
intro 2584
* 6 172
+ 2543 172
= 2586 2587
imp 58 2588
all 2589
* 172 0
+ 2388 0
= 2591 2592
ind 58
* 6 0
= 2595 1
+ 2447 0
= 1 2597
add0 2388
law 2599
refl 2592
law 2601
subst 2598 2592 2388 2600 2602
= 1 2447
refl 2388
law 2605
subst 2604 2388 0 2392 2606
subst 1150 2388 2592 2603 2607
mul0 172
law 2609
subst 2596 0 2592 2608 2610
mp 2593 2594 2611
* 147 6
= 2613 1
+ 55 6
* 147 5
+ 2616 147
= 2617 1
+ 57 6
+ 66 5
+ 2620 147
= 2621 1
+ 57 5
s 2623
+ 2620 17
s 2625
= 2626 1
+ 2561 1
s 2628
+ 2562 5
s 2630
= 2631 1
+ 2561 172
+ 2562 6
= 2634 1634
= 1 2559
refl 2543
law 2637
subst 2636 2543 2561 2578 2638
refl 2633
law 2640
subst 2635 2561 2543 2639 2641
= 1 2634
addS 2561 1
law 2644
subst 2643 2633 2629 2645 2641
subst 2632 2633 2587 2642 2646
= 2626 172
+ 2620 1
+ 2456 5
= 2649 2650
+ 401 5
+ 2652 1
+ 2497 5
= 2653 2654
all 2655
spec 29 56 283
spec 2656 1 2657
spec 2651 5 2658
refl 2624
law 2660
subst 2648 2623 2628 2659 2661
subst 2627 2629 2587 2647 2662
addS 57 5
law 2664
subst 2622 2624 2587 2663 2665
= 2617 1638
refl 2615
law 2668
subst 2667 55 57 283 2669
subst 2618 2619 2587 2666 2670
mulS 6 1
law 2672
subst 2614 2615 2587 2671 2673
intro 2674
gen 2675
mp 2590 2612 2676
gen 2677
mp 60 2585 2678
intro 2679
* 51 172
= 2681 172
imp 53 2682
all 2683
* 51 0
= 2685 0
ind 53
mul0 51
law 2688
mp 2686 2687 2689
* 51 6
= 2691 1
+ 52 51
* 51 5
+ 2694 51
= 2695 1
+ 52 0
s 2697
+ 2694 0
s 2699
= 2700 1
s 52
s 2694
= 2703 172
refl 2702
law 2705
subst 2704 52 1 283 2706
= 2700 172
add0 52
law 2709
refl 2698
law 2711
subst 2708 2697 52 2710 2712
subst 2701 2702 172 2707 2713
addS 52 0
law 2715
subst 2696 2698 172 2714 2716
mulS 51 1
law 2718
subst 2692 2693 172 2717 2719
intro 2720
gen 2721
mp 2684 2690 2722
mp 54 2680 2723
intro 2724
* 0 172
= 2726 0
imp 49 2727
all 2728
* 0 0
= 2730 0
ind 49
mul0 0
law 2733
mp 2731 2732 2734
* 0 6
= 2736 1
+ 48 0
+ 2551 0
= 2739 1
add0 48
law 2741
subst 2740 48 0 283 2742
mulS 0 1
law 2744
subst 2737 2738 0 2743 2745
intro 2746
gen 2747
mp 2729 2735 2748
mp 50 2725 2749
intro 2750
= 104 25
= 103 17
imp 2752 2753
= 119 8
= 118 5
imp 2755 2756
all 2757
spec 40 17 283
spec 2758 5 2759
spec 2754 1 2760
= 137 1
= 1747 1
spec 14 5 1388
subst 2763 13 8 2764 283
subst 2762 42 8 2765 1790
mp 36 2761 2766
intro 2767
gen 2768
gen 2769
gen 2770
mp 47 2751 2771
intro 2772
+ 17 172
= 2774 1632
imp 2775 37
imp 38 2776
all 2777
= 1395 1393
imp 2779 95
ind 38
subst 2365 1393 1 1399 283
subst 1321 1395 1 2782 1655
intro 2783
mp 2780 2781 2784
= 1742 9
inj 25 8
law 2787
+ 103 6
= 2789 1
subst 2790 1632 9 2531 283
= 1 2789
addS 17 1
law 2793
refl 2774
law 2795
subst 2792 2774 1742 2794 2796
subst 1745 2774 9 2791 2797
mp 2786 2788 2798
mp 36 283 2799
intro 2800
intro 2801
gen 2802
mp 2778 2785 2803
gen 2804
gen 2805
mp 41 2773 2806
intro 2807
+ 103 18
= 2809 1
+ 237 5
= 2811 1
+ 577 1
+ 733 1
+ 17 104
= 2814 2815
spec 1877 17 1878
spec 2816 1 2817
= 2811 13
spec 1758 5 1759
refl 19
law 2821
subst 2819 18 577 2820 2822
subst 2812 2813 31 2818 2823
= 1 2811
+ 237 1
+ 103 25
= 2826 2827
= 667 2271
all 2829
spec 23 17 283
spec 2830 5 2831
spec 2828 1 2832
subst 2825 19 20 2833 2822
subst 2810 19 31 2824 2834
gen 2835
gen 2836
gen 2837
mp 35 2808 2838
intro 2839
+ 17 13
+ 137 17
= 1 2842
spec 2830 1 2831
spec 1876 5 2844
refl 26
law 2846
subst 2843 26 2841 2845 2847
= 2809 104
refl 20
law 2850
subst 2849 8 13 619 2851
subst 2810 2841 26 2848 2852
subst 2812 20 26 2853 2833
gen 2854
gen 2855
gen 2856
mp 30 2840 2857
intro 2858
+ 18 172
+ 17 1632
= 2860 2861
imp 21 2862
all 2863
+ 8 0
+ 5 1393
= 2865 2866
ind 21
+ 18 0
= 2869 1
= 18 25
= 1 1395
refl 1393
law 2873
subst 2872 1393 1 1399 2874
refl 8
law 2876
subst 2871 1 1393 2875 2877
add0 8
law 2879
subst 2870 8 2866 2878 2880
mp 2867 2868 2881
+ 237 6
= 2883 1
s 19
s 2811
= 2886 1
s 20
s 2809
= 2889 1
+ 17 9
+ 103 2482
= 2892 104
= 1 1646
subst 2894 1632 9 2531 1711
refl 2891
law 2896
subst 2893 9 1632 2895 2897
= 1 2892
addS 17 8
law 2900
subst 2899 2891 2888 2901 2897
subst 2890 2891 2861 2898 2902
= 2886 172
refl 2885
law 2905
subst 2904 19 20 283 2906
subst 2887 2888 2861 2903 2907
addS 18 1
law 2909
subst 2884 2885 2861 2908 2910
intro 2911
gen 2912
mp 2864 2882 2913
gen 2914
gen 2915
mp 24 2859 2916
intro 2917
+ 172 5
= 1632 2919
imp 14 2920
all 2921
= 1393 2
ind 14
= 1 668
refl 2
law 2926
subst 2925 2 1 2375 2927
subst 2363 1 2 2928 1399
mp 2923 2924 2929
= 2482 1
s 13
+ 6 17
= 1 2933
spec 11 1 283
spec 10 5 2935
refl 2919
law 2937
subst 2934 2919 2932 2936 2938
= 2482 172
refl 9
law 2941
subst 2940 8 13 283 2942
subst 2931 2932 2919 2939 2943
subst 1647 9 2919 2944 2531
intro 2945
gen 2946
mp 2922 2930 2947
gen 2948
mp 16 2918 2949
intro 2950
+ 6 172
s 1632
= 2952 2953
imp 10 2954
all 2955
+ 172 0
= 2957 1394
ind 10
+ 6 0
= 2960 1
subst 1585 1 1393 2875 1608
add0 172
law 2963
subst 2961 172 1394 2962 2964
mp 2958 2959 2965
+ 147 6
= 2967 1
s 7
s 1648
= 2970 1
s 9
s 2482
= 2973 172
refl 2972
law 2975
subst 2974 9 1632 2895 2976
= 2970 172
refl 2969
law 2979
subst 2978 7 9 283 2980
subst 2971 2972 2953 2977 2981
addS 6 1
law 2983
subst 2968 2969 2953 2982 2984
intro 2985
gen 2986
mp 2956 2966 2987
gen 2988
mp 12 2951 2989
intro 2990
+ 0 172
= 2992 172
imp 3 2993
all 2994
+ 0 0
= 2996 0
ind 3
add0 0
law 2999
mp 2997 2998 3000
+ 0 6
= 3002 1
s 2
s 668
= 3005 172
refl 3004
law 3007
subst 3006 2 1 283 3008
addS 0 1
law 3010
subst 3003 3004 172 3009 3011
intro 3012
gen 3013
mp 2995 3001 3014
mp 4 2991 3015"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 13 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((n0 + n2) + n5) = ((n1 + n3) + n4)) → (((∀ n7 : Nat, (((n6 * n7) = (n2 + n3)) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = (n4 + n5)) → False)) → False) → ((∀ n7 : Nat, (((n6 * n7) = (n0 + n1)) → False)) → False)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((n0 + n2) + n5) = ((n1 + n3) + n4)) → ((∃ n7 : Nat, ((n6 * n7) = (n2 + n3))) → ((∃ n7 : Nat, ((n6 * n7) = (n4 + n5))) → (∃ n7 : Nat, ((n6 * n7) = (n0 + n1)))))))))))))))) :=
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
