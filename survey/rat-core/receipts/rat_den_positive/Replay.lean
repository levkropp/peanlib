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
  peanis_table% "v n0
z
= 0 1
bot
imp 2 3
s 1
+ 5 0
v n1
= 6 7
imp 8 3
all 9
imp 10 3
imp 4 11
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
* 0 1
= 36 0
all 37
s 0
* 1 39
= 40 1
all 41
* 39 1
= 43 1
all 44
* 6 1
* 5 1
+ 47 1
= 46 48
all 49
all 50
* 1 5
= 47 52
all 53
all 54
* 17 8
* 17 5
* 17 1
+ 57 58
= 56 59
all 60
all 61
all 62
* 18 1
+ 58 47
= 64 65
all 66
all 67
all 68
* 57 1
* 17 47
= 70 71
all 72
all 73
all 74
= 2 5
bot
imp 76 77
all 78
imp 79 77
all 80
= 1 0
imp 82 77
s 1
= 5 84
imp 85 77
all 86
imp 87 77
imp 83 88
all 89
= 25 5
imp 91 77
all 92
imp 93 77
= 5 1
imp 95 77
s 17
+ 97 1
= 98 5
imp 99 77
all 100
imp 101 77
imp 96 102
imp 94 103
all 104
all 105
= 0 1
imp 107 77
+ 39 1
= 109 5
imp 110 77
all 111
imp 112 77
imp 108 113
imp 80 114
hyp
spec 105 0 116
spec 115 1 117
spec 80 1 116
mp 80 118 119
refl 0
law 121
subst 82 0 1 116 122
mp 82 116 123
intro 124
mp 108 120 125
intro 126
gen 127
intro 128
v n3
s 130
+ 131 1
= 132 17
imp 133 77
all 134
imp 135 77
spec 89 1 116
mp 83 137 116
v n4
s 139
+ 140 1
= 141 130
imp 142 77
all 143
imp 144 77
spec 143 1 116
+ 140 5
= 147 1
+ 130 5
= 1 130
+ 139 17
= 1 151
refl 149
law 153
subst 152 149 17 116 154
refl 17
law 156
subst 150 17 149 155 157
+ 139 1
= 147 159
= 1 17
refl 5
law 162
subst 161 5 84 116 163
+ 1 130
+ 39 165
+ 130 84
+ 139 6
= 1 168
= 168 1
+ 130 109
+ 39 5
+ 139 172
= 173 1
+ 130 1
+ 39 175
+ 139 5
+ 39 177
= 178 109
+ 1 139
= 159 180
spec 15 130 116
spec 181 1 182
refl 176
law 184
subst 179 175 165 183 185
+ 139 109
+ 39 159
= 187 188
v n5
+ 190 8
+ 190 1
+ 5 192
= 191 193
all 194
spec 34 130 116
spec 195 39 196
spec 189 1 197
subst 174 176 166 186 198
= 168 159
= 6 1
+ 1 39
spec 15 1 116
spec 14 39 203
+ 5 39
= 1 205
= 205 1
+ 1 0
s 208
+ 5 0
s 210
= 211 84
add0 1
law 213
refl 209
law 215
subst 212 208 1 214 216
addS 1 0
law 218
subst 207 209 84 217 219
refl 202
law 221
subst 206 202 84 220 222
subst 201 202 109 204 223
refl 167
law 225
subst 200 84 109 224 226
subst 170 171 166 199 227
subst 169 167 166 228 226
+ 39 130
+ 230 1
+ 39 139
+ 232 5
= 233 1
+ 232 1
= 235 188
+ 172 1
+ 39 8
= 237 238
all 239
spec 23 39 116
spec 240 130 241
spec 236 1 242
subst 234 176 166 186 243
= 147 13
= 140 1
+ 130 39
spec 181 39 182
+ 139 39
= 1 249
= 249 1
+ 130 0
s 252
+ 139 0
s 254
= 255 84
add0 130
law 257
refl 253
law 259
subst 256 252 130 258 260
addS 130 0
law 262
subst 251 253 131 261 263
refl 247
law 265
subst 250 247 131 264 266
subst 246 247 230 248 267
refl 132
law 269
subst 245 131 230 268 270
subst 148 231 166 244 271
subst 148 166 167 229 272
subst 160 84 5 164 273
subst 148 149 17 158 274
mp 133 146 275
intro 276
mp 145 116 277
intro 278
gen 279
mp 87 138 280
intro 281
dne 282
mp 136 116 283
intro 284
= 17 5
= 130 1
= 130 175
= 1 5
refl 1
law 290
subst 289 1 0 116 291
= 1 252
+ 17 0
add0 17
law 295
refl 294
law 297
subst 293 294 17 296 298
subst 288 0 1 292 299
subst 287 25 5 116 300
mp 286 116 301
intro 302
dne 303
mp 136 116 304
intro 305
mp 83 285 306
intro 307
dne 308
mp 136 116 309
intro 310
gen 311
mp 93 116 312
intro 313
dne 314
intro 315
intro 316
gen 317
gen 318
mp 106 129 319
intro 320
= 84 0
imp 322 77
= 6 84
imp 324 77
all 325
imp 326 77
imp 323 327
imp 89 328
all 329
= 0 0
imp 331 77
= 0 84
imp 333 77
all 334
imp 335 77
imp 332 336
ind 89
mp 331 116 122
intro 339
dne 340
intro 341
mp 337 338 342
= 84 84
spec 325 1 116
refl 84
law 346
mp 344 345 347
intro 348
intro 349
intro 350
gen 351
mp 330 343 352
mp 90 321 353
intro 354
spec 78 1 116
spec 3 1 116
mp 3 356 357
intro 358
gen 359
mp 81 355 360
intro 361
* 57 84
* 5 84
* 17 364
= 363 365
imp 72 366
all 367
* 47 0
* 1 0
* 5 370
= 369 371
ind 72
* 57 0
= 374 1
* 5 0
* 17 0
= 377 58
= 1 376
mul0 1
law 380
refl 370
law 382
subst 379 370 0 381 383
refl 376
law 385
subst 378 0 370 384 386
= 1 377
mul0 5
law 389
subst 388 376 0 390 386
subst 107 376 371 387 391
mul0 47
law 393
subst 375 0 371 392 394
mp 372 373 395
* 130 17
* 397 6
= 398 1
+ 70 57
* 397 5
+ 401 397
= 402 1
+ 71 57
* 130 57
+ 405 397
= 406 1
+ 47 5
* 17 408
+ 57 17
* 130 410
* 130 1
= 411 412
* 17 6
= 1 414
mulS 5 1
law 416
refl 364
law 418
subst 415 364 408 417 419
refl 409
law 421
subst 413 408 364 420 422
= 1 411
+ 57 1
* 130 425
+ 405 412
= 426 427
* 139 8
* 139 5
* 139 1
+ 430 431
= 429 432
all 433
spec 62 17 116
spec 434 47 435
spec 428 5 436
subst 424 409 404 437 422
subst 407 409 365 423 438
+ 1 397
= 402 440
refl 400
law 442
subst 441 70 71 116 443
subst 403 404 365 439 444
mulS 57 1
law 446
subst 399 400 365 445 447
intro 448
gen 449
mp 368 396 450
gen 451
gen 452
mp 75 362 453
intro 454
+ 130 17
* 456 5
= 457 1
* 1 18
* 5 456
= 460 1
* 1 17
+ 462 52
* 5 130
* 5 17
+ 464 465
= 466 1
+ 58 52
* 130 5
+ 469 465
+ 469 1
= 470 471
spec 54 1 116
spec 53 5 473
refl 468
law 475
subst 472 52 47 474 476
+ 1 465
= 466 478
spec 53 17 473
refl 463
law 481
subst 479 462 58 480 482
subst 467 468 65 477 483
* 5 175
+ 464 47
= 485 486
spec 62 1 116
spec 61 17 488
spec 487 5 489
subst 461 463 65 484 490
* 456 1
* 1 456
= 492 493
spec 54 18 116
spec 494 1 495
subst 458 459 65 491 496
gen 497
gen 498
gen 499
mp 69 455 500
intro 501
+ 5 84
* 17 503
* 17 84
+ 57 505
= 504 506
imp 60 507
all 508
* 5 208
+ 47 376
= 510 511
ind 60
* 17 210
= 514 1
= 57 1
+ 47 0
+ 57 0
= 518 425
refl 517
law 520
subst 519 0 376 391 521
= 1 518
add0 47
law 524
subst 523 517 47 525 521
subst 516 517 511 522 526
= 514 58
refl 510
law 529
subst 528 208 1 214 530
subst 515 47 511 527 531
mp 512 513 532
+ 17 6
* 130 534
= 535 1
* 17 9
s 18
* 130 538
= 539 1
+ 56 17
* 130 18
+ 542 130
= 543 1
+ 59 17
+ 397 469
+ 546 130
= 547 1
+ 58 17
+ 57 549
+ 469 130
+ 397 551
+ 397 1
= 552 553
* 130 6
= 1 555
mulS 17 1
law 557
refl 505
law 559
subst 556 505 549 558 560
refl 550
law 562
subst 554 549 505 561 563
+ 546 1
+ 397 471
= 565 566
* 139 130
+ 568 5
+ 569 1
+ 568 8
= 570 571
all 572
spec 23 57 116
spec 573 58 574
spec 567 17 575
subst 548 550 506 564 576
= 543 165
refl 541
law 579
subst 578 56 59 116 580
subst 544 545 506 577 581
mulS 17 8
law 583
subst 540 541 506 582 584
= 535 412
addS 5 1
law 587
refl 504
law 589
subst 586 503 9 588 590
subst 536 537 506 585 591
intro 592
gen 593
mp 509 533 594
gen 595
gen 596
mp 63 502 597
intro 598
* 84 5
= 364 600
imp 53 601
all 602
= 370 36
ind 53
= 376 1
* 0 5
= 1 607
spec 37 1 116
refl 36
law 610
subst 608 36 0 609 611
subst 606 0 36 612 381
mp 604 605 613
= 414 1
= 410 1
+ 52 5
* 6 17
= 1 618
spec 50 1 116
spec 49 5 620
refl 600
law 622
subst 619 600 617 621 623
+ 1 17
= 410 625
refl 408
law 627
subst 626 47 52 116 628
subst 616 617 600 624 629
subst 615 408 600 630 417
intro 631
gen 632
mp 603 614 633
gen 634
mp 55 599 635
intro 636
* 6 84
+ 364 84
= 638 639
imp 49 640
all 641
* 84 0
+ 370 0
= 643 644
ind 49
* 6 0
= 647 1
+ 376 0
= 1 649
add0 370
law 651
refl 644
law 653
subst 650 644 370 652 654
subst 107 370 644 655 384
mul0 84
law 657
subst 648 0 644 656 658
mp 645 646 659
* 97 6
= 661 1
+ 46 6
* 97 5
+ 664 97
= 665 1
+ 48 6
+ 57 5
+ 668 97
= 669 1
+ 48 5
s 671
+ 668 17
s 673
= 674 1
+ 408 1
s 676
+ 410 5
s 678
= 679 1
+ 408 84
+ 410 6
+ 1 6
= 682 683
refl 681
law 685
subst 684 408 364 420 686
= 1 682
addS 408 1
law 689
subst 688 681 677 690 686
subst 680 681 639 687 691
= 674 84
+ 668 1
+ 425 5
= 694 695
+ 397 5
+ 697 1
+ 553 5
= 698 699
all 700
spec 29 47 116
spec 701 1 702
spec 696 5 703
refl 672
law 705
subst 693 671 676 704 706
subst 675 677 639 692 707
addS 48 5
law 709
subst 670 672 639 708 710
+ 1 97
= 665 712
refl 663
law 714
subst 713 46 48 116 715
subst 666 667 639 711 716
mulS 6 1
law 718
subst 662 663 639 717 719
intro 720
gen 721
mp 642 660 722
gen 723
mp 51 637 724
intro 725
* 39 84
= 727 84
imp 44 728
all 729
* 39 0
= 731 0
ind 44
mul0 39
law 734
mp 732 733 735
* 39 6
= 737 1
+ 43 39
* 39 5
+ 740 39
= 741 1
+ 43 0
s 743
+ 740 0
s 745
= 746 1
s 43
s 740
= 749 84
refl 748
law 751
subst 750 43 1 116 752
= 746 84
add0 43
law 755
refl 744
law 757
subst 754 743 43 756 758
subst 747 748 84 753 759
addS 43 0
law 761
subst 742 744 84 760 762
mulS 39 1
law 764
subst 738 739 84 763 765
intro 766
gen 767
mp 730 736 768
mp 45 726 769
intro 770
* 5 39
= 772 1
+ 370 1
+ 376 5
= 775 1
= 775 13
refl 774
law 778
subst 777 370 0 381 779
subst 776 2 1 357 780
mulS 1 0
law 782
subst 773 774 1 781 783
gen 784
mp 42 771 785
intro 786
* 0 84
= 788 0
imp 37 789
all 790
* 0 0
= 792 0
ind 37
mul0 0
law 795
mp 793 794 796
* 0 6
= 798 1
+ 36 0
+ 607 0
= 801 1
add0 36
law 803
subst 802 36 0 116 804
mulS 0 1
law 806
subst 799 800 0 805 807
intro 808
gen 809
mp 791 797 810
mp 38 787 811
intro 812
+ 130 18
= 814 1
+ 456 5
= 816 1
+ 5 17
+ 818 1
+ 17 130
+ 820 1
+ 17 175
= 821 822
+ 149 1
+ 130 8
= 824 825
all 826
spec 23 5 116
spec 827 17 828
spec 823 1 829
= 816 13
= 175 165
spec 15 17 116
spec 832 5 833
refl 19
law 835
subst 831 18 818 834 836
subst 817 819 31 830 837
= 1 816
+ 456 1
+ 130 25
= 840 841
+ 177 1
+ 139 8
= 843 844
all 845
spec 23 17 116
spec 846 5 847
spec 842 1 848
subst 839 19 20 849 836
subst 815 19 31 838 850
gen 851
gen 852
gen 853
mp 35 813 854
intro 855
+ 17 13
+ 149 17
= 1 858
spec 846 1 847
spec 826 5 860
refl 26
law 862
subst 859 26 857 861 863
= 814 175
= 25 625
spec 15 5 116
spec 866 1 867
refl 20
law 869
subst 865 8 13 868 870
subst 815 857 26 864 871
subst 817 20 26 872 849
gen 873
gen 874
gen 875
mp 30 856 876
intro 877
+ 18 84
+ 17 503
= 879 880
imp 21 881
all 882
+ 8 0
+ 5 208
= 884 885
ind 21
+ 18 0
= 888 1
= 18 25
= 1 210
refl 208
law 892
subst 891 208 1 214 893
refl 8
law 895
subst 890 1 208 894 896
add0 8
law 898
subst 889 8 885 897 899
mp 886 887 900
+ 456 6
= 902 1
s 19
s 816
= 905 1
s 20
s 814
= 908 1
+ 17 9
+ 130 538
= 911 175
= 1 534
refl 503
law 914
subst 913 503 9 588 915
refl 910
law 917
subst 912 9 503 916 918
= 1 911
addS 17 8
law 921
subst 920 910 907 922 918
subst 909 910 880 919 923
= 905 84
refl 904
law 926
subst 925 19 20 116 927
subst 906 907 880 924 928
addS 18 1
law 930
subst 903 904 880 929 931
intro 932
gen 933
mp 883 901 934
gen 935
gen 936
mp 24 878 937
intro 938
+ 84 5
= 503 940
imp 14 941
all 942
= 208 2
ind 14
= 210 1
+ 0 5
= 1 947
refl 2
law 949
subst 948 2 1 357 950
subst 946 1 2 951 214
mp 944 945 952
= 534 1
= 538 1
s 13
+ 6 17
= 1 957
spec 11 1 116
spec 10 5 959
refl 940
law 961
subst 958 940 956 960 962
= 538 84
refl 9
law 965
subst 964 8 13 116 966
subst 955 956 940 963 967
subst 954 9 940 968 588
intro 969
gen 970
mp 943 953 971
gen 972
mp 16 939 973
intro 974
+ 6 84
s 503
= 976 977
imp 10 978
all 979
+ 84 0
= 981 209
ind 10
+ 6 0
= 984 1
subst 324 1 208 894 347
add0 84
law 987
subst 985 84 209 986 988
mp 982 983 989
+ 97 6
= 991 1
s 7
+ 97 5
s 994
= 995 1
s 9
s 538
= 998 84
refl 997
law 1000
subst 999 9 503 916 1001
= 995 84
refl 993
law 1004
subst 1003 7 9 116 1005
subst 996 997 977 1002 1006
addS 6 1
law 1008
subst 992 993 977 1007 1009
intro 1010
gen 1011
mp 980 990 1012
gen 1013
mp 12 975 1014
intro 1015
+ 0 84
= 1017 84
imp 3 1018
all 1019
+ 0 0
= 1021 0
ind 3
add0 0
law 1024
mp 1022 1023 1025
+ 0 6
= 1027 1
s 2
s 947
= 1030 84
refl 1029
law 1032
subst 1031 2 1 116 1033
addS 0 1
law 1035
subst 1028 1029 84 1034 1036
intro 1037
gen 1038
mp 1020 1026 1039
mp 4 1016 1040"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (((n0 = 0) → False) → ((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((n0 = 0) → False) → (∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)))) :=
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
