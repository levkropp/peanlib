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
v n6
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n5
= 3 10
imp 11 6
all 12
imp 13 6
v n3
* 10 15
v n9
= 16 17
v n2
* 10 19
v n8
= 20 21
v n4
v n1
* 23 24
v n7
= 25 26
* 23 2
= 28 4
* 17 4
* 26 21
= 30 31
* 15 2
* 24 19
= 33 34
imp 32 35
imp 35 32
imp 37 6
imp 36 38
imp 39 6
imp 29 40
imp 27 41
imp 22 42
imp 18 43
imp 14 44
imp 9 45
all 46
all 47
all 48
all 49
all 50
all 51
all 52
all 53
all 54
all 55"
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
* 66 1
* 17 56
= 79 80
all 81
all 82
all 83
= 8 5
bot
imp 85 86
all 87
imp 88 86
all 89
= 2 5
imp 91 86
all 92
imp 93 86
all 94
= 5 1
= 25 5
imp 97 86
all 98
imp 99 86
imp 96 100
all 101
all 102
v n3
+ 104 1
= 105 17
imp 106 86
all 107
imp 108 86
= 105 5
imp 110 86
all 111
imp 112 86
imp 100 113
imp 109 114
all 115
all 116
all 117
v n4
+ 119 1
= 120 104
imp 121 86
all 122
imp 123 86
+ 119 17
+ 125 1
+ 104 5
= 126 127
imp 128 86
all 129
imp 130 86
imp 100 131
imp 124 132
all 133
all 134
all 135
all 136
* 119 17
+ 138 1
* 104 5
= 139 140
imp 141 86
all 142
imp 143 86
imp 100 144
imp 124 145
all 146
all 147
all 148
all 149
s 17
+ 151 1
= 152 6
imp 153 86
all 154
imp 155 86
imp 100 156
all 157
all 158
= 7 5
imp 160 86
all 161
imp 162 86
imp 163 86
all 164
= 152 5
imp 166 86
all 167
imp 168 86
imp 96 86
imp 169 170
all 171
all 172
= 1 0
imp 174 86
s 1
= 5 176
imp 177 86
all 178
imp 179 86
imp 175 180
all 181
imp 100 86
= 8 17
imp 184 86
all 185
imp 186 86
imp 183 187
all 188
all 189
imp 170 169
imp 100 191
all 192
all 193
imp 187 96
imp 100 195
all 196
all 197
= 7 17
imp 199 86
all 200
imp 201 86
imp 183 202
all 203
all 204
imp 169 86
imp 206 187
all 207
all 208
s 119
+ 210 1
= 211 104
imp 212 86
all 213
imp 214 86
+ 51 1
= 216 17
imp 217 86
all 218
imp 219 86
s 138
+ 221 1
= 222 140
imp 223 86
all 224
imp 225 86
imp 100 226
imp 220 227
imp 215 228
all 229
all 230
all 231
all 232
= 216 104
imp 234 86
all 235
imp 236 86
= 66 67
imp 238 96
imp 237 239
all 240
all 241
all 242
= 216 5
imp 244 86
all 245
imp 246 86
= 216 66
imp 248 86
all 249
imp 250 86
imp 247 251
imp 220 252
all 253
all 254
* 104 1
* 5 17
= 256 257
v n9
v n6
* 259 260
v n7
v n8
* 262 263
= 261 264
imp 258 265
imp 265 258
hyp
v n5
* 269 119
* 270 256
* 270 257
= 271 272
* 260 269
= 216 274
imp 275 86
all 276
imp 277 86
* 262 260
= 216 279
imp 280 86
all 281
imp 282 86
* 119 5
* 274 284
* 274 1
= 285 286
= 284 1
imp 287 288
imp 283 289
* 263 262
= 216 291
imp 292 86
all 293
imp 294 86
* 279 5
* 279 1
= 296 297
imp 298 96
imp 295 299
all 300
spec 242 270 268
spec 301 256 302
spec 290 257 303
= 216 269
imp 305 86
all 306
imp 307 86
= 216 260
imp 309 86
all 310
imp 311 86
= 216 262
imp 313 86
all 314
imp 315 86
* 262 5
= 216 317
imp 318 86
all 319
imp 320 86
imp 247 321
imp 316 322
spec 254 269 268
spec 323 119 324
mp 312 325 268
mp 308 326 268
mp 278 304 327
= 285 1
v n10
* 330 262
= 331 1
* 17 104
* 274 333
= 1 334
= 334 1
* 269 17
* 284 337
* 260 104
* 337 339
= 340 1
* 262 337
* 263 339
* 263 1
= 343 344
refl 342
law 346
subst 345 337 263 268 347
* 1 339
= 340 349
refl 338
law 351
subst 350 284 262 268 352
subst 341 342 264 348 353
* 119 269
* 17 355
* 5 356
= 1 340
* 5 119
* 17 269
* 359 360
* 104 260
* 360 362
= 363 1
* 119 360
* 5 365
* 269 362
* 17 367
= 368 67
= 367 1
* 17 119
* 371 269
* 104 269
* 373 1
* 269 1
* 104 375
= 374 376
* 284 1
* 119 56
= 378 379
all 380
spec 83 17 268
spec 381 119 382
spec 377 269 383
* 138 269
* 269 104
* 386 260
* 1 260
= 387 388
* 1 269
= 375 390
spec 63 119 268
spec 391 17 392
refl 385
law 394
subst 389 138 371 393 395
= 1 387
* 386 1
* 269 256
= 398 399
* 260 5
* 401 1
* 260 56
= 402 403
all 404
spec 83 119 268
spec 405 17 406
spec 400 269 407
subst 397 385 365 408 395
subst 370 385 372 396 409
subst 370 372 356 384 410
refl 366
law 412
subst 369 365 356 411 413
* 360 1
* 17 375
= 415 416
* 140 1
* 104 56
= 418 419
all 420
spec 83 5 268
spec 421 119 422
spec 417 360 423
subst 364 366 357 414 424
* 359 337
* 360 339
= 427 415
* 260 1
= 429 388
spec 63 269 268
spec 430 17 431
refl 426
law 433
subst 428 337 360 432 434
spec 391 5 392
subst 350 284 359 436 352
subst 341 426 361 435 437
subst 341 361 357 425 438
subst 358 338 357 439 352
* 355 257
* 269 260
* 442 333
= 443 1
* 5 360
* 119 445
* 17 362
* 269 447
= 448 1
* 284 360
* 337 362
* 1 362
= 451 452
refl 450
law 454
subst 453 284 359 436 455
= 1 451
* 337 1
* 269 67
= 458 459
spec 405 5 406
spec 460 360 461
subst 457 450 446 462 455
subst 449 450 361 456 463
subst 449 361 366 424 464
subst 449 366 357 414 465
* 269 257
* 119 467
* 260 333
* 269 469
= 470 375
= 469 1
* 5 337
* 17 339
= 474 67
refl 473
law 476
subst 475 337 360 432 477
* 5 269
* 479 17
* 17 260
* 481 1
* 17 429
= 482 483
spec 421 269 422
spec 484 17 485
* 269 5
* 487 17
* 260 17
* 489 104
* 1 104
= 490 491
spec 430 5 431
refl 488
law 494
subst 492 487 479 493 495
= 1 490
* 489 1
* 260 67
= 498 499
* 317 1
* 262 56
= 501 502
all 503
spec 83 269 268
spec 504 5 505
spec 500 17 506
subst 497 488 467 507 495
subst 472 488 480 496 508
subst 472 480 473 486 509
subst 472 473 445 478 510
refl 468
law 512
subst 471 467 445 511 513
* 442 1
* 269 429
= 515 516
spec 405 269 406
spec 517 257 518
subst 444 468 446 514 519
subst 444 446 357 466 520
* 1 333
= 334 522
spec 430 119 431
refl 272
law 525
subst 523 270 355 524 526
subst 336 441 357 521 527
subst 336 357 338 440 528
subst 336 338 264 354 529
subst 335 272 264 530 526
subst 332 264 272 531 268
* 119 1
* 386 533
* 260 119
* 535 487
= 536 1
* 259 533
* 330 487
* 330 1
= 539 540
refl 538
law 542
subst 541 533 260 268 543
* 1 487
= 536 545
refl 534
law 547
subst 546 386 259 268 548
subst 537 538 261 544 549
* 104 355
* 1 551
= 1 536
* 1 119
* 373 554
* 119 260
* 556 479
= 557 1
* 1 355
* 104 559
* 5 442
* 119 561
= 562 1
* 491 355
* 359 1
* 5 533
= 565 566
spec 83 1 268
spec 82 104 568
spec 567 355 569
* 256 355
* 284 442
* 1 442
= 572 573
= 533 554
spec 63 104 268
spec 575 1 576
refl 571
law 578
subst 574 256 491 577 579
= 1 572
* 487 1
* 269 56
= 582 583
all 584
spec 83 104 268
spec 585 1 586
spec 380 355 587
subst 581 571 560 588 579
subst 563 571 564 580 589
subst 563 564 552 570 590
* 269 554
* 104 592
* 260 479
* 119 594
= 595 533
= 594 1
* 1 270
* 5 274
= 599 56
refl 598
law 601
subst 600 270 355 524 602
* 390 119
* 5 260
* 605 1
* 5 429
= 606 607
spec 82 269 568
spec 608 119 609
* 375 119
* 401 269
= 612 390
spec 430 1 431
refl 611
law 615
subst 613 375 390 614 616
= 1 612
spec 504 1 505
spec 404 119 619
subst 618 611 592 620 616
subst 597 611 604 617 621
subst 597 604 598 610 622
subst 597 598 559 603 623
refl 593
law 625
subst 596 592 559 624 626
* 556 1
* 119 429
= 628 629
spec 585 269 586
spec 630 554 631
subst 558 593 560 627 632
subst 558 560 552 591 633
* 373 533
* 556 487
= 636 628
spec 391 1 392
refl 635
law 639
subst 637 533 554 638 640
spec 430 104 431
subst 546 386 373 642 548
subst 537 635 555 641 643
subst 537 555 552 634 644
subst 553 534 552 645 548
* 355 491
* 442 359
= 648 1
* 1 373
* 119 650
* 5 556
* 269 652
= 653 1
* 119 373
* 1 655
* 269 556
* 5 657
= 658 56
= 657 1
* 104 119
* 661 269
* 355 1
* 119 375
= 663 664
spec 585 119 586
spec 665 269 666
* 119 104
* 668 269
* 270 260
= 670 388
spec 391 104 392
refl 669
law 673
subst 671 668 661 672 674
= 1 670
* 270 1
* 269 533
= 677 678
spec 405 104 406
spec 679 269 680
subst 676 669 655 681 674
subst 660 669 662 675 682
subst 660 662 551 667 683
refl 656
law 685
subst 659 655 551 684 686
* 554 373
* 479 1
* 5 375
= 689 690
spec 82 119 568
spec 691 373 692
* 533 373
* 487 556
* 1 556
= 695 696
refl 694
law 698
subst 697 533 554 638 699
= 1 695
spec 405 1 406
spec 584 373 702
subst 701 694 651 703 699
subst 654 694 688 700 704
subst 654 688 656 693 705
subst 654 656 552 687 706
* 269 491
* 119 708
* 260 359
* 269 710
= 711 375
= 710 1
* 1 386
* 5 535
= 715 56
refl 714
law 717
subst 716 386 373 642 718
* 390 104
spec 608 104 609
* 375 104
* 401 119
= 723 554
refl 722
law 725
subst 724 375 390 614 726
= 1 723
spec 404 104 619
subst 728 722 708 729 726
subst 713 722 720 727 730
subst 713 720 714 721 731
subst 713 714 650 719 732
refl 709
law 734
subst 712 708 650 733 735
spec 517 491 518
subst 649 709 651 736 737
subst 649 651 552 707 738
* 355 256
* 442 284
= 741 515
refl 740
law 743
subst 742 256 491 577 744
* 1 284
= 285 746
refl 271
law 748
subst 747 270 355 524 749
subst 329 740 647 745 750
subst 329 647 552 739 751
subst 329 552 534 646 752
subst 329 534 261 550 753
subst 329 261 272 532 754
mp 273 328 755
intro 756
mp 267 268 757
subst 287 256 257 268 749
subst 329 272 264 530 759
= 1 285
subst 761 271 261 754 749
subst 332 271 264 760 762
intro 763
mp 266 758 764
intro 765
intro 766
intro 767
intro 768
intro 769
intro 770
intro 771
gen 772
gen 773
gen 774
gen 775
gen 776
gen 777
gen 778
gen 779
gen 780
gen 781
intro 782
* 51 51
+ 784 1
= 785 66
imp 786 86
all 787
imp 788 86
= 216 784
imp 790 86
all 791
imp 792 86
= 785 5
imp 794 86
all 795
imp 796 86
imp 797 247
imp 793 798
imp 100 247
imp 220 800
all 801
spec 117 51 268
spec 802 784 803
spec 799 56 804
= 51 784
= 51 1
imp 807 247
spec 102 51 268
spec 808 784 809
= 1 784
spec 53 51 268
refl 784
law 813
subst 811 784 51 812 814
mp 806 810 815
mp 793 805 816
= 785 140
imp 818 86
all 819
imp 820 86
imp 247 821
imp 237 822
= 216 119
imp 824 86
all 825
imp 826 86
* 51 17
+ 828 1
= 829 284
imp 830 86
all 831
imp 832 86
imp 100 833
imp 827 834
all 835
= 829 140
imp 837 86
all 838
imp 839 86
imp 100 840
imp 237 841
all 842
all 843
spec 149 51 268
spec 844 5 845
spec 836 51 846
spec 823 1 847
mp 220 848 268
mp 247 849 268
mp 789 817 850
intro 851
intro 852
gen 853
gen 854
mp 255 783 855
intro 856
= 8 104
imp 858 86
all 859
imp 860 86
= 17 1
imp 861 862
imp 113 863
spec 197 5 268
spec 864 1 865
imp 202 86
spec 208 1 268
spec 207 5 868
* 1 17
= 870 257
* 5 104
s 872
+ 873 1
= 874 333
imp 875 86
all 876
imp 877 86
s 371
+ 879 1
= 880 5
imp 881 86
all 882
imp 883 86
= 872 1
imp 885 86
imp 884 886
spec 172 870 268
spec 887 257 888
= 105 104
imp 890 86
all 891
imp 892 86
= 152 104
imp 894 86
all 895
imp 896 86
= 120 5
imp 898 86
all 899
imp 900 86
= 880 140
imp 902 86
all 903
imp 904 86
imp 901 905
imp 827 906
imp 897 907
s 104
+ 909 1
= 910 119
imp 911 86
all 912
imp 913 86
* 104 17
s 915
+ 916 1
= 917 284
imp 918 86
all 919
imp 920 86
imp 100 921
imp 220 922
imp 914 923
all 924
spec 232 1 268
spec 231 5 926
spec 925 17 927
spec 908 17 928
mp 202 929 268
mp 237 930 268
spec 89 17 268
mp 893 931 932
mp 878 889 933
= 1 333
= 333 1
= 915 1
= 256 491
spec 63 17 268
spec 938 1 939
subst 937 67 870 940 268
= 1 915
spec 938 5 939
refl 66
law 944
subst 942 66 257 943 945
subst 936 66 870 941 946
refl 257
law 948
subst 935 257 870 947 949
mp 871 934 950
intro 951
mp 867 869 952
mp 100 866 953
= 910 5
imp 955 86
all 956
imp 957 86
imp 958 86
imp 959 861
spec 208 5 268
spec 960 1 961
= 257 870
s 333
+ 964 1
= 965 872
imp 966 86
all 967
imp 968 86
s 661
+ 970 1
= 971 5
imp 972 86
all 973
imp 974 86
imp 936 86
imp 975 976
spec 172 257 268
spec 977 870 978
= 910 17
imp 980 86
all 981
imp 982 86
= 971 66
imp 984 86
all 985
imp 986 86
imp 901 987
imp 827 988
imp 983 989
s 269
+ 991 1
= 992 104
imp 993 86
all 994
imp 995 86
s 337
+ 997 1
= 998 140
imp 999 86
all 1000
imp 1001 86
imp 100 1002
imp 220 1003
imp 996 1004
all 1005
all 1006
spec 232 5 268
spec 1007 1 1008
spec 230 17 1009
spec 990 17 1010
mp 169 1011 268
mp 237 1012 268
mp 893 1013 932
mp 969 979 1014
mp 963 1015 947
intro 1016
mp 206 962 1017
mp 187 954 1018
intro 1019
intro 1020
gen 1021
gen 1022
gen 1023
mp 243 857 1024
intro 1025
* 210 17
+ 1027 1
= 1028 140
imp 1029 86
all 1030
imp 1031 86
= 222 1027
imp 1033 86
all 1034
imp 1035 86
s 386
+ 1037 1
* 991 104
= 1038 1039
imp 1040 86
all 1041
imp 1042 86
+ 1039 1
= 1044 5
imp 1045 86
all 1046
imp 1047 86
= 1038 5
imp 1049 86
all 1050
imp 1051 86
imp 1048 1052
imp 1043 1053
s 535
+ 1055 1
= 1056 17
imp 1057 86
all 1058
imp 1059 86
= 1056 5
imp 1061 86
all 1062
imp 1063 86
imp 100 1064
imp 1060 1065
all 1066
* 909 5
s 140
spec 117 1069 268
spec 1067 1068 1070
spec 1054 67 1071
+ 138 51
+ 1073 1
= 1074 1027
imp 1075 86
all 1076
imp 1077 86
= 222 1073
imp 1079 86
all 1080
imp 1081 86
+ 386 51
= 1038 1083
imp 1084 86
all 1085
imp 1086 86
+ 1083 1
= 1088 5
imp 1089 86
all 1090
imp 1091 86
imp 1092 1052
imp 1087 1093
+ 140 51
spec 1067 1095 1070
spec 1094 1068 1096
= 1069 1095
= 221 1
imp 1099 1052
spec 102 1069 268
spec 1100 1095 1101
+ 51 872
= 1 1073
= 1073 1
+ 872 51
+ 371 1
+ 1 371
= 1107 1108
spec 15 872 268
spec 1109 51 1110
+ 1 51
= 1073 1112
spec 575 5 576
refl 1095
law 1115
subst 1113 140 872 1114 1116
subst 1105 1106 1103 1111 1117
subst 1104 1095 1103 1118 1116
+ 371 51
= 1 1120
= 1120 1
+ 872 0
s 1123
+ 371 0
s 1125
= 1126 176
add0 872
law 1128
refl 1124
law 1130
subst 1127 1123 872 1129 1131
addS 872 0
law 1133
subst 1122 1124 873 1132 1134
refl 1106
law 1136
subst 1121 1106 873 1135 1137
= 221 176
refl 1069
law 1140
subst 1139 140 872 1114 1141
subst 1099 873 1106 1138 1142
subst 1099 1106 1103 1111 1143
subst 1099 1103 1095 1119 1144
mp 1098 1102 1145
mp 1082 1097 1146
+ 138 17
+ 1148 1
= 1149 1027
imp 1150 86
all 1151
imp 1152 86
= 1074 1148
imp 1154 86
all 1155
imp 1156 86
+ 386 104
= 1088 1158
imp 1159 86
all 1160
imp 1161 86
+ 1158 1
= 1163 5
imp 1164 86
all 1165
imp 1166 86
imp 1167 1092
imp 1162 1168
+ 535 51
+ 1170 1
= 1171 17
imp 1172 86
all 1173
imp 1174 86
= 1171 5
imp 1176 86
all 1177
imp 1178 86
imp 100 1179
imp 1175 1180
all 1181
+ 140 5
spec 117 1095 268
spec 1182 1183 1184
spec 1169 1068 1185
= 139 138
imp 1187 86
all 1188
imp 1189 86
+ 386 1
= 1191 386
imp 1192 86
all 1193
imp 1194 86
+ 386 5
= 1088 1196
imp 1197 86
all 1198
imp 1199 86
imp 247 1200
imp 1195 1201
+ 535 1
= 1203 535
imp 1204 86
all 1205
imp 1206 86
+ 535 17
+ 1208 1
+ 535 5
= 1209 1210
imp 1211 86
all 1212
imp 1213 86
imp 100 1214
imp 1207 1215
all 1216
* 262 269
+ 1218 1
= 1219 104
imp 1220 86
all 1221
imp 1222 86
+ 1218 17
+ 1224 1
= 1225 127
imp 1226 86
all 1227
imp 1228 86
imp 100 1229
imp 1223 1230
all 1231
all 1232
spec 136 140 268
spec 1233 140 1234
spec 1217 51 1235
spec 1202 5 1236
spec 89 140 268
mp 1190 1237 1238
mp 220 1239 268
mp 1157 1186 1240
= 1183 1068
= 1148 1
imp 1243 1167
spec 102 1183 268
spec 1244 1068 1245
+ 5 872
= 1 1027
= 1027 1
+ 51 104
* 1250 5
+ 51 119
* 1252 17
= 1253 1
* 51 5
+ 1255 140
+ 828 138
= 1257 1
+ 5 140
+ 17 138
= 1260 25
refl 1259
law 1262
subst 1261 140 872 1114 1263
+ 1 138
= 1257 1265
spec 53 5 268
refl 1256
law 1268
subst 1266 1255 5 1267 1269
subst 1258 1259 1247 1264 1270
* 1252 1
+ 52 533
= 1272 1273
+ 51 5
* 1275 1
+ 52 56
= 1276 1277
all 1278
spec 77 51 268
spec 1279 104 1280
spec 1274 5 1281
subst 1254 1256 1247 1271 1282
= 1027 870
= 210 1
+ 104 51
+ 1 119
= 120 1287
spec 15 104 268
spec 1288 51 1289
+ 119 51
= 1 1291
= 1291 1
+ 104 0
s 1294
+ 119 0
s 1296
= 1297 176
add0 104
law 1299
refl 1295
law 1301
subst 1298 1294 104 1300 1302
addS 104 0
law 1304
subst 1293 1295 909 1303 1305
refl 1286
law 1307
subst 1292 1286 909 1306 1308
subst 1285 1286 1250 1290 1309
refl 1068
law 1311
subst 1284 909 1250 1310 1312
subst 1249 1251 1247 1283 1313
subst 1248 1068 1247 1314 1312
+ 872 5
spec 1109 5 1110
= 1148 42
refl 1183
law 1319
subst 1318 140 872 1114 1320
subst 1243 1316 1247 1317 1321
subst 1243 1247 1068 1315 1322
mp 1242 1246 1323
mp 1153 1241 1324
mp 1078 1147 1325
mp 1036 1072 1326
= 992 119
imp 1328 86
all 1329
imp 1330 86
= 1044 284
imp 1332 86
all 1333
imp 1334 86
imp 113 1335
imp 1331 1336
s 260
+ 1338 1
= 1339 269
imp 1340 86
all 1341
imp 1342 86
* 1338 17
+ 1344 1
= 1345 487
imp 1346 86
all 1347
imp 1348 86
imp 100 1349
imp 1343 1350
all 1351
s 262
+ 1353 1
= 1354 104
imp 1355 86
all 1356
imp 1357 86
* 1353 17
+ 1359 1
= 1360 140
imp 1361 86
all 1362
imp 1363 86
imp 100 1364
imp 1358 1365
all 1366
all 1367
spec 149 909 268
spec 1368 17 1369
spec 1352 5 1370
spec 1337 1 1371
mp 215 1372 268
mp 100 1373 268
mp 1032 1327 1374
intro 1375
intro 1376
intro 1377
gen 1378
gen 1379
gen 1380
gen 1381
mp 233 1026 1382
intro 1383
imp 187 86
spec 204 1 268
spec 203 5 1386
mp 1385 1387 268
mp 169 268 1388
intro 1389
dne 1390
intro 1391
gen 1392
gen 1393
mp 209 1384 1394
intro 1395
= 1 5
imp 1397 86
spec 193 1 268
spec 192 5 1399
imp 113 86
imp 1401 861
spec 189 5 268
spec 1402 1 1403
mp 183 1404 268
mp 187 1400 1405
imp 862 113
spec 102 5 268
spec 1407 1 1408
refl 1
law 1410
subst 1397 1 5 268 1411
mp 96 1409 1412
mp 100 268 1413
intro 1414
mp 1398 1406 1415
intro 1416
gen 1417
gen 1418
mp 205 1396 1419
intro 1420
= 152 17
imp 1422 86
all 1423
imp 1424 86
spec 164 5 268
imp 100 958
imp 983 1427
= 211 17
imp 1429 86
all 1430
imp 1431 86
= 211 5
imp 1433 86
all 1434
imp 1435 86
imp 100 1436
imp 1432 1437
all 1438
spec 117 6 268
spec 1439 1 1440
spec 1428 5 1441
imp 862 86
imp 1443 958
imp 113 1444
spec 193 5 268
spec 1445 1 1446
mp 100 1447 268
mp 170 1448 268
mp 169 1442 1449
mp 187 1450 268
mp 1425 1426 1451
intro 1452
dne 1453
intro 1454
intro 1455
gen 1456
gen 1457
mp 198 1421 1458
intro 1459
spec 181 1 268
mp 175 1461 268
spec 213 1 268
+ 210 5
= 1464 1
= 1 104
= 1 125
refl 127
law 1468
subst 1467 127 17 268 1469
refl 17
law 1471
subst 1466 17 127 1470 1472
= 1464 120
= 1 17
refl 5
law 1476
subst 1475 5 176 268 1477
+ 1 104
+ 51 1479
+ 104 176
+ 119 6
= 1 1482
= 1482 1
+ 104 216
+ 119 1275
= 1486 1
+ 51 105
+ 119 5
+ 51 1489
= 1490 216
spec 1288 1 1289
refl 1488
law 1493
subst 1491 105 1479 1492 1494
+ 119 216
+ 51 120
= 1496 1497
+ 269 8
+ 269 1
+ 5 1500
= 1499 1501
all 1502
spec 34 104 268
spec 1503 51 1504
spec 1498 1 1505
subst 1487 1488 1480 1495 1506
= 1482 120
= 6 1
spec 15 1 268
spec 14 51 1510
+ 5 51
= 1 1512
= 1512 1
+ 1 0
s 1515
+ 5 0
s 1517
= 1518 176
add0 1
law 1520
refl 1516
law 1522
subst 1519 1515 1 1521 1523
addS 1 0
law 1525
subst 1514 1516 176 1524 1526
refl 1112
law 1528
subst 1513 1112 176 1527 1529
subst 1509 1112 216 1511 1530
refl 1481
law 1532
subst 1508 176 216 1531 1533
subst 1484 1485 1480 1507 1534
subst 1483 1481 1480 1535 1533
+ 1250 1
+ 1252 5
= 1538 1
+ 1252 1
= 1540 1497
+ 1275 1
+ 51 8
= 1542 1543
all 1544
spec 23 51 268
spec 1545 104 1546
spec 1541 1 1547
subst 1539 1488 1480 1495 1548
= 1464 13
refl 910
law 1551
subst 1550 909 1250 1310 1552
subst 1465 1537 1480 1549 1553
subst 1465 1480 1481 1536 1554
subst 1474 176 5 1478 1555
subst 1465 127 17 1473 1556
mp 980 1463 1557
intro 1558
mp 215 268 1559
intro 1560
gen 1561
mp 179 1462 1562
intro 1563
dne 1564
mp 983 268 1565
intro 1566
= 104 1
= 104 105
subst 1397 1 0 268 1411
= 1 1294
+ 17 0
add0 17
law 1573
refl 1572
law 1575
subst 1571 1572 17 1574 1576
subst 1569 0 1 1570 1577
subst 1568 25 5 268 1578
mp 37 268 1579
intro 1580
dne 1581
mp 983 268 1582
intro 1583
mp 175 1567 1584
intro 1585
dne 1586
mp 983 268 1587
intro 1588
gen 1589
mp 99 268 1590
intro 1591
dne 1592
intro 1593
intro 1594
gen 1595
gen 1596
mp 194 1460 1597
intro 1598
= 8 151
imp 1600 86
all 1601
imp 1602 86
imp 206 1603
all 1604
imp 189 1605
all 1606
imp 94 86
= 8 0
imp 1609 86
all 1610
imp 1611 86
imp 1608 1612
all 1613
ind 189
spec 94 1 268
mp 94 268 1616
intro 1617
dne 1618
intro 1619
gen 1620
mp 1614 1615 1621
= 25 909
imp 1623 86
all 1624
imp 1625 86
= 8 210
imp 1627 86
all 1628
imp 1629 86
spec 158 1 268
spec 157 17 1631
imp 901 86
= 8 119
imp 1634 86
all 1635
imp 1636 86
imp 1633 1637
spec 1638 1 268
= 211 6
imp 1640 86
all 1641
imp 1642 86
imp 901 1643
spec 158 17 268
spec 1644 1 1645
mp 113 1646 268
subst 1436 176 5 1478 1647
mp 983 268 1648
intro 1649
mp 1401 1639 1650
mp 861 1632 1651
subst 1630 176 5 1478 1652
mp 1626 268 1653
intro 1654
gen 1655
mp 179 1462 1656
intro 1657
dne 1658
mp 1603 268 1659
intro 1660
= 8 909
imp 1662 86
all 1663
imp 1664 86
spec 94 6 268
subst 1665 0 1 1570 1666
mp 1603 268 1667
intro 1668
mp 175 1661 1669
intro 1670
dne 1671
intro 1672
gen 1673
intro 1674
gen 1675
mp 1607 1622 1676
mp 190 1599 1677
intro 1678
= 176 0
imp 1680 86
= 6 176
imp 1682 86
all 1683
imp 1684 86
imp 1681 1685
imp 181 1686
all 1687
= 0 0
imp 1689 86
= 0 176
imp 1691 86
all 1692
imp 1693 86
imp 1690 1694
ind 181
refl 0
law 1697
mp 1689 268 1698
intro 1699
dne 1700
intro 1701
mp 1695 1696 1702
= 176 176
spec 1683 1 268
refl 176
law 1706
mp 1704 1705 1707
intro 1708
intro 1709
intro 1710
gen 1711
mp 1688 1703 1712
mp 182 1679 1713
intro 1714
mp 169 1442 268
spec 102 1 268
spec 101 5 1717
subst 1475 5 1 268 1477
mp 1397 1718 1719
mp 187 1716 1720
mp 1425 1426 1721
intro 1722
intro 1723
gen 1724
gen 1725
mp 173 1715 1726
intro 1727
nz 1
law 1729
+ 5 176
= 1731 1517
+ 1 6
= 1733 1515
= 6 0
imp 1734 1735
+ 1 151
= 1737 13
= 151 5
imp 1738 1739
all 1740
spec 46 176 268
spec 1741 0 1742
spec 1736 5 1743
+ 17 6
= 1745 1
+ 151 5
= 1747 1
= 1 1572
add0 5
law 1750
refl 1517
law 1752
subst 1749 1517 5 1751 1753
subst 1748 5 1517 1754 268
+ 51 13
= 1 1747
+ 51 17
+ 1758 5
= 1759 1
+ 51 18
= 1761 216
= 25 42
spec 15 5 268
spec 1763 1 1764
refl 1543
law 1766
subst 1762 8 13 1765 1767
+ 1758 1
+ 51 25
= 1769 1770
spec 1545 5 1546
spec 1771 1 1772
subst 1760 1543 1756 1768 1773
= 1747 13
= 151 1
spec 1763 51 1764
+ 17 51
= 1 1778
= 1778 1
s 1572
= 1781 176
refl 1518
law 1783
subst 1782 1517 5 1751 1784
addS 5 0
law 1786
subst 1780 1518 6 1785 1787
refl 1512
law 1789
subst 1779 1512 6 1788 1790
subst 1776 1512 1275 1777 1791
refl 7
law 1793
subst 1775 6 1275 1792 1794
subst 1748 1542 1756 1774 1795
subst 1757 7 1756 1796 1794
+ 5 216
+ 17 1275
= 1799 1
+ 17 216
= 1801 1770
+ 104 8
+ 5 105
= 1803 1804
all 1805
spec 34 5 268
spec 1806 51 1807
spec 1802 1 1808
subst 1800 1543 1756 1768 1809
= 1745 25
refl 1731
law 1812
subst 1811 176 216 1531 1813
subst 1746 1798 1756 1810 1814
subst 1746 1756 7 1797 1815
subst 1746 7 1517 1755 1816
mp 1732 1744 1817
mp 1680 1730 1818
mp 86 268 1819
intro 1820
gen 1821
mp 162 268 1822
intro 1823
dne 1824
intro 1825
gen 1826
mp 165 1728 1827
intro 1828
= 910 151
imp 1830 86
all 1831
imp 1832 86
spec 1831 1 268
+ 909 5
= 1835 176
= 1 127
refl 25
law 1838
subst 1837 25 5 268 1839
subst 1475 5 25 1840 1477
= 1835 1
+ 51 42
s 25
s 127
= 1 1845
= 1845 1
+ 42 51
+ 5 104
+ 1849 51
= 1850 1
+ 1 1758
= 1798 1543
spec 34 1 268
spec 33 51 1854
spec 1853 17 1855
+ 1 1778
+ 5 1286
= 1858 8
= 105 1479
spec 15 17 268
spec 1860 51 1861
refl 1857
law 1863
subst 1859 1778 1758 1862 1864
+ 1849 1
= 1866 1804
spec 23 1 268
spec 22 17 1868
spec 1867 51 1869
subst 1851 1857 1852 1865 1870
subst 1851 1852 1843 1856 1871
s 42
= 1 1850
+ 42 0
s 1875
+ 1849 0
s 1877
= 1878 176
add0 42
law 1880
refl 1876
law 1882
subst 1879 1875 42 1881 1883
addS 42 0
law 1885
subst 1851 1876 1873 1884 1886
refl 1848
law 1888
subst 1874 1848 1873 1887 1889
= 1845 176
spec 1860 1 1861
refl 1844
law 1893
subst 1891 25 42 1892 1894
subst 1847 1873 1848 1890 1895
subst 1847 1848 1843 1872 1896
subst 1846 1844 1843 1897 1894
+ 1250 5
= 1899 1
+ 51 127
= 1901 216
refl 1770
law 1903
subst 1902 25 42 1892 1904
= 1537 1488
spec 1545 17 1546
spec 1906 1 1907
subst 1900 1770 1843 1905 1908
= 1835 13
= 909 1
= 1 1286
= 1286 1
= 1295 176
refl 1781
law 1915
subst 1914 1572 17 1574 1916
addS 17 0
law 1918
subst 1913 1781 151 1917 1919
refl 1778
law 1921
subst 1912 1778 151 1920 1922
subst 1911 1778 1758 1862 1923
refl 152
law 1925
subst 1910 151 1758 1924 1926
subst 1842 1769 1843 1909 1927
subst 1842 1843 1844 1898 1928
subst 1836 25 5 1841 1929
mp 153 1834 1930
intro 1931
mp 1833 268 1932
intro 1933
gen 1934
mp 99 268 1935
intro 1936
dne 1937
intro 1938
gen 1939
gen 1940
mp 159 1829 1941
intro 1942
= 1191 138
imp 1944 86
all 1945
imp 1946 86
= 1203 386
imp 1948 86
all 1949
imp 1950 86
+ 872 533
+ 386 1952
= 1953 138
spec 1949 1952 268
+ 371 61
+ 535 1956
= 1957 491
+ 269 5
= 1 269
+ 260 17
= 1 1961
refl 1959
law 1963
subst 1962 1959 119 268 1964
refl 119
law 1966
subst 1960 119 1959 1965 1967
* 1961 5
+ 371 1969
+ 535 1970
* 1961 1
= 1971 1972
= 1 1489
refl 105
law 1975
subst 1974 105 17 268 1976
subst 1466 17 105 1977 1472
= 1971 1
+ 872 373
+ 390 1980
+ 61 1981
* 1959 105
* 1961 1489
= 1 1984
= 1984 1
+ 5 269
* 1987 1479
+ 17 260
+ 5 119
* 1989 1990
= 1991 1
+ 61 872
+ 390 373
+ 1993 1994
+ 257 371
+ 605 556
+ 1996 1997
= 1998 1
+ 872 1994
+ 61 2000
+ 371 1997
+ 257 2002
+ 257 1
= 2003 2004
+ 605 1
+ 371 2006
+ 605 1107
= 2007 2008
+ 373 8
+ 373 1
+ 5 2011
= 2010 2012
all 2013
spec 34 872 268
spec 2014 390 2015
spec 2009 373 2016
refl 2001
law 2018
subst 2005 2000 1981 2017 2019
+ 1996 1
+ 257 1107
= 2021 2022
+ 333 5
+ 2024 1
+ 333 8
= 2025 2026
all 2027
spec 23 61 268
spec 2028 872 2029
spec 2023 1994 2030
subst 1999 2001 1982 2020 2031
* 5 1479
* 269 1479
+ 2033 2034
* 17 1990
* 260 1990
+ 2036 2037
= 2038 1
+ 1993 2034
+ 1996 2037
= 2041 2021
= 2037 1
+ 375 386
+ 401 535
= 2045 1
+ 390 386
+ 605 535
= 2048 2006
refl 2047
law 2050
subst 2049 386 373 642 2051
+ 1 535
= 2045 2053
refl 2044
law 2055
subst 2054 375 390 614 2056
subst 2046 2047 1994 2052 2057
* 260 8
+ 401 429
= 2059 2060
* 262 8
* 262 1
+ 317 2063
= 2062 2064
all 2065
spec 71 269 268
spec 2066 1 2067
spec 2061 104 2068
subst 2043 2044 1994 2058 2069
refl 2040
law 2071
subst 2042 2034 1994 2070 2072
+ 1 2037
= 2038 2074
= 2036 1
+ 56 872
+ 66 371
= 2078 1108
= 67 870
spec 63 5 268
spec 2080 1 2081
refl 2077
law 2083
subst 2079 56 61 2082 2084
* 104 8
+ 140 256
= 2086 2087
all 2088
spec 71 5 268
spec 2089 1 2090
spec 69 104 2091
subst 2076 2077 1993 2085 2092
refl 2035
law 2094
subst 2075 2033 1993 2093 2095
subst 2039 2040 1995 2073 2096
* 1989 1
+ 67 429
= 2098 2099
* 127 1
+ 256 56
= 2101 2102
all 2103
spec 77 5 268
spec 2104 269 2105
spec 2100 1479 2106
subst 1992 2035 1995 2097 2107
subst 1992 1995 1982 2032 2108
* 1987 105
* 1989 1489
= 2111 2098
refl 2110
law 2113
subst 2112 105 1479 1492 2114
* 1 1489
= 1984 2116
+ 260 1
+ 1 260
= 2118 2119
spec 15 269 268
spec 2120 5 2121
refl 1983
law 2123
subst 2117 1959 1987 2122 2124
subst 1986 2110 1988 2115 2125
subst 1986 1988 1982 2109 2126
subst 1985 1983 1982 2127 2124
+ 390 872
+ 61 2129
+ 373 2130
+ 605 371
+ 257 2132
+ 556 2133
= 2134 1
+ 373 2129
+ 61 2136
+ 556 2132
+ 257 2138
= 2139 2004
= 2138 1
+ 373 872
+ 390 2142
+ 556 371
+ 605 2144
= 2145 2006
+ 556 1
+ 1 556
= 2147 2148
spec 15 373 268
spec 2149 872 2150
refl 2143
law 2152
subst 2146 2142 1980 2151 2153
+ 556 2006
+ 605 2147
= 2155 2156
* 269 262
+ 2158 8
+ 2158 1
+ 5 2160
= 2159 2161
all 2162
spec 34 373 268
spec 2163 390 2164
spec 2157 872 2165
subst 2141 2143 1981 2154 2166
refl 2137
law 2168
subst 2140 2136 1981 2167 2169
+ 556 2004
+ 257 2147
= 2171 2172
spec 2163 61 2164
spec 2173 2129 2174
subst 2135 2137 1982 2170 2175
* 1959 1
+ 872 2177
+ 373 2178
+ 556 1970
= 2180 2147
= 1970 1
+ 61 390
+ 872 2183
+ 257 605
+ 371 2185
= 2186 1
+ 872 390
+ 61 2188
+ 371 605
+ 257 2190
= 2191 2004
spec 1109 390 1110
refl 2189
law 2194
subst 2192 2188 2129 2193 2195
+ 371 2004
= 2197 2022
spec 2014 61 2015
spec 2198 390 2199
subst 2187 2189 2130 2196 2200
= 1970 1107
= 1969 1
* 1987 1
* 1989 5
= 2205 1
+ 56 375
+ 66 401
= 2208 1
+ 61 375
+ 257 401
= 2211 2004
refl 2210
law 2213
subst 2212 375 390 614 2214
+ 1 401
= 2208 2216
refl 2207
law 2218
subst 2217 56 61 2082 2219
subst 2209 2210 2183 2215 2220
spec 2100 1 2106
subst 2206 2207 2183 2221 2222
= 1969 61
refl 2177
law 2225
subst 2224 1959 1987 2122 2226
subst 2203 2204 2183 2223 2227
refl 2178
law 2229
subst 2202 2177 2183 2228 2230
subst 2182 2184 2130 2201 2231
refl 2179
law 2233
subst 2181 2178 2130 2232 2234
+ 1 1970
= 1971 2236
+ 386 2178
refl 2238
law 2239
subst 2237 386 373 642 2240
subst 1979 2179 2131 2235 2241
subst 1979 2131 1982 2176 2242
subst 1979 1982 1983 2128 2243
subst 1973 105 17 1978 2244
subst 1958 1959 119 1968 2245
mp 1954 1955 2246
intro 2247
mp 1951 268 2248
intro 2249
gen 2250
mp 108 268 2251
intro 2252
dne 2253
mp 1947 268 2254
intro 2255
gen 2256
mp 123 268 2257
intro 2258
dne 2259
intro 2260
intro 2261
gen 2262
gen 2263
gen 2264
gen 2265
mp 150 1943 2266
intro 2267
+ 269 104
+ 2269 1
= 2270 125
imp 2271 86
all 2272
imp 2273 86
+ 260 119
+ 2275 1
= 2276 2269
imp 2277 86
all 2278
imp 2279 86
+ 2269 8
= 2281 125
spec 2278 8 268
+ 2275 18
= 2284 1479
+ 1961 1
= 2284 2286
= 2284 1
+ 104 269
+ 5 2289
+ 1 2290
+ 1959 105
+ 1961 1489
= 1 2293
= 2293 1
+ 1987 1479
+ 1989 1990
= 2297 1
+ 1 2289
+ 5 2299
spec 1806 1 1807
spec 32 2289 2301
+ 269 1479
+ 5 2303
+ 260 1990
+ 17 2305
= 2306 25
= 2305 1
+ 1 2269
+ 5 2275
= 2310 8
spec 2120 104 2121
refl 2309
law 2313
subst 2311 2269 2289 2312 2314
+ 260 8
+ 5 2118
= 2316 2317
+ 262 8
+ 262 1
+ 5 2320
= 2319 2321
all 2322
spec 34 269 268
spec 2323 1 2324
spec 2318 104 2325
subst 2308 2309 2299 2315 2326
refl 2304
law 2328
subst 2307 2303 2299 2327 2329
+ 1989 1
+ 17 2118
= 2331 2332
+ 127 1
= 2334 1803
all 2335
spec 23 5 268
spec 2336 269 2337
spec 2333 1479 2338
subst 2298 2304 2300 2330 2339
subst 2298 2300 2291 2302 2340
+ 1987 105
+ 1989 1489
= 2343 2331
refl 2342
law 2345
subst 2344 105 1479 1492 2346
+ 1 1489
= 2293 2348
refl 2292
law 2350
subst 2349 1959 1987 2122 2351
subst 2295 2342 2296 2347 2352
subst 2295 2296 2291 2341 2353
subst 2294 2292 2291 2354 2351
+ 2289 13
+ 119 260
+ 5 17
+ 2357 2358
= 2359 1
+ 1 1987
+ 104 2361
+ 5 1989
+ 119 2363
= 2364 1
+ 104 1987
+ 1 2366
+ 119 1989
+ 5 2368
= 2369 8
+ 119 25
+ 17 120
= 2371 2372
spec 1503 5 1504
spec 2373 269 2374
refl 2367
law 2376
subst 2370 2366 2290 2375 2377
+ 119 8
+ 5 120
= 2379 2380
spec 1503 1 1504
spec 2381 1987 2382
subst 2365 2367 2291 2378 2383
+ 269 13
+ 104 2385
+ 260 2358
+ 119 2387
= 2388 120
= 2387 1
+ 1 1959
+ 5 1961
= 2392 8
refl 2391
law 2394
subst 2393 1959 1987 2122 2395
spec 2318 5 2325
subst 2390 2391 2361 2396 2397
refl 2386
law 2399
subst 2389 2385 2361 2398 2400
+ 2357 1
+ 119 2118
= 2402 2403
+ 1959 1
= 2405 1499
all 2406
spec 23 104 268
spec 2407 269 2408
spec 2404 13 2409
subst 2360 2386 2362 2401 2410
subst 2360 2362 2291 2384 2411
+ 2289 8
+ 2357 18
= 2414 2402
refl 2413
law 2416
subst 2415 8 13 1765 2417
+ 1 18
= 2284 2419
refl 2281
law 2421
subst 2420 2269 2289 2312 2422
subst 2288 2413 2356 2418 2423
subst 2288 2356 2291 2412 2424
subst 2288 2291 2292 2355 2425
subst 2287 105 17 1978 2426
subst 2285 1959 119 1968 2427
mp 2282 2283 2428
intro 2429
mp 2280 268 2430
intro 2431
gen 2432
mp 108 268 2433
intro 2434
dne 2435
mp 2274 268 2436
intro 2437
gen 2438
mp 123 268 2439
intro 2440
dne 2441
intro 2442
intro 2443
gen 2444
gen 2445
gen 2446
gen 2447
mp 137 2268 2448
intro 2449
= 120 17
imp 2451 86
all 2452
imp 2453 86
= 1500 104
imp 2455 86
all 2456
imp 2457 86
= 2379 17
spec 2456 8 268
+ 269 18
= 2461 1
= 2461 13
= 1 119
+ 269 17
= 1 2465
refl 1489
law 2467
subst 2466 1489 104 268 2468
refl 104
law 2470
subst 2464 104 1489 2469 2471
+ 1 1990
+ 1489 1
+ 2465 5
= 1 2475
= 2475 1
+ 1990 1
+ 17 269
+ 2479 5
= 2480 1
+ 5 1287
spec 32 119 2301
+ 17 1959
= 2484 25
+ 1 269
= 1500 2486
spec 15 119 268
spec 2487 1 2488
refl 2380
law 2490
subst 2485 120 1287 2489 2491
+ 2479 1
+ 17 1500
= 2493 2494
spec 2336 119 2337
spec 2495 1 2496
subst 2481 2380 2482 2492 2497
subst 2481 2482 2473 2483 2498
= 2475 13
spec 2487 5 2488
refl 2474
law 2502
subst 2500 1489 1990 2501 2503
subst 2477 2478 2473 2499 2504
subst 2476 2474 2473 2505 2503
+ 119 13
+ 269 2358
= 2508 1
+ 5 2465
= 2510 8
refl 2348
law 2512
subst 2511 1489 1990 2501 2513
all 2318
spec 34 119 268
spec 2515 1 2516
spec 1502 5 2517
subst 2509 2348 2473 2514 2518
= 2461 1500
refl 2379
law 2521
subst 2520 8 13 1765 2522
subst 2462 2507 2473 2519 2523
subst 2462 2473 2474 2506 2524
subst 2463 1489 104 2472 2525
subst 2462 105 17 1978 2526
mp 2459 2460 2527
intro 2528
mp 2458 268 2529
intro 2530
gen 2531
mp 108 268 2532
intro 2533
dne 2534
mp 2454 268 2535
intro 2536
gen 2537
mp 108 268 2538
intro 2539
dne 2540
intro 2541
intro 2542
gen 2543
gen 2544
gen 2545
mp 118 2450 2546
intro 2547
= 1517 1
spec 98 0 268
= 1572 1
subst 2551 5 1 268 1751
mp 2549 2550 2552
intro 2553
intro 2554
gen 2555
gen 2556
mp 103 2548 2557
intro 2558
spec 92 1 268
spec 3 1 268
mp 3 2560 2561
intro 2562
gen 2563
mp 95 2559 2564
intro 2565
= 1515 1
spec 87 0 268
mp 2567 2568 1521
intro 2569
gen 2570
mp 90 2566 2571
intro 2572
* 66 176
* 5 176
* 17 2575
= 2574 2576
imp 81 2577
all 2578
* 56 0
* 1 0
* 5 2581
= 2580 2582
ind 81
* 66 0
= 2585 1
= 0 1
* 5 0
* 17 0
= 2589 67
= 1 2588
mul0 1
law 2592
refl 2581
law 2594
subst 2591 2581 0 2593 2595
refl 2588
law 2597
subst 2590 0 2581 2596 2598
= 1 2589
mul0 5
law 2601
subst 2600 2588 0 2602 2598
subst 2587 2588 2582 2599 2603
mul0 56
law 2605
subst 2586 0 2582 2604 2606
mp 2583 2584 2607
* 915 6
= 2609 1
+ 79 66
* 915 5
+ 2612 915
= 2613 1
+ 80 66
* 104 66
+ 2616 915
= 2617 1
+ 56 5
* 17 2619
+ 66 17
* 104 2621
= 2622 256
* 17 6
= 1 2624
mulS 5 1
law 2626
refl 2575
law 2628
subst 2625 2575 2619 2627 2629
refl 2620
law 2631
subst 2623 2619 2575 2630 2632
= 1 2622
+ 66 1
* 104 2635
+ 2616 256
= 2636 2637
* 119 8
+ 284 533
= 2639 2640
all 2641
spec 71 17 268
spec 2642 56 2643
spec 2638 5 2644
subst 2634 2620 2615 2645 2632
subst 2618 2620 2576 2633 2646
+ 1 915
= 2613 2648
refl 2611
law 2650
subst 2649 79 80 268 2651
subst 2614 2615 2576 2647 2652
mulS 66 1
law 2654
subst 2610 2611 2576 2653 2655
intro 2656
gen 2657
mp 2579 2608 2658
gen 2659
gen 2660
mp 84 2573 2661
intro 2662
+ 104 17
* 2664 5
= 2665 1
* 1 18
* 5 2664
= 2668 1
+ 870 61
+ 872 257
= 2671 1
+ 67 61
+ 140 257
+ 140 1
= 2674 2675
spec 63 1 268
spec 62 5 2677
refl 2673
law 2679
subst 2676 61 56 2678 2680
+ 1 257
= 2671 2682
spec 62 17 2677
refl 2670
law 2685
subst 2683 870 67 2684 2686
subst 2672 2673 74 2681 2687
* 5 105
+ 872 56
= 2689 2690
spec 71 1 268
spec 70 17 2692
spec 2691 5 2693
subst 2669 2670 74 2688 2694
* 2664 1
* 1 2664
= 2696 2697
spec 63 18 268
spec 2698 1 2699
subst 2666 2667 74 2695 2700
gen 2701
gen 2702
gen 2703
mp 78 2663 2704
intro 2705
* 17 1731
* 17 176
+ 66 2708
= 2707 2709
imp 69 2710
all 2711
* 5 1515
+ 56 2588
= 2713 2714
ind 69
* 17 1517
= 2717 1
= 66 1
+ 56 0
+ 66 0
= 2721 2635
refl 2720
law 2723
subst 2722 0 2588 2603 2724
= 1 2721
add0 56
law 2727
subst 2726 2720 56 2728 2724
subst 2719 2720 2714 2725 2729
= 2717 67
refl 2713
law 2732
subst 2731 1515 1 1521 2733
subst 2718 56 2714 2730 2734
mp 2715 2716 2735
* 104 1745
= 2737 1
* 17 9
s 18
* 104 2740
= 2741 1
+ 65 17
* 104 18
+ 2744 104
= 2745 1
+ 68 17
+ 915 140
+ 2748 104
= 2749 1
+ 67 17
+ 66 2751
+ 140 104
+ 915 2753
+ 915 1
= 2754 2755
* 104 6
= 1 2757
mulS 17 1
law 2759
refl 2708
law 2761
subst 2758 2708 2751 2760 2762
refl 2752
law 2764
subst 2756 2751 2708 2763 2765
+ 2748 1
+ 915 2675
= 2767 2768
+ 668 5
+ 2770 1
+ 668 8
= 2771 2772
all 2773
spec 23 66 268
spec 2774 67 2775
spec 2769 17 2776
subst 2750 2752 2709 2766 2777
= 2745 1479
refl 2743
law 2780
subst 2779 65 68 268 2781
subst 2746 2747 2709 2778 2782
mulS 17 8
law 2784
subst 2742 2743 2709 2783 2785
= 2737 256
addS 5 1
law 2788
refl 2707
law 2790
subst 2787 1731 9 2789 2791
subst 2738 2739 2709 2786 2792
intro 2793
gen 2794
mp 2712 2736 2795
gen 2796
gen 2797
mp 72 2706 2798
intro 2799
* 176 5
= 2575 2801
imp 62 2802
all 2803
= 2581 48
ind 62
= 2588 1
* 0 5
= 1 2808
spec 49 1 268
refl 48
law 2811
subst 2809 48 0 2810 2812
subst 2807 0 48 2813 2593
mp 2805 2806 2814
= 2624 1
= 2621 1
+ 61 5
* 6 17
= 1 2819
spec 59 1 268
spec 58 5 2821
refl 2801
law 2823
subst 2820 2801 2818 2822 2824
= 2621 42
refl 2619
law 2827
subst 2826 56 61 268 2828
subst 2817 2818 2801 2825 2829
subst 2816 2619 2801 2830 2627
intro 2831
gen 2832
mp 2804 2815 2833
gen 2834
mp 64 2800 2835
intro 2836
* 6 176
+ 2575 176
= 2838 2839
imp 58 2840
all 2841
* 176 0
+ 2581 0
= 2843 2844
ind 58
* 6 0
= 2847 1
+ 2588 0
= 1 2849
add0 2581
law 2851
refl 2844
law 2853
subst 2850 2844 2581 2852 2854
subst 2587 2581 2844 2855 2596
mul0 176
law 2857
subst 2848 0 2844 2856 2858
mp 2845 2846 2859
* 151 6
= 2861 1
+ 55 6
* 151 5
+ 2864 151
= 2865 1
+ 57 6
+ 66 5
+ 2868 151
= 2869 1
+ 57 5
s 2871
+ 2868 17
s 2873
= 2874 1
+ 2619 1
s 2876
+ 2621 5
s 2878
= 2879 1
+ 2619 176
+ 2621 6
= 2882 1733
refl 2881
law 2884
subst 2883 2619 2575 2630 2885
= 1 2882
addS 2619 1
law 2888
subst 2887 2881 2877 2889 2885
subst 2880 2881 2839 2886 2890
= 2874 176
+ 2868 1
+ 2635 5
= 2893 2894
+ 915 5
+ 2896 1
+ 2755 5
= 2897 2898
all 2899
spec 29 56 268
spec 2900 1 2901
spec 2895 5 2902
refl 2872
law 2904
subst 2892 2871 2876 2903 2905
subst 2875 2877 2839 2891 2906
addS 57 5
law 2908
subst 2870 2872 2839 2907 2909
= 2865 1737
refl 2863
law 2912
subst 2911 55 57 268 2913
subst 2866 2867 2839 2910 2914
mulS 6 1
law 2916
subst 2862 2863 2839 2915 2917
intro 2918
gen 2919
mp 2842 2860 2920
gen 2921
mp 60 2837 2922
intro 2923
* 51 176
= 2925 176
imp 53 2926
all 2927
* 51 0
= 2929 0
ind 53
mul0 51
law 2932
mp 2930 2931 2933
* 51 6
= 2935 1
+ 52 51
+ 1255 51
= 2938 1
+ 52 0
s 2940
+ 1255 0
s 2942
= 2943 1
s 52
s 1255
= 2946 176
refl 2945
law 2948
subst 2947 52 1 268 2949
= 2943 176
add0 52
law 2952
refl 2941
law 2954
subst 2951 2940 52 2953 2955
subst 2944 2945 176 2950 2956
addS 52 0
law 2958
subst 2939 2941 176 2957 2959
mulS 51 1
law 2961
subst 2936 2937 176 2960 2962
intro 2963
gen 2964
mp 2928 2934 2965
mp 54 2924 2966
intro 2967
* 0 176
= 2969 0
imp 49 2970
all 2971
* 0 0
= 2973 0
ind 49
mul0 0
law 2976
mp 2974 2975 2977
* 0 6
= 2979 1
+ 48 0
+ 2808 0
= 2982 1
add0 48
law 2984
subst 2983 48 0 268 2985
mulS 0 1
law 2987
subst 2980 2981 0 2986 2988
intro 2989
gen 2990
mp 2972 2978 2991
mp 50 2968 2992
intro 2993
= 105 25
= 104 17
imp 2995 2996
= 120 8
= 119 5
imp 2998 2999
all 3000
spec 40 17 268
spec 3001 5 3002
spec 2997 1 3003
= 127 1
= 1849 1
spec 14 5 1510
subst 3006 13 8 3007 268
subst 3005 42 8 3008 1892
mp 36 3004 3009
intro 3010
gen 3011
gen 3012
gen 3013
mp 47 2994 3014
intro 3015
+ 17 176
= 3017 1731
imp 3018 37
imp 38 3019
all 3020
= 1517 1515
imp 3022 96
ind 38
subst 2551 1515 1 1521 268
subst 862 1517 1 3025 1754
intro 3026
mp 3023 3024 3027
= 1844 9
inj 25 8
law 3030
+ 104 6
= 3032 1
subst 3033 1731 9 2789 268
= 1 3032
addS 17 1
law 3036
refl 3017
law 3038
subst 3035 3017 1844 3037 3039
subst 1847 3017 9 3034 3040
mp 3029 3031 3041
mp 36 268 3042
intro 3043
intro 3044
gen 3045
mp 3021 3028 3046
gen 3047
gen 3048
mp 41 3016 3049
intro 3050
+ 104 18
= 3052 1
+ 2664 5
= 3054 1
+ 2358 1
+ 17 104
+ 3057 1
+ 17 105
= 3058 3059
spec 2336 17 2337
spec 3060 1 3061
= 3054 13
spec 1860 5 1861
refl 19
law 3065
subst 3063 18 2358 3064 3066
subst 3055 3056 31 3062 3067
= 1 3054
+ 2664 1
+ 104 25
= 3070 3071
= 2474 2379
all 3073
spec 23 17 268
spec 3074 5 3075
spec 3072 1 3076
subst 3069 19 20 3077 3066
subst 3053 19 31 3068 3078
gen 3079
gen 3080
gen 3081
mp 35 3051 3082
intro 3083
+ 17 13
+ 127 17
= 1 3086
spec 3074 1 3075
spec 2335 5 3088
refl 26
law 3090
subst 3087 26 3085 3089 3091
= 3052 105
refl 20
law 3094
subst 3093 8 13 1765 3095
subst 3053 3085 26 3092 3096
subst 3055 20 26 3097 3077
gen 3098
gen 3099
gen 3100
mp 30 3084 3101
intro 3102
+ 18 176
+ 17 1731
= 3104 3105
imp 21 3106
all 3107
+ 8 0
+ 5 1515
= 3109 3110
ind 21
+ 18 0
= 3113 1
= 18 25
= 1 1517
refl 1515
law 3117
subst 3116 1515 1 1521 3118
refl 8
law 3120
subst 3115 1 1515 3119 3121
add0 8
law 3123
subst 3114 8 3110 3122 3124
mp 3111 3112 3125
+ 2664 6
= 3127 1
s 19
s 3054
= 3130 1
s 20
s 3052
= 3133 1
+ 17 9
+ 104 2740
= 3136 105
= 1 1745
subst 3138 1731 9 2789 1813
refl 3135
law 3140
subst 3137 9 1731 3139 3141
= 1 3136
addS 17 8
law 3144
subst 3143 3135 3132 3145 3141
subst 3134 3135 3105 3142 3146
= 3130 176
refl 3129
law 3149
subst 3148 19 20 268 3150
subst 3131 3132 3105 3147 3151
addS 18 1
law 3153
subst 3128 3129 3105 3152 3154
intro 3155
gen 3156
mp 3108 3126 3157
gen 3158
gen 3159
mp 24 3103 3160
intro 3161
+ 176 5
= 1731 3163
imp 14 3164
all 3165
= 1515 2
ind 14
+ 0 5
= 1 3169
refl 2
law 3171
subst 3170 2 1 2561 3172
subst 2549 1 2 3173 1521
mp 3167 3168 3174
= 2740 1
s 13
+ 6 17
= 1 3178
spec 11 1 268
spec 10 5 3180
refl 3163
law 3182
subst 3179 3163 3177 3181 3183
= 2740 176
refl 9
law 3186
subst 3185 8 13 268 3187
subst 3176 3177 3163 3184 3188
subst 1746 9 3163 3189 2789
intro 3190
gen 3191
mp 3166 3175 3192
gen 3193
mp 16 3162 3194
intro 3195
+ 6 176
s 1731
= 3197 3198
imp 10 3199
all 3200
+ 176 0
= 3202 1516
ind 10
+ 6 0
= 3205 1
subst 1682 1 1515 3119 1707
add0 176
law 3208
subst 3206 176 1516 3207 3209
mp 3203 3204 3210
+ 151 6
= 3212 1
s 7
s 1747
= 3215 1
s 9
s 2740
= 3218 176
refl 3217
law 3220
subst 3219 9 1731 3139 3221
= 3215 176
refl 3214
law 3224
subst 3223 7 9 268 3225
subst 3216 3217 3198 3222 3226
addS 6 1
law 3228
subst 3213 3214 3198 3227 3229
intro 3230
gen 3231
mp 3201 3211 3232
gen 3233
mp 12 3196 3234
intro 3235
+ 0 176
= 3237 176
imp 3 3238
all 3239
+ 0 0
= 3241 0
ind 3
add0 0
law 3244
mp 3242 3243 3245
+ 0 6
= 3247 1
s 2
s 3169
= 3250 176
refl 3249
law 3252
subst 3251 2 1 268 3253
addS 0 1
law 3255
subst 3248 3249 176 3254 3256
intro 3257
gen 3258
mp 3240 3246 3259
mp 4 3236 3260"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 12 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n4) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n5) → False)) → False) → (((n4 * n6) = n0) → (((n4 * n7) = n1) → (((n5 * n8) = n2) → (((n5 * n9) = n3) → (((((n0 * n3) = (n2 * n1)) → ((n6 * n9) = (n8 * n7))) → ((((n6 * n9) = (n8 * n7)) → ((n0 * n3) = (n2 * n1))) → False)) → False))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n4)) → ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n5)) → (((n4 * n6) = n0) → (((n4 * n7) = n1) → (((n5 * n8) = n2) → (((n5 * n9) = n3) → ((((n0 * n3) = (n2 * n1)) → ((n6 * n9) = (n8 * n7))) ∧ (((n6 * n9) = (n8 * n7)) → ((n0 * n3) = (n2 * n1)))))))))))))))))))) :=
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
