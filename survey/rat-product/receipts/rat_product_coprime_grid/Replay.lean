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
v n5
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n3
= 2 9
imp 10 5
all 11
imp 12 5
z
s 14
= 1 15
imp 13 16
imp 8 17
all 18
v n4
= 2 20
imp 21 5
all 22
imp 23 5
imp 24 17
all 25
v n2
= 2 27
imp 28 5
all 29
imp 30 5
imp 31 16
imp 8 32
all 33
imp 24 32
all 35
* 3 20
= 2 37
imp 38 5
all 39
imp 40 5
* 9 27
= 2 42
imp 43 5
all 44
imp 45 5
imp 46 16
imp 41 47
all 48
imp 36 49
imp 34 50
imp 26 51
imp 19 52
all 53
all 54
all 55
all 56"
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
= 59 122
imp 241 89
all 242
imp 243 89
= 59 17
imp 245 89
all 246
imp 247 89
= 1 51
imp 248 249
imp 244 250
all 251
imp 244 249
imp 248 253
all 254
imp 252 255
all 256
all 257
imp 226 89
all 259
imp 260 89
imp 261 201
all 262
imp 248 248
imp 102 264
all 265
imp 266 89
imp 92 267
imp 268 89
imp 269 89
imp 102 270
imp 271 89
all 272
+ 51 1
= 274 5
imp 275 89
all 276
imp 277 89
imp 278 207
all 279
= 274 6
imp 281 89
all 282
imp 283 89
all 284
s 122
= 7 286
imp 287 89
all 288
imp 289 89
* 286 1
+ 291 5
= 292 17
imp 293 89
all 294
imp 295 89
imp 296 89
imp 290 297
imp 298 89
imp 299 89
all 300
imp 301 89
all 302
all 303
= 7 122
imp 305 89
all 306
imp 307 89
+ 69 1
= 309 122
imp 310 89
imp 308 311
imp 312 89
imp 313 89
all 314
imp 315 89
imp 316 89
all 317
imp 318 89
imp 278 319
all 320
all 321
= 17 0
= 1 122
imp 323 324
= 274 122
imp 326 89
all 327
imp 328 89
* 122 1
+ 330 5
= 331 137
imp 332 89
all 333
imp 334 89
imp 335 89
imp 308 336
imp 337 89
imp 329 338
imp 339 89
imp 325 340
imp 341 89
imp 313 342
all 343
all 344
all 345
all 346
= 5 0
= 1 17
imp 348 349
= 274 17
imp 351 89
all 352
imp 353 89
= 7 17
imp 355 89
all 356
imp 357 89
+ 70 5
= 359 122
imp 360 89
all 361
imp 362 89
imp 363 89
imp 358 364
imp 365 89
imp 354 366
imp 367 89
imp 350 368
imp 369 89
imp 370 89
all 371
imp 372 89
all 373
all 374
imp 183 118
all 376
all 377
= 59 137
imp 379 89
all 380
imp 381 89
imp 244 248
imp 382 383
all 384
imp 385 89
imp 248 386
imp 387 89
imp 388 89
imp 244 389
imp 390 89
imp 382 248
imp 244 392
all 393
imp 394 89
imp 244 395
imp 396 89
imp 397 89
imp 248 398
imp 399 89
imp 391 400
all 401
all 402
all 403
= 330 17
imp 405 89
all 406
imp 407 89
= 330 18
imp 409 89
all 410
imp 411 89
= 330 5
imp 413 89
all 414
imp 415 89
imp 412 416
imp 408 417
all 418
all 419
all 420
imp 412 408
imp 416 422
all 423
all 424
all 425
+ 17 158
+ 0 330
= 427 428
imp 429 89
all 430
imp 431 89
imp 432 89
all 433
imp 434 89
= 70 5
imp 436 89
all 437
imp 438 89
imp 435 439
all 440
all 441
v n5
* 443 5
+ 137 444
* 443 1
+ 122 446
= 445 447
imp 448 89
all 449
imp 450 89
imp 451 89
all 452
imp 453 89
+ 122 444
+ 17 446
= 455 456
imp 457 89
all 458
imp 459 89
imp 460 89
all 461
imp 462 89
= 445 456
imp 464 89
all 465
imp 466 89
imp 467 89
all 468
imp 469 89
imp 463 470
imp 454 471
all 472
all 473
all 474
all 475
* 137 5
+ 122 477
* 137 1
+ 17 479
= 478 480
imp 481 89
all 482
imp 483 89
imp 484 89
all 485
imp 486 89
+ 17 477
+ 122 479
= 488 489
imp 490 89
all 491
imp 492 89
imp 493 89
all 494
imp 495 89
imp 487 496
all 497
all 498
all 499
= 479 122
imp 501 89
all 502
imp 503 89
imp 487 463
imp 504 505
all 506
all 507
all 508
all 509
imp 439 435
all 511
all 512
= 59 443
imp 514 89
all 515
imp 516 89
imp 517 248
imp 382 518
all 519
imp 520 89
imp 382 521
imp 522 89
imp 523 89
imp 244 524
imp 525 89
imp 244 518
all 527
imp 528 89
imp 382 529
imp 530 89
imp 531 89
imp 248 532
imp 533 89
imp 526 534
imp 454 535
all 536
all 537
all 538
all 539
imp 323 348
= 7 137
imp 542 89
all 543
imp 544 89
* 122 17
+ 546 1
= 547 137
imp 548 89
imp 545 549
imp 550 89
imp 551 89
all 552
imp 553 89
imp 329 554
imp 555 89
imp 541 556
imp 557 89
imp 313 558
all 559
all 560
all 561
all 562
imp 348 201
imp 354 316
imp 565 89
imp 564 566
imp 567 89
imp 568 89
all 569
imp 570 89
all 571
all 572
imp 210 358
all 574
all 575
s 137
+ 577 1
s 443
= 578 579
imp 580 89
all 581
imp 582 89
* 577 5
+ 584 122
= 585 443
* 577 1
+ 587 17
= 588 443
imp 589 214
imp 586 590
imp 583 591
all 592
all 593
all 594
all 595
all 596
all 597
+ 286 1
= 599 443
imp 600 89
all 601
imp 602 89
* 137 122
+ 604 17
= 605 443
imp 606 89
imp 603 607
imp 608 89
= 7 443
imp 610 89
all 611
imp 612 89
+ 477 1
= 614 443
imp 615 89
imp 613 616
imp 617 89
= 122 5
= 17 1
imp 620 89
imp 619 621
imp 622 89
imp 618 623
imp 609 624
all 625
all 626
all 627
all 628
all 629
all 630
imp 342 313
imp 558 632
imp 329 633
all 634
all 635
all 636
all 637
imp 342 310
imp 558 639
all 640
all 641
all 642
all 643
+ 137 330
= 427 645
imp 646 89
all 647
imp 648 89
imp 649 89
all 650
imp 651 89
imp 370 652
all 653
all 654
all 655
= 122 0
= 5 17
imp 657 658
= 274 137
imp 660 89
all 661
imp 662 89
= 179 137
imp 664 89
all 665
imp 666 89
+ 479 17
= 668 122
imp 669 89
all 670
imp 671 89
imp 672 89
imp 667 673
imp 674 89
imp 663 675
imp 676 89
imp 659 677
imp 678 89
imp 517 392
all 680
imp 681 89
imp 244 682
imp 683 89
imp 684 89
imp 382 685
imp 686 89
imp 534 687
imp 679 688
all 689
all 690
all 691
all 692
= 25 122
imp 694 89
all 695
imp 696 89
imp 391 89
all 698
imp 699 89
imp 697 700
all 701
all 702
all 703
all 700
all 705
imp 439 416
imp 408 707
all 708
all 709
all 710
* 546 1
= 712 158
imp 713 89
all 714
imp 715 89
imp 439 716
all 717
all 718
all 719
imp 323 89
imp 716 439
imp 721 722
all 723
all 724
all 725
= 330 443
imp 727 89
all 728
imp 729 89
= 330 137
imp 731 89
all 732
imp 733 89
v n6
= 59 735
imp 736 89
all 737
imp 738 89
imp 517 382
imp 739 740
all 741
imp 742 89
imp 734 743
imp 744 89
imp 745 89
imp 730 746
imp 747 89
* 17 443
= 59 749
imp 750 89
all 751
imp 752 89
* 17 137
= 59 754
imp 755 89
all 756
imp 757 89
* 17 122
= 59 759
imp 760 89
all 761
imp 762 89
imp 758 763
imp 753 764
imp 748 765
all 766
all 767
all 768
all 769
all 770
imp 114 439
all 772
all 773
= 55 17
imp 775 89
all 776
imp 777 89
= 59 51
imp 779 89
all 780
imp 781 89
imp 248 782
imp 244 783
all 784
imp 785 89
imp 97 786
imp 787 89
imp 788 89
imp 778 789
imp 790 89
imp 252 791
all 792
all 793
= 330 69
imp 795 89
all 796
imp 797 89
imp 408 798
all 799
all 800
all 801
= 59 546
imp 803 89
all 804
imp 805 89
imp 806 244
imp 244 806
imp 808 89
imp 807 809
imp 810 89
imp 255 811
all 812
all 813
all 814
imp 382 249
imp 248 816
all 817
imp 806 248
imp 248 806
imp 820 89
imp 819 821
imp 822 89
imp 818 823
all 824
all 825
all 826
imp 382 250
all 828
imp 252 829
imp 408 830
all 831
all 832
all 833
= 59 604
imp 835 89
all 836
imp 837 89
imp 838 250
all 839
imp 252 840
imp 829 841
all 842
all 843
all 844
* 443 137
= 59 846
imp 847 89
all 848
imp 849 89
imp 850 249
imp 806 851
all 852
imp 838 249
imp 248 854
all 855
imp 840 856
hyp
spec 257 59 858
spec 857 546 859
imp 248 851
all 861
imp 244 851
all 863
imp 517 250
all 865
* 443 122
= 59 867
imp 868 89
all 869
imp 870 89
imp 871 250
all 872
imp 252 873
imp 866 874
all 875
spec 844 5 858
spec 876 1 877
spec 842 546 878
imp 850 253
all 880
* 735 443
= 59 882
imp 883 89
all 884
imp 885 89
imp 886 250
all 887
imp 886 249
imp 248 889
all 890
imp 888 891
spec 257 546 858
spec 892 5 893
imp 382 253
all 895
imp 517 253
all 897
imp 739 250
all 899
imp 866 888
imp 900 901
v n7
= 59 903
imp 904 89
all 905
imp 906 89
imp 907 250
all 908
* 903 122
= 59 910
imp 911 89
all 912
imp 913 89
imp 914 250
all 915
imp 252 916
imp 909 917
all 918
spec 844 122 858
spec 919 17 920
spec 902 5 921
mp 898 922 858
mp 896 923 858
mp 881 894 924
mp 864 879 925
imp 850 250
all 927
spec 892 1 893
spec 902 1 921
mp 866 930 858
mp 829 931 858
mp 928 929 932
mp 862 926 933
mp 853 860 934
intro 935
intro 936
intro 937
intro 938
gen 939
gen 940
gen 941
gen 942
intro 943
spec 895 1 858
imp 838 244
imp 244 838
imp 947 89
imp 946 948
imp 517 249
imp 248 950
all 951
imp 739 249
imp 248 953
all 954
imp 850 382
imp 382 850
imp 957 89
imp 956 958
imp 959 89
imp 955 960
imp 907 249
imp 248 962
all 963
* 735 17
= 59 965
imp 966 89
all 967
imp 968 89
imp 969 248
imp 248 969
imp 971 89
imp 970 972
imp 973 89
imp 964 974
all 975
spec 826 122 858
spec 976 17 977
spec 961 1 978
imp 244 950
all 980
= 70 122
imp 982 89
all 983
imp 984 89
imp 829 252
imp 985 986
spec 833 1 858
spec 832 5 988
spec 987 122 989
mp 248 990 858
imp 900 955
spec 257 122 858
spec 992 5 993
mp 898 994 858
mp 981 991 995
mp 952 979 996
mp 946 858 858
intro 998
intro 999
mp 949 997 1000
intro 1001
dne 1002
mp 838 1003 858
mp 244 945 1004
mp 248 1005 858
intro 1006
intro 1007
gen 1008
intro 1009
intro 1010
gen 1011
gen 1012
gen 1013
mp 845 944 1014
intro 1015
= 70 443
imp 1017 89
all 1018
imp 1019 89
= 446 5
imp 1021 89
all 1022
imp 1023 89
imp 1024 439
imp 1020 1025
spec 710 1 858
spec 709 122 1027
spec 1026 17 1028
mp 382 1029 858
mp 504 1030 858
mp 244 945 1031
mp 248 1032 858
intro 1033
intro 1034
gen 1035
intro 1036
intro 1037
gen 1038
gen 1039
gen 1040
mp 834 1016 1041
intro 1042
imp 763 248
imp 248 763
imp 1045 89
imp 1044 1046
* 122 137
= 59 1048
imp 1049 89
all 1050
imp 1051 89
imp 1052 244
imp 244 1052
imp 1054 89
imp 1053 1055
imp 1056 89
imp 952 1057
= 59 156
imp 1059 89
all 1060
imp 1061 89
imp 1062 382
imp 382 1062
imp 1064 89
imp 1063 1065
imp 1066 89
imp 255 1067
all 1068
spec 814 5 858
spec 1069 17 1070
spec 1058 1 1071
mp 818 1072 858
mp 1044 858 858
intro 1074
intro 1075
mp 1047 1073 1076
intro 1077
dne 1078
* 5 17
* 1 122
= 330 1081
spec 66 17 858
spec 1082 5 1083
subst 439 69 1080 1084 858
mp 763 1079 1085
intro 1086
mp 819 858 1087
= 1 546
refl 69
law 1090
subst 1089 69 1080 1084 1091
= 70 158
imp 1093 89
all 1094
imp 1095 89
imp 985 1096
spec 801 1 858
spec 800 5 1098
spec 1097 17 1099
mp 248 1100 858
subst 439 1080 69 1092 1101
intro 1102
mp 820 1088 1103
intro 1104
intro 1105
gen 1106
gen 1107
gen 1108
mp 827 1043 1109
intro 1110
* 17 51
spec 53 17 858
= 59 158
imp 1114 89
all 1115
imp 1116 89
imp 244 782
imp 248 1118
all 1119
imp 1120 89
imp 778 1121
imp 1122 89
imp 1123 89
imp 97 1124
imp 1125 89
= 55 122
imp 1127 89
all 1128
imp 1129 89
imp 382 782
imp 244 1131
all 1132
imp 1133 89
imp 1130 1134
imp 1135 89
imp 1136 89
imp 778 1137
imp 1138 89
* 137 51
= 59 1140
imp 1141 89
all 1142
imp 1143 89
imp 838 1144
imp 1062 1145
imp 1139 1146
= 55 137
imp 1148 89
all 1149
imp 1150 89
imp 517 782
imp 382 1152
all 1153
imp 1154 89
imp 1151 1155
imp 1156 89
imp 1157 89
imp 1130 1158
imp 1159 89
= 59 1112
imp 1161 89
all 1162
imp 1163 89
imp 758 1164
imp 763 1165
imp 1160 1166
all 1167
imp 739 382
imp 517 1169
all 1170
imp 1171 89
imp 730 1172
imp 1173 89
imp 1174 89
imp 734 1175
imp 1176 89
imp 753 763
imp 758 1178
imp 1177 1179
all 1180
all 1181
spec 770 1 858
spec 769 5 1183
spec 1182 51 1184
spec 1168 17 1185
spec 1147 1 1186
spec 793 1 858
spec 792 5 1188
mp 255 1189 858
mp 1126 1187 1190
* 1 17
= 1192 70
spec 1115 17 858
= 1 158
spec 1082 1 1083
refl 70
law 1197
subst 1195 70 1192 1196 1198
mp 1193 1194 1199
intro 1200
mp 1117 1191 1201
mp 806 1202 858
subst 439 1112 17 1113 1203
intro 1204
mp 807 858 1205
= 70 137
imp 1207 89
all 1208
imp 1209 89
= 70 477
imp 1211 89
all 1212
imp 1213 89
imp 1210 1214
spec 800 17 1098
spec 1215 5 1216
mp 244 1217 858
intro 1218
mp 808 1206 1219
intro 1220
intro 1221
gen 1222
gen 1223
gen 1224
mp 815 1111 1225
intro 1226
= 479 546
imp 1228 89
all 1229
imp 1230 89
* 122 64
= 1232 69
spec 1229 64 858
* 137 1080
= 1235 1
* 330 5
* 477 17
= 1238 1192
refl 1237
law 1240
subst 1239 330 17 858 1241
= 1 1238
* 477 1
* 137 59
= 1244 1245
* 444 1
* 443 59
= 1247 1248
all 1249
spec 86 122 858
spec 1250 1 1251
spec 1246 5 1252
subst 1243 1237 1232 1253 1241
subst 1236 1237 69 1242 1254
mp 1233 1234 1255
intro 1256
mp 1231 858 1257
intro 1258
gen 1259
mp 407 858 1260
intro 1261
dne 1262
intro 1263
gen 1264
gen 1265
gen 1266
mp 802 1227 1267
intro 1268
spec 97 5 858
mp 778 858 1270
spec 97 1 858
mp 97 858 1272
spec 773 1 858
spec 772 51 1274
mp 244 945 858
mp 248 1276 858
mp 249 1275 1277
intro 1278
intro 1279
gen 1280
mp 785 1273 1281
intro 1282
mp 788 1271 1283
intro 1284
intro 1285
gen 1286
gen 1287
mp 794 1269 1288
intro 1289
spec 92 5 858
subst 416 5 1 858 1291
intro 1292
gen 1293
gen 1294
mp 774 1290 1295
intro 1296
imp 348 89
* 122 735
= 59 1299
imp 1300 89
all 1301
imp 1302 89
* 122 443
= 59 1304
imp 1305 89
all 1306
imp 1307 89
* 137 903
= 59 1309
imp 1310 89
all 1311
imp 1312 89
* 137 735
= 59 1314
imp 1315 89
all 1316
imp 1317 89
imp 1318 248
imp 1313 1319
all 1320
imp 1321 89
imp 1308 1322
imp 1323 89
imp 1324 89
imp 1303 1325
imp 1326 89
imp 1327 89
all 1328
v n8
* 443 1330
= 59 1331
imp 1332 89
all 1333
imp 1334 89
imp 1335 383
all 1336
imp 1337 89
imp 248 1338
imp 1339 89
imp 1340 89
imp 1313 1341
imp 1342 89
imp 1343 89
all 1344
imp 1345 89
* 5 122
* 5 137
spec 705 1348 858
spec 1346 1347 1349
= 70 1048
imp 1351 89
all 1352
imp 1353 89
= 330 1304
imp 1355 89
all 1356
imp 1357 89
= 330 1299
imp 1359 89
all 1360
imp 1361 89
mp 1324 858 858
intro 1363
intro 1364
mp 1326 858 1365
intro 1366
dne 1367
mp 1321 858 858
intro 1369
intro 1370
mp 1323 1368 1371
intro 1372
dne 1373
spec 1320 17 1374
= 749 749
spec 1360 443 858
refl 749
law 1378
mp 1376 1377 1379
intro 1380
mp 1362 1375 1381
= 754 754
spec 1356 137 858
refl 754
law 1385
mp 1383 1384 1386
intro 1387
mp 1358 1382 1388
* 137 443
= 330 1390
imp 1391 89
all 1392
imp 1393 89
= 70 1390
imp 1395 89
all 1396
imp 1397 89
= 479 5
imp 1399 89
all 1400
imp 1401 89
imp 416 1402
imp 504 1403
= 446 17
imp 1405 89
all 1406
imp 1407 89
imp 439 1024
imp 1408 1409
all 1410
spec 710 17 858
spec 1411 5 1412
spec 1404 1048 1413
= 330 1314
imp 1415 89
all 1416
imp 1417 89
= 330 1309
imp 1419 89
all 1420
imp 1421 89
* 443 903
= 59 1423
imp 1424 89
all 1425
imp 1426 89
imp 1427 244
imp 1335 1428
= 70 1314
imp 1430 89
all 1431
imp 1432 89
all 1429
imp 1434 89
imp 1433 1435
= 70 1309
imp 1437 89
all 1438
imp 1439 89
imp 1436 89
imp 1441 89
imp 1440 1442
mp 1441 858 858
intro 1444
intro 1445
mp 1443 858 1446
intro 1447
dne 1448
mp 1434 858 858
intro 1450
intro 1451
mp 1436 1449 1452
intro 1453
dne 1454
spec 1429 17 1455
mp 1422 1456 858
mp 1418 1457 858
mp 408 1414 1458
* 443 735
= 59 1460
imp 1461 89
all 1462
imp 1463 89
* 443 17
* 1465 1
= 1466 444
imp 1467 89
all 1468
imp 1469 89
imp 439 1470
* 965 1
* 735 5
= 1472 1473
imp 1474 89
all 1475
imp 1476 89
imp 439 1477
all 1478
spec 719 122 858
spec 1479 1 1480
spec 1471 137 1481
= 59 1330
imp 1483 89
all 1484
imp 1485 89
imp 907 739
imp 1486 1487
= 446 735
imp 1489 89
all 1490
imp 1491 89
all 1488
imp 1493 89
imp 1492 1494
= 446 903
imp 1496 89
all 1497
imp 1498 89
imp 1495 89
imp 1500 89
imp 1499 1501
mp 1500 858 858
intro 1503
intro 1504
mp 1502 858 1505
intro 1506
dne 1507
mp 1493 858 858
intro 1509
intro 1510
mp 1495 1508 1511
intro 1512
dne 1513
spec 1488 1 1514
= 1244 1309
imp 1516 89
all 1517
imp 1518 89
imp 657 89
= 137 0
imp 1521 89
imp 1470 439
imp 1522 1523
= 443 0
imp 1525 89
imp 1477 439
imp 1526 1527
all 1528
spec 725 122 858
spec 1529 1 1530
spec 1524 735 1531
mp 1520 1532 858
= 1 477
refl 330
law 1535
subst 1534 330 5 858 1536
mp 1440 858 858
intro 1538
intro 1539
mp 1443 858 1540
intro 1541
dne 1542
subst 1335 5 330 1537 1543
mp 1519 1533 1544
mp 907 1515 1545
= 1244 1314
imp 1547 89
all 1548
imp 1549 89
spec 1524 443 1531
mp 1520 1551 858
mp 1433 858 858
intro 1553
intro 1554
mp 1436 1449 1555
intro 1556
dne 1557
subst 1427 5 330 1537 1558
mp 1550 1552 1559
mp 739 1546 1560
mp 517 1482 1561
subst 1464 330 5 858 1562
mp 1398 1459 1563
mp 1394 858 1564
intro 1565
gen 1566
mp 415 1389 1567
intro 1568
dne 1569
mp 1354 858 1570
intro 1571
gen 1572
mp 1329 1350 1573
intro 1574
dne 1575
mp 763 858 1576
intro 1577
= 1 759
= 1081 0
refl 5
law 1581
subst 349 5 0 858 1582
spec 49 17 858
subst 1580 0 5 1583 1584
refl 1080
law 1586
subst 1579 1080 0 1585 1587
spec 102 1 858
subst 439 0 1080 1588 1589
mp 763 858 1590
intro 1591
mp 1298 1578 1592
intro 1593
dne 1594
intro 1595
intro 1596
intro 1597
gen 1598
gen 1599
gen 1600
gen 1601
gen 1602
mp 771 1297 1603
intro 1604
spec 406 1 858
= 137 203
imp 1607 89
all 1608
spec 208 122 858
mp 1520 1610 858
= 158 17
* 158 203
= 1613 230
* 156 203
* 122 203
= 1615 1616
= 156 122
imp 1617 1618
* 867 203
= 1620 231
= 867 5
imp 1621 1622
all 1623
spec 239 158 858
spec 1624 17 1625
spec 1619 1 1626
* 156 1
= 1628 330
* 156 443
= 1630 1
* 604 5
* 846 17
= 1633 1
* 1 443
= 446 1635
spec 66 137 858
spec 1636 17 1637
subst 1634 156 754 1638 858
* 5 1048
= 1 1633
* 1048 5
* 1390 17
= 1643 1
* 122 1348
* 137 749
= 1646 1
* 1347 137
* 754 1
* 17 479
= 1649 1650
* 158 1
* 122 59
= 1652 1653
all 1654
spec 86 5 858
spec 1655 122 1656
spec 1651 137 1657
* 158 137
= 1630 1635
* 1 137
= 479 1661
spec 66 122 858
spec 1662 5 1663
refl 1659
law 1665
subst 1660 158 1347 1664 1666
= 1 1630
* 137 70
= 1628 1669
spec 1250 5 1251
spec 1670 137 1671
subst 1668 1659 1645 1672 1666
subst 1647 1659 1648 1667 1673
subst 1647 1648 1640 1658 1674
* 122 477
* 137 1465
= 1677 479
spec 1636 5 1637
refl 1676
law 1680
subst 1678 477 1348 1679 1681
* 1390 1
* 137 446
= 1683 1684
spec 1250 137 1251
spec 1685 5 1686
subst 1644 1676 1645 1682 1687
subst 1644 1645 1640 1675 1688
= 1633 1192
spec 1636 122 1637
refl 1632
law 1692
subst 1690 604 1048 1691 1693
subst 1634 1642 1640 1689 1694
subst 1641 1632 1640 1695 1693
subst 1631 1648 1640 1658 1667
subst 1631 1640 1632 1696 1697
subst 1631 1632 754 1639 1698
subst 1629 137 203 858 1699
mp 1614 1627 1700
mp 1612 858 1701
intro 1702
gen 1703
mp 1609 1611 1704
intro 1705
dne 1706
mp 436 1606 1707
intro 1708
mp 408 858 1709
intro 1710
gen 1711
mp 715 858 1712
intro 1713
dne 1714
intro 1715
intro 1716
gen 1717
gen 1718
gen 1719
mp 726 1605 1720
intro 1721
* 604 1
= 1723 156
imp 1724 89
all 1725
imp 1726 89
spec 1725 1 858
= 1632 1
* 122 70
* 137 158
= 1731 479
refl 1730
law 1733
subst 1732 70 5 858 1734
* 1 759
= 1 1731
= 1731 1
* 122 1192
* 137 1347
= 1740 1
* 1 546
* 5 604
= 1743 59
spec 1662 17 1663
refl 1742
law 1746
subst 1744 546 759 1745 1747
* 1081 17
* 1348 1
* 5 479
= 1750 1751
spec 86 1 858
spec 85 122 1753
spec 1752 17 1754
* 330 17
* 477 122
= 1757 1081
spec 1662 1 1663
refl 1756
law 1760
subst 1758 330 1081 1759 1761
= 1 1757
spec 1246 17 1252
subst 1763 1756 1739 1764 1761
subst 1741 1756 1749 1762 1765
subst 1741 1749 1742 1755 1766
subst 1741 1742 1736 1748 1767
subst 1732 70 1192 1196 1734
subst 1738 1739 1736 1768 1769
subst 1737 1730 1736 1770 1734
* 759 1
= 1642 1
* 17 1081
= 1645 1
* 1192 122
* 1347 1
* 5 330
= 1777 1778
spec 85 17 1753
spec 1779 122 1780
* 70 122
= 1659 1661
refl 1782
law 1784
subst 1783 70 1192 1196 1785
= 1 1659
all 1246
spec 86 17 858
spec 1788 1 1789
spec 1654 122 1790
subst 1787 1782 1774 1791 1785
subst 1775 1782 1776 1786 1792
subst 1775 1776 1736 1781 1793
* 17 330
= 1676 330
refl 1795
law 1797
subst 1796 330 1081 1759 1798
* 1048 1
* 122 479
= 1800 1801
spec 1788 122 1789
spec 1802 1 1803
subst 1773 1795 1774 1799 1804
subst 1773 1774 1736 1794 1805
= 1632 64
refl 712
law 1808
subst 1807 546 759 1745 1809
subst 1729 1772 1736 1806 1810
subst 1729 1736 1730 1771 1811
subst 1729 1730 158 1735 1812
mp 713 1728 1813
intro 1814
mp 1727 858 1815
intro 1816
gen 1817
mp 438 858 1818
intro 1819
dne 1820
intro 1821
gen 1822
gen 1823
gen 1824
mp 720 1722 1825
intro 1826
= 479 17
imp 1828 89
all 1829
imp 1830 89
= 446 122
imp 1832 89
all 1833
imp 1834 89
= 1245 17
spec 1833 59 858
* 443 69
= 1838 1
* 1465 5
= 1840 1
= 1840 64
refl 1244
law 1843
subst 1842 477 122 858 1844
subst 1841 330 17 858 1845
= 1 1840
* 443 70
= 1466 1848
* 1473 1
* 735 59
= 1850 1851
all 1852
spec 86 137 858
spec 1853 5 1854
spec 1849 1 1855
subst 1847 1244 1245 1856 1844
subst 1839 1244 17 1846 1857
mp 1836 1837 1858
intro 1859
mp 1835 858 1860
intro 1861
gen 1862
mp 407 858 1863
intro 1864
dne 1865
mp 1831 858 1866
intro 1867
gen 1868
mp 407 858 1869
intro 1870
dne 1871
intro 1872
intro 1873
gen 1874
gen 1875
gen 1876
mp 711 1827 1877
intro 1878
= 25 17
imp 1880 89
all 1881
imp 1882 89
= 123 122
imp 1884 89
all 1885
imp 1886 89
imp 517 383
all 1888
imp 1889 89
imp 248 1890
imp 1891 89
imp 1892 89
imp 382 1893
imp 1894 89
imp 1895 89
all 1896
imp 1897 89
imp 1887 1898
= 25 137
imp 1900 89
all 1901
imp 1902 89
imp 1903 700
all 1904
spec 703 5 858
spec 1905 5 1906
spec 1899 1 1907
spec 107 5 858
mp 1883 1908 1909
gen 1910
gen 1911
mp 706 1879 1912
intro 1913
= 25 286
imp 1915 89
all 1916
imp 1917 89
imp 1918 700
all 1919
all 1920
imp 703 1921
all 1922
= 25 0
imp 1924 89
all 1925
imp 1926 89
imp 1927 700
all 1928
all 1929
ind 703
imp 244 264
all 1932
imp 1933 89
imp 92 1934
imp 1935 89
imp 1936 89
imp 248 1937
imp 1938 89
spec 698 1 858
= 70 17
imp 1941 89
all 1942
imp 1943 89
imp 244 244
imp 248 1945
all 1946
imp 1947 89
imp 1944 1948
imp 1949 89
imp 1950 89
imp 439 1951
imp 1952 89
spec 262 5 858
mp 1927 1954 858
subst 349 5 0 1955 1582
spec 272 1 858
subst 1953 0 5 1956 1957
mp 1939 1940 1958
intro 1959
intro 1960
gen 1961
gen 1962
mp 1930 1931 1963
= 1 5
imp 323 1965
= 331 17
imp 1967 89
all 1968
imp 1969 89
imp 1970 89
imp 308 1971
imp 1972 89
imp 329 1973
imp 1974 89
imp 1966 1975
imp 1976 89
imp 1977 89
all 1978
spec 374 1 858
spec 373 5 1980
imp 687 89
all 1982
imp 1983 89
imp 534 89
all 1985
= 8 137
imp 1987 89
all 1988
imp 1989 89
= 25 443
imp 1991 89
all 1992
imp 1993 89
imp 1994 700
= 25 735
imp 1996 89
all 1997
imp 1998 89
imp 1999 700
all 2000
spec 2001 1 858
spec 1995 17 2002
= 7 577
imp 2004 89
all 2005
imp 2006 89
spec 377 1 858
spec 376 122 2008
= 123 577
imp 2010 89
all 2011
imp 2012 89
= 138 5
imp 2014 89
all 2015
imp 2016 89
imp 2017 196
imp 667 2018
= 599 17
imp 2020 89
all 2021
imp 2022 89
= 599 5
imp 2024 89
all 2025
imp 2026 89
imp 118 2027
imp 2023 2028
all 2029
spec 135 203 858
spec 2030 17 2031
spec 2019 286 2032
mp 1974 858 858
intro 2034
intro 2035
mp 1976 858 2036
intro 2037
dne 2038
= 0 17
imp 2040 89
= 2 122
imp 2042 89
all 2043
imp 2044 89
= 0 1
imp 2046 89
imp 2047 278
imp 112 2048
spec 220 0 858
spec 2049 17 2050
spec 112 17 858
mp 2045 2051 2052
refl 0
law 2054
subst 201 0 17 858 2055
mp 323 858 2056
intro 2057
mp 2041 2053 2058
mp 329 2039 2059
mp 308 858 858
intro 2061
intro 2062
mp 1972 2060 2063
intro 2064
dne 2065
mp 308 2033 2066
mp 2013 2067 858
mp 2007 2009 2068
mp 1990 2003 2069
imp 739 518
all 2071
imp 2072 89
imp 382 2073
imp 2074 89
imp 2075 89
imp 517 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
spec 2079 1 858
= 17 122
imp 1521 2083
= 274 443
imp 2085 89
all 2086
imp 2087 89
+ 446 122
= 2089 137
imp 2090 89
all 2091
imp 2092 89
imp 2093 89
imp 603 2094
imp 2095 89
imp 2088 2096
imp 2097 89
imp 2084 2098
imp 2099 89
imp 739 248
imp 382 2101
all 2102
imp 2103 89
imp 517 2104
imp 2105 89
imp 2106 89
imp 244 2107
imp 2108 89
imp 2109 2078
imp 2100 2110
= 5 137
imp 1525 2112
= 274 735
imp 2114 89
all 2115
imp 2116 89
= 179 735
imp 2118 89
all 2119
imp 2120 89
* 735 1
+ 2122 17
= 2123 443
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
imp 2121 2128
imp 2129 89
imp 2117 2130
imp 2131 89
imp 2113 2132
imp 2133 89
imp 907 248
imp 244 2135
all 2136
imp 2137 89
imp 739 2138
imp 2139 89
imp 2140 89
imp 248 2141
imp 2142 89
imp 907 2101
all 2144
imp 2145 89
imp 517 2146
imp 2147 89
imp 2148 89
imp 739 2149
imp 2150 89
imp 2143 2151
imp 2134 2152
all 2153
= 735 0
imp 2155 658
= 274 903
imp 2157 89
all 2158
imp 2159 89
= 179 903
imp 2161 89
all 2162
imp 2163 89
* 903 1
+ 2165 17
= 2166 122
imp 2167 89
all 2168
imp 2169 89
imp 2170 89
imp 2164 2171
imp 2172 89
imp 2160 2173
imp 2174 89
imp 2156 2175
imp 2176 89
imp 1486 248
imp 244 2178
all 2179
imp 2180 89
imp 907 2181
imp 2182 89
imp 2183 89
imp 248 2184
imp 2185 89
imp 1486 392
all 2187
imp 2188 89
imp 244 2189
imp 2190 89
imp 2191 89
imp 907 2192
imp 2193 89
imp 2186 2194
imp 2177 2195
all 2196
all 2197
spec 692 122 858
spec 2198 17 2199
spec 2154 5 2200
spec 2111 1 2201
mp 679 2202 858
mp 534 2203 858
mp 687 2082 2204
intro 2205
mp 2081 858 2206
intro 2207
gen 2208
mp 1986 2070 2209
intro 2210
dne 2211
mp 1984 858 2212
intro 2213
gen 2214
mp 1979 1981 2215
intro 2216
dne 2217
mp 700 858 2218
intro 2219
subst 1953 0 5 1583 1957
mp 1939 1940 2221
intro 2222
mp 700 858 2223
intro 2224
mp 1298 2220 2225
intro 2226
dne 2227
intro 2228
gen 2229
gen 2230
intro 2231
gen 2232
mp 1923 1964 2233
mp 704 1914 2234
intro 2235
imp 517 2101
all 2237
imp 2238 89
imp 517 2239
imp 2240 89
imp 2241 89
imp 382 2242
imp 2243 89
imp 2244 2078
imp 739 383
all 2246
imp 2247 89
imp 248 2248
imp 2249 89
imp 2250 89
imp 517 2251
imp 2252 89
imp 244 2101
all 2254
imp 2255 89
imp 517 2256
imp 2257 89
imp 2258 89
imp 248 2259
imp 2260 89
imp 2253 2261
all 2262
spec 403 17 858
spec 2263 122 2264
spec 2245 1 2265
+ 137 446
= 455 2267
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
+ 137 1473
+ 443 2122
= 2275 2276
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
imp 2109 2244
imp 2283 2284
* 903 5
+ 443 2286
+ 122 2165
= 2287 2288
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
imp 517 2135
all 2296
imp 2297 89
imp 739 2298
imp 2299 89
imp 2300 89
imp 382 2301
imp 2302 89
imp 2303 2143
imp 2295 2304
all 2305
* 1330 5
+ 137 2307
* 1330 1
+ 122 2309
= 2308 2310
imp 2311 89
all 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
imp 382 2178
all 2318
imp 2319 89
imp 907 2320
imp 2321 89
imp 2322 89
imp 244 2323
imp 2324 89
imp 2325 2186
imp 2317 2326
all 2327
all 2328
spec 539 122 858
spec 2329 5 2330
spec 2306 17 2331
spec 2285 1 2332
imp 1521 324
+ 446 5
= 2335 137
imp 2336 89
all 2337
imp 2338 89
imp 2339 89
imp 613 2340
imp 2341 89
imp 2088 2342
imp 2343 89
imp 2334 2344
imp 2345 89
+ 17 1473
= 2347 2276
imp 2348 89
all 2349
imp 2350 89
imp 2351 89
all 2352
imp 2353 89
imp 2346 2354
= 1 137
imp 348 2356
= 359 443
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
imp 358 2362
imp 2363 89
imp 354 2364
imp 2365 89
imp 2357 2366
imp 2367 89
+ 735 330
= 427 2369
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
imp 2368 2376
all 2377
spec 655 17 858
spec 2378 122 2379
spec 2355 5 2380
mp 679 2381 858
mp 2274 2333 2382
mp 534 2383 858
mp 526 2266 2384
intro 2385
intro 2386
gen 2387
gen 2388
gen 2389
gen 2390
mp 693 2236 2391
intro 2392
imp 323 201
+ 158 1
= 2395 137
imp 2396 89
imp 545 2397
imp 2398 89
imp 2399 89
all 2400
imp 2401 89
imp 329 2402
imp 2403 89
imp 2394 2404
imp 2405 89
imp 2406 89
all 2407
= 309 443
imp 2409 89
imp 308 2410
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
imp 354 2415
imp 2416 89
imp 564 2417
imp 2418 89
imp 2419 89
all 2420
imp 2421 89
spec 572 17 858
spec 2422 5 2423
+ 443 479
= 478 2425
imp 2426 89
all 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
spec 2430 1 858
+ 5 70
* 17 0
+ 122 2435
= 2434 2436
spec 647 0 858
= 427 1
+ 158 17
= 2440 1
* 122 0
+ 137 2442
= 1 2443
= 2443 1
+ 122 0
add0 122
law 2447
= 2443 138
mul0 17
law 2450
refl 2436
law 2452
subst 2449 2435 0 2451 2453
subst 2445 2446 122 2448 2454
subst 2444 2436 122 2455 2453
= 5 122
imp 323 2457
= 179 122
imp 2459 89
all 2460
imp 2461 89
+ 330 17
= 2463 137
imp 2464 89
all 2465
imp 2466 89
imp 2467 89
imp 2462 2468
imp 2469 89
imp 329 2470
imp 2471 89
imp 2458 2472
imp 2473 89
imp 657 348
= 157 443
imp 2476 89
imp 613 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
imp 663 2482
imp 2483 89
imp 2475 2484
imp 2485 89
imp 657 2356
+ 479 5
= 2488 443
imp 2489 89
all 2490
imp 2491 89
imp 2492 89
imp 545 2493
imp 2494 89
imp 663 2495
imp 2496 89
imp 2487 2497
imp 2498 89
imp 2499 2396
imp 2486 2500
imp 1521 348
= 7 735
imp 2503 89
all 2504
imp 2505 89
+ 1465 1
= 2507 735
imp 2508 89
imp 2506 2509
imp 2510 89
imp 2511 89
all 2512
imp 2513 89
imp 2088 2514
imp 2515 89
imp 2502 2516
imp 2517 89
= 1 443
imp 1521 2519
= 2335 735
imp 2521 89
all 2522
imp 2523 89
imp 2524 89
imp 613 2525
imp 2526 89
imp 2088 2527
imp 2528 89
imp 2520 2529
imp 2530 89
imp 2531 615
imp 2518 2532
all 2533
= 547 903
imp 2535 89
imp 545 2536
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
imp 329 2541
imp 2542 89
imp 541 2543
imp 2544 89
= 1 735
imp 323 2546
= 331 903
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
imp 308 2552
imp 2553 89
imp 329 2554
imp 2555 89
imp 2547 2556
imp 2557 89
= 309 735
imp 2558 2559
imp 2545 2560
all 2561
all 2562
spec 643 122 858
spec 2563 17 2564
spec 2534 1 2565
spec 2501 5 2566
mp 2406 2567 858
mp 2474 2568 858
subst 2441 122 2436 2456 2569
+ 1192 5
= 1 2440
= 2440 42
refl 359
law 2574
subst 2573 70 1192 1196 2575
subst 2572 359 2571 2576 2575
+ 5 1192
= 25 42
spec 15 5 858
spec 2579 1192 2580
= 427 25
refl 2434
law 2583
subst 2582 70 1192 1196 2584
subst 2439 2578 2571 2581 2585
subst 2439 2571 359 2577 2586
subst 2439 359 2436 2570 2587
mp 2437 2438 2588
intro 2589
mp 649 2433 2590
intro 2591
mp 2432 858 2592
intro 2593
gen 2594
mp 2408 2424 2595
intro 2596
dne 2597
intro 2598
gen 2599
gen 2600
gen 2601
mp 656 2393 2602
intro 2603
imp 657 323
+ 604 1
= 2606 443
imp 2607 89
imp 613 2608
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
imp 663 2613
imp 2614 89
imp 2605 2615
imp 2616 89
imp 2499 551
imp 2617 2618
imp 663 2619
imp 2531 618
imp 2518 2621
imp 2088 2622
all 2623
imp 2559 89
imp 308 2625
imp 2626 89
imp 2558 2627
imp 2545 2628
imp 329 2629
all 2630
all 2631
spec 637 122 858
spec 2632 17 2633
spec 2624 5 2634
spec 2620 1 2635
mp 329 2636 2059
mp 558 2637 858
mp 342 2638 858
mp 310 858 858
intro 2640
intro 2641
mp 312 2639 2642
intro 2643
dne 2644
mp 310 858 2645
intro 2646
+ 546 5
= 2648 1
mp 325 858 858
intro 2650
intro 2651
mp 341 858 2652
intro 2653
dne 2654
mp 323 2655 858
spec 3 1 858
= 2648 13
= 546 1
* 0 5
spec 49 5 858
= 546 1192
subst 2662 17 0 858 1091
subst 2659 2660 0 2661 2663
refl 309
law 2665
subst 2658 69 0 2664 2666
subst 2649 2 1 2657 2667
subst 2649 1 122 2656 2668
mp 310 858 2669
intro 2670
mp 721 2647 2671
intro 2672
dne 2673
intro 2674
intro 2675
gen 2676
gen 2677
gen 2678
gen 2679
mp 644 2604 2680
intro 2681
mp 555 858 858
intro 2683
intro 2684
mp 557 858 2685
intro 2686
dne 2687
mp 329 2688 858
= 2648 137
imp 2690 89
imp 667 2691
imp 2692 89
= 668 443
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
imp 667 2698
imp 2699 89
imp 603 2695
imp 2701 89
+ 846 1
= 2703 735
imp 2704 89
imp 2506 2705
imp 2706 89
= 122 1
imp 658 89
imp 2708 2709
= 179 443
imp 2711 89
all 2712
imp 2713 89
+ 604 5
= 2715 443
imp 2716 89
imp 2714 2717
imp 2718 89
= 599 735
imp 2720 89
all 2721
imp 2722 89
+ 846 17
= 2724 735
imp 2725 89
imp 2723 2726
imp 2727 89
+ 444 1
= 2729 735
imp 2730 89
imp 2506 2731
imp 2732 89
= 137 5
imp 2734 621
imp 2735 89
imp 2733 2736
imp 2728 2737
= 578 903
imp 2739 89
all 2740
imp 2741 89
+ 882 122
= 2743 903
imp 2744 89
imp 2742 2745
imp 2746 89
= 7 903
imp 2748 89
all 2749
imp 2750 89
+ 1473 1
= 2752 903
imp 2753 89
imp 2751 2754
imp 2755 89
= 443 5
imp 2708 89
imp 2757 2758
imp 2759 89
imp 2756 2760
imp 2747 2761
all 2762
= 599 1330
imp 2764 89
all 2765
imp 2766 89
* 903 735
+ 2768 17
= 2769 1330
imp 2770 89
imp 2767 2771
imp 2772 89
= 7 1330
imp 2774 89
all 2775
imp 2776 89
+ 2286 1
= 2778 1330
imp 2779 89
imp 2777 2780
imp 2781 89
= 735 5
imp 2783 621
imp 2784 89
imp 2782 2785
imp 2773 2786
all 2787
all 2788
v n9
= 599 2790
imp 2791 89
all 2792
imp 2793 89
* 1330 122
+ 2795 17
= 2796 2790
imp 2797 89
imp 2794 2798
imp 2799 89
= 7 2790
imp 2801 89
all 2802
imp 2803 89
+ 2307 1
= 2805 2790
imp 2806 89
imp 2804 2807
imp 2808 89
imp 2809 623
imp 2800 2810
all 2811
all 2812
all 2813
v n10
= 605 2815
imp 2816 89
imp 603 2817
imp 2818 89
= 614 2815
imp 2820 89
imp 613 2821
imp 2822 89
imp 2823 623
imp 2819 2824
all 2825
all 2826
all 2827
all 2828
spec 630 443 858
spec 2829 137 2830
spec 2814 122 2831
spec 2789 5 2832
spec 2763 1 2833
spec 2738 17 2834
mp 2719 2835 858
mp 2702 2836 858
mp 658 858 858
intro 2838
intro 2839
mp 2710 2837 2840
intro 2841
dne 2842
subst 2707 5 17 2843 858
intro 2844
mp 603 858 858
mp 2694 2846 858
intro 2847
mp 2702 2845 2848
mp 609 858 2849
intro 2850
gen 2851
mp 2696 858 2852
intro 2853
dne 2854
intro 2855
mp 2697 858 858
intro 2857
intro 2858
mp 2699 858 2859
intro 2860
dne 2861
mp 2697 2856 2862
intro 2863
mp 667 858 858
intro 2865
intro 2866
mp 2699 858 2867
intro 2868
dne 2869
mp 667 2864 2870
intro 2871
imp 657 2112
imp 663 2700
imp 2874 89
imp 2873 2875
mp 2874 858 858
intro 2877
intro 2878
mp 2876 858 2879
intro 2880
dne 2881
mp 663 2882 858
mp 2700 2872 2883
intro 2884
mp 548 858 858
intro 2886
intro 2887
mp 550 858 2888
intro 2889
dne 2890
mp 548 2885 2891
intro 2892
mp 545 858 858
intro 2894
intro 2895
mp 550 858 2896
intro 2897
dne 2898
mp 545 2893 2899
intro 2900
mp 551 2901 858
mp 2693 858 2902
intro 2903
gen 2904
mp 553 2689 2905
intro 2906
dne 2907
intro 2908
intro 2909
intro 2910
gen 2911
gen 2912
gen 2913
gen 2914
mp 638 2682 2915
intro 2916
= 443 203
imp 2918 89
all 2919
spec 279 137 858
= 274 286
imp 2922 89
all 2923
imp 2924 89
= 274 577
imp 2926 89
all 2927
imp 2928 89
= 578 5
imp 2930 89
all 2931
imp 2932 89
imp 2933 278
imp 2929 2934
imp 118 278
imp 354 2936
all 2937
spec 135 51 858
spec 2938 178 2939
spec 2935 137 2940
imp 112 284
spec 185 0 858
spec 2942 17 2943
mp 2045 2944 2052
mp 2925 2941 2945
intro 2846
intro 2947
mp 608 858 2948
intro 2949
dne 2950
mp 603 2946 2951
mp 2088 2921 2952
= 137 17
imp 619 89
imp 2954 2955
imp 2956 89
= 578 6
imp 2958 89
all 2959
imp 2960 89
* 203 137
+ 2962 122
= 2963 735
imp 2964 89
imp 2961 2965
imp 2966 89
* 203 17
+ 2968 5
= 2969 735
imp 2970 89
imp 183 2971
imp 2972 89
= 123 443
imp 2974 89
all 2975
imp 2976 89
+ 443 1
= 2978 122
imp 2979 89
all 2980
imp 2981 89
+ 735 1
= 2983 5
imp 2984 89
all 2985
imp 2986 89
= 8 735
imp 2988 89
all 2989
imp 2990 89
= 443 1
imp 2991 2992
imp 2987 2993
spec 224 137 858
spec 2994 17 2995
= 599 178
imp 2997 89
all 2998
imp 2999 89
* 6 122
+ 3001 17
= 3002 903
+ 58 137
= 3004 903
imp 3005 1990
imp 3003 3006
imp 3000 3007
= 578 286
imp 3009 89
all 3010
imp 3011 89
* 178 5
+ 3013 122
= 3014 1330
* 178 1
+ 3016 443
= 3017 1330
imp 3018 214
imp 3015 3019
imp 3012 3020
all 3021
+ 579 1
= 3023 577
imp 3024 89
all 3025
imp 3026 89
* 286 5
+ 3028 137
= 3029 2790
+ 291 17
= 3031 2790
imp 3032 214
imp 3030 3033
imp 3027 3034
all 3035
all 3036
= 585 2815
= 588 2815
imp 3039 214
imp 3038 3040
imp 583 3041
all 3042
all 3043
all 3044
v n11
= 585 3046
= 588 3046
imp 3048 214
imp 3047 3049
imp 583 3050
all 3051
all 3052
all 3053
all 3054
spec 597 735 858
spec 3055 1 3056
spec 3045 5 3057
spec 3037 122 3058
spec 3022 17 3059
spec 3008 137 3060
mp 183 3061 858
mp 2970 3062 858
mp 2964 3063 858
mp 2982 2996 3064
= 3023 178
imp 3066 89
all 3067
imp 3068 89
* 6 443
+ 3070 137
= 3071 903
+ 58 17
= 3073 903
imp 3074 2991
imp 3072 3075
imp 3069 3076
s 735
+ 3078 1
= 3079 286
imp 3080 89
all 3081
imp 3082 89
+ 3013 443
= 3084 1330
+ 3016 122
= 3086 1330
imp 3087 214
imp 3085 3088
imp 3083 3089
all 3090
s 903
+ 3092 1
= 3093 577
imp 3094 89
all 3095
imp 3096 89
+ 3028 735
= 3098 2790
imp 3099 3033
imp 3097 3100
all 3101
all 3102
spec 3045 122 3057
spec 3103 5 3104
spec 3091 137 3105
spec 3077 17 3106
mp 2961 3107 858
mp 2964 3108 858
mp 2970 3109 858
mp 2977 3065 3110
mp 2954 858 3111
+ 2962 5
= 2963 3113
+ 1 137
= 3115 42
imp 3116 2954
+ 1 443
= 3118 13
imp 3119 2757
all 3120
spec 46 122 858
spec 3121 5 3122
spec 3117 2962 3123
= 3071 1
= 903 1
= 3002 3073
refl 137
law 3128
subst 2519 137 17 3111 3129
refl 2969
law 3131
subst 3127 17 137 3130 3132
= 1 3002
subst 3134 2969 735 858 3132
subst 3126 2969 3113 3133 3135
subst 3125 735 3113 3136 858
mp 3114 3124 3137
mp 619 3112 3138
intro 3139
intro 3140
mp 2970 858 858
intro 3142
intro 3143
mp 2972 858 3144
intro 3145
dne 3146
mp 2970 3141 3147
intro 3148
mp 183 858 858
intro 3150
intro 3151
mp 2972 858 3152
intro 3153
dne 3154
mp 183 3149 3155
intro 3156
+ 1081 17
= 3158 903
imp 3159 89
imp 2027 3160
imp 3161 89
subst 3162 443 203 858 858
mp 2973 3157 3163
intro 3164
mp 2964 858 858
intro 3166
intro 3167
mp 2966 858 3168
intro 3169
dne 3170
mp 2964 3165 3171
intro 3172
mp 2961 858 858
intro 3174
intro 3175
mp 2966 858 3176
intro 3177
dne 3178
mp 2961 3173 3179
intro 3180
= 3023 5
imp 3182 89
all 3183
imp 3184 89
+ 1635 137
= 3186 903
imp 3187 89
imp 3185 3188
imp 3189 89
subst 3190 443 203 858 858
mp 2967 3181 3191
mp 2957 858 3192
intro 3193
gen 3194
mp 2920 2953 3195
intro 3196
dne 3197
intro 3198
intro 3199
gen 3200
gen 3201
gen 3202
gen 3203
gen 3204
gen 3205
mp 631 2917 3206
intro 3207
* 579 17
+ 3209 137
s 3210
+ 3211 1
= 3212 3210
imp 3213 89
all 3214
imp 3215 89
spec 191 585 858
* 579 5
+ 3218 122
+ 3219 1
= 3220 3210
imp 3221 89
all 3222
imp 3223 89
= 3212 3219
imp 3225 89
all 3226
imp 3227 89
* 3078 122
+ 3229 443
s 3230
+ 3231 1
* 3078 17
+ 3233 137
= 3232 3234
imp 3235 89
all 3236
imp 3237 89
+ 3234 1
= 3239 5
imp 3240 89
all 3241
imp 3242 89
= 3232 5
imp 3244 89
all 3245
imp 3246 89
imp 3243 3247
imp 3238 3248
* 3092 137
+ 3250 735
s 3251
+ 3252 1
= 3253 17
imp 3254 89
all 3255
imp 3256 89
= 3253 5
imp 3258 89
all 3259
imp 3260 89
imp 118 3261
imp 3257 3262
all 3263
s 585
spec 135 3265 858
spec 3264 588 3266
spec 3249 585 3267
+ 3209 579
+ 3269 1
= 3270 3219
imp 3271 89
all 3272
imp 3273 89
= 3212 3269
imp 3275 89
all 3276
imp 3277 89
+ 3229 3078
= 3232 3279
imp 3280 89
all 3281
imp 3282 89
+ 3279 1
= 3284 5
imp 3285 89
all 3286
imp 3287 89
imp 3288 3247
imp 3283 3289
+ 584 577
spec 3264 3291 3266
spec 3290 588 3292
+ 3209 577
+ 3294 1
= 3295 3269
imp 3296 89
all 3297
imp 3298 89
= 3212 3294
imp 3300 89
all 3301
imp 3302 89
+ 3229 579
= 3232 3304
imp 3305 89
all 3306
imp 3307 89
+ 3304 1
= 3309 5
imp 3310 89
all 3311
imp 3312 89
imp 3313 3247
imp 3308 3314
+ 584 286
spec 3264 3316 3266
spec 3315 3291 3317
= 3265 3316
= 3211 1
imp 3320 3247
spec 120 3265 858
spec 3321 3316 3322
= 1 3294
addS 584 122
law 3325
refl 3316
law 3327
subst 3324 3316 3265 3326 3328
mp 3319 3323 3329
mp 3303 3318 3330
+ 3209 1
= 3332 3209
imp 3333 89
all 3334
imp 3335 89
+ 3229 1
= 3337 3229
imp 3338 89
all 3339
imp 3340 89
+ 3229 5
= 3309 3342
imp 3343 89
all 3344
imp 3345 89
imp 3185 3346
imp 3341 3347
+ 3250 1
= 3349 3250
imp 3350 89
all 3351
imp 3352 89
+ 3250 17
+ 3354 1
+ 3250 5
= 3355 3356
imp 3357 89
all 3358
imp 3359 89
imp 118 3360
imp 3353 3361
all 3362
s 1330
* 3364 443
+ 3365 1
= 3366 122
imp 3367 89
all 3368
imp 3369 89
+ 3365 17
+ 3371 1
= 3372 145
imp 3373 89
all 3374
imp 3375 89
imp 118 3376
imp 3370 3377
all 3378
all 3379
spec 154 584 858
spec 3380 584 3381
spec 3363 286 3382
spec 3348 577 3383
spec 107 584 858
mp 3336 3384 3385
mp 583 3386 858
mp 3299 3331 3387
mp 3278 3293 3388
+ 3218 1
= 3390 3219
imp 3391 89
all 3392
imp 3393 89
= 3270 3218
imp 3395 89
all 3396
imp 3397 89
= 3284 3233
imp 3399 89
all 3400
imp 3401 89
+ 3233 1
= 3403 5
imp 3404 89
all 3405
imp 3406 89
imp 3407 3288
imp 3402 3408
+ 3250 3092
+ 3410 1
= 3411 17
imp 3412 89
all 3413
imp 3414 89
= 3411 5
imp 3416 89
all 3417
imp 3418 89
imp 118 3419
imp 3415 3420
all 3421
spec 135 3291 858
spec 3422 587 3423
spec 3409 588 3424
* 579 178
+ 3426 1
= 3427 3218
imp 3428 89
all 3429
imp 3430 89
= 3270 3426
imp 3432 89
all 3433
imp 3434 89
* 3078 286
= 3284 3436
imp 3437 89
all 3438
imp 3439 89
+ 3436 1
= 3441 5
imp 3442 89
all 3443
imp 3444 89
imp 3445 3288
imp 3440 3446
* 577 6
spec 3422 3448 3423
spec 3447 587 3449
= 3291 3448
= 3269 1
imp 3452 3288
spec 120 3291 858
spec 3453 3448 3454
= 1 3426
mulS 577 5
law 3457
refl 3448
law 3459
subst 3456 3448 3291 3458 3460
mp 3451 3455 3461
mp 3435 3450 3462
= 3023 579
imp 3464 89
all 3465
imp 3466 89
= 3079 3078
imp 3468 89
all 3469
imp 3470 89
* 3078 5
= 3441 3472
imp 3473 89
all 3474
imp 3475 89
imp 2027 3476
imp 3471 3477
= 3093 3092
imp 3479 89
all 3480
imp 3481 89
* 3092 17
+ 3483 1
* 3092 5
= 3484 3485
imp 3486 89
all 3487
imp 3488 89
imp 118 3489
imp 3482 3490
all 3491
+ 3364 1
= 3493 122
imp 3494 89
all 3495
imp 3496 89
* 3364 17
+ 3498 1
= 3499 158
imp 3500 89
all 3501
imp 3502 89
imp 118 3503
imp 3497 3504
all 3505
all 3506
spec 167 577 858
spec 3507 577 3508
spec 3492 6 3509
spec 3478 1 3510
spec 107 577 858
mp 3467 3511 3512
mp 196 3513 858
mp 3431 3463 3514
mp 3398 3425 3515
= 588 588
spec 3392 17 858
refl 588
law 3519
mp 3517 3518 3520
intro 3521
mp 3394 3516 3522
mp 3274 3389 3523
mp 3228 3268 3524
= 588 585
= 3219 1
imp 3527 3243
spec 120 588 858
spec 3528 585 3529
= 1 3210
refl 585
law 3532
subst 3531 585 443 858 3533
subst 3527 443 585 3534 858
mp 3526 3530 3535
mp 3224 3525 3536
mp 3216 3217 3537
intro 3538
imp 214 89
spec 575 1 858
spec 574 5 3541
mp 3540 3542 858
mp 196 3539 3543
intro 3544
dne 3545
intro 3546
intro 3547
intro 3548
gen 3549
gen 3550
gen 3551
gen 3552
gen 3553
gen 3554
mp 598 3208 3555
intro 3556
imp 1965 89
spec 220 1 858
spec 219 5 3559
imp 131 89
= 8 122
imp 3562 89
all 3563
imp 3564 89
imp 3561 3565
spec 216 5 858
spec 3566 1 3567
mp 210 3568 858
mp 214 3560 3569
imp 620 131
spec 120 5 858
spec 3571 1 3572
refl 1
law 3574
subst 1965 1 5 858 3575
mp 114 3573 3576
mp 118 858 3577
intro 3578
mp 3558 3570 3579
intro 3580
gen 3581
gen 3582
mp 576 3557 3583
intro 3584
= 309 137
imp 3586 89
imp 308 3587
imp 3588 89
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
imp 278 3595
spec 321 5 858
spec 3596 1 3597
spec 2049 1 2050
spec 112 1 858
mp 112 3599 3600
subst 201 0 1 858 2055
mp 201 858 3602
intro 3603
mp 2047 3601 3604
mp 278 3598 3605
imp 2408 89
imp 657 201
imp 618 89
all 3609
imp 3610 89
imp 663 3611
imp 3612 89
imp 3608 3613
imp 3614 89
imp 3615 89
all 3616
imp 3617 89
spec 3616 5 858
imp 551 2617
imp 618 2518
all 3621
imp 2627 2545
all 3623
all 3624
spec 562 122 858
spec 3625 17 3626
spec 3622 5 3627
spec 3620 1 3628
mp 313 3629 858
mp 558 3619 3630
intro 3631
mp 3618 858 3632
intro 3633
gen 3634
mp 315 858 3635
intro 3636
dne 3637
mp 3607 858 3638
intro 3639
gen 3640
mp 318 3606 3641
intro 3642
dne 3643
mp 571 858 3644
intro 3645
= 0 0
imp 201 3647
* 5 0
+ 3649 1
= 3650 17
imp 3651 89
imp 358 3652
imp 3653 89
imp 3654 89
all 3655
imp 3656 89
imp 278 3657
imp 3658 89
imp 3648 3659
imp 3660 89
spec 569 0 858
intro 2055
mp 3648 858 3663
imp 278 2047
spec 199 0 858
spec 3665 1 3666
mp 278 3667 858
subst 1965 1 0 858 3575
mp 2046 3668 3669
intro 3670
dne 3671
intro 3672
mp 3658 3664 3673
intro 3674
mp 3661 3662 3675
intro 3676
mp 571 858 3677
intro 3678
mp 202 3646 3679
intro 3680
dne 3681
gen 3682
gen 3683
mp 573 3585 3684
intro 3685
spec 3665 17 3666
= 274 178
imp 3688 89
all 3689
imp 3690 89
imp 196 278
imp 3691 3692
spec 2938 203 2939
spec 3693 17 3694
spec 2942 1 2943
mp 112 3696 3600
mp 284 3695 3697
mp 312 858 2063
intro 3699
dne 3700
mp 308 3698 3701
mp 329 3687 3702
refl 17
law 3704
subst 324 17 0 858 3705
mp 2040 3703 3706
intro 3707
dne 3708
intro 3709
mp 541 858 3710
spec 552 1 858
mp 313 3712 858
intro 3713
intro 3714
mp 555 3711 3715
intro 3716
intro 3717
gen 3718
gen 3719
gen 3720
gen 3721
mp 563 3686 3722
intro 3723
+ 122 69
+ 0 70
= 3725 3726
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
all 3731
imp 3732 89
spec 441 1 858
spec 440 5 3734
+ 137 69
= 3736 3726
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
+ 137 70
= 3725 3744
imp 3745 89
all 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
+ 137 158
+ 443 330
= 3752 3753
imp 3754 89
all 3755
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
+ 443 158
+ 17 330
= 3761 3762
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
= 3752 3762
imp 3770 89
all 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
imp 3769 3776
imp 3760 3777
+ 443 477
= 3779 489
imp 3780 89
all 3781
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
= 3779 480
imp 3787 89
all 3788
imp 3789 89
imp 3790 89
all 3791
imp 3792 89
imp 487 3793
imp 3786 3794
all 3795
spec 475 1 858
spec 474 5 3797
spec 3796 17 3798
spec 3778 0 3799
+ 122 70
= 3736 3801
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
all 3806
imp 3807 89
= 427 3753
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
imp 3769 3815
spec 499 1 858
spec 498 17 3817
spec 3816 5 3818
+ 443 1473
+ 17 2122
= 3820 3821
imp 3822 89
all 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
imp 3828 3769
imp 1020 3829
= 330 735
imp 3831 89
all 3832
imp 3833 89
+ 122 2286
+ 17 2165
= 3835 3836
imp 3837 89
all 3838
imp 3839 89
imp 3840 89
all 3841
imp 3842 89
imp 3843 487
imp 3834 3844
all 3845
spec 509 1 858
spec 508 122 3847
spec 3846 17 3848
spec 3830 5 3849
mp 523 858 858
intro 3851
intro 3852
mp 525 858 3853
intro 3854
dne 3855
mp 382 858 858
intro 3857
intro 3858
mp 522 3856 3859
intro 3860
dne 3861
mp 382 3850 3862
mp 454 3863 858
mp 3808 3819 3864
mp 3751 3800 3865
spec 512 1 858
spec 511 17 3867
mp 244 858 858
intro 3869
intro 3870
mp 525 858 3871
intro 3872
dne 3873
mp 244 3868 3874
mp 3743 3866 3875
mp 3733 3735 3876
mp 248 858 3877
mp 382 858 3862
imp 739 244
imp 517 3880
all 3881
imp 3882 89
imp 1020 3883
imp 3884 89
imp 3885 89
imp 1210 3886
mp 3885 858 858
intro 3888
intro 3889
mp 3887 858 3890
intro 3891
dne 3892
mp 3882 858 858
intro 3894
intro 3895
mp 3884 3893 3896
intro 3897
dne 3898
spec 3881 1 3899
+ 443 69
= 3901 3726
imp 3902 89
all 3903
imp 3904 89
imp 3905 89
all 3906
imp 3907 89
spec 440 122 3734
= 3901 3744
imp 3910 89
all 3911
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
+ 735 158
= 3917 3753
imp 3918 89
all 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
= 3917 3762
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
all 3929
imp 3930 89
imp 3769 3931
imp 3924 3932
+ 903 477
= 3934 489
imp 3935 89
all 3936
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
= 3934 480
imp 3942 89
all 3943
imp 3944 89
imp 3945 89
all 3946
imp 3947 89
imp 487 3948
imp 3941 3949
all 3950
spec 474 122 3797
spec 3951 17 3952
spec 3933 0 3953
+ 443 70
= 3736 3955
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
spec 3816 122 3818
= 70 735
imp 3964 89
all 3965
imp 3966 89
= 2287 3836
imp 3968 89
all 3969
imp 3970 89
imp 3971 89
all 3972
imp 3973 89
imp 3974 3769
imp 3967 3975
= 330 903
imp 3977 89
all 3978
imp 3979 89
+ 122 2307
+ 17 2309
= 3981 3982
imp 3983 89
all 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
imp 3989 487
imp 3980 3990
all 3991
spec 508 137 3847
spec 3992 17 3993
spec 3976 122 3994
mp 517 3995 858
+ 137 2122
= 3820 3997
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
+ 735 2286
= 4005 3836
imp 4006 89
all 4007
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
+ 17 2286
+ 735 2165
= 4013 4014
imp 4015 89
all 4016
imp 4017 89
imp 4018 89
all 4019
imp 4020 89
imp 4012 4021
+ 17 2307
= 4023 2310
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
imp 3989 4030
all 4031
spec 499 137 858
spec 4032 122 4033
spec 4022 17 4034
mp 4004 4035 858
mp 2283 3996 4036
mp 3962 3963 4037
mp 3916 3954 4038
mp 244 3868 858
mp 3743 4039 4040
mp 3908 3909 4041
mp 382 3900 4042
mp 517 4043 858
intro 4044
intro 4045
gen 4046
mp 528 3879 4047
intro 4048
mp 531 3878 4049
intro 4050
intro 4051
intro 4052
gen 4053
gen 4054
gen 4055
gen 4056
mp 540 3724 4057
intro 4058
+ 0 479
= 478 4060
imp 4061 89
all 4062
imp 4063 89
imp 4064 89
all 4065
imp 4066 89
+ 17 2442
= 4068 428
imp 4069 89
all 4070
imp 4071 89
spec 4065 0 858
+ 5 2435
= 4074 3726
spec 4070 1 858
= 4068 1
= 158 1
+ 0 158
= 1 4079
= 4079 1
+ 0 1192
spec 3 1192 858
= 4079 2
refl 3726
law 4085
subst 4084 70 1192 1196 4086
subst 4081 4082 1192 4083 4087
subst 4080 3726 1192 4088 4086
subst 4078 1192 3726 4089 1196
subst 1195 70 5 858 1198
subst 620 70 3726 4090 4091
+ 5 0
add0 5
law 4094
= 4068 25
refl 4074
law 4097
subst 4096 2435 0 2451 4098
subst 4077 4093 5 4095 4099
subst 4077 5 3726 4092 4100
mp 4075 4076 4101
intro 4102
mp 4072 4073 4103
intro 4104
mp 4067 858 4105
intro 4106
gen 4107
mp 438 858 4108
intro 4109
dne 4110
intro 4111
gen 4112
gen 4113
mp 513 4059 4114
intro 4115
+ 122 2122
= 2275 4117
imp 4118 89
all 4119
imp 4120 89
imp 4121 89
all 4122
imp 4123 89
+ 137 2165
= 2287 4125
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
all 4130
imp 4131 89
+ 735 2307
+ 443 2309
= 4133 4134
imp 4135 89
all 4136
imp 4137 89
imp 4138 89
all 4139
imp 4140 89
* 903 546
+ 443 4142
= 4143 4125
imp 4144 89
all 4145
imp 4146 89
spec 4139 69 858
* 735 69
+ 137 4149
* 735 70
+ 122 4151
= 4150 4152
spec 4145 70 858
= 4143 1
* 965 5
+ 137 4156
* 910 17
+ 443 4158
= 4159 1
+ 443 965
= 4161 1
= 2275 1
+ 122 1472
* 910 5
+ 137 4165
= 4166 1
* 17 735
* 1 4168
+ 4169 122
* 903 158
+ 137 4171
= 1 4172
= 4172 1
+ 122 4169
= 138 3115
spec 15 122 858
spec 4176 4169 4177
= 4172 138
= 4171 1
* 735 1192
* 903 1347
= 4182 1
* 1 965
* 5 910
= 4185 59
* 1 903
= 2165 4187
spec 66 735 858
spec 4188 17 4189
refl 4184
law 4191
subst 4186 965 4168 4190 4192
* 1 735
* 4194 17
* 5 903
* 4196 1
* 5 2165
= 4197 4198
spec 85 735 1753
spec 4199 17 4200
* 2122 17
* 2286 122
= 4203 1081
spec 4188 1 4189
refl 4202
law 4206
subst 4204 2122 4194 4205 4207
= 1 4203
* 2286 1
* 903 59
= 4210 4211
* 2307 1
* 1330 59
= 4213 4214
all 4215
spec 86 735 858
spec 4216 1 4217
spec 4212 17 4218
subst 4209 4202 4181 4219 4207
subst 4183 4202 4195 4208 4220
subst 4183 4195 4184 4201 4221
subst 4183 4184 4169 4193 4222
= 4171 2165
refl 4151
law 4225
subst 4224 70 1192 1196 4226
subst 4180 4181 4169 4223 4227
refl 4152
law 4229
subst 4179 4151 4169 4228 4230
subst 4174 4175 4170 4178 4231
subst 4173 4152 4170 4232 4230
= 4166 138
= 4165 1
* 4168 1
* 122 903
* 4237 5
= 4238 1
* 17 4194
* 122 4196
= 4241 1
* 1192 735
spec 1779 735 1780
* 70 735
* 158 903
= 4246 4187
refl 4245
law 4248
subst 4247 70 1192 1196 4249
= 1 4246
spec 1654 735 1790
subst 4251 4245 4240 4252 4249
subst 4242 4245 4243 4250 4253
subst 4242 4243 4169 4244 4254
* 17 2122
* 122 2286
= 4257 330
refl 4256
law 4259
subst 4258 2122 4194 4205 4260
* 4237 1
* 122 2165
= 4262 4263
spec 1788 735 1789
spec 4264 1 4265
subst 4239 4256 4240 4261 4266
subst 4239 4240 4169 4255 4267
= 4165 64
refl 1472
law 4270
subst 4269 965 4168 4190 4271
subst 4235 4236 4169 4268 4272
refl 4164
law 4274
subst 4234 1472 4169 4273 4275
subst 4167 4175 4170 4178 4276
subst 4167 4170 4152 4233 4277
+ 137 64
= 2275 4279
= 1 910
refl 965
law 4282
subst 4281 965 443 858 4283
refl 447
law 4285
subst 4280 443 965 4284 4286
subst 4163 4164 4152 4278 4287
subst 4162 447 4152 4288 858
+ 443 1192
= 4159 4290
refl 4157
law 4292
subst 4291 965 443 858 4293
subst 4160 445 4152 4289 4294
* 5 4168
+ 4296 137
= 1 4159
+ 137 4296
= 2978 3118
spec 15 137 858
spec 4300 4296 4301
= 4159 2978
= 4158 1
* 4168 5
* 4237 17
= 4306 1
* 5 735
* 17 4308
* 17 903
* 122 4310
= 4311 1
* 1080 735
= 1772 1795
spec 1655 17 1656
spec 4314 735 4315
* 69 735
* 546 903
= 4318 4187
refl 4317
law 4320
subst 4319 69 1080 1084 4321
= 1 4318
= 712 1730
spec 1788 5 1789
spec 4324 735 4325
subst 4323 4317 4309 4326 4321
subst 4312 4317 4313 4322 4327
subst 4312 4313 4296 4316 4328
* 17 1473
* 903 17
* 122 4331
= 4332 330
spec 4188 5 4189
refl 4330
law 4335
subst 4333 1473 4308 4334 4336
spec 4264 5 4265
subst 4307 4330 4309 4337 4338
subst 4307 4309 4296 4329 4339
= 4158 1192
refl 4156
law 4342
subst 4341 965 4168 4190 4343
subst 4304 4305 4296 4340 4344
subst 4303 4156 4296 4345 4293
subst 4160 4299 4297 4302 4346
subst 4298 4157 4297 4347 4293
= 4143 2978
= 4142 1
* 735 1080
* 903 759
= 4352 1
* 5 965
* 17 910
= 4355 70
refl 4354
law 4357
subst 4356 965 4168 4190 4358
* 4308 17
* 4310 1
* 17 2165
= 4361 4362
spec 1655 735 1656
spec 4363 17 4364
* 1473 17
* 4331 122
= 4367 1081
refl 4366
law 4369
subst 4368 1473 4308 4334 4370
= 1 4367
* 4331 1
* 903 70
= 4373 4374
spec 4216 5 4217
spec 4375 17 4376
subst 4372 4366 4351 4377 4370
subst 4353 4366 4360 4371 4378
subst 4353 4360 4354 4365 4379
subst 4353 4354 4296 4359 4380
= 4142 2165
refl 4149
law 4383
subst 4382 69 1080 1084 4384
subst 4350 4351 4296 4381 4385
refl 4150
law 4387
subst 4349 4149 4296 4386 4388
subst 4155 4299 4297 4302 4389
subst 4155 4297 4157 4348 4390
subst 4155 4157 4152 4295 4391
mp 4153 4154 4392
intro 4393
mp 4147 4148 4394
intro 4395
mp 4141 858 4396
intro 4397
gen 4398
mp 450 858 4399
intro 4400
dne 4401
mp 4132 858 4402
intro 4403
gen 4404
mp 453 858 4405
intro 4406
dne 4407
mp 4124 858 4408
intro 4409
gen 4410
mp 503 858 4411
intro 4412
dne 4413
intro 4414
intro 4415
gen 4416
gen 4417
gen 4418
gen 4419
mp 510 4116 4420
intro 4421
spec 2281 1 858
= 480 478
spec 2269 5 858
+ 137 1465
= 1 4426
refl 478
law 4428
subst 4427 478 480 858 4429
mp 4424 4425 4430
intro 4431
mp 2271 4423 4432
intro 4433
mp 2283 858 4434
intro 4435
gen 4436
mp 483 858 4437
intro 4438
dne 4439
mp 2274 858 4440
intro 4441
gen 4442
mp 486 858 4443
intro 4444
dne 4445
intro 4446
gen 4447
gen 4448
gen 4449
mp 500 4422 4450
intro 4451
= 3820 4117
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
all 4457
imp 4458 89
= 4005 4125
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
all 4464
imp 4465 89
+ 903 2307
= 4467 4134
imp 4468 89
all 4469
imp 4470 89
imp 4471 89
all 4472
imp 4473 89
* 2790 5
+ 1330 4475
* 2790 1
+ 735 4477
= 4476 4478
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
all 4483
imp 4484 89
* 1330 143
+ 903 4486
= 4487 4134
imp 4488 89
all 4489
imp 4490 89
spec 4483 145 858
* 903 145
+ 735 4493
* 903 25
+ 137 4495
= 4494 4496
spec 4489 25 858
= 4487 1
+ 735 910
+ 4500 2286
* 1330 137
+ 903 4502
* 1330 17
+ 4503 4504
= 4505 1
+ 443 4331
+ 4507 2286
+ 735 2795
+ 4509 4504
= 4510 1
+ 2287 4331
+ 735 4504
+ 4513 2795
= 4514 1
+ 4125 4331
+ 443 2307
+ 4517 2795
= 4518 1
+ 4310 137
+ 4187 4520
* 1330 145
+ 443 4522
= 1 4523
= 4523 1
+ 4187 4310
+ 137 4526
* 5 1330
* 122 1330
+ 4528 4529
+ 443 4530
= 4531 1
+ 137 4310
+ 4187 4533
+ 443 4529
+ 4528 4535
+ 4528 1
= 4536 4537
spec 4300 4310 4301
refl 4534
law 4540
subst 4538 4533 4520 4539 4541
+ 443 4537
+ 4528 2978
= 4543 4544
+ 735 8
+ 5 2983
= 4546 4547
all 4548
spec 34 137 858
spec 4549 4187 4550
spec 4545 4310 4551
subst 4532 4534 4521 4542 4552
= 4523 2978
= 4522 1
* 903 42
+ 5 122
* 1330 4557
= 4558 1
+ 2165 4331
+ 2307 2795
= 4561 1
+ 4187 4331
+ 4528 2795
= 4564 4537
* 1 1330
= 2309 4566
spec 66 903 858
spec 4567 17 4568
refl 4563
law 4570
subst 4565 4331 4310 4569 4571
+ 1 2795
= 4561 4573
spec 4567 1 4568
refl 4560
law 4576
subst 4574 2165 4187 4575 4577
subst 4562 4563 4526 4572 4578
* 1330 8
+ 2307 2309
= 4580 4581
* 2790 8
+ 4475 4477
= 4583 4584
all 4585
spec 74 903 858
spec 4586 1 4587
spec 4582 17 4588
subst 4559 4560 4526 4579 4589
= 4522 2309
+ 1 122
= 123 4592
spec 15 17 858
spec 4593 1 4594
refl 4495
law 4596
subst 4591 25 42 4595 4597
subst 4555 4556 4526 4590 4598
refl 4496
law 4600
subst 4554 4495 4526 4599 4601
subst 4525 4527 4521 4553 4602
subst 4524 4496 4521 4603 4601
+ 4187 137
+ 4605 4310
+ 4528 443
+ 4607 4529
= 4608 1
+ 4607 1
= 4610 4544
* 17 2790
+ 4612 5
+ 4613 1
+ 4612 8
= 4614 4615
all 4616
spec 23 4187 858
spec 4617 137 4618
spec 4611 4310 4619
subst 4609 4534 4521 4542 4620
+ 4605 4331
+ 4607 2795
= 4623 4610
refl 4622
law 4625
subst 4624 4331 4310 4569 4626
= 4518 4573
= 4517 1
+ 137 4187
spec 4300 4187 4301
= 4517 2978
refl 4125
law 4633
subst 4632 2165 4187 4575 4634
subst 4629 4630 4605 4631 4635
refl 4516
law 4637
subst 4628 4125 4605 4636 4638
subst 4519 4622 4606 4627 4639
subst 4519 4606 4521 4621 4640
subst 4519 4521 4496 4604 4641
= 4514 4573
refl 4512
law 4644
subst 4643 2287 4125 858 4645
subst 4515 4516 4496 4642 4646
+ 4310 443
+ 4196 4648
= 1 4514
+ 4196 443
+ 4651 4310
* 17 1330
+ 4653 735
+ 4654 4529
= 4655 1
+ 443 4310
+ 4196 4657
+ 735 4529
+ 4653 4659
+ 4653 1
= 4660 4661
+ 1 735
= 2983 4663
spec 15 443 858
spec 4664 4310 4665
refl 4658
law 4667
subst 4662 4657 4648 4666 4668
+ 4654 1
+ 4653 2983
= 4670 4671
* 122 2790
+ 4673 5
+ 4674 1
+ 4673 8
= 4675 4676
all 4677
spec 23 4196 858
spec 4678 443 4679
spec 4672 4310 4680
subst 4656 4658 4649 4669 4681
+ 4651 4331
+ 4654 2795
= 4684 4670
refl 4683
law 4686
subst 4685 4331 4310 4569 4687
= 4513 1
+ 443 4196
spec 4664 4196 4665
= 4513 2983
spec 4567 5 4568
refl 2287
law 4694
subst 4692 2286 4196 4693 4695
subst 4689 4690 4651 4691 4696
subst 4643 2287 4651 4697 4645
subst 4515 4683 4652 4688 4698
subst 4515 4652 4649 4682 4699
subst 4650 4512 4649 4700 4645
+ 4648 4196
+ 4529 735
+ 4703 4653
= 4704 1
+ 4310 4651
+ 4529 4661
+ 4529 1
+ 4653 4708
= 4707 4709
* 137 2790
+ 4711 8
+ 4711 1
+ 5 4713
= 4712 4714
all 4715
spec 34 4310 858
spec 4716 4196 4717
spec 4710 443 4718
+ 4310 4690
+ 735 4653
+ 4529 4721
= 4722 4708
refl 4720
law 4724
subst 4723 4690 4651 4691 4725
+ 4703 1
+ 4529 2983
= 4727 4728
+ 4711 5
+ 4730 1
= 4731 4712
all 4732
spec 23 4310 858
spec 4733 443 4734
spec 4729 4196 4735
subst 4705 4720 4706 4726 4736
subst 4705 4706 4649 4719 4737
+ 4648 2286
+ 4703 4504
= 4740 4727
refl 4739
law 4742
subst 4741 2286 4196 4693 4743
+ 1 4504
= 4510 4745
= 4509 1
= 4509 2983
refl 4507
law 4749
subst 4748 4331 4310 4569 4750
subst 4747 4657 4648 4666 4751
refl 4508
law 4753
subst 4746 4507 4648 4752 4754
subst 4511 4739 4702 4744 4755
subst 4511 4702 4649 4738 4756
subst 4511 4649 4512 4701 4757
subst 4511 4512 4496 4647 4758
= 4505 4745
refl 4501
law 4761
subst 4760 4500 4507 858 4762
subst 4506 4508 4496 4759 4763
+ 4237 735
+ 4196 4765
= 1 4505
+ 4765 4196
* 137 1330
+ 4769 903
+ 4770 4653
= 4771 1
+ 4196 735
+ 4237 4773
+ 4769 4661
+ 4769 1
+ 4653 4776
= 4775 4777
* 443 2790
+ 4779 8
+ 4779 1
+ 5 4781
= 4780 4782
all 4783
spec 34 4237 858
spec 4784 4196 4785
spec 4778 735 4786
+ 735 4196
+ 4237 4788
+ 903 4653
+ 4769 4790
= 4791 4776
+ 903 1
+ 1 903
= 4793 4794
spec 15 735 858
spec 4795 4196 4796
refl 4789
law 4798
subst 4792 4788 4773 4797 4799
+ 4770 1
+ 4769 4793
= 4801 4802
+ 4779 5
+ 4804 1
= 4805 4780
all 4806
spec 23 4237 858
spec 4807 735 4808
spec 4803 4196 4809
subst 4772 4789 4774 4800 4810
subst 4772 4774 4766 4787 4811
+ 4765 2286
+ 4770 4504
= 4814 4801
refl 4813
law 4816
subst 4815 2286 4196 4693 4817
= 4503 1
+ 735 4237
spec 4795 4237 4796
= 4503 4793
spec 4567 122 4568
refl 4500
law 4824
subst 4822 910 4237 4823 4825
subst 4819 4820 4765 4821 4826
subst 4760 4500 4765 4827 4762
subst 4506 4813 4768 4818 4828
subst 4506 4768 4766 4812 4829
subst 4767 4501 4766 4830 4762
+ 4196 4237
+ 735 4832
+ 4653 4769
+ 903 4834
= 4835 1
+ 4196 4820
+ 903 4769
+ 4653 4838
= 4839 4661
refl 4837
law 4841
subst 4840 4820 4765 4821 4842
+ 903 4661
+ 4653 4793
= 4844 4845
+ 1330 8
+ 1330 1
+ 5 4848
= 4847 4849
all 4850
spec 34 735 858
spec 4851 4196 4852
spec 4846 4237 4853
subst 4836 4837 4766 4843 4854
= 4487 4793
= 4486 1
* 903 4557
+ 17 137
* 1330 4859
= 4860 1
+ 2286 910
+ 4504 4502
= 4863 1
+ 4196 910
+ 4653 4502
= 4866 4661
refl 4865
law 4868
subst 4867 910 4237 4823 4869
+ 1 4502
= 4863 4871
refl 4862
law 4873
subst 4872 2286 4196 4693 4874
subst 4864 4865 4832 4870 4875
* 1330 25
+ 4504 2309
= 4877 4878
spec 4586 5 4587
spec 4879 122 4880
subst 4861 4862 4832 4876 4881
= 4486 2309
spec 4176 5 4177
refl 4493
law 4885
subst 4883 145 4557 4884 4886
subst 4857 4858 4832 4882 4887
refl 4494
law 4889
subst 4856 4493 4832 4888 4890
subst 4499 4833 4766 4855 4891
subst 4499 4766 4501 4831 4892
subst 4499 4501 4496 4764 4893
mp 4497 4498 4894
intro 4895
mp 4491 4492 4896
intro 4897
mp 4485 858 4898
intro 4899
gen 4900
mp 4128 858 4901
intro 4902
dne 4903
mp 4474 858 4904
intro 4905
gen 4906
mp 4131 858 4907
intro 4908
dne 4909
mp 4466 858 4910
intro 4911
gen 4912
mp 450 858 4913
intro 4914
dne 4915
mp 4459 858 4916
intro 4917
gen 4918
mp 453 858 4919
intro 4920
dne 4921
intro 4922
intro 4923
gen 4924
gen 4925
gen 4926
gen 4927
mp 476 4452 4928
intro 4929
+ 122 156
= 479 4931
imp 4932 89
all 4933
imp 4934 89
= 479 156
imp 4936 89
all 4937
imp 4938 89
+ 137 5
= 446 4940
imp 4941 89
all 4942
imp 4943 89
= 446 137
imp 4945 89
all 4946
imp 4947 89
imp 4944 4948
imp 1024 4949
= 2122 5
imp 4951 89
all 4952
imp 4953 89
= 2122 18
imp 4955 89
all 4956
imp 4957 89
= 2122 17
imp 4959 89
all 4960
imp 4961 89
imp 4958 4962
imp 4954 4963
all 4964
spec 425 122 858
spec 4965 17 4966
spec 4950 158 4967
= 158 158
spec 4937 5 858
refl 158
law 4971
mp 4969 4970 4972
intro 4973
mp 4939 4968 4974
= 330 427
spec 4933 1 858
= 477 1
= 1 4931
refl 427
law 4980
subst 4979 427 428 858 4981
+ 0 477
= 1 4983
= 4983 1
+ 0 1081
spec 3 1081 858
= 4983 2
refl 428
law 4989
subst 4988 330 1081 1759 4990
subst 4985 4986 1081 4987 4991
subst 4984 428 1081 4992 4990
subst 4978 1081 428 4993 1759
subst 4978 428 427 4982 4994
mp 4976 4977 4995
intro 4996
mp 4935 4975 4997
mp 504 858 4998
intro 4999
gen 5000
mp 431 858 5001
intro 5002
dne 5003
mp 408 858 5004
intro 5005
gen 5006
mp 434 858 5007
intro 5008
dne 5009
intro 5010
gen 5011
gen 5012
mp 442 4930 5013
intro 5014
+ 5 17
= 330 5016
imp 5017 89
all 5018
imp 5019 89
= 479 18
imp 5021 89
all 5022
imp 5023 89
imp 5024 1402
imp 1831 5025
= 446 18
imp 5027 89
all 5028
imp 5029 89
imp 5030 1024
imp 1408 5031
all 5032
spec 420 17 858
spec 5033 1 5034
spec 5026 5 5035
mp 416 5036 858
spec 2579 1 2580
subst 1402 8 13 5038 858
mp 5020 5037 5039
intro 5040
intro 5041
gen 5042
gen 5043
gen 5044
mp 426 5015 5045
intro 5046
+ 122 17
= 479 5048
imp 5049 89
all 5050
+ 137 122
+ 5052 1
= 5053 137
imp 5054 89
all 5055
imp 5056 89
spec 102 137 858
subst 4954 0 17 3706 5058
intro 5059
= 123 0
imp 5061 89
all 5062
imp 5063 89
spec 262 17 858
+ 122 137
+ 5066 1
+ 0 137
= 5067 5068
imp 5069 89
all 5070
imp 5071 89
+ 4940 1
+ 0 5
= 5073 5074
imp 5075 89
all 5076
imp 5077 89
= 138 0
imp 5079 89
all 5080
imp 5081 89
imp 5078 5082
+ 443 5
+ 5084 1
= 5085 18
imp 5086 89
all 5087
imp 5088 89
= 2978 17
imp 5090 89
all 5091
imp 5092 89
imp 5089 5093
all 5094
spec 176 17 858
spec 5095 0 5096
spec 5083 122 5097
= 5053 5068
imp 5099 89
all 5100
imp 5101 89
= 5067 5052
imp 5103 89
all 5104
imp 5105 89
+ 137 443
+ 5107 1
+ 443 137
= 5108 5109
imp 5110 89
all 5111
imp 5112 89
+ 5109 1
= 5114 5
imp 5115 89
all 5116
imp 5117 89
= 5108 5
imp 5119 89
all 5120
imp 5121 89
imp 5118 5122
imp 5113 5123
+ 0 122
+ 443 735
+ 5126 1
= 5127 17
imp 5128 89
all 5129
imp 5130 89
= 5127 5
imp 5132 89
all 5133
imp 5134 89
imp 118 5135
imp 5131 5136
all 5137
+ 17 122
spec 135 5139 858
spec 5138 5048 5140
spec 5124 5125 5141
= 5139 5048
= 5066 1
imp 5144 5122
spec 120 5139 858
spec 5145 5048 5146
= 1 5052
spec 4176 17 4177
refl 5048
law 5150
subst 5148 5048 5139 5149 5151
mp 5143 5147 5152
mp 5106 5142 5153
= 138 5068
imp 5155 89
all 5156
imp 5157 89
= 5114 443
imp 5159 89
all 5160
imp 5161 89
= 2978 5
imp 5163 89
all 5164
imp 5165 89
imp 5166 5118
imp 5162 5167
+ 735 443
+ 5169 1
= 5170 17
imp 5171 89
all 5172
imp 5173 89
= 5170 5
imp 5175 89
all 5176
imp 5177 89
imp 118 5178
imp 5174 5179
all 5180
spec 135 5048 858
spec 5181 122 5182
spec 5168 5125 5183
mp 5057 5184 858
= 122 5125
= 137 1
imp 5187 5166
spec 120 122 858
spec 5188 5125 5189
= 1 5068
spec 3 122 858
refl 5125
law 5193
subst 5191 5125 122 5192 5194
mp 5186 5190 5195
mp 5158 5185 5196
mp 5102 5154 5197
mp 5072 5098 5198
mp 5064 5065 5199
mp 323 5060 5200
intro 5201
= 2729 137
imp 5203 89
all 5204
imp 5205 89
= 5053 444
imp 5207 89
all 5208
imp 5209 89
= 5114 965
imp 5211 89
all 5212
imp 5213 89
+ 965 1
= 5215 5
imp 5216 89
all 5217
imp 5218 89
imp 5219 5118
imp 5214 5220
spec 5181 479 5182
spec 5221 122 5222
= 5048 479
= 5052 1
imp 5225 5118
spec 120 5048 858
spec 5226 479 5227
= 1 444
refl 479
law 5230
subst 5229 479 5048 858 5231
mp 5224 5228 5232
mp 5210 5223 5233
= 2507 137
imp 5235 89
all 5236
imp 5237 89
= 2729 1465
imp 5239 89
all 5240
imp 5241 89
* 735 122
= 5215 5243
imp 5244 89
all 5245
imp 5246 89
+ 5243 1
= 5248 5
imp 5249 89
all 5250
imp 5251 89
imp 5252 5219
imp 5247 5253
+ 910 1
= 5255 17
imp 5256 89
all 5257
imp 5258 89
= 5255 5
imp 5260 89
all 5261
imp 5262 89
imp 118 5263
imp 5259 5264
all 5265
spec 135 479 858
spec 5266 477 5267
spec 5254 122 5268
= 2978 443
imp 5270 89
all 5271
imp 5272 89
= 2983 735
imp 5274 89
all 5275
imp 5276 89
= 5215 1473
imp 5278 89
all 5279
imp 5280 89
imp 118 5281
imp 5277 5282
= 4793 903
imp 5284 89
all 5285
imp 5286 89
+ 4331 1
= 5288 2286
imp 5289 89
all 5290
imp 5291 89
imp 118 5292
imp 5287 5293
all 5294
= 4848 122
imp 5296 89
all 5297
imp 5298 89
+ 4504 1
= 5300 158
imp 5301 89
all 5302
imp 5303 89
imp 118 5304
imp 5299 5305
all 5306
all 5307
spec 167 137 858
spec 5308 137 5309
spec 5295 1 5310
spec 5283 5 5311
spec 107 137 858
mp 5273 5312 5313
mp 214 5314 3569
mp 5242 5269 5315
= 477 122
= 1465 1
imp 5318 5252
spec 120 477 858
spec 5319 122 5320
mp 5317 5321 858
mp 5238 5316 5322
mp 5206 5234 5323
mp 5057 5202 5324
mp 1835 858 5325
intro 5326
= 2122 137
imp 5328 89
all 5329
imp 5330 89
spec 5329 1 858
= 2267 5052
+ 1 1473
= 5334 3115
= 1473 137
imp 5335 5336
+ 1 4331
= 5338 13
= 4331 5
imp 5339 5340
all 5341
spec 46 446 858
spec 5342 122 5343
spec 5337 137 5344
= 3820 1
+ 1465 446
+ 5243 1473
= 5348 1
* 443 25
* 735 145
= 5351 1
= 5351 2122
refl 5350
law 5354
subst 5353 25 5 858 5355
subst 5352 444 5052 858 5356
= 1 5351
* 735 123
+ 5243 2122
= 5359 5360
* 903 8
+ 2286 2165
= 5362 5363
all 5364
spec 74 443 858
spec 5365 17 5366
spec 5361 1 5367
subst 5358 5350 5347 5368 5355
subst 5349 5350 5052 5357 5369
= 3820 5334
= 1 5243
refl 1465
law 5373
subst 5372 1465 137 858 5374
refl 2267
law 5376
subst 5371 137 1465 5375 5377
subst 5346 5347 5052 5370 5378
mp 5333 5345 5379
mp 1832 5332 5380
intro 5381
mp 5331 858 5382
intro 5383
gen 5384
mp 117 858 5385
intro 5386
dne 5387
mp 1835 858 5388
intro 5389
mp 210 5327 5390
intro 5391
dne 5392
mp 1835 858 5393
intro 5394
gen 5395
mp 5051 858 5396
intro 5397
dne 5398
mp 1831 858 5399
intro 5400
gen 5401
mp 407 858 5402
intro 5403
dne 5404
intro 5405
intro 5406
gen 5407
gen 5408
gen 5409
mp 421 5047 5410
intro 5411
mp 388 858 858
intro 5413
intro 5414
mp 390 858 5415
intro 5416
dne 5417
mp 248 858 858
intro 5419
intro 5420
mp 387 5418 5421
intro 5422
dne 5423
mp 248 858 5424
mp 390 858 3871
intro 5426
dne 5427
mp 244 858 5428
imp 382 244
imp 517 5430
all 5431
imp 5432 89
imp 985 5433
imp 5434 89
imp 5435 89
imp 1210 5436
mp 5435 858 858
intro 5438
intro 5439
mp 5437 858 5440
intro 5441
dne 5442
mp 5432 858 858
intro 5444
intro 5445
mp 5434 5443 5446
intro 5447
dne 5448
spec 5431 1 5449
mp 382 5450 858
mp 244 5451 858
intro 5452
intro 5453
gen 5454
mp 394 5429 5455
intro 5456
mp 397 5425 5457
intro 5458
intro 5459
gen 5460
gen 5461
gen 5462
mp 404 5412 5463
intro 5464
+ 17 51
+ 5466 1
+ 5 51
= 5467 5468
imp 5469 89
all 5470
imp 5471 89
= 5073 18
imp 5473 89
all 5474
imp 5475 89
= 138 17
imp 5477 89
all 5478
imp 5479 89
imp 5476 5480
all 5481
spec 176 5 858
spec 5482 1 5483
spec 174 51 5484
= 179 5468
imp 5486 89
all 5487
imp 5488 89
= 5467 178
imp 5490 89
all 5491
imp 5492 89
+ 122 51
+ 5494 1
= 5495 286
imp 5496 89
all 5497
imp 5498 89
= 5495 5
imp 5500 89
all 5501
imp 5502 89
imp 2027 5503
imp 5499 5504
+ 1 51
+ 137 51
+ 5507 1
= 5508 17
imp 5509 89
all 5510
imp 5511 89
= 5508 5
imp 5513 89
all 5514
imp 5515 89
imp 118 5516
imp 5512 5517
all 5518
spec 135 5468 858
spec 5519 6 5520
spec 5505 5506 5521
= 5468 6
= 5466 1
imp 5524 5503
spec 120 5468 858
spec 5525 6 5526
+ 51 5
= 1 178
= 178 1
spec 2579 51 2580
= 1 5466
s 4093
+ 17 0
s 5534
= 5535 203
refl 5533
law 5537
subst 5536 4093 5 4095 5538
addS 5 0
law 5540
subst 5524 5533 6 5539 5541
refl 5468
law 5543
subst 5532 5468 6 5542 5544
subst 5530 5468 5528 5531 5545
refl 6
law 5547
subst 5529 6 5528 5546 5548
subst 5524 5528 6 5549 5531
mp 5523 5527 5550
mp 5493 5522 5551
= 7 5468
imp 5553 89
all 5554
imp 5555 89
imp 196 2027
imp 3000 5557
= 578 17
imp 5559 89
all 5560
imp 5561 89
imp 118 2933
imp 5562 5563
all 5564
spec 135 6 858
spec 5565 203 5566
spec 5558 5506 5567
mp 183 5568 858
= 203 5506
= 6 1
imp 5571 196
spec 120 203 858
spec 5572 5506 5573
= 1 5468
spec 15 1 858
spec 14 51 5576
refl 5506
law 5578
subst 5575 5506 274 5577 5579
= 5468 1
+ 1 0
s 5582
= 5533 203
add0 1
law 5585
refl 5583
law 5587
subst 5584 5582 1 5586 5588
addS 1 0
law 5590
subst 5581 5583 203 5589 5591
subst 5575 5506 203 5592 5579
subst 5571 5506 274 5577 5593
subst 5571 274 5506 5580 5594
mp 5570 5574 5595
mp 5556 5569 5596
mp 5489 5552 5597
mp 5472 5485 5598
intro 5599
gen 5600
gen 5601
mp 378 5465 5602
intro 5603
imp 342 89
all 5605
imp 5606 89
imp 2499 89
all 5608
imp 5609 89
spec 5608 1 858
imp 551 2499
imp 618 2531
all 5613
imp 2627 2558
all 5615
all 5616
spec 346 122 858
spec 5617 17 5618
spec 5614 5 5619
spec 5612 1 5620
mp 313 5621 858
mp 342 5611 5622
intro 5623
mp 5610 858 5624
intro 5625
gen 5626
mp 315 858 5627
intro 5628
dne 5629
mp 5607 858 5630
intro 5631
gen 5632
mp 318 3606 5633
intro 5634
dne 5635
mp 373 858 5636
intro 5637
= 5 5
imp 201 5639
+ 59 17
= 5641 17
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
imp 196 5646
imp 5647 89
imp 278 5648
imp 5649 89
imp 5640 5650
imp 5651 89
spec 371 5 858
intro 1582
mp 5640 858 5654
mp 5649 5655 3673
intro 5656
mp 5652 5653 5657
intro 5658
mp 373 858 5659
intro 5660
mp 202 5638 5661
intro 5662
dne 5663
gen 5664
gen 5665
mp 375 5604 5666
intro 5667
mp 325 858 3710
mp 308 858 3701
spec 333 5 858
mp 312 858 2642
intro 5672
dne 5673
mp 310 5671 5674
intro 5675
mp 335 5670 5676
intro 5677
intro 5678
mp 339 5669 5679
intro 5680
intro 5681
gen 5682
gen 5683
gen 5684
gen 5685
mp 347 5668 5686
intro 5687
spec 279 1 858
mp 278 5689 858
imp 2402 89
all 5691
imp 5692 89
imp 2415 89
all 5694
imp 5695 89
subst 349 5 203 858 1582
= 7 178
imp 5698 89
all 5699
imp 5700 89
+ 3016 5
= 5702 137
imp 5703 89
all 5704
imp 5705 89
imp 5706 89
imp 5701 5707
imp 5708 89
imp 5709 89
all 5710
spec 303 1 858
spec 302 17 5712
+ 3028 1
= 5714 443
imp 5715 89
imp 2007 5716
imp 5717 89
imp 5718 89
all 5719
imp 5720 89
imp 5721 89
all 5722
imp 5723 89
= 7 579
imp 5725 89
all 5726
imp 5727 89
+ 584 1
= 5729 735
imp 5730 89
imp 5728 5731
imp 5732 89
imp 5733 89
all 5734
imp 5735 89
imp 5736 89
all 5737
imp 5738 89
spec 5737 1 858
= 179 286
imp 5741 89
all 5742
imp 5743 89
imp 5744 5704
imp 5745 89
spec 5719 5 858
mp 5744 858 858
mp 5703 5748 858
intro 5749
mp 5746 5747 5750
intro 5751
mp 5721 5740 5752
intro 5753
mp 5739 858 5754
intro 5755
gen 5756
mp 5705 858 5757
intro 5758
dne 5759
intro 5760
mp 5706 858 858
intro 5762
intro 5763
mp 5708 858 5764
intro 5765
dne 5766
mp 5706 5761 5767
intro 5768
mp 5701 858 858
intro 5770
intro 5771
mp 5708 858 5772
intro 5773
dne 5774
mp 5701 5769 5775
intro 5776
mp 5709 5777 858
mp 5724 858 5778
intro 5779
gen 5780
mp 5711 5713 5781
intro 5782
dne 5783
subst 5696 203 5 5697 5784
mp 5693 858 5785
intro 5786
gen 5787
mp 206 5690 5788
intro 5789
dne 5790
intro 5791
gen 5792
gen 5793
mp 322 5688 5794
intro 5795
= 292 178
imp 5797 89
all 5798
imp 5799 89
imp 5800 89
imp 290 5801
imp 5802 89
imp 5803 89
all 5804
imp 5805 89
imp 302 5806
all 5807
= 5702 0
imp 5809 89
all 5810
imp 5811 89
imp 5812 89
imp 5701 5813
imp 5814 89
imp 5815 89
all 5816
imp 5817 89
ind 302
+ 58 0
= 5820 0
imp 5821 89
all 5822
imp 5823 89
imp 5824 89
imp 284 5825
imp 5826 89
spec 5816 0 858
spec 284 1 858
mp 284 858 5829
* 203 0
+ 5831 0
= 5832 0
spec 5822 0 858
* 6 0
+ 5835 0
= 5836 1
mul0 203
law 5838
add0 5831
law 5840
subst 5837 5831 0 5839 5841
mp 5833 5834 5842
intro 5843
mp 5824 5830 5844
intro 5845
mp 5827 5828 5846
intro 5847
mp 5818 5819 5848
+ 587 5
= 5850 286
imp 5851 89
all 5852
imp 5853 89
imp 5854 89
imp 2007 5855
imp 5856 89
imp 5857 89
all 5858
imp 5859 89
mp 296 858 858
intro 5861
intro 5862
mp 298 858 5863
intro 5864
dne 5865
* 579 1
+ 5867 5
= 5868 577
imp 5869 89
all 5870
imp 5871 89
imp 5872 89
imp 5728 5873
imp 5874 89
imp 5875 89
all 5876
imp 5877 89
= 6 286
imp 5879 89
s 178
+ 5881 1
= 5882 577
imp 5883 89
all 5884
imp 5885 89
+ 587 178
= 5887 286
imp 5888 89
all 5889
imp 5890 89
imp 5891 89
imp 5886 5892
imp 5893 89
spec 5876 6 858
= 179 577
imp 5896 89
all 5897
imp 5898 89
imp 5530 89
s 286
+ 5901 1
= 5902 5
imp 5903 89
all 5904
imp 5905 89
imp 5900 5906
imp 2027 5907
spec 220 6 858
spec 5908 286 5909
mp 5899 5910 858
mp 5880 5911 858
mp 5886 858 5912
+ 291 6
= 5914 178
spec 5889 1 858
+ 584 178
= 5917 1
s 292
+ 584 17
s 5920
= 5921 203
refl 5919
law 5923
subst 5922 292 17 858 5924
addS 291 5
law 5926
subst 5918 5919 178 5925 5927
mp 5915 5916 5928
intro 5929
mp 5891 5913 5930
intro 5931
mp 5894 5895 5932
intro 5933
mp 5878 858 5934
intro 5935
+ 587 0
= 5937 286
imp 5938 89
all 5939
imp 5940 89
imp 5941 89
imp 2929 5942
imp 5943 89
spec 5876 0 858
spec 284 122 858
mp 2929 858 5946
* 286 203
+ 5948 0
= 5949 178
spec 5939 203 858
+ 3448 0
= 5952 1
+ 291 286
= 3291 1
+ 64 1
+ 64 178
= 5956 5957
= 1 577
subst 5529 6 286 858 5548
refl 286
law 5961
subst 5959 286 6 5960 5962
+ 58 6
refl 5964
law 5965
subst 5958 6 286 5963 5966
subst 5955 5914 178 5928 5967
mulS 286 1
law 5969
add0 5948
law 5971
subst 5953 5948 5954 5970 5972
subst 5953 5954 178 5968 5973
mp 5950 5951 5974
intro 5975
mp 5941 5947 5976
intro 5977
mp 5944 5945 5978
intro 5979
mp 5878 858 5980
intro 5981
mp 5880 5936 5982
intro 5983
dne 5984
mp 5878 858 5985
intro 5986
gen 5987
mp 295 5866 5988
intro 5989
dne 5990
intro 5991
mp 290 858 858
intro 5993
intro 5994
mp 298 858 5995
intro 5996
dne 5997
mp 290 5992 5998
mp 5860 858 5999
intro 6000
gen 6001
mp 301 858 6002
intro 6003
dne 6004
intro 6005
gen 6006
mp 5808 5849 6007
gen 6008
mp 304 5796 6009
intro 6010
gen 3697
mp 285 6011 6012
intro 6013
spec 208 1 858
mp 202 6015 3671
intro 6016
gen 6017
mp 280 6014 6018
intro 6019
mp 102 858 1589
spec 92 1 858
mp 92 858 6022
intro 858
intro 6024
gen 6025
mp 266 6023 6026
intro 6027
mp 269 6021 6028
intro 6029
gen 6030
mp 273 6020 6031
intro 6032
spec 224 1 858
spec 223 0 6034
mp 261 6035 858
mp 112 6036 3600
intro 6037
gen 6038
mp 263 6033 6039
intro 6040
intro 1277
intro 6042
gen 6043
intro 6044
gen 6045
gen 6046
mp 258 6041 6047
intro 6048
imp 127 89
= 231 230
= 123 137
imp 6052 89
all 6053
imp 6054 89
= 230 1616
imp 6056 2083
imp 6055 6057
= 1616 231
imp 6059 619
imp 5480 6060
all 6061
spec 236 5 858
spec 6062 17 6063
spec 6058 1 6064
imp 2017 89
imp 6066 1990
spec 216 17 858
spec 6067 5 6068
mp 6050 6069 858
mp 697 6065 6070
* 122 6
= 1 6072
refl 230
law 6074
subst 6073 230 231 858 6075
mp 6051 6071 6076
subst 349 5 17 6077 1582
mp 37 858 6078
intro 6079
= 1616 230
= 122 17
imp 6081 6082
imp 142 6083
* 137 203
= 6085 231
imp 6086 2734
imp 5093 6087
all 6088
spec 236 17 858
spec 6089 5 6090
spec 6084 1 6091
mp 127 6092 858
mp 232 6093 858
mp 37 858 6094
intro 6095
mp 6050 6080 6096
intro 6097
dne 6098
intro 6099
gen 6100
gen 6101
gen 6102
mp 240 6049 6103
intro 6104
* 1 6
= 6106 0
= 137 138
+ 137 0
= 1 6109
refl 2446
law 6111
subst 6110 2446 122 2448 6112
subst 6108 0 1 3669 6113
subst 5187 123 17 858 6114
intro 6115
= 5956 0
+ 1080 1
= 6118 0
imp 6119 201
spec 228 64 858
spec 6120 1 6121
+ 1080 5
= 6123 1
* 5 178
= 1 6125
mulS 1 5
law 6127
refl 6106
law 6129
subst 6126 6106 5956 6128 6130
subst 6124 6106 0 858 6131
mp 6117 6122 6132
mp 201 6116 6133
intro 6134
+ 6072 6106
+ 6072 0
= 6136 6137
+ 1 6125
= 6139 5582
= 6125 0
imp 6140 6141
* 17 286
+ 1 6143
= 6144 13
= 6143 5
imp 6145 6146
all 6147
spec 46 6106 858
spec 6148 0 6149
spec 6142 6072 6150
* 137 178
+ 6152 6125
= 6153 1
* 123 6
* 4940 178
= 6156 1
* 17 6
* 122 178
= 6159 1
+ 6152 0
= 1 6161
add0 6072
law 6163
refl 6137
law 6165
subst 6162 6137 6072 6164 6166
= 1 6152
refl 6072
law 6169
subst 6168 6072 6158 858 6170
subst 6160 6072 6137 6167 6171
* 1 178
= 6156 6173
refl 6155
law 6175
subst 6174 123 17 858 6176
subst 6157 6158 6137 6172 6177
+ 1347 122
+ 64 6179
+ 1 6180
= 1 6156
* 4592 5528
+ 5 137
+ 51 17
* 6184 6185
= 6186 1
+ 1 64
+ 6188 6179
+ 5 1080
+ 6190 1
+ 5 6118
= 6191 6192
spec 23 1 858
spec 22 64 6194
spec 6193 6179 6195
* 1 5528
* 122 5528
+ 6197 6198
* 5 6185
* 137 6185
+ 6200 6201
= 6202 1
+ 6188 6198
+ 6190 6201
= 6205 6191
= 6201 1
+ 122 1347
spec 4176 1347 4177
* 122 51
+ 6210 158
+ 1140 156
= 6212 1
+ 122 158
+ 137 156
= 6215 138
refl 6214
law 6217
subst 6216 158 1347 1664 6218
+ 1 156
= 6212 6220
spec 53 122 858
refl 6211
law 6223
subst 6221 6210 122 6222 6224
subst 6213 6214 6208 6219 6225
* 137 274
+ 1140 479
= 6227 6228
* 443 8
+ 444 446
= 6230 6231
all 6232
spec 74 122 858
spec 6233 51 6234
spec 6229 5 6235
subst 6207 6211 6208 6226 6236
subst 6207 6208 6179 6209 6237
refl 6204
law 6239
subst 6206 6198 6179 6238 6240
+ 1 6201
= 6202 6242
= 6200 1
+ 52 64
* 5 51
+ 6246 1080
+ 1 1080
= 6247 6248
spec 53 1 858
refl 6245
law 6251
subst 6249 52 1 6250 6252
* 5 274
+ 6246 59
= 6254 6255
spec 74 1 858
spec 73 51 6257
spec 6256 5 6258
subst 6244 6245 6188 6253 6259
refl 6199
law 6261
subst 6243 6197 6188 6260 6262
subst 6203 6204 6189 6241 6263
* 6184 1
+ 59 479
= 6265 6266
spec 80 1 858
spec 79 122 6268
spec 6267 5528 6269
subst 6187 6199 6189 6264 6270
subst 6187 6189 6181 6196 6271
* 4592 6
* 6184 178
= 6274 6265
refl 6273
law 6276
subst 6275 6 5528 5546 6277
spec 4176 1 4177
subst 6174 123 4592 6279 6176
subst 6157 6273 6183 6278 6280
subst 6157 6183 6181 6272 6281
subst 6182 6155 6181 6282 6176
+ 6179 6188
+ 754 137
+ 6285 6190
= 6286 1
+ 64 122
+ 1 6288
+ 1347 6289
+ 1080 137
+ 5 6291
+ 754 6292
= 6293 1
+ 1347 6288
+ 1 6295
+ 754 6291
+ 5 6297
= 6298 8
+ 754 6118
+ 754 1
+ 1080 6301
= 6300 6302
+ 1304 8
+ 1304 1
+ 5 6305
= 6304 6306
all 6307
spec 34 1347 858
spec 6308 64 6309
spec 6303 122 6310
refl 6296
law 6312
subst 6299 6295 6180 6311 6313
+ 754 8
+ 5 6301
= 6315 6316
spec 6308 1 6309
spec 6317 6288 6318
subst 6294 6296 6181 6314 6319
+ 122 6188
+ 1347 6321
+ 137 6190
+ 754 6323
= 6324 6301
= 6323 1
+ 122 64
+ 1 6327
+ 137 1080
+ 5 6329
= 6330 8
spec 4176 64 4177
refl 6328
law 6333
subst 6331 6327 6288 6332 6334
+ 137 8
+ 5 138
= 6336 6337
+ 443 8
+ 5 2978
= 6339 6340
all 6341
spec 34 122 858
spec 6342 1 6343
spec 6338 64 6344
subst 6326 6328 6289 6335 6345
refl 6322
law 6347
subst 6325 6321 6289 6346 6348
+ 6285 1
+ 754 138
= 6350 6351
+ 1304 5
+ 6353 1
= 6354 6304
all 6355
spec 23 1347 858
spec 6356 122 6357
spec 6352 6188 6358
subst 6287 6322 6290 6349 6359
subst 6287 6290 6181 6320 6360
+ 6179 6106
+ 6285 6125
= 6363 6350
= 6125 1
= 6125 59
subst 6366 6 5528 5546 6130
subst 6365 6197 6188 6260 6367
refl 6362
law 6369
subst 6364 6106 6188 6368 6370
= 6153 6139
= 6152 1
= 6152 479
subst 6374 6 5528 5546 6170
subst 6373 6198 6179 6238 6375
refl 6136
law 6377
subst 6372 6072 6179 6376 6378
subst 6154 6362 6284 6371 6379
subst 6154 6284 6181 6361 6380
subst 6154 6181 6155 6283 6381
subst 6154 6155 6137 6178 6382
mp 6138 6151 6383
mp 6107 6135 6384
mp 6082 858 6385
intro 6386
gen 6387
mp 126 858 6388
intro 6389
dne 6390
intro 6391
intro 6392
gen 6393
gen 6394
gen 6395
mp 237 6105 6396
intro 6397
+ 5 203
= 6399 0
= 203 0
imp 6400 6401
imp 227 6402
all 6403
= 5582 0
imp 6405 3647
ind 227
mp 6406 6407 3663
= 9 0
nz 8
law 6410
s 18
= 6412 1
+ 17 6
= 1 6414
addS 5 1
law 6416
refl 6399
law 6418
subst 6415 6399 9 6417 6419
subst 6413 6399 0 858 6420
mp 6409 6411 6421
intro 6422
dne 6423
intro 6424
intro 6425
gen 6426
mp 6404 6408 6427
gen 6428
mp 229 6398 6429
intro 6430
= 179 17
imp 6432 89
all 6433
imp 6434 89
spec 191 5 858
spec 5565 1 5566
spec 2029 5 6437
imp 621 2027
imp 131 6439
spec 220 5 858
spec 6440 1 6441
mp 118 6442 858
mp 197 6443 858
mp 196 6438 6444
mp 214 6445 858
mp 6435 6436 6446
intro 6447
dne 6448
intro 6449
intro 6450
gen 6451
gen 6452
mp 225 6431 6453
intro 6454
mp 202 6015 858
= 578 122
imp 6457 89
all 6458
imp 6459 89
spec 6458 1 858
+ 577 5
= 6462 1
= 1 143
refl 145
law 6465
subst 6464 145 17 858 6466
subst 324 17 145 6467 3705
= 6462 138
+ 51 4592
+ 122 203
+ 137 6
= 1 6472
= 6472 1
+ 122 274
+ 137 5528
= 6476 1
+ 51 123
+ 51 4940
= 6479 274
refl 6478
law 6481
subst 6480 123 4592 6279 6482
+ 137 274
+ 51 138
= 6484 6485
spec 6342 51 6343
spec 6486 1 6487
subst 6477 6478 6470 6483 6488
= 6472 138
refl 6471
law 6491
subst 6490 203 274 5594 6492
subst 6474 6475 6470 6489 6493
subst 6473 6471 6470 6494 6492
+ 51 122
+ 6496 1
+ 51 137
+ 6498 5
= 6499 1
+ 6498 1
= 6501 6485
+ 5528 1
+ 51 8
= 6503 6504
all 6505
spec 23 51 858
spec 6506 122 6507
spec 6502 1 6508
subst 6500 6478 6470 6483 6509
= 6462 13
= 577 1
spec 4176 51 4177
= 1 5507
= 5507 1
s 2446
s 6109
= 6517 203
refl 6516
law 6519
subst 6518 2446 122 2448 6520
addS 122 0
law 6522
subst 6515 6516 286 6521 6523
refl 5494
law 6525
subst 6514 5494 286 6524 6526
subst 6512 5494 6496 6513 6527
refl 599
law 6529
subst 6511 286 6496 6528 6530
subst 6463 6497 6470 6510 6531
subst 6463 6470 6471 6495 6532
subst 6469 203 5 5697 6533
subst 6463 145 17 6468 6534
mp 2020 6461 6535
intro 6536
mp 6460 858 6537
intro 6538
gen 6539
mp 206 6456 6540
intro 6541
dne 6542
mp 2023 858 6543
intro 6544
= 122 123
= 1 2446
add0 17
law 6548
refl 5534
law 6550
subst 6547 5534 17 6549 6551
subst 6546 0 1 3669 6552
subst 2708 25 5 858 6553
mp 37 858 6554
intro 6555
dne 6556
mp 2023 858 6557
intro 6558
mp 202 6545 6559
intro 6560
dne 6561
mp 2023 858 6562
intro 6563
gen 6564
mp 117 858 6565
intro 6566
dne 6567
intro 6568
intro 6569
gen 6570
gen 6571
mp 221 6455 6572
intro 6573
imp 196 89
= 8 178
imp 6576 89
all 6577
imp 6578 89
imp 6575 6579
all 6580
imp 216 6581
all 6582
imp 112 89
imp 6584 261
all 6585
ind 216
mp 112 858 3600
intro 6588
dne 6589
intro 6590
gen 6591
mp 6586 6587 6592
= 8 577
imp 6594 89
all 6595
imp 6596 89
spec 185 1 858
spec 184 17 6598
spec 6067 1 858
imp 2017 2961
spec 185 17 858
spec 6601 1 6602
mp 131 6603 858
subst 2933 203 5 5697 6604
mp 2023 858 6605
intro 6606
mp 3561 6600 6607
mp 3565 6599 6608
subst 6597 203 5 5697 6609
mp 1918 858 6610
intro 6611
gen 6612
mp 206 6456 6613
intro 6614
dne 6615
mp 6579 858 6616
intro 6617
= 8 286
imp 6619 89
all 6620
imp 6621 89
spec 112 6 858
subst 6622 0 1 3669 6623
mp 6579 858 6624
intro 6625
mp 202 6618 6626
intro 6627
dne 6628
intro 6629
gen 6630
intro 6631
gen 6632
mp 6583 6593 6633
mp 217 6574 6634
intro 6635
imp 6401 89
= 6 203
imp 6638 89
all 6639
imp 6640 89
imp 6637 6641
imp 208 6642
all 6643
imp 3647 89
= 0 203
imp 6646 89
all 6647
imp 6648 89
imp 6645 6649
ind 208
mp 3647 858 2055
intro 6652
dne 6653
intro 6654
mp 6650 6651 6655
= 203 203
spec 6639 1 858
refl 203
law 6659
mp 6657 6658 6660
intro 6661
intro 6662
intro 6663
gen 6664
mp 6644 6656 6665
mp 209 6636 6666
intro 6667
mp 196 6438 858
spec 120 1 858
spec 119 5 6670
subst 349 5 1 858 1582
mp 1965 6671 6672
mp 214 6669 6673
mp 6435 6436 6674
intro 6675
intro 6676
gen 6677
gen 6678
mp 200 6668 6679
intro 6680
nz 1
law 6682
= 6399 4093
+ 1 6
= 6685 5582
= 6 0
imp 6686 6687
+ 1 178
= 6689 13
= 178 5
imp 6690 6691
all 6692
spec 46 203 858
spec 6693 0 6694
spec 6688 5 6695
= 6414 1
+ 178 5
= 6698 1
= 1 5534
refl 4093
law 6701
subst 6700 4093 5 4095 6702
subst 6699 5 4093 6703 858
+ 51 13
= 1 6698
+ 6185 5
= 6707 1
+ 51 18
= 6709 274
refl 6504
law 6711
subst 6710 8 13 5038 6712
+ 6185 1
+ 51 25
= 6714 6715
spec 6506 5 6507
spec 6716 1 6717
subst 6708 6504 6705 6713 6718
= 6698 13
refl 7
law 6721
subst 6720 6 5528 5546 6722
subst 6699 6503 6705 6719 6723
subst 6706 7 6705 6724 6722
+ 5 274
+ 17 5528
= 6727 1
+ 17 274
= 6729 6715
+ 122 8
+ 5 123
= 6731 6732
all 6733
spec 34 5 858
spec 6734 51 6735
spec 6730 1 6736
subst 6728 6504 6705 6713 6737
= 6414 25
subst 6739 203 274 5594 6419
subst 6697 6726 6705 6738 6740
subst 6697 6705 7 6725 6741
subst 6697 7 4093 6704 6742
mp 6684 6696 6743
mp 6401 6683 6744
mp 89 858 6745
intro 6746
gen 6747
mp 189 858 6748
intro 6749
dne 6750
intro 6751
gen 6752
mp 192 6681 6753
intro 6754
spec 2998 1 858
+ 286 5
= 6757 203
= 1 145
refl 25
law 6760
subst 6759 25 5 858 6761
subst 349 5 25 6762 1582
= 6757 1
+ 51 42
s 25
s 145
= 1 6767
= 6767 1
+ 42 51
+ 4557 51
= 6771 1
+ 1 6185
= 6726 6504
spec 34 1 858
spec 33 51 6775
spec 6774 17 6776
+ 1 5466
+ 5 5494
= 6779 8
spec 4593 51 4594
refl 6778
law 6782
subst 6780 5466 6185 6781 6783
+ 4557 1
= 6785 6732
spec 22 17 6194
spec 6786 51 6787
subst 6772 6778 6773 6784 6788
subst 6772 6773 6765 6777 6789
s 42
= 1 6771
+ 42 0
s 6793
+ 4557 0
s 6795
= 6796 203
add0 42
law 6798
refl 6794
law 6800
subst 6797 6793 42 6799 6801
addS 42 0
law 6803
subst 6772 6794 6791 6802 6804
refl 6770
law 6806
subst 6792 6770 6791 6805 6807
= 6767 203
refl 6766
law 6810
subst 6809 25 42 4595 6811
subst 6769 6791 6770 6808 6812
subst 6769 6770 6765 6790 6813
subst 6768 6766 6765 6814 6811
+ 6496 5
= 6816 1
+ 51 145
= 6818 274
refl 6715
law 6820
subst 6819 25 42 4595 6821
= 6497 6478
spec 6506 17 6507
spec 6823 1 6824
subst 6817 6715 6765 6822 6825
= 6757 13
= 286 1
= 1 5494
= 5494 1
= 6516 203
refl 5535
law 6832
subst 6831 5534 17 6549 6833
addS 17 0
law 6835
subst 6830 5535 178 6834 6836
refl 5466
law 6838
subst 6829 5466 178 6837 6839
subst 6828 5466 6185 6781 6840
refl 179
law 6842
subst 6827 178 6185 6841 6843
subst 6764 6714 6765 6826 6844
subst 6764 6765 6766 6815 6845
subst 6758 25 5 6763 6846
mp 180 6756 6847
intro 6848
mp 3000 858 6849
intro 6850
gen 6851
mp 117 858 6852
intro 6853
dne 6854
intro 6855
gen 6856
gen 6857
mp 186 6755 6858
intro 6859
spec 140 1 858
+ 123 5
= 6862 18
= 5073 123
= 4940 122
imp 6864 6865
+ 443 17
+ 6867 1
= 6868 8
= 6867 5
imp 6869 6870
all 6871
spec 40 123 858
spec 6872 17 6873
spec 6866 5 6874
+ 4940 17
= 6876 1
+ 1 4557
+ 143 5
= 1 6879
= 6879 1
+ 4859 5
= 6882 1
+ 5 4592
spec 6734 1 6735
spec 32 122 6885
+ 17 4940
= 6887 25
refl 6732
law 6889
subst 6888 123 4592 6279 6890
+ 4859 1
+ 17 138
= 6892 6893
= 169 6731
all 6895
spec 23 5 858
spec 6896 122 6897
spec 6894 1 6898
subst 6883 6732 6884 6891 6899
subst 6883 6884 6878 6886 6900
= 6879 13
refl 169
law 6903
subst 6902 145 4557 4884 6904
subst 6881 6785 6878 6901 6905
subst 6880 169 6878 6906 6904
+ 4592 5
+ 6184 17
= 6909 1
+ 1 145
+ 5 143
= 6912 8
refl 6911
law 6914
subst 6913 145 4557 4884 6915
+ 6184 1
= 6917 6337
spec 22 122 6194
spec 6918 5 6919
subst 6910 6911 6878 6916 6920
= 6876 42
refl 6862
law 6923
subst 6922 123 4592 6279 6924
subst 6877 6908 6878 6921 6925
subst 6877 6878 169 6907 6926
subst 6877 169 18 858 6927
mp 6863 6875 6928
mp 124 6861 6929
intro 6930
mp 142 858 6931
intro 6932
gen 6933
mp 172 858 6934
intro 6935
dne 6936
intro 6937
gen 6938
gen 6939
gen 6940
mp 177 6860 6941
intro 6942
+ 867 1
= 6944 156
imp 6945 89
all 6946
imp 6947 89
* 735 137
+ 6949 1
= 6950 867
imp 6951 89
all 6952
imp 6953 89
+ 1347 479
+ 867 6955
= 6956 156
spec 6952 6955 858
+ 754 64
+ 6949 6959
= 6960 1081
+ 735 17
= 1 6962
refl 5084
law 6964
subst 6963 5084 137 858 6965
subst 2519 137 5084 6966 3129
* 6962 5
+ 754 6968
+ 6949 6969
* 6962 1
= 6970 6971
= 1 4940
refl 123
law 6974
subst 6973 123 17 858 6975
subst 324 17 123 6976 3705
= 6970 1
+ 1347 1304
+ 1635 6979
+ 64 6980
* 5084 123
* 6962 4940
= 1 6983
= 6983 1
+ 5 443
* 6986 4592
+ 17 735
* 6988 6184
= 6989 1
+ 64 1347
+ 1635 1304
+ 6991 6992
+ 1080 754
+ 4308 1314
+ 6994 6995
= 6996 1
+ 1347 6992
+ 64 6998
+ 754 6995
+ 1080 7000
= 7001 6118
+ 4308 1
+ 754 7003
+ 4308 6301
= 7004 7005
spec 6308 1635 6309
spec 7006 1304 7007
refl 6999
law 7009
subst 7002 6998 6980 7008 7010
+ 6994 1
= 7012 6302
+ 759 5
+ 7014 1
+ 759 8
= 7015 7016
all 7017
spec 23 64 858
spec 7018 1347 7019
spec 7013 6992 7020
subst 6997 6999 6981 7011 7021
* 5 4592
* 443 4592
+ 7023 7024
* 17 6184
* 735 6184
+ 7026 7027
= 7028 1
+ 6991 7024
+ 6994 7027
= 7031 7012
= 7027 1
+ 446 867
+ 1473 6949
= 7035 1
+ 1635 867
+ 4308 6949
= 7038 7003
= 2122 4194
spec 66 443 858
spec 7040 122 7041
refl 7037
law 7043
subst 7039 867 1304 7042 7044
+ 1 6949
= 7035 7046
spec 7040 1 7041
refl 7034
law 7049
subst 7047 446 1635 7048 7050
subst 7036 7037 6992 7045 7051
* 735 8
+ 1473 2122
= 7053 7054
spec 5365 1 5366
spec 7055 122 7056
subst 7033 7034 6992 7052 7057
refl 7030
law 7059
subst 7032 7024 6992 7058 7060
+ 1 7027
= 7028 7062
= 7026 1
+ 59 1347
+ 69 754
+ 1 754
= 7066 7067
= 70 1192
spec 66 5 858
spec 7069 1 7070
refl 7065
law 7072
subst 7068 59 64 7071 7073
* 122 8
+ 158 330
= 7075 7076
all 7077
spec 74 5 858
spec 7078 1 7079
spec 72 122 7080
subst 7064 7065 6991 7074 7081
refl 7025
law 7083
subst 7063 7023 6991 7082 7084
subst 7029 7030 6993 7061 7085
* 6988 1
+ 70 2122
= 7087 7088
* 145 1
+ 330 59
= 7090 7091
all 7092
spec 80 5 858
spec 7093 443 7094
spec 7089 4592 7095
subst 6990 7025 6993 7086 7096
subst 6990 6993 6981 7022 7097
* 6986 123
* 6988 4940
= 7100 7087
refl 7099
law 7102
subst 7101 123 4592 6279 7103
* 1 4940
= 6983 7105
spec 4664 5 4665
refl 6982
law 7108
subst 7106 5084 6986 7107 7109
subst 6985 7099 6987 7104 7110
subst 6985 6987 6981 7098 7111
subst 6984 6982 6981 7112 7109
+ 1635 1347
+ 64 7114
+ 1304 7115
+ 4308 754
+ 1080 7117
+ 1314 7118
= 7119 1
+ 1304 7114
+ 64 7121
+ 1314 7117
+ 1080 7123
= 7124 6118
= 7123 1
+ 1304 1347
+ 1635 7127
+ 1314 754
+ 4308 7129
= 7130 7003
+ 1314 1
+ 1 1314
= 7132 7133
spec 15 1304 858
spec 7134 1347 7135
refl 7128
law 7137
subst 7131 7127 6979 7136 7138
+ 1314 7003
+ 4308 7132
= 7140 7141
+ 1423 8
+ 1423 1
+ 5 7144
= 7143 7145
all 7146
spec 34 1304 858
spec 7147 1635 7148
spec 7142 1347 7149
subst 7126 7128 6980 7139 7150
refl 7122
law 7152
subst 7125 7121 6980 7151 7153
+ 1314 6118
+ 1080 7132
= 7155 7156
spec 7147 64 7148
spec 7157 7114 7158
subst 7120 7122 6981 7154 7159
* 5084 1
+ 1347 7161
+ 1304 7162
+ 1314 6969
= 7164 7132
= 6969 1
+ 64 1635
+ 1347 7167
+ 1080 4308
+ 754 7169
= 7170 1
+ 1347 1635
+ 64 7172
+ 754 4308
+ 1080 7174
= 7175 6118
= 6301 7067
spec 15 1347 858
spec 7177 1635 7178
refl 7173
law 7180
subst 7176 7172 7114 7179 7181
spec 6303 1635 6310
subst 7171 7173 7115 7182 7183
= 6969 6301
= 6968 1
* 6986 1
* 6988 5
= 7188 1
+ 59 446
+ 69 1473
= 7191 1
+ 64 446
+ 1080 1473
= 7194 6118
refl 7193
law 7196
subst 7195 446 1635 7048 7197
= 7191 5334
refl 7190
law 7200
subst 7199 59 64 7071 7201
subst 7192 7193 7167 7198 7202
spec 7089 1 7095
subst 7189 7190 7167 7203 7204
= 6968 64
refl 7161
law 7207
subst 7206 5084 6986 7107 7208
subst 7186 7187 7167 7205 7209
refl 7162
law 7211
subst 7185 7161 7167 7210 7212
subst 7166 7168 7115 7184 7213
refl 7163
law 7215
subst 7165 7162 7115 7214 7216
+ 1 6969
= 6970 7218
+ 867 7162
refl 7220
law 7221
subst 7219 867 1304 7042 7222
subst 6978 7163 7116 7217 7223
subst 6978 7116 6981 7160 7224
subst 6978 6981 6982 7113 7225
subst 6972 123 17 6977 7226
subst 6961 5084 137 6967 7227
mp 6957 6958 7228
intro 7229
mp 6954 858 7230
intro 7231
gen 7232
mp 126 858 7233
intro 7234
dne 7235
mp 6948 858 7236
intro 7237
gen 7238
mp 141 858 7239
intro 7240
dne 7241
intro 7242
intro 7243
gen 7244
gen 7245
gen 7246
gen 7247
mp 168 6943 7248
intro 7249
+ 443 122
+ 7251 1
= 7252 143
imp 7253 89
all 7254
imp 7255 89
+ 735 137
+ 7257 1
= 7258 7251
imp 7259 89
all 7260
imp 7261 89
+ 7251 8
= 7263 143
spec 7260 8 858
+ 7257 18
= 7266 4592
+ 6962 1
= 7266 7268
= 7266 1
+ 122 443
+ 5 7271
+ 1 7272
+ 5084 123
+ 6962 4940
= 1 7275
= 7275 1
+ 6986 4592
+ 6988 6184
= 7279 1
+ 1 7271
+ 5 7281
spec 32 7271 6885
+ 443 4592
+ 5 7284
+ 735 6184
+ 17 7286
= 7287 25
= 7286 1
+ 1 7251
+ 5 7257
= 7291 8
spec 4664 122 4665
refl 7290
law 7294
subst 7292 7251 7271 7293 7295
+ 903 8
+ 5 4793
= 7297 7298
all 7299
spec 34 443 858
spec 7300 1 7301
spec 4548 122 7302
subst 7289 7290 7281 7296 7303
refl 7285
law 7305
subst 7288 7284 7281 7304 7306
+ 6988 1
+ 17 2983
= 7308 7309
spec 6896 443 6897
spec 7310 4592 7311
subst 7280 7285 7282 7307 7312
subst 7280 7282 7273 7283 7313
+ 6986 123
+ 6988 4940
= 7316 7308
refl 7315
law 7318
subst 7317 123 4592 6279 7319
+ 1 4940
= 7275 7321
refl 7274
law 7323
subst 7322 5084 6986 7107 7324
subst 7277 7315 7278 7320 7325
subst 7277 7278 7273 7314 7326
subst 7276 7274 7273 7327 7324
+ 7271 13
+ 137 735
+ 7330 5016
= 7331 1
+ 1 6986
+ 122 7333
+ 5 6988
+ 137 7335
= 7336 1
+ 122 6986
+ 1 7338
+ 137 6988
+ 5 7340
= 7341 8
+ 137 25
= 7343 6893
spec 6342 5 6343
spec 7344 443 7345
refl 7339
law 7347
subst 7342 7338 7272 7346 7348
spec 6338 6986 6344
subst 7337 7339 7273 7349 7350
+ 443 13
+ 122 7352
+ 735 5016
+ 137 7354
= 7355 138
= 7354 1
+ 1 5084
+ 5 6962
= 7359 8
refl 7358
law 7361
subst 7360 5084 6986 7107 7362
spec 4548 5 7302
subst 7357 7358 7333 7363 7364
refl 7353
law 7366
subst 7356 7352 7333 7365 7367
+ 7330 1
+ 137 2983
= 7369 7370
= 5085 6339
all 7372
spec 23 122 858
spec 7373 443 7374
spec 7371 13 7375
subst 7332 7353 7334 7368 7376
subst 7332 7334 7273 7351 7377
+ 7271 8
+ 7330 18
= 7380 7369
refl 7379
law 7382
subst 7381 8 13 5038 7383
+ 1 18
= 7266 7385
refl 7263
law 7387
subst 7386 7251 7271 7293 7388
subst 7270 7379 7329 7384 7389
subst 7270 7329 7273 7378 7390
subst 7270 7273 7274 7328 7391
subst 7269 123 17 6977 7392
subst 7267 5084 137 6967 7393
mp 7264 7265 7394
intro 7395
mp 7262 858 7396
intro 7397
gen 7398
mp 126 858 7399
intro 7400
dne 7401
mp 7256 858 7402
intro 7403
gen 7404
mp 141 858 7405
intro 7406
dne 7407
intro 7408
intro 7409
gen 7410
gen 7411
gen 7412
gen 7413
mp 155 7250 7414
intro 7415
= 6336 17
spec 2980 8 858
+ 443 18
= 7419 1
= 7419 13
= 1 6867
refl 4940
law 7423
subst 7422 4940 122 858 7424
refl 122
law 7426
subst 2356 122 4940 7425 7427
+ 1 6184
+ 6867 5
= 1 7430
= 7430 1
+ 17 443
+ 7433 5
= 7434 1
+ 5 3115
spec 32 137 6885
+ 17 5084
= 7438 25
spec 4300 1 4301
refl 6337
law 7441
subst 7439 138 3115 7440 7442
+ 7433 1
+ 17 2978
= 7444 7445
spec 6896 137 6897
spec 7446 1 7447
subst 7435 6337 7436 7443 7448
subst 7435 7436 7429 7437 7449
= 7430 13
spec 4300 5 4301
refl 5073
law 7453
subst 7451 4940 6184 7452 7454
subst 7432 6917 7429 7450 7455
subst 7431 5073 7429 7456 7454
+ 137 13
+ 443 5016
= 7459 1
+ 5 6867
= 7461 8
refl 7321
law 7463
subst 7462 4940 6184 7452 7464
spec 4549 1 4550
spec 6341 5 7466
subst 7460 7321 7429 7465 7467
= 7419 2978
refl 6336
law 7470
subst 7469 8 13 5038 7471
subst 7420 7458 7429 7468 7472
subst 7420 7429 5073 7457 7473
subst 7421 4940 122 7428 7474
subst 7420 123 17 6977 7475
mp 7417 7418 7476
intro 7477
mp 2982 858 7478
intro 7479
gen 7480
mp 126 858 7481
intro 7482
dne 7483
mp 5480 858 7484
intro 7485
gen 7486
mp 126 858 7487
intro 7488
dne 7489
intro 7490
intro 7491
gen 7492
gen 7493
gen 7494
mp 136 7416 7495
intro 7496
= 4093 1
spec 116 0 858
= 5534 1
subst 7500 5 1 858 4095
mp 7498 7499 7501
intro 7502
intro 7503
gen 7504
gen 7505
mp 121 7497 7506
intro 7507
spec 110 1 858
mp 3 7509 2657
intro 7510
gen 7511
mp 113 7508 7512
intro 7513
= 5582 1
spec 105 0 858
mp 7515 7516 5586
intro 7517
gen 7518
mp 108 7514 7519
intro 7520
* 1 0
= 7522 0
spec 100 0 858
mul0 1
law 7525
mp 7523 7524 7526
intro 7527
gen 7528
mp 103 7521 7529
intro 7530
spec 95 1 858
spec 56 1 858
mp 56 7532 7533
intro 7534
gen 7535
mp 98 7531 7536
intro 7537
spec 90 51 858
mp 53 7539 6250
intro 7540
gen 7541
mp 93 7538 7542
intro 7543
* 69 203
* 17 231
= 7545 7546
imp 84 7547
all 7548
* 59 0
* 5 7522
= 7550 7551
ind 84
* 69 0
= 7554 1
= 2435 70
= 1 3649
refl 7522
law 7558
subst 7557 7522 0 7526 7559
refl 3649
law 7561
subst 7556 0 7522 7560 7562
= 1 2435
mul0 5
law 7565
subst 7564 3649 0 7566 7562
subst 2046 3649 7551 7563 7567
mul0 59
law 7569
subst 7555 0 7551 7568 7570
mp 7552 7553 7571
* 546 6
= 7573 1
+ 82 69
* 546 5
+ 7576 546
= 7577 1
+ 83 69
* 122 69
+ 7580 546
= 7581 1
+ 59 5
* 17 7583
+ 69 17
* 122 7585
= 7586 330
= 1 6158
mulS 5 1
law 7589
refl 231
law 7591
subst 7588 231 7583 7590 7592
refl 7584
law 7594
subst 7587 7583 231 7593 7595
= 1 7586
* 122 309
+ 7580 330
= 7598 7599
* 137 8
+ 477 479
= 7601 7602
all 7603
spec 74 17 858
spec 7604 59 7605
spec 7600 5 7606
subst 7597 7584 7579 7607 7595
subst 7582 7584 7546 7596 7608
+ 1 546
= 7577 7610
refl 7575
law 7612
subst 7611 82 83 858 7613
subst 7578 7579 7546 7609 7614
mulS 69 1
law 7616
subst 7574 7575 7546 7615 7617
intro 7618
gen 7619
mp 7549 7572 7620
gen 7621
gen 7622
mp 87 7544 7623
intro 7624
* 5048 5
= 7626 1
* 1 18
* 5 5048
= 7629 1
+ 1192 64
+ 1347 1080
= 7632 1
+ 70 64
+ 158 1080
= 7635 2395
spec 66 1 858
spec 65 5 7637
refl 7634
law 7639
subst 7636 64 59 7638 7640
= 7632 6248
spec 65 17 7637
refl 7631
law 7644
subst 7642 1192 70 7643 7645
subst 7633 7634 77 7641 7646
* 5 123
+ 1347 59
= 7648 7649
spec 73 17 6257
spec 7650 5 7651
subst 7630 7631 77 7647 7652
* 5048 1
* 1 5048
= 7654 7655
spec 66 18 858
spec 7656 1 7657
subst 7627 7628 77 7653 7658
gen 7659
gen 7660
gen 7661
mp 81 7625 7662
intro 7663
* 17 6399
+ 69 230
= 7665 7666
imp 72 7667
all 7668
* 5 5582
+ 59 3649
= 7670 7671
ind 72
* 17 4093
= 7674 1
= 69 1
+ 59 0
+ 69 0
= 7678 309
refl 7677
law 7680
subst 7679 0 3649 7567 7681
= 1 7678
add0 59
law 7684
subst 7683 7677 59 7685 7681
subst 7676 7677 7671 7682 7686
= 7674 70
refl 7670
law 7689
subst 7688 5582 1 5586 7690
subst 7675 59 7671 7687 7691
mp 7672 7673 7692
* 122 6414
= 7694 1
* 17 9
* 122 6412
= 7697 1
+ 68 17
* 122 18
+ 7700 122
= 7701 1
+ 71 17
+ 546 158
+ 7704 122
= 7705 1
+ 70 17
+ 69 7707
+ 158 122
+ 546 7709
= 7710 547
mulS 17 1
law 7712
subst 6073 230 7707 7713 6075
refl 7708
law 7715
subst 7711 7707 230 7714 7716
+ 7704 1
+ 546 2395
= 7718 7719
+ 2715 1
+ 604 8
= 7721 7722
all 7723
spec 23 69 858
spec 7724 70 7725
spec 7720 17 7726
subst 7706 7708 7666 7717 7727
= 7701 4592
refl 7699
law 7730
subst 7729 68 71 858 7731
subst 7702 7703 7666 7728 7732
mulS 17 8
law 7734
subst 7698 7699 7666 7733 7735
= 7694 330
refl 7665
law 7738
subst 7737 6399 9 6417 7739
subst 7695 7696 7666 7736 7740
intro 7741
gen 7742
mp 7669 7693 7743
gen 7744
gen 7745
mp 75 7664 7746
intro 7747
* 203 5
= 231 7749
imp 65 7750
all 7751
= 7522 48
ind 65
= 3649 1
= 1 2660
spec 49 1 858
refl 48
law 7758
subst 7756 48 0 7757 7759
subst 7755 0 48 7760 7526
mp 7753 7754 7761
= 6158 1
= 7585 1
+ 64 5
* 6 17
= 1 7766
spec 62 1 858
spec 61 5 7768
refl 7749
law 7770
subst 7767 7749 7765 7769 7771
= 7585 42
refl 7583
law 7774
subst 7773 59 64 858 7775
subst 7764 7765 7749 7772 7776
subst 7763 7583 7749 7777 7590
intro 7778
gen 7779
mp 7752 7762 7780
gen 7781
mp 67 7748 7782
intro 7783
* 6 203
+ 231 203
= 7785 7786
imp 61 7787
all 7788
+ 7522 0
= 5831 7790
ind 61
= 5835 1
+ 3649 0
= 1 7794
add0 7522
law 7796
refl 7790
law 7798
subst 7795 7790 7522 7797 7799
subst 2046 7522 7790 7800 7560
subst 7793 0 7790 7801 5839
mp 7791 7792 7802
* 178 6
= 7804 1
+ 3013 178
= 7806 1
+ 60 6
+ 69 5
+ 7809 178
= 7810 1
+ 60 5
s 7812
+ 7809 17
s 7814
= 7815 1
+ 7583 1
s 7817
+ 7585 5
s 7819
= 7820 1
+ 7583 203
+ 7585 6
= 7823 6685
refl 7822
law 7825
subst 7824 7583 231 7593 7826
= 1 7823
addS 7583 1
law 7829
subst 7828 7822 7818 7830 7826
subst 7821 7822 7786 7827 7831
= 7815 203
+ 7809 1
+ 309 5
= 7834 7835
+ 2648 1
+ 547 5
= 7837 7838
all 7839
spec 29 59 858
spec 7840 1 7841
spec 7836 5 7842
refl 7813
law 7844
subst 7833 7812 7817 7843 7845
subst 7816 7818 7786 7832 7846
addS 60 5
law 7848
subst 7811 7813 7786 7847 7849
= 7806 6689
subst 7851 58 60 858 5966
subst 7807 7808 7786 7850 7852
mulS 6 1
law 7854
subst 7805 5964 7786 7853 7855
intro 7856
gen 7857
mp 7789 7803 7858
gen 7859
mp 63 7784 7860
intro 7861
* 51 203
= 7863 203
imp 56 7864
all 7865
* 51 0
= 7867 0
ind 56
mul0 51
law 7870
mp 7868 7869 7871
* 51 6
= 7873 1
+ 55 51
* 51 5
+ 7876 51
= 7877 1
+ 55 0
s 7879
+ 7876 0
s 7881
= 7882 1
s 55
s 7876
= 7885 203
refl 7884
law 7887
subst 7886 55 1 858 7888
= 7882 203
add0 55
law 7891
refl 7880
law 7893
subst 7890 7879 55 7892 7894
subst 7883 7884 203 7889 7895
addS 55 0
law 7897
subst 7878 7880 203 7896 7898
mulS 51 1
law 7900
subst 7874 7875 203 7899 7901
intro 7902
gen 7903
mp 7866 7872 7904
mp 57 7862 7905
intro 7906
= 6246 1
+ 7522 1
+ 3649 5
= 7910 1
= 7910 13
refl 7909
law 7913
subst 7912 7522 0 7526 7914
subst 7911 2 1 2657 7915
mulS 1 0
law 7917
subst 7908 7909 1 7916 7918
gen 7919
mp 54 7907 7920
intro 7921
* 0 203
= 7923 0
imp 49 7924
all 7925
* 0 0
= 7927 0
ind 49
mul0 0
law 7930
mp 7928 7929 7931
* 0 6
= 7933 1
+ 48 0
+ 2660 0
= 7936 1
add0 48
law 7938
subst 7937 48 0 858 7939
mulS 0 1
law 7941
subst 7934 7935 0 7940 7942
intro 7943
gen 7944
mp 7926 7932 7945
mp 50 7922 7946
intro 7947
= 123 25
imp 7949 6082
= 138 8
imp 7951 2734
all 7952
spec 40 17 858
spec 7953 5 7954
spec 7950 1 7955
= 145 1
= 4557 1
spec 14 5 5576
subst 7958 13 8 7959 858
subst 7957 42 8 7960 4595
mp 36 7956 7961
intro 7962
gen 7963
gen 7964
gen 7965
mp 47 7948 7966
intro 7967
+ 17 203
= 7969 6399
imp 7970 37
imp 38 7971
all 7972
= 4093 5582
imp 7974 114
ind 38
subst 7500 5582 1 5586 858
subst 620 4093 1 7977 6703
intro 7978
mp 7975 7976 7979
= 6766 9
inj 25 8
law 7982
+ 122 6
= 7984 1
subst 7985 6399 9 6417 858
= 1 7984
addS 17 1
law 7988
refl 7969
law 7990
subst 7987 7969 6766 7989 7991
subst 6769 7969 9 7986 7992
mp 7981 7983 7993
mp 36 858 7994
intro 7995
intro 7996
gen 7997
mp 7973 7980 7998
gen 7999
gen 8000
mp 41 7968 8001
intro 8002
+ 122 18
= 8004 1
+ 5048 5
= 8006 1
+ 5016 1
+ 5139 1
+ 17 123
= 8009 8010
spec 6896 17 6897
spec 8011 1 8012
= 8006 13
spec 4593 5 4594
refl 19
law 8016
subst 8014 18 5016 8015 8017
subst 8007 8008 31 8013 8018
= 1 8006
+ 5048 1
+ 122 25
= 8021 8022
= 5073 6336
all 8024
spec 23 17 858
spec 8025 5 8026
spec 8023 1 8027
subst 8020 19 20 8028 8017
subst 8005 19 31 8019 8029
gen 8030
gen 8031
gen 8032
mp 35 8003 8033
intro 8034
+ 17 13
+ 145 17
= 1 8037
spec 8025 1 8026
spec 6895 5 8039
refl 26
law 8041
subst 8038 26 8036 8040 8042
= 8004 123
refl 20
law 8045
subst 8044 8 13 5038 8046
subst 8005 8036 26 8043 8047
subst 8007 20 26 8048 8028
gen 8049
gen 8050
gen 8051
mp 30 8035 8052
intro 8053
+ 18 203
+ 17 6399
= 8055 8056
imp 21 8057
all 8058
+ 8 0
+ 5 5582
= 8060 8061
ind 21
+ 18 0
= 8064 1
= 18 25
= 1 4093
refl 5582
law 8068
subst 8067 5582 1 5586 8069
refl 8
law 8071
subst 8066 1 5582 8070 8072
add0 8
law 8074
subst 8065 8 8061 8073 8075
mp 8062 8063 8076
+ 5048 6
= 8078 1
s 19
s 8006
= 8081 1
s 20
s 8004
= 8084 1
+ 17 9
+ 122 6412
= 8087 123
refl 8086
law 8089
subst 8088 9 6399 6420 8090
= 1 8087
addS 17 8
law 8093
subst 8092 8086 8083 8094 8090
subst 8085 8086 8056 8091 8095
= 8081 203
refl 8080
law 8098
subst 8097 19 20 858 8099
subst 8082 8083 8056 8096 8100
addS 18 1
law 8102
subst 8079 8080 8056 8101 8103
intro 8104
gen 8105
mp 8059 8077 8106
gen 8107
gen 8108
mp 24 8054 8109
intro 8110
+ 203 5
= 6399 8112
imp 14 8113
all 8114
= 5582 2
ind 14
= 1 5074
refl 2
law 8119
subst 8118 2 1 2657 8120
subst 7498 1 2 8121 5586
mp 8116 8117 8122
s 13
+ 6 17
= 1 8125
spec 11 1 858
spec 10 5 8127
refl 8112
law 8129
subst 8126 8112 8124 8128 8130
= 6412 203
refl 9
law 8133
subst 8132 8 13 858 8134
subst 6413 8124 8112 8131 8135
subst 6697 9 8112 8136 6417
intro 8137
gen 8138
mp 8115 8123 8139
gen 8140
mp 16 8111 8141
intro 8142
+ 6 203
s 6399
= 8144 8145
imp 10 8146
all 8147
+ 203 0
= 8149 5583
ind 10
+ 6 0
= 8152 1
subst 6638 1 5582 8070 6660
add0 203
law 8155
subst 8153 203 5583 8154 8156
mp 8150 8151 8157
+ 178 6
= 8159 1
s 7
s 6698
= 8162 1
s 9
s 6412
= 8165 203
refl 8164
law 8167
subst 8166 9 6399 6420 8168
= 8162 203
refl 8161
law 8171
subst 8170 7 9 858 8172
subst 8163 8164 8145 8169 8173
addS 6 1
law 8175
subst 8160 8161 8145 8174 8176
intro 8177
gen 8178
mp 8148 8158 8179
gen 8180
mp 12 8143 8181
intro 8182
+ 0 203
= 8184 203
imp 3 8185
all 8186
+ 0 0
= 8188 0
ind 3
add0 0
law 8191
mp 8189 8190 8192
+ 0 6
= 8194 1
s 2
s 5074
= 8197 203
refl 8196
law 8199
subst 8198 2 1 858 8200
addS 0 1
law 8202
subst 8195 8196 203 8201 8203
intro 8204
gen 8205
mp 8187 8193 8206
mp 4 8183 8207"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 13
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 8
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 14
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 1
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 13 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 14 result5
    (link Peanis.Theory.pa target part5.rest 1 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (n4 = (Nat.succ 0))))) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (n4 = (Nat.succ 0))))) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (n4 = (Nat.succ 0))))) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (n4 = (Nat.succ 0))))) → (∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = (n0 * n1)) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = (n2 * n3)) → False)) → False) → (n4 = (Nat.succ 0))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n2)) → (n4 = (Nat.succ 0))))) → ((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → ((∃ n5 : Nat, ((n4 * n5) = n2)) → (n4 = (Nat.succ 0))))) → ((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n3)) → (n4 = (Nat.succ 0))))) → ((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → ((∃ n5 : Nat, ((n4 * n5) = n3)) → (n4 = (Nat.succ 0))))) → (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = (n0 * n1))) → ((∃ n5 : Nat, ((n4 * n5) = (n2 * n3))) → (n4 = (Nat.succ 0))))))))))))) :=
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
