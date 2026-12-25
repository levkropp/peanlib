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
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
* 10 2
= 11 4
= 4 0
= 2 0
imp 13 14
imp 14 13
imp 16 6
imp 15 17
imp 18 6
imp 12 19
imp 9 20
all 21
all 22
all 23"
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
= 2 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 5 1
= 25 5
imp 86 80
all 87
imp 88 80
imp 85 89
all 90
all 91
v n3
+ 93 1
= 94 17
imp 95 80
all 96
imp 97 80
= 94 5
imp 99 80
all 100
imp 101 80
imp 89 102
imp 98 103
all 104
all 105
all 106
v n4
+ 108 1
= 109 93
imp 110 80
all 111
imp 112 80
* 108 17
+ 114 1
* 93 5
= 115 116
imp 117 80
all 118
imp 119 80
imp 89 120
imp 113 121
all 122
all 123
all 124
all 125
= 7 5
imp 127 80
all 128
imp 129 80
imp 130 80
all 131
s 17
+ 133 1
= 134 5
imp 135 80
all 136
imp 137 80
imp 85 80
imp 138 139
all 140
all 141
= 1 0
imp 143 80
s 1
= 5 145
imp 146 80
all 147
imp 148 80
imp 144 149
all 150
imp 139 138
imp 89 152
all 153
all 154
+ 51 1
= 156 17
imp 157 80
all 158
imp 159 80
= 156 5
imp 161 80
all 162
imp 163 80
= 156 66
imp 165 80
all 166
imp 167 80
imp 164 168
imp 160 169
all 170
all 171
= 17 0
imp 143 173
imp 173 143
hyp
= 0 56
= 0 1
imp 178 80
imp 164 179
spec 141 0 176
spec 180 56 181
= 156 93
imp 183 80
all 184
imp 185 80
= 156 116
imp 187 80
all 188
imp 189 80
imp 164 190
imp 186 191
spec 171 5 176
spec 192 1 193
mp 160 194 176
imp 179 164
imp 83 196
spec 154 0 176
spec 197 1 198
spec 83 1 176
mp 83 199 200
refl 0
law 202
subst 143 0 1 176 203
mp 143 176 204
intro 205
mp 179 201 206
mp 164 195 207
mp 168 182 208
= 1 66
= 66 1
subst 211 17 0 176 176
refl 56
law 213
subst 210 56 0 212 214
mp 177 209 215
intro 216
dne 217
mp 143 176 218
intro 219
mp 143 176 176
intro 221
mp 144 220 222
intro 223
dne 224
intro 225
mp 175 176 226
= 93 1
* 5 0
mul0 5
law 230
= 66 67
subst 232 1 0 176 214
subst 211 229 0 231 233
subst 210 56 17 176 214
subst 228 56 0 234 235
intro 236
mp 174 227 237
intro 238
intro 239
intro 240
gen 241
gen 242
gen 243
intro 244
* 51 51
+ 246 1
= 247 66
imp 248 80
all 249
imp 250 80
= 156 246
imp 252 80
all 253
imp 254 80
= 247 5
imp 256 80
all 257
imp 258 80
imp 259 164
imp 255 260
imp 89 164
imp 160 262
all 263
spec 106 51 176
spec 264 246 265
spec 261 56 266
= 51 246
= 51 1
imp 269 164
spec 91 51 176
spec 270 246 271
= 1 246
spec 53 51 176
refl 246
law 275
subst 273 246 51 274 276
mp 268 272 277
mp 255 267 278
= 247 116
imp 280 80
all 281
imp 282 80
imp 164 283
imp 186 284
= 156 108
imp 286 80
all 287
imp 288 80
* 51 17
+ 290 1
* 108 5
= 291 292
imp 293 80
all 294
imp 295 80
imp 89 296
imp 289 297
all 298
= 291 116
imp 300 80
all 301
imp 302 80
imp 89 303
imp 186 304
all 305
all 306
spec 125 51 176
spec 307 5 308
spec 299 51 309
spec 285 1 310
mp 160 311 176
mp 164 312 176
mp 251 279 313
intro 314
intro 315
gen 316
gen 317
mp 172 245 318
intro 319
s 93
+ 321 1
= 322 17
imp 323 80
all 324
imp 325 80
spec 150 1 176
mp 144 327 176
s 108
+ 329 1
= 330 93
imp 331 80
all 332
imp 333 80
spec 332 1 176
+ 329 5
= 336 1
+ 93 5
= 1 93
+ 108 17
= 1 340
refl 338
law 342
subst 341 338 17 176 343
refl 17
law 345
subst 339 17 338 344 346
= 336 109
= 1 17
refl 5
law 350
subst 349 5 145 176 351
+ 1 93
+ 51 353
+ 93 145
+ 108 6
= 1 356
= 356 1
+ 93 156
+ 51 5
+ 108 360
= 361 1
+ 51 94
+ 108 5
+ 51 364
= 365 156
+ 1 108
= 109 367
spec 15 93 176
spec 368 1 369
refl 363
law 371
subst 366 94 353 370 372
+ 108 156
+ 51 109
= 374 375
v n5
+ 377 8
+ 377 1
+ 5 379
= 378 380
all 381
spec 34 93 176
spec 382 51 383
spec 376 1 384
subst 362 363 354 373 385
= 356 109
= 6 1
+ 1 51
spec 15 1 176
spec 14 51 390
+ 5 51
= 1 392
= 392 1
+ 1 0
s 395
+ 5 0
s 397
= 398 145
add0 1
law 400
refl 396
law 402
subst 399 395 1 401 403
addS 1 0
law 405
subst 394 396 145 404 406
refl 389
law 408
subst 393 389 145 407 409
subst 388 389 156 391 410
refl 355
law 412
subst 387 145 156 411 413
subst 358 359 354 386 414
subst 357 355 354 415 413
+ 51 93
+ 417 1
+ 51 108
+ 419 5
= 420 1
+ 419 1
= 422 375
+ 360 1
+ 51 8
= 424 425
all 426
spec 23 51 176
spec 427 93 428
spec 423 1 429
subst 421 363 354 373 430
= 336 13
= 329 1
+ 93 51
spec 368 51 369
+ 108 51
= 1 436
= 436 1
+ 93 0
s 439
+ 108 0
s 441
= 442 145
add0 93
law 444
refl 440
law 446
subst 443 439 93 445 447
addS 93 0
law 449
subst 438 440 321 448 450
refl 434
law 452
subst 437 434 321 451 453
subst 433 434 417 435 454
refl 322
law 456
subst 432 321 417 455 457
subst 337 418 354 431 458
subst 337 354 355 416 459
subst 348 145 5 352 460
subst 337 338 17 347 461
mp 323 335 462
intro 463
mp 334 176 464
intro 465
gen 466
mp 148 328 467
intro 468
dne 469
mp 326 176 470
intro 471
= 93 94
= 1 5
refl 1
law 475
subst 474 1 0 176 476
= 1 439
+ 17 0
add0 17
law 480
refl 479
law 482
subst 478 479 17 481 483
subst 473 0 1 477 484
subst 228 25 5 176 485
mp 37 176 486
intro 487
dne 488
mp 326 176 489
intro 490
mp 144 472 491
intro 492
dne 493
mp 326 176 494
intro 495
gen 496
mp 88 176 497
intro 498
dne 499
intro 500
intro 501
gen 502
gen 503
mp 155 320 504
intro 505
= 145 0
imp 507 80
= 6 145
imp 509 80
all 510
imp 511 80
imp 508 512
imp 150 513
all 514
= 0 0
imp 516 80
= 0 145
imp 518 80
all 519
imp 520 80
imp 517 521
ind 150
mp 516 176 203
intro 524
dne 525
intro 526
mp 522 523 527
= 145 145
spec 510 1 176
refl 145
law 531
mp 529 530 532
intro 533
intro 534
intro 535
gen 536
mp 515 528 537
mp 151 506 538
intro 539
= 134 17
imp 541 80
all 542
imp 543 80
spec 131 5 176
= 8 17
imp 546 80
all 547
imp 548 80
= 322 5
imp 550 80
all 551
imp 552 80
imp 89 553
imp 326 554
= 330 17
imp 556 80
all 557
imp 558 80
= 330 5
imp 560 80
all 561
imp 562 80
imp 89 563
imp 559 564
all 565
spec 106 6 176
spec 566 1 567
spec 555 5 568
mp 138 569 176
spec 91 1 176
spec 90 5 571
subst 349 5 1 176 351
mp 474 572 573
mp 549 570 574
mp 544 545 575
intro 576
intro 577
gen 578
gen 579
mp 142 540 580
intro 581
nz 1
law 583
+ 5 145
= 585 397
+ 1 6
= 587 395
= 6 0
imp 588 589
+ 1 133
= 591 13
= 133 5
imp 592 593
all 594
spec 46 145 176
spec 595 0 596
spec 590 5 597
+ 17 6
= 599 1
+ 133 5
= 601 1
= 1 479
add0 5
law 604
refl 397
law 606
subst 603 397 5 605 607
subst 602 5 397 608 176
+ 51 13
= 1 601
+ 51 17
+ 612 5
= 613 1
+ 51 18
= 615 156
= 25 42
spec 15 5 176
spec 617 1 618
refl 425
law 620
subst 616 8 13 619 621
+ 612 1
+ 51 25
= 623 624
spec 427 5 428
spec 625 1 626
subst 614 425 610 622 627
= 601 13
= 133 1
spec 617 51 618
+ 17 51
= 1 632
= 632 1
s 479
= 635 145
refl 398
law 637
subst 636 397 5 605 638
addS 5 0
law 640
subst 634 398 6 639 641
refl 392
law 643
subst 633 392 6 642 644
subst 630 392 360 631 645
refl 7
law 647
subst 629 6 360 646 648
subst 602 424 610 628 649
subst 611 7 610 650 648
+ 5 156
+ 17 360
= 653 1
+ 17 156
= 655 624
+ 93 8
+ 5 94
= 657 658
all 659
spec 34 5 176
spec 660 51 661
spec 656 1 662
subst 654 425 610 622 663
= 599 25
refl 585
law 666
subst 665 145 156 411 667
subst 600 652 610 664 668
subst 600 610 7 651 669
subst 600 7 397 609 670
mp 586 598 671
mp 507 584 672
mp 80 176 673
intro 674
gen 675
mp 129 176 676
intro 677
dne 678
intro 679
gen 680
mp 132 582 681
intro 682
* 377 93
+ 684 1
= 685 114
imp 686 80
all 687
imp 688 80
v n6
* 690 108
+ 691 1
= 692 684
imp 693 80
all 694
imp 695 80
* 5 93
* 108 1
+ 697 698
+ 684 699
= 700 114
spec 694 699 176
* 17 108
+ 703 61
+ 691 704
* 1 93
= 705 706
+ 377 5
= 1 377
+ 690 17
= 1 710
refl 708
law 712
subst 711 708 108 176 713
refl 108
law 715
subst 709 108 708 714 716
* 710 5
+ 703 718
+ 691 719
* 710 1
= 720 721
= 1 364
refl 94
law 724
subst 723 94 17 176 725
subst 339 17 94 726 346
= 720 1
* 1 377
* 93 377
+ 697 730
+ 729 731
+ 61 732
* 708 94
* 710 364
= 1 735
= 735 1
+ 5 377
* 738 353
+ 17 690
+ 5 108
* 740 741
= 742 1
+ 61 697
+ 729 730
+ 744 745
* 5 17
+ 747 703
* 5 690
* 108 690
+ 749 750
+ 748 751
= 752 1
+ 697 745
+ 61 754
+ 703 751
+ 747 756
+ 747 1
= 757 758
+ 749 1
+ 703 760
+ 703 1
+ 749 762
= 761 763
+ 730 8
+ 730 1
+ 5 766
= 765 767
all 768
spec 34 697 176
spec 769 729 770
spec 764 730 771
refl 755
law 773
subst 759 754 732 772 774
+ 748 1
+ 747 762
= 776 777
* 17 93
+ 779 5
+ 780 1
+ 779 8
= 781 782
all 783
spec 23 61 176
spec 784 697 785
spec 778 745 786
subst 753 755 733 775 787
* 5 353
* 377 353
+ 789 790
* 17 741
* 690 741
+ 792 793
= 794 1
+ 744 790
+ 748 793
= 797 776
= 793 1
* 377 1
+ 800 684
* 690 5
+ 802 691
= 803 1
+ 729 684
+ 749 691
= 806 760
* 690 1
* 1 690
= 808 809
spec 63 377 176
spec 810 93 811
refl 805
law 813
subst 807 684 730 812 814
+ 1 691
= 803 816
spec 810 1 811
refl 801
law 819
subst 817 800 729 818 820
subst 804 805 745 815 821
* 690 8
+ 802 808
= 823 824
v n7
* 826 8
* 826 5
* 826 1
+ 828 829
= 827 830
all 831
spec 71 377 176
spec 832 1 833
spec 825 93 834
subst 799 801 745 822 835
refl 796
law 837
subst 798 790 745 836 838
+ 1 793
= 794 840
= 792 1
+ 56 697
+ 66 703
+ 1 703
= 844 845
* 1 17
= 67 847
spec 63 5 176
spec 848 1 849
refl 843
law 851
subst 846 56 61 850 852
* 93 8
* 93 1
+ 116 855
= 854 856
all 857
spec 71 5 176
spec 858 1 859
spec 69 93 860
subst 842 843 744 853 861
refl 791
law 863
subst 841 789 744 862 864
subst 795 796 746 839 865
* 740 1
+ 67 808
= 867 868
* 338 1
+ 855 56
= 870 871
all 872
spec 77 5 176
spec 873 377 874
spec 869 353 875
subst 743 791 746 866 876
subst 743 746 733 788 877
* 738 94
* 740 364
= 880 867
refl 879
law 882
subst 881 94 353 370 883
* 1 364
= 735 885
+ 690 1
+ 1 690
= 887 888
spec 15 377 176
spec 889 5 890
refl 734
law 892
subst 886 708 738 891 893
subst 737 879 739 884 894
subst 737 739 733 878 895
subst 736 734 733 896 893
+ 729 697
+ 61 898
+ 730 899
+ 749 703
+ 747 901
+ 750 902
= 903 1
+ 730 898
+ 61 905
+ 750 901
+ 747 907
= 908 758
= 907 1
+ 730 697
+ 729 911
+ 750 703
+ 749 913
= 914 760
+ 750 1
+ 1 750
= 916 917
spec 15 730 176
spec 918 697 919
refl 912
law 921
subst 915 911 731 920 922
+ 750 760
+ 749 916
= 924 925
* 377 826
+ 927 8
+ 927 1
+ 5 929
= 928 930
all 931
spec 34 730 176
spec 932 729 933
spec 926 697 934
subst 910 912 732 923 935
refl 906
law 937
subst 909 905 732 936 938
+ 750 758
+ 747 916
= 940 941
spec 932 61 933
spec 942 898 943
subst 904 906 733 939 944
* 708 1
+ 697 946
+ 730 947
+ 750 719
= 949 916
= 719 1
+ 61 729
+ 697 952
+ 747 749
+ 703 954
= 955 1
+ 697 729
+ 61 957
+ 703 749
+ 747 959
= 960 758
= 762 845
spec 15 697 176
spec 962 729 963
refl 958
law 965
subst 961 957 898 964 966
+ 703 758
= 968 777
spec 769 61 770
spec 969 729 970
subst 956 958 899 967 971
= 719 762
= 718 1
* 738 1
* 740 5
= 976 1
+ 56 800
+ 66 802
= 979 1
+ 61 800
+ 747 802
= 982 758
refl 981
law 984
subst 983 800 729 818 985
+ 1 802
= 979 987
refl 978
law 989
subst 988 56 61 850 990
subst 980 981 952 986 991
spec 869 1 875
subst 977 978 952 992 993
= 718 61
refl 946
law 996
subst 995 708 738 891 997
subst 974 975 952 994 998
refl 947
law 1000
subst 973 946 952 999 1001
subst 951 953 899 972 1002
refl 948
law 1004
subst 950 947 899 1003 1005
+ 1 719
= 720 1007
+ 684 947
refl 1009
law 1010
subst 1008 684 730 812 1011
subst 728 948 900 1006 1012
subst 728 900 733 945 1013
subst 728 733 734 897 1014
subst 722 94 17 727 1015
subst 707 708 108 717 1016
mp 701 702 1017
intro 1018
mp 696 176 1019
intro 1020
gen 1021
mp 97 176 1022
intro 1023
dne 1024
mp 689 176 1025
intro 1026
gen 1027
mp 112 176 1028
intro 1029
dne 1030
intro 1031
intro 1032
gen 1033
gen 1034
gen 1035
gen 1036
mp 126 683 1037
intro 1038
= 109 17
imp 1040 80
all 1041
imp 1042 80
= 379 93
imp 1044 80
all 1045
imp 1046 80
+ 108 8
= 1048 17
spec 1045 8 176
+ 377 18
= 1051 1
= 1051 13
= 1 108
+ 377 17
= 1 1055
refl 364
law 1057
subst 1056 364 93 176 1058
refl 93
law 1060
subst 1054 93 364 1059 1061
+ 1 741
+ 364 1
+ 1055 5
= 1 1065
= 1065 1
+ 741 1
+ 17 377
+ 1069 5
= 1070 1
+ 5 367
spec 660 1 661
spec 32 108 1073
+ 5 109
+ 17 708
= 1076 25
+ 1 377
= 379 1078
spec 15 108 176
spec 1079 1 1080
refl 1075
law 1082
subst 1077 109 367 1081 1083
+ 1069 1
+ 17 379
= 1085 1086
+ 338 1
= 1088 657
all 1089
spec 23 5 176
spec 1090 108 1091
spec 1087 1 1092
subst 1071 1075 1072 1084 1093
subst 1071 1072 1063 1074 1094
= 1065 13
spec 1079 5 1080
refl 1064
law 1098
subst 1096 364 741 1097 1099
subst 1067 1068 1063 1095 1100
subst 1066 1064 1063 1101 1099
+ 108 13
+ 5 17
+ 377 1104
= 1105 1
+ 1 364
+ 5 1055
= 1108 8
refl 1107
law 1110
subst 1109 364 741 1097 1111
+ 690 8
+ 5 887
= 1113 1114
all 1115
spec 34 108 176
spec 1116 1 1117
spec 381 5 1118
subst 1106 1107 1063 1112 1119
= 1051 379
refl 1048
law 1122
subst 1121 8 13 619 1123
subst 1052 1103 1063 1120 1124
subst 1052 1063 1064 1102 1125
subst 1053 364 93 1062 1126
subst 1052 94 17 727 1127
mp 1049 1050 1128
intro 1129
mp 1047 176 1130
intro 1131
gen 1132
mp 97 176 1133
intro 1134
dne 1135
mp 1043 176 1136
intro 1137
gen 1138
mp 97 176 1139
intro 1140
dne 1141
intro 1142
intro 1143
gen 1144
gen 1145
gen 1146
mp 107 1039 1147
intro 1148
= 397 1
spec 87 0 176
= 479 1
subst 1152 5 1 176 605
mp 1150 1151 1153
intro 1154
intro 1155
gen 1156
gen 1157
mp 92 1149 1158
intro 1159
spec 81 1 176
spec 3 1 176
mp 3 1161 1162
intro 1163
gen 1164
mp 84 1160 1165
intro 1166
+ 93 17
* 1168 5
= 1169 1
* 1 18
* 5 1168
= 1172 1
+ 847 61
+ 697 747
= 1175 1
+ 67 61
+ 116 747
+ 116 1
= 1178 1179
spec 63 1 176
spec 62 5 1181
refl 1177
law 1183
subst 1180 61 56 1182 1184
+ 1 747
= 1175 1186
spec 62 17 1181
refl 1174
law 1189
subst 1187 847 67 1188 1190
subst 1176 1177 74 1185 1191
* 5 94
+ 697 56
= 1193 1194
spec 71 1 176
spec 70 17 1196
spec 1195 5 1197
subst 1173 1174 74 1192 1198
* 1168 1
* 1 1168
= 1200 1201
spec 63 18 176
spec 1202 1 1203
subst 1170 1171 74 1199 1204
gen 1205
gen 1206
gen 1207
mp 78 1167 1208
intro 1209
* 17 585
* 17 145
+ 66 1212
= 1211 1213
imp 69 1214
all 1215
* 5 395
+ 56 229
= 1217 1218
ind 69
* 17 397
= 1221 1
+ 56 0
+ 66 0
+ 66 1
= 1224 1225
* 17 0
= 1 1227
refl 229
law 1229
subst 1228 229 0 231 1230
refl 1223
law 1232
subst 1226 0 229 1231 1233
= 1 1224
add0 56
law 1236
subst 1235 1223 56 1237 1233
subst 211 1223 1218 1234 1238
= 1221 67
refl 1217
law 1241
subst 1240 395 1 401 1242
subst 1222 56 1218 1239 1243
mp 1219 1220 1244
* 93 599
= 1246 1
* 17 9
s 18
* 93 1249
= 1250 1
+ 65 17
* 93 18
+ 1253 93
= 1254 1
+ 68 17
* 93 17
+ 1257 116
+ 1258 93
= 1259 1
+ 67 17
+ 66 1261
+ 116 93
+ 1257 1263
+ 1257 1
= 1264 1265
* 93 6
= 1 1267
mulS 17 1
law 1269
refl 1212
law 1271
subst 1268 1212 1261 1270 1272
refl 1262
law 1274
subst 1266 1261 1212 1273 1275
+ 1258 1
+ 1257 1179
= 1277 1278
* 108 93
+ 1280 5
+ 1281 1
+ 1280 8
= 1282 1283
all 1284
spec 23 66 176
spec 1285 67 1286
spec 1279 17 1287
subst 1260 1262 1213 1276 1288
= 1254 353
refl 1252
law 1291
subst 1290 65 68 176 1292
subst 1255 1256 1213 1289 1293
mulS 17 8
law 1295
subst 1251 1252 1213 1294 1296
= 1246 855
addS 5 1
law 1299
refl 1211
law 1301
subst 1298 585 9 1300 1302
subst 1247 1248 1213 1297 1303
intro 1304
gen 1305
mp 1216 1245 1306
gen 1307
gen 1308
mp 72 1210 1309
intro 1310
* 5 145
* 145 5
= 1312 1313
imp 62 1314
all 1315
* 1 0
= 1317 48
ind 62
= 229 1
* 0 5
= 1 1321
spec 49 1 176
refl 48
law 1324
subst 1322 48 0 1323 1325
mul0 1
law 1327
subst 1320 0 48 1326 1328
mp 1318 1319 1329
* 17 6
= 1331 1
+ 56 5
+ 66 17
= 1334 1
+ 61 5
* 6 17
= 1 1337
spec 59 1 176
spec 58 5 1339
refl 1313
law 1341
subst 1338 1313 1336 1340 1342
= 1334 42
refl 1333
law 1345
subst 1344 56 61 176 1346
subst 1335 1336 1313 1343 1347
mulS 5 1
law 1349
subst 1332 1333 1313 1348 1350
intro 1351
gen 1352
mp 1316 1330 1353
gen 1354
mp 64 1311 1355
intro 1356
* 6 145
+ 1312 145
= 1358 1359
imp 58 1360
all 1361
* 145 0
+ 1317 0
= 1363 1364
ind 58
* 6 0
= 1367 1
+ 229 0
= 1 1369
add0 1317
law 1371
refl 1364
law 1373
subst 1370 1364 1317 1372 1374
= 1 229
refl 1317
law 1377
subst 1376 1317 0 1328 1378
subst 178 1317 1364 1375 1379
mul0 145
law 1381
subst 1368 0 1364 1380 1382
mp 1365 1366 1383
* 133 6
= 1385 1
+ 55 6
* 133 5
+ 1388 133
= 1389 1
+ 57 6
+ 66 5
+ 1392 133
= 1393 1
+ 57 5
s 1395
+ 1392 17
s 1397
= 1398 1
+ 1333 1
s 1400
+ 1334 5
s 1402
= 1403 1
+ 1333 145
+ 1334 6
= 1406 587
= 1 1331
refl 1312
law 1409
subst 1408 1312 1333 1350 1410
refl 1405
law 1412
subst 1407 1333 1312 1411 1413
= 1 1406
addS 1333 1
law 1416
subst 1415 1405 1401 1417 1413
subst 1404 1405 1359 1414 1418
= 1398 145
+ 1392 1
+ 1225 5
= 1421 1422
+ 1257 5
+ 1424 1
+ 1265 5
= 1425 1426
all 1427
spec 29 56 176
spec 1428 1 1429
spec 1423 5 1430
refl 1396
law 1432
subst 1420 1395 1400 1431 1433
subst 1399 1401 1359 1419 1434
addS 57 5
law 1436
subst 1394 1396 1359 1435 1437
= 1389 591
refl 1387
law 1440
subst 1439 55 57 176 1441
subst 1390 1391 1359 1438 1442
mulS 6 1
law 1444
subst 1386 1387 1359 1443 1445
intro 1446
gen 1447
mp 1362 1384 1448
gen 1449
mp 60 1357 1450
intro 1451
* 51 145
= 1453 145
imp 53 1454
all 1455
* 51 0
= 1457 0
ind 53
mul0 51
law 1460
mp 1458 1459 1461
* 51 6
= 1463 1
+ 52 51
* 51 5
+ 1466 51
= 1467 1
+ 52 0
s 1469
+ 1466 0
s 1471
= 1472 1
s 52
s 1466
= 1475 145
refl 1474
law 1477
subst 1476 52 1 176 1478
= 1472 145
add0 52
law 1481
refl 1470
law 1483
subst 1480 1469 52 1482 1484
subst 1473 1474 145 1479 1485
addS 52 0
law 1487
subst 1468 1470 145 1486 1488
mulS 51 1
law 1490
subst 1464 1465 145 1489 1491
intro 1492
gen 1493
mp 1456 1462 1494
mp 54 1452 1495
intro 1496
* 0 145
= 1498 0
imp 49 1499
all 1500
* 0 0
= 1502 0
ind 49
mul0 0
law 1505
mp 1503 1504 1506
* 0 6
= 1508 1
+ 48 0
+ 1321 0
= 1511 1
add0 48
law 1513
subst 1512 48 0 176 1514
mulS 0 1
law 1516
subst 1509 1510 0 1515 1517
intro 1518
gen 1519
mp 1501 1507 1520
mp 50 1497 1521
intro 1522
= 94 25
= 93 17
imp 1524 1525
= 109 8
= 108 5
imp 1527 1528
all 1529
spec 40 17 176
spec 1530 5 1531
spec 1526 1 1532
= 338 1
+ 5 93
= 1535 1
spec 14 5 390
subst 1536 13 8 1537 176
= 94 353
spec 15 17 176
spec 1539 1 1540
subst 1534 42 8 1538 1541
mp 36 1533 1542
intro 1543
gen 1544
gen 1545
gen 1546
mp 47 1523 1547
intro 1548
+ 17 145
= 1550 585
imp 1551 37
imp 38 1552
all 1553
= 397 395
imp 1555 85
ind 38
= 17 1
subst 1152 395 1 401 176
subst 1558 397 1 1559 608
intro 1560
mp 1556 1557 1561
s 25
= 1563 9
inj 25 8
law 1565
s 338
= 1567 1
+ 93 6
= 1569 1
subst 1570 585 9 1300 176
= 1 1569
addS 17 1
law 1573
refl 1550
law 1575
subst 1572 1550 1563 1574 1576
subst 1568 1550 9 1571 1577
mp 1564 1566 1578
mp 36 176 1579
intro 1580
intro 1581
gen 1582
mp 1554 1562 1583
gen 1584
gen 1585
mp 41 1549 1586
intro 1587
+ 93 18
= 1589 1
+ 1168 5
= 1591 1
+ 1104 1
+ 17 93
+ 1594 1
+ 17 94
= 1595 1596
spec 1090 17 1091
spec 1597 1 1598
= 1591 13
spec 1539 5 1540
refl 19
law 1602
subst 1600 18 1104 1601 1603
subst 1592 1593 31 1599 1604
= 1 1591
+ 1168 1
+ 93 25
= 1607 1608
= 1064 1048
all 1610
spec 23 17 176
spec 1611 5 1612
spec 1609 1 1613
subst 1606 19 20 1614 1603
subst 1590 19 31 1605 1615
gen 1616
gen 1617
gen 1618
mp 35 1588 1619
intro 1620
+ 17 13
+ 338 17
= 1 1623
spec 1611 1 1612
spec 1089 5 1625
refl 26
law 1627
subst 1624 26 1622 1626 1628
= 1589 94
refl 20
law 1631
subst 1630 8 13 619 1632
subst 1590 1622 26 1629 1633
subst 1592 20 26 1634 1614
gen 1635
gen 1636
gen 1637
mp 30 1621 1638
intro 1639
+ 18 145
+ 17 585
= 1641 1642
imp 21 1643
all 1644
+ 8 0
+ 5 395
= 1646 1647
ind 21
+ 18 0
= 1650 1
= 18 25
= 1 397
refl 395
law 1654
subst 1653 395 1 401 1655
refl 8
law 1657
subst 1652 1 395 1656 1658
add0 8
law 1660
subst 1651 8 1647 1659 1661
mp 1648 1649 1662
+ 1168 6
= 1664 1
s 19
s 1591
= 1667 1
s 20
s 1589
= 1670 1
+ 17 9
+ 93 1249
= 1673 94
= 1 599
subst 1675 585 9 1300 667
refl 1672
law 1677
subst 1674 9 585 1676 1678
= 1 1673
addS 17 8
law 1681
subst 1680 1672 1669 1682 1678
subst 1671 1672 1642 1679 1683
= 1667 145
refl 1666
law 1686
subst 1685 19 20 176 1687
subst 1668 1669 1642 1684 1688
addS 18 1
law 1690
subst 1665 1666 1642 1689 1691
intro 1692
gen 1693
mp 1645 1663 1694
gen 1695
gen 1696
mp 24 1640 1697
intro 1698
+ 145 5
= 585 1700
imp 14 1701
all 1702
= 395 2
ind 14
+ 0 5
= 1 1706
refl 2
law 1708
subst 1707 2 1 1162 1709
subst 1150 1 2 1710 401
mp 1704 1705 1711
= 1249 1
s 13
+ 6 17
= 1 1715
spec 11 1 176
spec 10 5 1717
refl 1700
law 1719
subst 1716 1700 1714 1718 1720
= 1249 145
refl 9
law 1723
subst 1722 8 13 176 1724
subst 1713 1714 1700 1721 1725
subst 600 9 1700 1726 1300
intro 1727
gen 1728
mp 1703 1712 1729
gen 1730
mp 16 1699 1731
intro 1732
+ 6 145
s 585
= 1734 1735
imp 10 1736
all 1737
+ 145 0
= 1739 396
ind 10
+ 6 0
= 1742 1
subst 509 1 395 1656 532
add0 145
law 1745
subst 1743 145 396 1744 1746
mp 1740 1741 1747
+ 133 6
= 1749 1
s 7
s 601
= 1752 1
s 9
s 1249
= 1755 145
refl 1754
law 1757
subst 1756 9 585 1676 1758
= 1752 145
refl 1751
law 1761
subst 1760 7 9 176 1762
subst 1753 1754 1735 1759 1763
addS 6 1
law 1765
subst 1750 1751 1735 1764 1766
intro 1767
gen 1768
mp 1738 1748 1769
gen 1770
mp 12 1733 1771
intro 1772
+ 0 145
= 1774 145
imp 3 1775
all 1776
+ 0 0
= 1778 0
ind 3
add0 0
law 1781
mp 1779 1780 1782
+ 0 6
= 1784 1
s 2
s 1706
= 1787 145
refl 1786
law 1789
subst 1788 2 1 176 1790
addS 0 1
law 1792
subst 1785 1786 145 1791 1793
intro 1794
gen 1795
mp 1777 1783 1796
mp 4 1773 1797"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 2
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 2 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → (((n1 * n2) = n0) → ((((n0 = 0) → (n2 = 0)) → (((n2 = 0) → (n0 = 0)) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (((n1 * n2) = n0) → (((n0 = 0) → (n2 = 0)) ∧ ((n2 = 0) → (n0 = 0)))))))) :=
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
