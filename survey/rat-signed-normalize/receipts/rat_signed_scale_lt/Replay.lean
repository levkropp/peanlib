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
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
v n1
* 10 11
v n4
= 12 13
* 10 2
= 15 4
s 10
+ 17 2
= 18 11
imp 19 6
all 20
imp 21 6
v n5
s 23
+ 24 2
= 25 13
imp 26 6
all 27
imp 28 6
imp 22 29
imp 29 22
imp 31 6
imp 30 32
imp 33 6
imp 16 34
imp 14 35
imp 9 36
all 37
all 38
all 39
all 40
all 41"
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
= 8 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 2 5
imp 85 80
all 86
imp 87 80
all 88
= 5 1
= 25 5
imp 91 80
all 92
imp 93 80
imp 90 94
all 95
all 96
v n3
+ 98 1
= 99 17
imp 100 80
all 101
imp 102 80
= 99 5
imp 104 80
all 105
imp 106 80
imp 94 107
imp 103 108
all 109
all 110
all 111
v n4
+ 113 1
= 114 98
imp 115 80
all 116
imp 117 80
+ 113 17
+ 119 1
+ 98 5
= 120 121
imp 122 80
all 123
imp 124 80
imp 94 125
imp 118 126
all 127
all 128
all 129
all 130
* 113 17
+ 132 1
* 98 5
= 133 134
imp 135 80
all 136
imp 137 80
imp 94 138
imp 118 139
all 140
all 141
all 142
all 143
s 17
+ 145 1
= 146 6
imp 147 80
all 148
imp 149 80
imp 94 150
all 151
all 152
= 7 5
imp 154 80
all 155
imp 156 80
imp 157 80
all 158
= 1 0
imp 160 80
s 1
= 5 162
imp 163 80
all 164
imp 165 80
imp 161 166
all 167
imp 94 80
= 8 17
imp 170 80
all 171
imp 172 80
imp 169 173
all 174
all 175
imp 90 80
= 146 5
imp 178 80
all 179
imp 180 80
imp 177 181
imp 94 182
all 183
all 184
s 113
+ 186 1
= 187 98
imp 188 80
all 189
imp 190 80
+ 51 1
= 192 17
imp 193 80
all 194
imp 195 80
s 132
+ 197 1
= 198 134
imp 199 80
all 200
imp 201 80
imp 94 202
imp 196 203
imp 191 204
all 205
all 206
all 207
all 208
= 7 17
imp 210 80
all 211
imp 212 80
imp 169 213
all 214
all 215
s 134
+ 217 1
= 218 66
imp 219 80
all 220
imp 221 80
s 98
+ 223 1
= 224 17
imp 225 80
all 226
imp 227 80
imp 222 228
all 229
all 230
all 231
v n5
s 233
+ 234 1
= 235 113
imp 236 80
all 237
imp 238 80
imp 239 181
imp 181 239
hyp
v n6
s 243
+ 244 1
= 245 5
imp 246 80
all 247
imp 248 80
* 1 17
* 5 98
= 251 1
= 1 134
* 98 1
* 1 98
= 254 255
spec 63 17 242
spec 256 1 257
refl 67
law 259
subst 253 67 250 258 260
subst 252 67 98 242 261
* 17 113
= 7 263
imp 264 80
all 265
imp 266 80
* 5 17
* 17 98
= 269 1
* 98 17
= 1 271
spec 256 5 257
refl 66
law 274
subst 272 66 268 273 275
subst 270 66 113 242 276
= 99 98
imp 278 80
all 279
imp 280 80
= 192 98
imp 282 80
all 283
imp 284 80
= 192 113
imp 286 80
all 287
imp 288 80
= 114 5
imp 290 80
all 291
imp 292 80
* 98 113
s 294
+ 295 1
= 296 66
imp 297 80
all 298
imp 299 80
imp 293 300
imp 289 301
imp 228 302
= 235 98
imp 304 80
all 305
imp 306 80
* 233 17
s 308
+ 309 1
= 310 134
imp 311 80
all 312
imp 313 80
imp 94 314
imp 196 315
imp 307 316
all 317
all 318
spec 208 5 242
spec 319 1 320
spec 206 17 321
spec 303 17 322
mp 181 323 242
mp 285 324 242
spec 83 17 242
mp 281 325 326
subst 267 268 113 277 327
subst 249 250 98 262 328
intro 329
mp 241 242 330
s 269
+ 332 1
= 333 251
imp 334 80
all 335
imp 336 80
* 113 5
s 338
+ 339 1
= 340 66
imp 341 80
all 342
imp 343 80
= 187 17
imp 345 80
all 346
imp 347 80
imp 344 348
all 349
spec 231 5 242
spec 350 1 351
spec 229 17 352
= 296 5
imp 354 80
all 355
imp 356 80
= 1 251
refl 250
law 359
subst 358 250 98 262 360
= 7 233
imp 362 80
all 363
imp 364 80
= 1 269
refl 268
law 367
subst 366 268 113 277 368
subst 365 113 268 369 242
subst 357 98 250 361 370
mp 337 353 371
intro 372
mp 240 331 373
intro 374
intro 375
intro 376
intro 377
gen 378
gen 379
gen 380
gen 381
gen 382
intro 383
= 25 98
imp 385 80
all 386
imp 387 80
imp 388 80
imp 107 80
= 7 98
imp 391 80
all 392
imp 393 80
imp 390 394
spec 215 5 242
spec 395 17 396
= 218 134
imp 398 80
all 399
imp 400 80
spec 158 67 242
+ 66 1
= 403 134
imp 404 80
all 405
imp 406 80
= 198 271
imp 408 80
all 409
imp 410 80
+ 271 1
= 412 5
imp 413 80
all 414
imp 415 80
= 198 5
imp 417 80
all 418
imp 419 80
imp 416 420
imp 411 421
* 233 98
s 423
+ 424 1
= 425 17
imp 426 80
all 427
imp 428 80
= 425 5
imp 430 80
all 431
imp 432 80
imp 94 433
imp 429 434
all 435
s 67
spec 111 437 242
spec 436 56 438
spec 422 67 439
mp 222 440 242
= 99 113
imp 442 80
all 443
imp 444 80
= 412 338
imp 446 80
all 447
imp 448 80
imp 94 449
imp 445 450
= 114 233
imp 452 80
all 453
imp 454 80
* 233 5
= 133 456
imp 457 80
all 458
imp 459 80
imp 94 460
imp 455 461
all 462
+ 233 1
= 464 98
imp 465 80
all 466
imp 467 80
+ 308 1
= 469 134
imp 470 80
all 471
imp 472 80
imp 94 473
imp 468 474
all 475
all 476
spec 143 5 242
spec 477 17 478
spec 463 1 479
spec 451 1 480
mp 388 481 242
spec 83 1 242
mp 83 482 483
mp 407 441 484
mp 401 402 485
intro 486
mp 389 397 487
intro 488
gen 489
gen 490
gen 491
mp 232 384 492
intro 493
= 1 5
imp 495 80
spec 184 1 242
spec 183 5 497
= 8 98
imp 499 80
all 500
imp 501 80
imp 390 502
spec 175 5 242
spec 503 1 504
mp 169 505 242
mp 173 498 506
= 17 1
imp 508 107
spec 96 5 242
spec 509 1 510
refl 1
law 512
subst 495 1 5 242 513
mp 90 511 514
mp 94 242 515
intro 516
mp 496 507 517
intro 518
gen 519
gen 520
mp 216 494 521
intro 522
* 186 17
+ 524 1
= 525 134
imp 526 80
all 527
imp 528 80
= 198 524
imp 530 80
all 531
imp 532 80
* 234 98
= 425 534
imp 535 80
all 536
imp 537 80
+ 534 1
= 539 5
imp 540 80
all 541
imp 542 80
imp 543 433
imp 538 544
* 243 113
s 546
+ 547 1
= 548 17
imp 549 80
all 550
imp 551 80
= 548 5
imp 553 80
all 554
imp 555 80
imp 94 556
imp 552 557
all 558
* 223 5
spec 111 217 242
spec 559 560 561
spec 545 67 562
+ 132 51
+ 564 1
= 565 524
imp 566 80
all 567
imp 568 80
= 198 564
imp 570 80
all 571
imp 572 80
+ 423 51
= 425 574
imp 575 80
all 576
imp 577 80
+ 574 1
= 579 5
imp 580 80
all 581
imp 582 80
imp 583 433
imp 578 584
+ 134 51
spec 559 586 561
spec 585 560 587
= 217 586
= 197 1
imp 590 433
spec 96 217 242
spec 591 586 592
+ 51 251
= 1 564
= 564 1
+ 251 51
+ 263 1
+ 1 263
= 598 599
spec 15 251 242
spec 600 51 601
+ 1 51
= 564 603
* 113 1
* 1 113
= 605 606
spec 63 98 242
spec 607 5 608
refl 586
law 610
subst 604 134 251 609 611
subst 596 597 594 602 612
subst 595 586 594 613 611
s 251
+ 263 51
= 1 616
= 616 1
+ 251 0
s 619
+ 263 0
s 621
= 622 162
add0 251
law 624
refl 620
law 626
subst 623 619 251 625 627
addS 251 0
law 629
subst 618 620 615 628 630
refl 597
law 632
subst 617 597 615 631 633
= 197 162
refl 217
law 636
subst 635 134 251 609 637
subst 590 615 597 634 638
subst 590 597 594 602 639
subst 590 594 586 614 640
mp 589 593 641
mp 573 588 642
+ 132 17
+ 644 1
= 645 524
imp 646 80
all 647
imp 648 80
= 565 644
imp 650 80
all 651
imp 652 80
+ 423 98
= 579 654
imp 655 80
all 656
imp 657 80
+ 654 1
= 659 5
imp 660 80
all 661
imp 662 80
imp 663 583
imp 658 664
+ 546 51
+ 666 1
= 667 17
imp 668 80
all 669
imp 670 80
= 667 5
imp 672 80
all 673
imp 674 80
imp 94 675
imp 671 676
all 677
+ 134 5
spec 111 586 242
spec 678 679 680
spec 665 560 681
= 133 132
imp 683 80
all 684
imp 685 80
+ 423 1
= 687 423
imp 688 80
all 689
imp 690 80
= 192 5
imp 692 80
all 693
imp 694 80
+ 423 5
= 579 696
imp 697 80
all 698
imp 699 80
imp 695 700
imp 691 701
+ 546 1
= 703 546
imp 704 80
all 705
imp 706 80
+ 546 17
+ 708 1
+ 546 5
= 709 710
imp 711 80
all 712
imp 713 80
imp 94 714
imp 707 715
all 716
v n7
* 718 233
+ 719 1
= 720 98
imp 721 80
all 722
imp 723 80
+ 719 17
+ 725 1
= 726 121
imp 727 80
all 728
imp 729 80
imp 94 730
imp 724 731
all 732
all 733
spec 130 134 242
spec 734 134 735
spec 717 51 736
spec 702 5 737
spec 83 134 242
mp 686 738 739
mp 196 740 242
mp 653 682 741
= 679 560
= 644 1
imp 744 663
spec 96 679 242
spec 745 560 746
+ 5 251
= 1 524
= 524 1
+ 51 98
* 751 5
+ 51 113
* 753 17
= 754 1
* 51 5
+ 756 134
* 51 17
+ 758 132
= 759 1
+ 5 134
+ 17 132
= 762 25
refl 761
law 764
subst 763 134 251 609 765
+ 1 132
= 759 767
spec 53 5 242
refl 757
law 770
subst 768 756 5 769 771
subst 760 761 748 766 772
* 753 1
+ 52 605
= 774 775
+ 51 5
* 777 1
+ 52 56
= 778 779
all 780
spec 77 51 242
spec 781 98 782
spec 776 5 783
subst 755 757 748 773 784
= 524 250
= 186 1
+ 98 51
+ 1 113
= 114 789
spec 15 98 242
spec 790 51 791
+ 113 51
= 1 793
= 793 1
+ 98 0
s 796
+ 113 0
s 798
= 799 162
add0 98
law 801
refl 797
law 803
subst 800 796 98 802 804
addS 98 0
law 806
subst 795 797 223 805 807
refl 788
law 809
subst 794 788 223 808 810
subst 787 788 751 792 811
refl 560
law 813
subst 786 223 751 812 814
subst 750 752 748 785 815
subst 749 560 748 816 814
+ 251 5
spec 600 5 601
= 644 42
refl 679
law 821
subst 820 134 251 609 822
subst 744 818 748 819 823
subst 744 748 560 817 824
mp 743 747 825
mp 649 742 826
mp 569 643 827
mp 533 563 828
= 539 338
imp 830 80
all 831
imp 832 80
imp 107 833
imp 239 834
= 245 233
imp 836 80
all 837
imp 838 80
* 244 17
+ 840 1
= 841 456
imp 842 80
all 843
imp 844 80
imp 94 845
imp 839 846
all 847
s 718
+ 849 1
= 850 98
imp 851 80
all 852
imp 853 80
* 849 17
+ 855 1
= 856 134
imp 857 80
all 858
imp 859 80
imp 94 860
imp 854 861
all 862
all 863
spec 143 223 242
spec 864 17 865
spec 848 5 866
spec 835 1 867
mp 191 868 242
mp 94 869 242
mp 529 829 870
intro 871
intro 872
intro 873
gen 874
gen 875
gen 876
gen 877
mp 209 523 878
intro 879
spec 167 1 242
mp 161 881 242
spec 189 1 242
+ 186 5
= 884 1
= 1 98
= 1 119
refl 121
law 888
subst 887 121 17 242 889
refl 17
law 891
subst 886 17 121 890 892
= 884 114
= 1 17
refl 5
law 896
subst 895 5 162 242 897
+ 1 98
+ 51 899
+ 98 162
+ 113 6
= 1 902
= 902 1
+ 98 192
+ 113 777
= 906 1
+ 51 99
+ 113 5
+ 51 909
= 910 192
spec 790 1 791
refl 908
law 913
subst 911 99 899 912 914
+ 113 192
+ 51 114
= 916 917
+ 233 8
+ 5 464
= 919 920
all 921
spec 34 98 242
spec 922 51 923
spec 918 1 924
subst 907 908 900 915 925
= 902 114
= 6 1
spec 15 1 242
spec 14 51 929
+ 5 51
= 1 931
= 931 1
+ 1 0
s 934
+ 5 0
s 936
= 937 162
add0 1
law 939
refl 935
law 941
subst 938 934 1 940 942
addS 1 0
law 944
subst 933 935 162 943 945
refl 603
law 947
subst 932 603 162 946 948
subst 928 603 192 930 949
refl 901
law 951
subst 927 162 192 950 952
subst 904 905 900 926 953
subst 903 901 900 954 952
+ 751 1
+ 753 5
= 957 1
+ 753 1
= 959 917
+ 777 1
+ 51 8
= 961 962
all 963
spec 23 51 242
spec 964 98 965
spec 960 1 966
subst 958 908 900 915 967
= 884 13
refl 224
law 970
subst 969 223 751 812 971
subst 885 956 900 968 972
subst 885 900 901 955 973
subst 894 162 5 898 974
subst 885 121 17 893 975
mp 225 883 976
intro 977
mp 191 242 978
intro 979
gen 980
mp 165 882 981
intro 982
dne 983
mp 228 242 984
intro 985
= 98 1
= 98 99
subst 495 1 0 242 513
= 1 796
+ 17 0
add0 17
law 992
refl 991
law 994
subst 990 991 17 993 995
subst 988 0 1 989 996
subst 987 25 5 242 997
mp 37 242 998
intro 999
dne 1000
mp 228 242 1001
intro 1002
mp 161 986 1003
intro 1004
dne 1005
mp 228 242 1006
intro 1007
gen 1008
mp 93 242 1009
intro 1010
dne 1011
intro 1012
intro 1013
gen 1014
gen 1015
mp 185 880 1016
intro 1017
imp 181 80
= 8 145
imp 1020 80
all 1021
imp 1022 80
imp 1019 1023
all 1024
imp 175 1025
all 1026
imp 88 80
= 8 0
imp 1029 80
all 1030
imp 1031 80
imp 1028 1032
all 1033
ind 175
spec 88 1 242
mp 88 242 1036
intro 1037
dne 1038
intro 1039
gen 1040
mp 1034 1035 1041
= 25 223
imp 1043 80
all 1044
imp 1045 80
= 8 186
imp 1047 80
all 1048
imp 1049 80
spec 152 1 242
spec 151 17 1051
imp 293 80
= 8 113
imp 1054 80
all 1055
imp 1056 80
imp 1053 1057
spec 1058 1 242
= 187 5
imp 1060 80
all 1061
imp 1062 80
= 187 6
imp 1064 80
all 1065
imp 1066 80
imp 293 1067
spec 152 17 242
spec 1068 1 1069
mp 107 1070 242
subst 1063 162 5 898 1071
mp 228 242 1072
intro 1073
mp 390 1059 1074
mp 502 1052 1075
subst 1050 162 5 898 1076
mp 1046 242 1077
intro 1078
gen 1079
mp 165 882 1080
intro 1081
dne 1082
mp 1023 242 1083
intro 1084
= 8 223
imp 1086 80
all 1087
imp 1088 80
spec 88 6 242
subst 1089 0 1 989 1090
mp 1023 242 1091
intro 1092
mp 161 1085 1093
intro 1094
dne 1095
intro 1096
gen 1097
intro 1098
gen 1099
mp 1027 1042 1100
mp 176 1018 1101
intro 1102
= 162 0
imp 1104 80
= 6 162
imp 1106 80
all 1107
imp 1108 80
imp 1105 1109
imp 167 1110
all 1111
= 0 0
imp 1113 80
= 0 162
imp 1115 80
all 1116
imp 1117 80
imp 1114 1118
ind 167
refl 0
law 1121
mp 1113 242 1122
intro 1123
dne 1124
intro 1125
mp 1119 1120 1126
= 162 162
spec 1107 1 242
refl 162
law 1130
mp 1128 1129 1131
intro 1132
intro 1133
intro 1134
gen 1135
mp 1112 1127 1136
mp 168 1103 1137
intro 1138
nz 1
law 1140
+ 5 162
= 1142 936
+ 1 6
= 1144 934
= 6 0
imp 1145 1146
+ 1 145
= 1148 13
= 145 5
imp 1149 1150
all 1151
spec 46 162 242
spec 1152 0 1153
spec 1147 5 1154
+ 17 6
= 1156 1
+ 145 5
= 1158 1
= 1 991
add0 5
law 1161
refl 936
law 1163
subst 1160 936 5 1162 1164
subst 1159 5 936 1165 242
+ 51 13
= 1 1158
+ 51 17
+ 1169 5
= 1170 1
+ 51 18
= 1172 192
= 25 42
spec 15 5 242
spec 1174 1 1175
refl 962
law 1177
subst 1173 8 13 1176 1178
+ 1169 1
+ 51 25
= 1180 1181
spec 964 5 965
spec 1182 1 1183
subst 1171 962 1167 1179 1184
= 1158 13
= 145 1
spec 1174 51 1175
+ 17 51
= 1 1189
= 1189 1
s 991
= 1192 162
refl 937
law 1194
subst 1193 936 5 1162 1195
addS 5 0
law 1197
subst 1191 937 6 1196 1198
refl 931
law 1200
subst 1190 931 6 1199 1201
subst 1187 931 777 1188 1202
refl 7
law 1204
subst 1186 6 777 1203 1205
subst 1159 961 1167 1185 1206
subst 1168 7 1167 1207 1205
+ 5 192
+ 17 777
= 1210 1
+ 17 192
= 1212 1181
+ 98 8
+ 5 99
= 1214 1215
all 1216
spec 34 5 242
spec 1217 51 1218
spec 1213 1 1219
subst 1211 962 1167 1179 1220
= 1156 25
refl 1142
law 1223
subst 1222 162 192 950 1224
subst 1157 1209 1167 1221 1225
subst 1157 1167 7 1208 1226
subst 1157 7 936 1166 1227
mp 1143 1155 1228
mp 1104 1141 1229
mp 80 242 1230
intro 1231
gen 1232
mp 156 242 1233
intro 1234
dne 1235
intro 1236
gen 1237
mp 159 1139 1238
intro 1239
= 224 145
imp 1241 80
all 1242
imp 1243 80
spec 1242 1 242
+ 223 5
= 1246 162
= 1 121
refl 25
law 1249
subst 1248 25 5 242 1250
subst 895 5 25 1251 897
= 1246 1
+ 51 42
s 25
s 121
= 1 1256
= 1256 1
+ 42 51
+ 5 98
+ 1260 51
= 1261 1
+ 1 1169
= 1209 962
spec 34 1 242
spec 33 51 1265
spec 1264 17 1266
+ 1 1189
+ 5 788
= 1269 8
= 99 899
spec 15 17 242
spec 1271 51 1272
refl 1268
law 1274
subst 1270 1189 1169 1273 1275
+ 1260 1
= 1277 1215
spec 23 1 242
spec 22 17 1279
spec 1278 51 1280
subst 1262 1268 1263 1276 1281
subst 1262 1263 1254 1267 1282
s 42
= 1 1261
+ 42 0
s 1286
+ 1260 0
s 1288
= 1289 162
add0 42
law 1291
refl 1287
law 1293
subst 1290 1286 42 1292 1294
addS 42 0
law 1296
subst 1262 1287 1284 1295 1297
refl 1259
law 1299
subst 1285 1259 1284 1298 1300
= 1256 162
spec 1271 1 1272
refl 1255
law 1304
subst 1302 25 42 1303 1305
subst 1258 1284 1259 1301 1306
subst 1258 1259 1254 1283 1307
subst 1257 1255 1254 1308 1305
+ 751 5
= 1310 1
+ 51 121
= 1312 192
refl 1181
law 1314
subst 1313 25 42 1303 1315
= 956 908
spec 964 17 965
spec 1317 1 1318
subst 1311 1181 1254 1316 1319
= 1246 13
= 223 1
= 1 788
= 788 1
= 797 162
refl 1192
law 1326
subst 1325 991 17 993 1327
addS 17 0
law 1329
subst 1324 1192 145 1328 1330
refl 1189
law 1332
subst 1323 1189 145 1331 1333
subst 1322 1189 1169 1273 1334
refl 146
law 1336
subst 1321 145 1169 1335 1337
subst 1253 1180 1254 1320 1338
subst 1253 1254 1255 1309 1339
subst 1247 25 5 1252 1340
mp 147 1245 1341
intro 1342
mp 1244 242 1343
intro 1344
gen 1345
mp 93 242 1346
intro 1347
dne 1348
intro 1349
gen 1350
gen 1351
mp 153 1240 1352
intro 1353
= 687 132
imp 1355 80
all 1356
imp 1357 80
= 703 423
imp 1359 80
all 1360
imp 1361 80
+ 251 605
+ 423 1363
= 1364 132
spec 1360 1363 242
+ 263 61
+ 546 1367
= 1368 255
+ 233 5
= 1 233
+ 243 17
= 1 1372
refl 1370
law 1374
subst 1373 1370 113 242 1375
refl 113
law 1377
subst 1371 113 1370 1376 1378
* 1372 5
+ 263 1380
+ 546 1381
* 1372 1
= 1382 1383
= 1 909
refl 99
law 1386
subst 1385 99 17 242 1387
subst 886 17 99 1388 892
= 1382 1
* 1 233
* 98 233
+ 251 1392
+ 1391 1393
+ 61 1394
* 1370 99
* 1372 909
= 1 1397
= 1397 1
+ 5 233
* 1400 899
+ 17 243
+ 5 113
* 1402 1403
= 1404 1
+ 61 251
+ 1391 1392
+ 1406 1407
+ 268 263
* 5 243
* 113 243
+ 1410 1411
+ 1409 1412
= 1413 1
+ 251 1407
+ 61 1415
+ 263 1412
+ 268 1417
+ 268 1
= 1418 1419
+ 1410 1
+ 263 1421
+ 1410 598
= 1422 1423
+ 1392 8
+ 1392 1
+ 5 1426
= 1425 1427
all 1428
spec 34 251 242
spec 1429 1391 1430
spec 1424 1392 1431
refl 1416
law 1433
subst 1420 1415 1394 1432 1434
+ 1409 1
+ 268 598
= 1436 1437
+ 269 5
+ 1439 1
+ 269 8
= 1440 1441
all 1442
spec 23 61 242
spec 1443 251 1444
spec 1438 1407 1445
subst 1414 1416 1395 1435 1446
* 5 899
* 233 899
+ 1448 1449
* 17 1403
* 243 1403
+ 1451 1452
= 1453 1
+ 1406 1449
+ 1409 1452
= 1456 1436
= 1452 1
* 233 1
+ 1459 423
* 243 5
+ 1461 546
= 1462 1
+ 1391 423
+ 1410 546
= 1465 1421
* 243 1
* 1 243
= 1467 1468
spec 63 233 242
spec 1469 98 1470
refl 1464
law 1472
subst 1466 423 1392 1471 1473
+ 1 546
= 1462 1475
spec 1469 1 1470
refl 1460
law 1478
subst 1476 1459 1391 1477 1479
subst 1463 1464 1407 1474 1480
* 243 8
+ 1461 1467
= 1482 1483
* 718 8
* 718 5
* 718 1
+ 1486 1487
= 1485 1488
all 1489
spec 71 233 242
spec 1490 1 1491
spec 1484 98 1492
subst 1458 1460 1407 1481 1493
refl 1455
law 1495
subst 1457 1449 1407 1494 1496
+ 1 1452
= 1453 1498
= 1451 1
+ 56 251
+ 66 263
= 1502 599
= 67 250
spec 63 5 242
spec 1504 1 1505
refl 1501
law 1507
subst 1503 56 61 1506 1508
* 98 8
+ 134 254
= 1510 1511
all 1512
spec 71 5 242
spec 1513 1 1514
spec 69 98 1515
subst 1500 1501 1406 1509 1516
refl 1450
law 1518
subst 1499 1448 1406 1517 1519
subst 1454 1455 1408 1497 1520
* 1402 1
+ 67 1467
= 1522 1523
* 121 1
+ 254 56
= 1525 1526
all 1527
spec 77 5 242
spec 1528 233 1529
spec 1524 899 1530
subst 1405 1450 1408 1521 1531
subst 1405 1408 1395 1447 1532
* 1400 99
* 1402 909
= 1535 1522
refl 1534
law 1537
subst 1536 99 899 912 1538
* 1 909
= 1397 1540
+ 243 1
+ 1 243
= 1542 1543
spec 15 233 242
spec 1544 5 1545
refl 1396
law 1547
subst 1541 1370 1400 1546 1548
subst 1399 1534 1401 1539 1549
subst 1399 1401 1395 1533 1550
subst 1398 1396 1395 1551 1548
+ 1391 251
+ 61 1553
+ 1392 1554
+ 1410 263
+ 268 1556
+ 1411 1557
= 1558 1
+ 1392 1553
+ 61 1560
+ 1411 1556
+ 268 1562
= 1563 1419
= 1562 1
+ 1392 251
+ 1391 1566
+ 1411 263
+ 1410 1568
= 1569 1421
+ 1411 1
+ 1 1411
= 1571 1572
spec 15 1392 242
spec 1573 251 1574
refl 1567
law 1576
subst 1570 1566 1393 1575 1577
+ 1411 1421
+ 1410 1571
= 1579 1580
* 233 718
+ 1582 8
+ 1582 1
+ 5 1584
= 1583 1585
all 1586
spec 34 1392 242
spec 1587 1391 1588
spec 1581 251 1589
subst 1565 1567 1394 1578 1590
refl 1561
law 1592
subst 1564 1560 1394 1591 1593
+ 1411 1419
+ 268 1571
= 1595 1596
spec 1587 61 1588
spec 1597 1553 1598
subst 1559 1561 1395 1594 1599
* 1370 1
+ 251 1601
+ 1392 1602
+ 1411 1381
= 1604 1571
= 1381 1
+ 61 1391
+ 251 1607
+ 268 1410
+ 263 1609
= 1610 1
+ 251 1391
+ 61 1612
+ 263 1410
+ 268 1614
= 1615 1419
spec 600 1391 601
refl 1613
law 1618
subst 1616 1612 1553 1617 1619
+ 263 1419
= 1621 1437
spec 1429 61 1430
spec 1622 1391 1623
subst 1611 1613 1554 1620 1624
= 1381 598
= 1380 1
* 1400 1
* 1402 5
= 1629 1
+ 56 1459
+ 66 1461
= 1632 1
+ 61 1459
+ 268 1461
= 1635 1419
refl 1634
law 1637
subst 1636 1459 1391 1477 1638
+ 1 1461
= 1632 1640
refl 1631
law 1642
subst 1641 56 61 1506 1643
subst 1633 1634 1607 1639 1644
spec 1524 1 1530
subst 1630 1631 1607 1645 1646
= 1380 61
refl 1601
law 1649
subst 1648 1370 1400 1546 1650
subst 1627 1628 1607 1647 1651
refl 1602
law 1653
subst 1626 1601 1607 1652 1654
subst 1606 1608 1554 1625 1655
refl 1603
law 1657
subst 1605 1602 1554 1656 1658
+ 1 1381
= 1382 1660
+ 423 1602
refl 1662
law 1663
subst 1661 423 1392 1471 1664
subst 1390 1603 1555 1659 1665
subst 1390 1555 1395 1600 1666
subst 1390 1395 1396 1552 1667
subst 1384 99 17 1389 1668
subst 1369 1370 113 1379 1669
mp 1365 1366 1670
intro 1671
mp 1362 242 1672
intro 1673
gen 1674
mp 102 242 1675
intro 1676
dne 1677
mp 1358 242 1678
intro 1679
gen 1680
mp 117 242 1681
intro 1682
dne 1683
intro 1684
intro 1685
gen 1686
gen 1687
gen 1688
gen 1689
mp 144 1354 1690
intro 1691
+ 233 98
+ 1693 1
= 1694 119
imp 1695 80
all 1696
imp 1697 80
+ 243 113
+ 1699 1
= 1700 1693
imp 1701 80
all 1702
imp 1703 80
+ 1693 8
= 1705 119
spec 1702 8 242
+ 1699 18
= 1708 899
+ 1372 1
= 1708 1710
= 1708 1
+ 98 233
+ 5 1713
+ 1 1714
+ 1370 99
+ 1372 909
= 1 1717
= 1717 1
+ 1400 899
+ 1402 1403
= 1721 1
+ 1 1713
+ 5 1723
spec 1217 1 1218
spec 32 1713 1725
+ 233 899
+ 5 1727
+ 243 1403
+ 17 1729
= 1730 25
= 1729 1
+ 1 1693
+ 5 1699
= 1734 8
spec 1544 98 1545
refl 1733
law 1737
subst 1735 1693 1713 1736 1738
+ 243 8
+ 5 1542
= 1740 1741
+ 718 8
+ 718 1
+ 5 1744
= 1743 1745
all 1746
spec 34 233 242
spec 1747 1 1748
spec 1742 98 1749
subst 1732 1733 1723 1739 1750
refl 1728
law 1752
subst 1731 1727 1723 1751 1753
+ 1402 1
+ 17 1542
= 1755 1756
+ 121 1
= 1758 1214
all 1759
spec 23 5 242
spec 1760 233 1761
spec 1757 899 1762
subst 1722 1728 1724 1754 1763
subst 1722 1724 1715 1726 1764
+ 1400 99
+ 1402 909
= 1767 1755
refl 1766
law 1769
subst 1768 99 899 912 1770
+ 1 909
= 1717 1772
refl 1716
law 1774
subst 1773 1370 1400 1546 1775
subst 1719 1766 1720 1771 1776
subst 1719 1720 1715 1765 1777
subst 1718 1716 1715 1778 1775
+ 1713 13
+ 113 243
+ 5 17
+ 1781 1782
= 1783 1
+ 1 1400
+ 98 1785
+ 5 1402
+ 113 1787
= 1788 1
+ 98 1400
+ 1 1790
+ 113 1402
+ 5 1792
= 1793 8
+ 113 25
+ 17 114
= 1795 1796
spec 922 5 923
spec 1797 233 1798
refl 1791
law 1800
subst 1794 1790 1714 1799 1801
+ 113 8
+ 5 114
= 1803 1804
spec 922 1 923
spec 1805 1400 1806
subst 1789 1791 1715 1802 1807
+ 233 13
+ 98 1809
+ 243 1782
+ 113 1811
= 1812 114
= 1811 1
+ 1 1370
+ 5 1372
= 1816 8
refl 1815
law 1818
subst 1817 1370 1400 1546 1819
spec 1742 5 1749
subst 1814 1815 1785 1820 1821
refl 1810
law 1823
subst 1813 1809 1785 1822 1824
+ 1781 1
+ 113 1542
= 1826 1827
+ 1370 1
= 1829 919
all 1830
spec 23 98 242
spec 1831 233 1832
spec 1828 13 1833
subst 1784 1810 1786 1825 1834
subst 1784 1786 1715 1808 1835
+ 1713 8
+ 1781 18
= 1838 1826
refl 1837
law 1840
subst 1839 8 13 1176 1841
+ 1 18
= 1708 1843
refl 1705
law 1845
subst 1844 1693 1713 1736 1846
subst 1712 1837 1780 1842 1847
subst 1712 1780 1715 1836 1848
subst 1712 1715 1716 1779 1849
subst 1711 99 17 1389 1850
subst 1709 1370 113 1379 1851
mp 1706 1707 1852
intro 1853
mp 1704 242 1854
intro 1855
gen 1856
mp 102 242 1857
intro 1858
dne 1859
mp 1698 242 1860
intro 1861
gen 1862
mp 117 242 1863
intro 1864
dne 1865
intro 1866
intro 1867
gen 1868
gen 1869
gen 1870
gen 1871
mp 131 1692 1872
intro 1873
= 114 17
imp 1875 80
all 1876
imp 1877 80
= 1803 17
spec 466 8 242
+ 233 18
= 1881 1
= 1881 13
= 1 113
+ 233 17
= 1 1885
refl 909
law 1887
subst 1886 909 98 242 1888
refl 98
law 1890
subst 1884 98 909 1889 1891
+ 1 1403
+ 909 1
+ 1885 5
= 1 1895
= 1895 1
+ 1403 1
+ 17 233
+ 1899 5
= 1900 1
+ 5 789
spec 32 113 1725
+ 17 1370
= 1904 25
+ 1 233
= 464 1906
spec 15 113 242
spec 1907 1 1908
refl 1804
law 1910
subst 1905 114 789 1909 1911
+ 1899 1
+ 17 464
= 1913 1914
spec 1760 113 1761
spec 1915 1 1916
subst 1901 1804 1902 1912 1917
subst 1901 1902 1893 1903 1918
= 1895 13
spec 1907 5 1908
refl 1894
law 1922
subst 1920 909 1403 1921 1923
subst 1897 1898 1893 1919 1924
subst 1896 1894 1893 1925 1923
+ 113 13
+ 233 1782
= 1928 1
+ 5 1885
= 1930 8
refl 1772
law 1932
subst 1931 909 1403 1921 1933
all 1742
spec 34 113 242
spec 1935 1 1936
spec 921 5 1937
subst 1929 1772 1893 1934 1938
= 1881 464
refl 1803
law 1941
subst 1940 8 13 1176 1942
subst 1882 1927 1893 1939 1943
subst 1882 1893 1894 1926 1944
subst 1883 909 98 1892 1945
subst 1882 99 17 1389 1946
mp 1879 1880 1947
intro 1948
mp 468 242 1949
intro 1950
gen 1951
mp 102 242 1952
intro 1953
dne 1954
mp 1878 242 1955
intro 1956
gen 1957
mp 102 242 1958
intro 1959
dne 1960
intro 1961
intro 1962
gen 1963
gen 1964
gen 1965
mp 112 1874 1966
intro 1967
= 936 1
spec 92 0 242
= 991 1
subst 1971 5 1 242 1162
mp 1969 1970 1972
intro 1973
intro 1974
gen 1975
gen 1976
mp 97 1968 1977
intro 1978
spec 86 1 242
spec 3 1 242
mp 3 1980 1981
intro 1982
gen 1983
mp 89 1979 1984
intro 1985
= 934 1
spec 81 0 242
mp 1987 1988 940
intro 1989
gen 1990
mp 84 1986 1991
intro 1992
+ 98 17
* 1994 5
= 1995 1
* 1 18
* 5 1994
= 1998 1
+ 250 61
+ 251 268
= 2001 1
+ 67 61
+ 134 268
+ 134 1
= 2004 2005
spec 63 1 242
spec 62 5 2007
refl 2003
law 2009
subst 2006 61 56 2008 2010
+ 1 268
= 2001 2012
spec 62 17 2007
refl 2000
law 2015
subst 2013 250 67 2014 2016
subst 2002 2003 74 2011 2017
* 5 99
+ 251 56
= 2019 2020
spec 71 1 242
spec 70 17 2022
spec 2021 5 2023
subst 1999 2000 74 2018 2024
* 1994 1
* 1 1994
= 2026 2027
spec 63 18 242
spec 2028 1 2029
subst 1996 1997 74 2025 2030
gen 2031
gen 2032
gen 2033
mp 78 1993 2034
intro 2035
* 17 1142
* 17 162
+ 66 2038
= 2037 2039
imp 69 2040
all 2041
* 5 934
* 5 0
+ 56 2044
= 2043 2045
ind 69
* 17 936
= 2048 1
= 66 1
+ 56 0
+ 66 0
= 2052 403
* 17 0
= 1 2054
mul0 5
law 2056
refl 2044
law 2058
subst 2055 2044 0 2057 2059
refl 2051
law 2061
subst 2053 0 2044 2060 2062
= 1 2052
add0 56
law 2065
subst 2064 2051 56 2066 2062
subst 2050 2051 2045 2063 2067
= 2048 67
refl 2043
law 2070
subst 2069 934 1 940 2071
subst 2049 56 2045 2068 2072
mp 2046 2047 2073
* 98 1156
= 2075 1
* 17 9
s 18
* 98 2078
= 2079 1
+ 65 17
* 98 18
+ 2082 98
= 2083 1
+ 68 17
+ 271 134
+ 2086 98
= 2087 1
+ 67 17
+ 66 2089
+ 134 98
+ 271 2091
= 2092 412
* 98 6
= 1 2094
mulS 17 1
law 2096
refl 2038
law 2098
subst 2095 2038 2089 2097 2099
refl 2090
law 2101
subst 2093 2089 2038 2100 2102
+ 2086 1
+ 271 2005
= 2104 2105
* 113 98
+ 2107 5
+ 2108 1
+ 2107 8
= 2109 2110
all 2111
spec 23 66 242
spec 2112 67 2113
spec 2106 17 2114
subst 2088 2090 2039 2103 2115
= 2083 899
refl 2081
law 2118
subst 2117 65 68 242 2119
subst 2084 2085 2039 2116 2120
mulS 17 8
law 2122
subst 2080 2081 2039 2121 2123
= 2075 254
addS 5 1
law 2126
refl 2037
law 2128
subst 2125 1142 9 2127 2129
subst 2076 2077 2039 2124 2130
intro 2131
gen 2132
mp 2042 2074 2133
gen 2134
gen 2135
mp 72 2036 2136
intro 2137
* 5 162
* 162 5
= 2139 2140
imp 62 2141
all 2142
* 1 0
= 2144 48
ind 62
= 2044 1
* 0 5
= 1 2148
spec 49 1 242
refl 48
law 2151
subst 2149 48 0 2150 2152
mul0 1
law 2154
subst 2147 0 48 2153 2155
mp 2145 2146 2156
* 17 6
= 2158 1
+ 56 5
+ 66 17
= 2161 1
+ 61 5
* 6 17
= 1 2164
spec 59 1 242
spec 58 5 2166
refl 2140
law 2168
subst 2165 2140 2163 2167 2169
= 2161 42
refl 2160
law 2172
subst 2171 56 61 242 2173
subst 2162 2163 2140 2170 2174
mulS 5 1
law 2176
subst 2159 2160 2140 2175 2177
intro 2178
gen 2179
mp 2143 2157 2180
gen 2181
mp 64 2138 2182
intro 2183
* 6 162
+ 2139 162
= 2185 2186
imp 58 2187
all 2188
* 162 0
+ 2144 0
= 2190 2191
ind 58
* 6 0
= 2194 1
= 0 1
+ 2044 0
= 1 2197
add0 2144
law 2199
refl 2191
law 2201
subst 2198 2191 2144 2200 2202
= 1 2044
refl 2144
law 2205
subst 2204 2144 0 2155 2206
subst 2196 2144 2191 2203 2207
mul0 162
law 2209
subst 2195 0 2191 2208 2210
mp 2192 2193 2211
* 145 6
= 2213 1
+ 55 6
* 145 5
+ 2216 145
= 2217 1
+ 57 6
+ 66 5
+ 2220 145
= 2221 1
+ 57 5
s 2223
+ 2220 17
s 2225
= 2226 1
+ 2160 1
s 2228
+ 2161 5
s 2230
= 2231 1
+ 2160 162
+ 2161 6
= 2234 1144
= 1 2158
refl 2139
law 2237
subst 2236 2139 2160 2177 2238
refl 2233
law 2240
subst 2235 2160 2139 2239 2241
= 1 2234
addS 2160 1
law 2244
subst 2243 2233 2229 2245 2241
subst 2232 2233 2186 2242 2246
= 2226 162
+ 2220 1
+ 403 5
= 2249 2250
+ 271 5
+ 2252 1
+ 412 5
= 2253 2254
all 2255
spec 29 56 242
spec 2256 1 2257
spec 2251 5 2258
refl 2224
law 2260
subst 2248 2223 2228 2259 2261
subst 2227 2229 2186 2247 2262
addS 57 5
law 2264
subst 2222 2224 2186 2263 2265
= 2217 1148
refl 2215
law 2268
subst 2267 55 57 242 2269
subst 2218 2219 2186 2266 2270
mulS 6 1
law 2272
subst 2214 2215 2186 2271 2273
intro 2274
gen 2275
mp 2189 2212 2276
gen 2277
mp 60 2184 2278
intro 2279
* 51 162
= 2281 162
imp 53 2282
all 2283
* 51 0
= 2285 0
ind 53
mul0 51
law 2288
mp 2286 2287 2289
* 51 6
= 2291 1
+ 52 51
+ 756 51
= 2294 1
+ 52 0
s 2296
+ 756 0
s 2298
= 2299 1
s 52
s 756
= 2302 162
refl 2301
law 2304
subst 2303 52 1 242 2305
= 2299 162
add0 52
law 2308
refl 2297
law 2310
subst 2307 2296 52 2309 2311
subst 2300 2301 162 2306 2312
addS 52 0
law 2314
subst 2295 2297 162 2313 2315
mulS 51 1
law 2317
subst 2292 2293 162 2316 2318
intro 2319
gen 2320
mp 2284 2290 2321
mp 54 2280 2322
intro 2323
* 0 162
= 2325 0
imp 49 2326
all 2327
* 0 0
= 2329 0
ind 49
mul0 0
law 2332
mp 2330 2331 2333
* 0 6
= 2335 1
+ 48 0
+ 2148 0
= 2338 1
add0 48
law 2340
subst 2339 48 0 242 2341
mulS 0 1
law 2343
subst 2336 2337 0 2342 2344
intro 2345
gen 2346
mp 2328 2334 2347
mp 50 2324 2348
intro 2349
= 99 25
= 98 17
imp 2351 2352
= 114 8
= 113 5
imp 2354 2355
all 2356
spec 40 17 242
spec 2357 5 2358
spec 2353 1 2359
= 121 1
= 1260 1
spec 14 5 929
subst 2362 13 8 2363 242
subst 2361 42 8 2364 1303
mp 36 2360 2365
intro 2366
gen 2367
gen 2368
gen 2369
mp 47 2350 2370
intro 2371
+ 17 162
= 2373 1142
imp 2374 37
imp 38 2375
all 2376
= 936 934
imp 2378 90
ind 38
subst 1971 934 1 940 242
subst 508 936 1 2381 1165
intro 2382
mp 2379 2380 2383
= 1255 9
inj 25 8
law 2386
+ 98 6
= 2388 1
subst 2389 1142 9 2127 242
= 1 2388
addS 17 1
law 2392
refl 2373
law 2394
subst 2391 2373 1255 2393 2395
subst 1258 2373 9 2390 2396
mp 2385 2387 2397
mp 36 242 2398
intro 2399
intro 2400
gen 2401
mp 2377 2384 2402
gen 2403
gen 2404
mp 41 2372 2405
intro 2406
+ 98 18
= 2408 1
+ 1994 5
= 2410 1
+ 1782 1
+ 17 98
+ 2413 1
+ 17 99
= 2414 2415
spec 1760 17 1761
spec 2416 1 2417
= 2410 13
spec 1271 5 1272
refl 19
law 2421
subst 2419 18 1782 2420 2422
subst 2411 2412 31 2418 2423
= 1 2410
+ 1994 1
+ 98 25
= 2426 2427
= 1894 1803
all 2429
spec 23 17 242
spec 2430 5 2431
spec 2428 1 2432
subst 2425 19 20 2433 2422
subst 2409 19 31 2424 2434
gen 2435
gen 2436
gen 2437
mp 35 2407 2438
intro 2439
+ 17 13
+ 121 17
= 1 2442
spec 2430 1 2431
spec 1759 5 2444
refl 26
law 2446
subst 2443 26 2441 2445 2447
= 2408 99
refl 20
law 2450
subst 2449 8 13 1176 2451
subst 2409 2441 26 2448 2452
subst 2411 20 26 2453 2433
gen 2454
gen 2455
gen 2456
mp 30 2440 2457
intro 2458
+ 18 162
+ 17 1142
= 2460 2461
imp 21 2462
all 2463
+ 8 0
+ 5 934
= 2465 2466
ind 21
+ 18 0
= 2469 1
= 18 25
= 1 936
refl 934
law 2473
subst 2472 934 1 940 2474
refl 8
law 2476
subst 2471 1 934 2475 2477
add0 8
law 2479
subst 2470 8 2466 2478 2480
mp 2467 2468 2481
+ 1994 6
= 2483 1
s 19
s 2410
= 2486 1
s 20
s 2408
= 2489 1
+ 17 9
+ 98 2078
= 2492 99
= 1 1156
subst 2494 1142 9 2127 1224
refl 2491
law 2496
subst 2493 9 1142 2495 2497
= 1 2492
addS 17 8
law 2500
subst 2499 2491 2488 2501 2497
subst 2490 2491 2461 2498 2502
= 2486 162
refl 2485
law 2505
subst 2504 19 20 242 2506
subst 2487 2488 2461 2503 2507
addS 18 1
law 2509
subst 2484 2485 2461 2508 2510
intro 2511
gen 2512
mp 2464 2482 2513
gen 2514
gen 2515
mp 24 2459 2516
intro 2517
+ 162 5
= 1142 2519
imp 14 2520
all 2521
= 934 2
ind 14
+ 0 5
= 1 2525
refl 2
law 2527
subst 2526 2 1 1981 2528
subst 1969 1 2 2529 940
mp 2523 2524 2530
= 2078 1
s 13
+ 6 17
= 1 2534
spec 11 1 242
spec 10 5 2536
refl 2519
law 2538
subst 2535 2519 2533 2537 2539
= 2078 162
refl 9
law 2542
subst 2541 8 13 242 2543
subst 2532 2533 2519 2540 2544
subst 1157 9 2519 2545 2127
intro 2546
gen 2547
mp 2522 2531 2548
gen 2549
mp 16 2518 2550
intro 2551
+ 6 162
s 1142
= 2553 2554
imp 10 2555
all 2556
+ 162 0
= 2558 935
ind 10
+ 6 0
= 2561 1
subst 1106 1 934 2475 1131
add0 162
law 2564
subst 2562 162 935 2563 2565
mp 2559 2560 2566
+ 145 6
= 2568 1
s 7
s 1158
= 2571 1
s 9
s 2078
= 2574 162
refl 2573
law 2576
subst 2575 9 1142 2495 2577
= 2571 162
refl 2570
law 2580
subst 2579 7 9 242 2581
subst 2572 2573 2554 2578 2582
addS 6 1
law 2584
subst 2569 2570 2554 2583 2585
intro 2586
gen 2587
mp 2557 2567 2588
gen 2589
mp 12 2552 2590
intro 2591
+ 0 162
= 2593 162
imp 3 2594
all 2595
+ 0 0
= 2597 0
ind 3
add0 0
law 2600
mp 2598 2599 2601
+ 0 6
= 2603 1
s 2
s 2525
= 2606 162
refl 2605
law 2608
subst 2607 2 1 242 2609
addS 0 1
law 2611
subst 2604 2605 162 2610 2612
intro 2613
gen 2614
mp 2596 2602 2615
mp 4 2592 2616"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 7
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 7 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n2) → False)) → False) → (((n2 * n3) = n0) → (((n2 * n4) = n1) → (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n4) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n1) → False)) → False)) → ((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n4) → False)) → False)) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n2)) → (((n2 * n3) = n0) → (((n2 * n4) = n1) → (((∃ n5 : Nat, (((Nat.succ n3) + n5) = n4)) → (∃ n5 : Nat, (((Nat.succ n0) + n5) = n1))) ∧ ((∃ n5 : Nat, (((Nat.succ n0) + n5) = n1)) → (∃ n5 : Nat, (((Nat.succ n3) + n5) = n4)))))))))))) :=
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
