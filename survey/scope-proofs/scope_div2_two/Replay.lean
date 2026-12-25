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
s 1
= 2 0
v n0
= 4 0
imp 3 5
+ 1 4
= 7 2
bot
imp 8 9
all 10
imp 11 9
v n1
s 13
+ 14 4
= 15 2
imp 16 9
all 17
imp 18 9
* 2 13
+ 20 4
= 21 2
imp 22 9
imp 19 23
imp 24 9
imp 25 9
all 26
imp 27 9
imp 12 28
imp 29 9
imp 6 30
imp 31 9
= 4 1
imp 32 33
all 34"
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
= 146 5
imp 160 80
all 161
imp 162 80
imp 90 80
imp 163 164
all 165
all 166
= 1 0
imp 168 80
s 1
= 5 170
imp 171 80
all 172
imp 173 80
imp 169 174
all 175
imp 94 80
= 8 17
imp 178 80
all 179
imp 180 80
imp 177 181
all 182
all 183
imp 164 163
imp 94 185
all 186
all 187
imp 181 90
imp 94 189
all 190
all 191
+ 51 1
= 193 5
imp 194 80
all 195
imp 196 80
imp 197 174
all 198
= 7 17
imp 200 80
all 201
imp 202 80
imp 177 203
all 204
all 205
s 113
+ 207 1
v n5
s 209
= 208 210
imp 211 80
all 212
imp 213 80
* 207 5
+ 215 98
= 216 209
* 207 1
+ 218 17
= 219 209
imp 220 181
imp 217 221
imp 214 222
all 223
all 224
all 225
all 226
all 227
all 228
s 98
+ 230 1
= 231 209
imp 232 80
all 233
imp 234 80
* 113 98
+ 236 17
= 237 209
imp 238 80
imp 235 239
imp 240 80
= 7 209
imp 242 80
all 243
imp 244 80
* 113 5
+ 246 1
= 247 209
imp 248 80
imp 245 249
imp 250 80
= 98 5
= 17 1
imp 253 80
imp 252 254
imp 255 80
imp 251 256
imp 241 257
all 258
all 259
all 260
all 261
all 262
all 263
= 17 0
= 5 0
imp 265 266
= 193 98
imp 268 80
all 269
imp 270 80
= 7 113
imp 272 80
all 273
imp 274 80
* 98 17
+ 276 1
= 277 113
imp 278 80
imp 275 279
imp 280 80
imp 281 80
all 282
imp 283 80
imp 271 284
imp 285 80
imp 267 286
imp 287 80
imp 265 168
+ 134 1
= 290 113
imp 291 80
imp 275 292
imp 293 80
imp 294 80
all 295
imp 296 80
imp 271 297
imp 298 80
imp 289 299
imp 300 80
imp 301 90
imp 288 302
all 303
all 304
all 305
all 306
= 7 98
imp 308 80
all 309
imp 310 80
+ 66 1
= 312 98
imp 313 80
imp 311 314
imp 315 80
imp 316 288
all 317
all 318
all 319
all 320
= 193 6
imp 322 80
all 323
imp 324 80
all 325
s 51
= 327 0
= 51 0
imp 328 329
= 193 327
imp 331 80
all 332
imp 333 80
= 7 327
imp 335 80
all 336
imp 337 80
* 327 51
+ 339 1
= 340 327
imp 341 80
imp 338 342
imp 343 80
imp 344 80
all 345
imp 346 80
imp 334 347
imp 348 80
imp 330 349
imp 350 80
imp 328 168
* 327 5
+ 353 1
= 354 327
imp 355 80
imp 338 356
imp 357 80
imp 358 80
all 359
imp 360 80
imp 334 361
imp 362 80
imp 352 363
imp 364 80
imp 328 266
* 327 17
+ 367 1
= 368 327
imp 369 80
imp 338 370
imp 371 80
imp 372 80
all 373
imp 374 80
imp 334 375
imp 376 80
imp 366 377
imp 378 80
imp 365 90
imp 379 380
all 381
= 277 327
imp 383 80
imp 275 384
imp 385 80
imp 386 80
all 387
imp 388 80
imp 271 389
imp 390 80
imp 267 391
imp 392 80
= 290 327
imp 394 80
imp 275 395
imp 396 80
imp 397 80
all 398
imp 399 80
imp 271 400
imp 401 80
imp 289 402
imp 403 80
imp 404 90
imp 393 405
all 406
all 407
hyp
spec 306 327 409
spec 408 327 410
spec 382 1 411
spec 381 51 412
mp 365 413 409
+ 339 0
= 415 327
imp 416 80
imp 334 417
imp 418 80
imp 344 351
imp 358 379
all 421
= 312 327
imp 423 80
imp 311 424
imp 425 80
imp 426 393
all 427
all 428
spec 320 327 409
spec 429 327 430
spec 422 51 431
spec 420 0 432
spec 325 51 409
mp 334 409 434
= 415 1
+ 51 51
= 1 327
= 1 437
= 437 1
+ 51 0
s 441
= 442 170
add0 51
law 444
refl 442
law 446
subst 443 441 51 445 447
addS 51 0
law 449
subst 440 442 327 448 450
refl 437
law 452
subst 439 437 327 451 453
refl 327
law 455
subst 438 327 437 454 456
+ 437 0
add0 437
law 459
+ 1 0
= 415 461
= 339 1
* 437 51
= 464 1
* 51 51
+ 466 466
= 467 1
+ 51 466
= 469 193
spec 53 51 409
refl 469
law 472
subst 470 466 51 471 473
+ 1 466
= 467 475
refl 467
law 477
subst 476 466 51 471 478
subst 468 469 437 474 479
* 437 1
+ 52 52
= 481 482
+ 51 5
* 484 1
+ 52 56
= 485 486
all 487
spec 77 51 409
spec 488 51 489
spec 483 51 490
subst 465 467 437 480 491
* 1 51
= 339 493
refl 339
law 495
subst 494 327 437 454 496
subst 463 464 437 492 497
refl 415
law 499
subst 462 339 437 498 500
subst 436 458 437 460 501
subst 436 437 327 457 502
mp 416 435 503
intro 504
mp 419 433 505
mp 351 414 506
intro 507
gen 508
intro 509
imp 88 325
spec 152 0 409
spec 511 1 512
spec 88 1 409
mp 88 513 514
gen 515
mp 326 510 516
intro 517
= 0 17
= 0 1
imp 520 80
imp 197 521
spec 166 0 409
spec 522 17 523
= 193 145
imp 525 80
all 526
imp 527 80
imp 163 197
imp 528 529
= 193 17
imp 531 80
all 532
imp 533 80
imp 94 197
imp 534 535
all 536
spec 111 51 409
spec 537 170 538
spec 530 17 539
mp 325 540 515
mp 311 409 409
intro 542
intro 543
mp 315 409 544
intro 545
dne 546
mp 311 541 547
mp 271 524 548
= 1 98
refl 17
law 551
subst 550 17 0 409 552
mp 519 549 553
intro 554
dne 555
intro 556
mp 267 409 557
spec 282 1 409
mp 316 559 409
intro 560
intro 561
mp 285 558 562
intro 563
intro 564
gen 565
gen 566
gen 567
gen 568
mp 321 518 569
intro 570
imp 265 80
mp 285 409 409
intro 573
intro 574
mp 287 409 575
intro 576
dne 577
imp 519 80
= 2 98
imp 580 80
all 581
imp 582 80
imp 521 197
imp 88 584
spec 187 0 409
spec 585 17 586
spec 88 17 409
mp 583 587 588
refl 0
law 590
subst 168 0 17 409 591
mp 265 409 592
intro 593
mp 579 589 594
mp 271 578 595
= 133 209
imp 597 80
imp 245 598
imp 599 80
imp 600 80
all 601
= 193 113
imp 603 80
all 604
imp 605 80
= 98 0
imp 607 266
imp 602 80
imp 606 609
imp 610 80
imp 608 611
mp 610 409 409
intro 613
intro 614
mp 612 409 615
intro 616
dne 617
= 0 98
imp 619 80
= 2 113
imp 621 80
all 622
imp 623 80
spec 585 98 586
spec 88 98 409
mp 624 625 626
subst 168 0 98 409 591
mp 607 409 628
intro 629
mp 620 627 630
mp 606 618 631
= 98 17
imp 633 164
= 146 209
imp 635 80
all 636
imp 637 80
+ 236 5
= 639 209
imp 640 80
imp 638 641
imp 642 80
v n6
= 231 644
imp 645 80
all 646
imp 647 80
* 209 113
+ 649 17
= 650 644
imp 651 80
imp 648 652
imp 653 80
= 7 644
imp 655 80
all 656
imp 657 80
* 209 98
+ 659 1
= 660 644
imp 661 80
imp 658 662
imp 663 80
= 113 98
imp 665 254
imp 666 80
imp 664 667
imp 654 668
v n7
= 208 670
imp 671 80
all 672
imp 673 80
* 644 209
+ 675 98
= 676 670
imp 677 80
imp 674 678
imp 679 80
= 7 670
imp 681 80
all 682
imp 683 80
* 644 5
+ 685 1
= 686 670
imp 687 80
imp 684 688
imp 689 80
= 209 5
= 98 1
imp 692 80
imp 691 693
imp 694 80
imp 690 695
imp 680 696
all 697
v n8
= 231 699
imp 700 80
all 701
imp 702 80
* 670 644
+ 704 17
= 705 699
imp 706 80
imp 703 707
imp 708 80
= 7 699
imp 710 80
all 711
imp 712 80
* 670 5
+ 714 1
= 715 699
imp 716 80
imp 713 717
imp 718 80
= 644 5
imp 720 254
imp 721 80
imp 719 722
imp 709 723
all 724
all 725
v n9
= 231 727
imp 728 80
all 729
imp 730 80
* 699 98
+ 732 17
= 733 727
imp 734 80
imp 731 735
imp 736 80
= 7 727
imp 738 80
all 739
imp 740 80
* 699 5
+ 742 1
= 743 727
imp 744 80
imp 741 745
imp 746 80
imp 747 256
imp 737 748
all 749
all 750
all 751
v n10
= 237 753
imp 754 80
imp 235 755
imp 756 80
= 247 753
imp 758 80
imp 245 759
imp 760 80
imp 761 256
imp 757 762
all 763
all 764
all 765
all 766
spec 263 209 409
spec 767 113 768
spec 752 98 769
spec 726 5 770
spec 698 17 771
spec 669 1 772
mp 643 773 409
mp 600 774 409
mp 633 409 409
intro 776
intro 777
mp 634 775 778
intro 779
dne 780
intro 781
mp 597 409 409
intro 783
intro 784
mp 599 409 785
intro 786
dne 787
mp 597 782 788
intro 789
mp 245 409 409
intro 791
intro 792
mp 599 409 793
intro 794
dne 795
mp 245 790 796
intro 797
mp 600 798 409
mp 633 409 799
intro 800
gen 801
mp 602 632 802
intro 803
dne 804
intro 805
mp 278 409 409
intro 807
intro 808
mp 280 409 809
intro 810
dne 811
mp 278 806 812
intro 813
mp 275 409 409
intro 815
intro 816
mp 280 409 817
intro 818
dne 819
mp 275 814 820
intro 821
mp 281 822 409
mp 37 409 823
intro 824
gen 825
mp 283 596 826
intro 827
dne 828
mp 90 409 829
intro 830
= 1 5
mp 289 409 409
intro 833
intro 834
mp 300 409 835
intro 836
dne 837
mp 265 838 409
refl 1
law 840
subst 832 1 0 839 841
mp 267 409 409
intro 843
intro 844
mp 287 409 845
intro 846
dne 847
mp 265 848 409
subst 253 0 1 842 849
mp 90 409 850
intro 851
mp 572 831 852
intro 853
dne 854
intro 855
intro 856
gen 857
gen 858
gen 859
gen 860
mp 307 571 861
intro 862
= 209 170
imp 864 80
all 865
= 193 209
imp 867 80
all 868
imp 869 80
spec 198 113 409
= 193 230
imp 872 80
all 873
imp 874 80
= 193 207
imp 876 80
all 877
imp 878 80
= 208 5
imp 880 80
all 881
imp 882 80
imp 883 197
imp 879 884
spec 537 145 538
spec 885 113 886
spec 511 17 512
mp 583 888 588
mp 875 887 889
mp 235 409 409
intro 891
intro 892
mp 240 409 893
intro 894
dne 895
mp 235 890 896
mp 870 871 897
= 113 17
imp 252 80
imp 899 900
imp 901 80
= 208 6
imp 903 80
all 904
imp 905 80
* 170 113
+ 907 98
= 908 644
imp 909 80
imp 906 910
imp 911 80
* 170 17
+ 913 5
= 914 644
imp 915 80
imp 150 916
imp 917 80
= 99 209
imp 919 80
all 920
imp 921 80
+ 209 1
= 923 98
imp 924 80
all 925
imp 926 80
+ 644 1
= 928 5
imp 929 80
all 930
imp 931 80
= 8 644
imp 933 80
all 934
imp 935 80
= 209 1
imp 936 937
imp 932 938
spec 191 113 409
spec 939 17 940
= 231 145
imp 942 80
all 943
imp 944 80
* 6 98
+ 946 17
= 947 670
+ 55 113
= 949 670
= 8 113
imp 951 80
all 952
imp 953 80
imp 950 954
imp 948 955
imp 945 956
= 208 230
imp 958 80
all 959
imp 960 80
* 145 5
+ 962 98
= 963 699
* 145 1
+ 965 209
= 966 699
imp 967 181
imp 964 968
imp 961 969
all 970
+ 210 1
= 972 207
imp 973 80
all 974
imp 975 80
* 230 5
+ 977 113
= 978 727
* 230 1
+ 980 17
= 981 727
imp 982 181
imp 979 983
imp 976 984
all 985
all 986
= 216 753
= 219 753
imp 989 181
imp 988 990
imp 214 991
all 992
all 993
all 994
v n11
= 216 996
= 219 996
imp 998 181
imp 997 999
imp 214 1000
all 1001
all 1002
all 1003
all 1004
spec 228 644 409
spec 1005 1 1006
spec 995 5 1007
spec 987 98 1008
spec 971 17 1009
spec 957 113 1010
mp 150 1011 409
mp 915 1012 409
mp 909 1013 409
mp 927 941 1014
= 972 145
imp 1016 80
all 1017
imp 1018 80
* 6 209
+ 1020 113
= 1021 670
+ 55 17
= 1023 670
imp 1024 936
imp 1022 1025
imp 1019 1026
s 644
+ 1028 1
= 1029 230
imp 1030 80
all 1031
imp 1032 80
+ 962 209
= 1034 699
+ 965 98
= 1036 699
imp 1037 181
imp 1035 1038
imp 1033 1039
all 1040
s 670
+ 1042 1
= 1043 207
imp 1044 80
all 1045
imp 1046 80
+ 977 644
= 1048 727
imp 1049 983
imp 1047 1050
all 1051
all 1052
spec 995 98 1007
spec 1053 5 1054
spec 1041 113 1055
spec 1027 17 1056
mp 906 1057 409
mp 909 1058 409
mp 915 1059 409
mp 922 1015 1060
mp 899 409 1061
+ 907 5
= 908 1063
+ 1 113
= 1065 42
imp 1066 899
+ 1 209
= 1068 13
imp 1069 691
all 1070
spec 46 98 409
spec 1071 5 1072
spec 1067 907 1073
= 1021 1
= 670 1
= 947 1023
= 1 209
refl 113
law 1079
subst 1078 113 17 1061 1080
refl 914
law 1082
subst 1077 17 113 1081 1083
= 1 947
subst 1085 914 644 409 1083
subst 1076 914 1063 1084 1086
subst 1075 644 1063 1087 409
mp 1064 1074 1088
mp 252 1062 1089
intro 1090
intro 1091
mp 915 409 409
intro 1093
intro 1094
mp 917 409 1095
intro 1096
dne 1097
mp 915 1092 1098
intro 1099
mp 150 409 409
intro 1101
intro 1102
mp 917 409 1103
intro 1104
dne 1105
mp 150 1100 1106
intro 1107
= 231 5
imp 1109 80
all 1110
imp 1111 80
* 1 98
+ 1113 17
= 1114 670
imp 1115 80
imp 1112 1116
imp 1117 80
subst 1118 209 170 409 409
mp 918 1108 1119
intro 1120
mp 909 409 409
intro 1122
intro 1123
mp 911 409 1124
intro 1125
dne 1126
mp 909 1121 1127
intro 1128
mp 906 409 409
intro 1130
intro 1131
mp 911 409 1132
intro 1133
dne 1134
mp 906 1129 1135
intro 1136
= 972 5
imp 1138 80
all 1139
imp 1140 80
* 1 209
+ 1142 113
= 1143 670
imp 1144 80
imp 1141 1145
imp 1146 80
subst 1147 209 170 409 409
mp 912 1137 1148
mp 902 409 1149
intro 1150
gen 1151
mp 866 898 1152
intro 1153
dne 1154
intro 1155
intro 1156
gen 1157
gen 1158
gen 1159
gen 1160
gen 1161
gen 1162
mp 264 863 1163
intro 1164
* 210 17
+ 1166 113
s 1167
+ 1168 1
= 1169 1167
imp 1170 80
all 1171
imp 1172 80
spec 158 216 409
* 210 5
+ 1175 98
+ 1176 1
= 1177 1167
imp 1178 80
all 1179
imp 1180 80
= 1169 1176
imp 1182 80
all 1183
imp 1184 80
* 1028 98
+ 1186 209
s 1187
+ 1188 1
* 1028 17
+ 1190 113
= 1189 1191
imp 1192 80
all 1193
imp 1194 80
+ 1191 1
= 1196 5
imp 1197 80
all 1198
imp 1199 80
= 1189 5
imp 1201 80
all 1202
imp 1203 80
imp 1200 1204
imp 1195 1205
* 1042 113
+ 1207 644
s 1208
+ 1209 1
= 1210 17
imp 1211 80
all 1212
imp 1213 80
= 1210 5
imp 1215 80
all 1216
imp 1217 80
imp 94 1218
imp 1214 1219
all 1220
s 216
spec 111 1222 409
spec 1221 219 1223
spec 1206 216 1224
+ 1166 210
+ 1226 1
= 1227 1176
imp 1228 80
all 1229
imp 1230 80
= 1169 1226
imp 1232 80
all 1233
imp 1234 80
+ 1186 1028
= 1189 1236
imp 1237 80
all 1238
imp 1239 80
+ 1236 1
= 1241 5
imp 1242 80
all 1243
imp 1244 80
imp 1245 1204
imp 1240 1246
+ 215 207
spec 1221 1248 1223
spec 1247 219 1249
+ 1166 207
+ 1251 1
= 1252 1226
imp 1253 80
all 1254
imp 1255 80
= 1169 1251
imp 1257 80
all 1258
imp 1259 80
+ 1186 210
= 1189 1261
imp 1262 80
all 1263
imp 1264 80
+ 1261 1
= 1266 5
imp 1267 80
all 1268
imp 1269 80
imp 1270 1204
imp 1265 1271
+ 215 230
spec 1221 1273 1223
spec 1272 1248 1274
= 1222 1273
= 1168 1
imp 1277 1204
spec 96 1222 409
spec 1278 1273 1279
= 1 1251
addS 215 98
law 1282
refl 1273
law 1284
subst 1281 1273 1222 1283 1285
mp 1276 1280 1286
mp 1260 1275 1287
+ 1166 1
= 1289 1166
imp 1290 80
all 1291
imp 1292 80
+ 1186 1
= 1294 1186
imp 1295 80
all 1296
imp 1297 80
+ 1186 5
= 1266 1299
imp 1300 80
all 1301
imp 1302 80
imp 1141 1303
imp 1298 1304
+ 1207 1
= 1306 1207
imp 1307 80
all 1308
imp 1309 80
+ 1207 17
+ 1311 1
+ 1207 5
= 1312 1313
imp 1314 80
all 1315
imp 1316 80
imp 94 1317
imp 1310 1318
all 1319
s 699
* 1321 209
+ 1322 1
= 1323 98
imp 1324 80
all 1325
imp 1326 80
+ 1322 17
+ 1328 1
= 1329 121
imp 1330 80
all 1331
imp 1332 80
imp 94 1333
imp 1327 1334
all 1335
all 1336
spec 130 215 409
spec 1337 215 1338
spec 1320 230 1339
spec 1305 207 1340
spec 83 215 409
mp 1293 1341 1342
mp 214 1343 409
mp 1256 1288 1344
mp 1235 1250 1345
+ 1175 1
= 1347 1176
imp 1348 80
all 1349
imp 1350 80
= 1227 1175
imp 1352 80
all 1353
imp 1354 80
= 1241 1190
imp 1356 80
all 1357
imp 1358 80
+ 1190 1
= 1360 5
imp 1361 80
all 1362
imp 1363 80
imp 1364 1245
imp 1359 1365
+ 1207 1042
+ 1367 1
= 1368 17
imp 1369 80
all 1370
imp 1371 80
= 1368 5
imp 1373 80
all 1374
imp 1375 80
imp 94 1376
imp 1372 1377
all 1378
spec 111 1248 409
spec 1379 218 1380
spec 1366 219 1381
* 210 145
+ 1383 1
= 1384 1175
imp 1385 80
all 1386
imp 1387 80
= 1227 1383
imp 1389 80
all 1390
imp 1391 80
* 1028 230
= 1241 1393
imp 1394 80
all 1395
imp 1396 80
+ 1393 1
= 1398 5
imp 1399 80
all 1400
imp 1401 80
imp 1402 1245
imp 1397 1403
* 207 6
spec 1379 1405 1380
spec 1404 218 1406
= 1248 1405
= 1226 1
imp 1409 1245
spec 96 1248 409
spec 1410 1405 1411
= 1 1383
mulS 207 5
law 1414
refl 1405
law 1416
subst 1413 1405 1248 1415 1417
mp 1408 1412 1418
mp 1392 1407 1419
= 972 210
imp 1421 80
all 1422
imp 1423 80
= 1029 1028
imp 1425 80
all 1426
imp 1427 80
* 1028 5
= 1398 1429
imp 1430 80
all 1431
imp 1432 80
imp 1112 1433
imp 1428 1434
= 1043 1042
imp 1436 80
all 1437
imp 1438 80
* 1042 17
+ 1440 1
* 1042 5
= 1441 1442
imp 1443 80
all 1444
imp 1445 80
imp 94 1446
imp 1439 1447
all 1448
+ 1321 1
= 1450 98
imp 1451 80
all 1452
imp 1453 80
* 1321 17
+ 1455 1
= 1456 134
imp 1457 80
all 1458
imp 1459 80
imp 94 1460
imp 1454 1461
all 1462
all 1463
spec 143 207 409
spec 1464 207 1465
spec 1449 6 1466
spec 1435 1 1467
spec 83 207 409
mp 1424 1468 1469
mp 163 1470 409
mp 1388 1420 1471
mp 1355 1382 1472
= 219 219
spec 1349 17 409
refl 219
law 1476
mp 1474 1475 1477
intro 1478
mp 1351 1473 1479
mp 1231 1346 1480
mp 1185 1225 1481
= 219 216
= 1176 1
imp 1484 1200
spec 96 219 409
spec 1485 216 1486
= 1 1167
refl 216
law 1489
subst 1488 216 209 409 1490
subst 1484 209 216 1491 409
mp 1483 1487 1492
mp 1181 1482 1493
mp 1173 1174 1494
intro 1495
imp 181 80
spec 205 1 409
spec 204 5 1498
mp 1497 1499 409
mp 163 1496 1500
intro 1501
dne 1502
intro 1503
intro 1504
intro 1505
gen 1506
gen 1507
gen 1508
gen 1509
gen 1510
gen 1511
mp 229 1165 1512
intro 1513
imp 832 80
spec 187 1 409
spec 186 5 1516
imp 107 80
= 8 98
imp 1519 80
all 1520
imp 1521 80
imp 1518 1522
spec 183 5 409
spec 1523 1 1524
mp 177 1525 409
mp 181 1517 1526
imp 253 107
spec 96 5 409
spec 1528 1 1529
subst 832 1 5 409 841
mp 90 1530 1531
mp 94 409 1532
intro 1533
mp 1515 1527 1534
intro 1535
gen 1536
gen 1537
mp 206 1514 1538
intro 1539
spec 175 1 409
spec 522 1 523
mp 197 1542 409
subst 832 1 0 409 841
mp 520 1543 1544
intro 1545
mp 169 1541 1546
intro 1547
gen 1548
mp 199 1540 1549
intro 1550
= 146 17
imp 1552 80
all 1553
imp 1554 80
spec 158 5 409
= 231 17
imp 1557 80
all 1558
imp 1559 80
imp 94 1112
imp 1560 1561
= 208 17
imp 1563 80
all 1564
imp 1565 80
imp 94 883
imp 1566 1567
all 1568
spec 111 6 409
spec 1569 1 1570
spec 1562 5 1571
imp 254 1112
imp 107 1573
spec 187 5 409
spec 1574 1 1575
mp 94 1576 409
mp 164 1577 409
mp 163 1572 1578
mp 181 1579 409
mp 1555 1556 1580
intro 1581
dne 1582
intro 1583
intro 1584
gen 1585
gen 1586
mp 192 1551 1587
intro 1588
mp 169 1541 409
= 208 98
imp 1591 80
all 1592
imp 1593 80
spec 1592 1 409
+ 207 5
= 1596 1
= 1 119
refl 121
law 1599
subst 1598 121 17 409 1600
subst 550 17 121 1601 552
= 1596 114
= 1 17
refl 5
law 1605
subst 1604 5 170 409 1606
+ 1 98
+ 51 1608
+ 98 170
+ 113 6
= 1 1611
= 1611 1
+ 98 193
+ 113 484
= 1615 1
+ 51 99
+ 113 5
+ 51 1618
= 1619 193
= 114 1065
spec 15 98 409
spec 1621 1 1622
refl 1617
law 1624
subst 1620 99 1608 1623 1625
+ 113 193
+ 51 114
= 1627 1628
+ 209 8
+ 5 923
= 1630 1631
all 1632
spec 34 98 409
spec 1633 51 1634
spec 1629 1 1635
subst 1616 1617 1609 1626 1636
= 1611 114
= 6 1
+ 1 51
spec 15 1 409
spec 14 51 1641
+ 5 51
= 1 1643
= 1643 1
s 461
+ 5 0
s 1647
= 1648 170
add0 1
law 1650
refl 1646
law 1652
subst 1649 461 1 1651 1653
addS 1 0
law 1655
subst 1645 1646 170 1654 1656
refl 1640
law 1658
subst 1644 1640 170 1657 1659
subst 1639 1640 193 1642 1660
refl 1610
law 1662
subst 1638 170 193 1661 1663
subst 1613 1614 1609 1637 1664
subst 1612 1610 1609 1665 1663
+ 51 98
+ 1667 1
+ 51 113
+ 1669 5
= 1670 1
+ 1669 1
= 1672 1628
+ 484 1
+ 51 8
= 1674 1675
all 1676
spec 23 51 409
spec 1677 98 1678
spec 1673 1 1679
subst 1671 1617 1609 1626 1680
= 1596 13
= 207 1
+ 98 51
spec 1621 51 1622
+ 113 51
= 1 1686
= 1686 1
+ 98 0
s 1689
+ 113 0
s 1691
= 1692 170
add0 98
law 1694
refl 1690
law 1696
subst 1693 1689 98 1695 1697
addS 98 0
law 1699
subst 1688 1690 230 1698 1700
refl 1684
law 1702
subst 1687 1684 230 1701 1703
subst 1683 1684 1667 1685 1704
refl 231
law 1706
subst 1682 230 1667 1705 1707
subst 1597 1668 1609 1681 1708
subst 1597 1609 1610 1666 1709
subst 1603 170 5 1607 1710
subst 1597 121 17 1602 1711
mp 1557 1595 1712
intro 1713
mp 1594 409 1714
intro 1715
gen 1716
mp 173 1590 1717
intro 1718
dne 1719
mp 1560 409 1720
intro 1721
= 98 99
= 1 1689
+ 17 0
add0 17
law 1726
refl 1725
law 1728
subst 1724 1725 17 1727 1729
subst 1723 0 1 1544 1730
subst 692 25 5 409 1731
mp 37 409 1732
intro 1733
dne 1734
mp 1560 409 1735
intro 1736
mp 169 1722 1737
intro 1738
dne 1739
mp 1560 409 1740
intro 1741
gen 1742
mp 93 409 1743
intro 1744
dne 1745
intro 1746
intro 1747
gen 1748
gen 1749
mp 188 1589 1750
intro 1751
imp 163 80
= 8 145
imp 1754 80
all 1755
imp 1756 80
imp 1753 1757
all 1758
imp 183 1759
all 1760
imp 88 80
= 8 0
imp 1763 80
all 1764
imp 1765 80
imp 1762 1766
all 1767
ind 183
mp 88 409 514
intro 1770
dne 1771
intro 1772
gen 1773
mp 1768 1769 1774
= 25 230
imp 1776 80
all 1777
imp 1778 80
= 8 207
imp 1780 80
all 1781
imp 1782 80
spec 152 1 409
spec 151 17 1784
= 114 5
imp 1786 80
all 1787
imp 1788 80
imp 1789 80
imp 1790 954
spec 1791 1 409
imp 1789 906
spec 152 17 409
spec 1793 1 1794
mp 107 1795 409
subst 883 170 5 1607 1796
mp 1560 409 1797
intro 1798
mp 1518 1792 1799
mp 1522 1785 1800
subst 1783 170 5 1607 1801
mp 1779 409 1802
intro 1803
gen 1804
mp 173 1590 1805
intro 1806
dne 1807
mp 1757 409 1808
intro 1809
= 8 230
imp 1811 80
all 1812
imp 1813 80
spec 88 6 409
subst 1814 0 1 1544 1815
mp 1757 409 1816
intro 1817
mp 169 1810 1818
intro 1819
dne 1820
intro 1821
gen 1822
intro 1823
gen 1824
mp 1761 1775 1825
mp 184 1752 1826
intro 1827
= 170 0
imp 1829 80
= 6 170
imp 1831 80
all 1832
imp 1833 80
imp 1830 1834
imp 175 1835
all 1836
= 0 0
imp 1838 80
= 0 170
imp 1840 80
all 1841
imp 1842 80
imp 1839 1843
ind 175
mp 1838 409 591
intro 1846
dne 1847
intro 1848
mp 1844 1845 1849
= 170 170
spec 1832 1 409
refl 170
law 1853
mp 1851 1852 1854
intro 1855
intro 1856
intro 1857
gen 1858
mp 1837 1850 1859
mp 176 1828 1860
intro 1861
mp 163 1572 409
spec 96 1 409
spec 95 5 1864
subst 1604 5 1 409 1606
mp 832 1865 1866
mp 181 1863 1867
mp 1555 1556 1868
intro 1869
intro 1870
gen 1871
gen 1872
mp 167 1862 1873
intro 1874
nz 1
law 1876
+ 5 170
= 1878 1647
+ 1 6
= 1880 461
= 6 0
imp 1881 1882
+ 1 145
= 1884 13
= 145 5
imp 1885 1886
all 1887
spec 46 170 409
spec 1888 0 1889
spec 1883 5 1890
+ 17 6
= 1892 1
+ 145 5
= 1894 1
= 1 1725
add0 5
law 1897
refl 1647
law 1899
subst 1896 1647 5 1898 1900
subst 1895 5 1647 1901 409
+ 51 13
= 1 1894
+ 51 17
+ 1905 5
= 1906 1
+ 51 18
= 1908 193
= 25 42
spec 15 5 409
spec 1910 1 1911
refl 1675
law 1913
subst 1909 8 13 1912 1914
+ 1905 1
+ 51 25
= 1916 1917
spec 1677 5 1678
spec 1918 1 1919
subst 1907 1675 1903 1915 1920
= 1894 13
= 145 1
spec 1910 51 1911
+ 17 51
= 1 1925
= 1925 1
s 1725
= 1928 170
refl 1648
law 1930
subst 1929 1647 5 1898 1931
addS 5 0
law 1933
subst 1927 1648 6 1932 1934
refl 1643
law 1936
subst 1926 1643 6 1935 1937
subst 1923 1643 484 1924 1938
refl 7
law 1940
subst 1922 6 484 1939 1941
subst 1895 1674 1903 1921 1942
subst 1904 7 1903 1943 1941
+ 5 193
+ 17 484
= 1946 1
+ 17 193
= 1948 1917
+ 98 8
+ 5 99
= 1950 1951
all 1952
spec 34 5 409
spec 1953 51 1954
spec 1949 1 1955
subst 1947 1675 1903 1915 1956
= 1892 25
refl 1878
law 1959
subst 1958 170 193 1661 1960
subst 1893 1945 1903 1957 1961
subst 1893 1903 7 1944 1962
subst 1893 7 1647 1902 1963
mp 1879 1891 1964
mp 1829 1877 1965
mp 80 409 1966
intro 1967
gen 1968
mp 156 409 1969
intro 1970
dne 1971
intro 1972
gen 1973
mp 159 1875 1974
intro 1975
spec 943 1 409
+ 230 5
= 1978 170
= 1 121
refl 25
law 1981
subst 1980 25 5 409 1982
subst 1604 5 25 1983 1606
= 1978 1
+ 51 42
s 25
s 121
= 1 1988
= 1988 1
+ 42 51
+ 5 98
+ 1992 51
= 1993 1
+ 1 1905
= 1945 1675
spec 34 1 409
spec 33 51 1997
spec 1996 17 1998
+ 1 1925
+ 5 1684
= 2001 8
= 99 1608
spec 15 17 409
spec 2003 51 2004
refl 2000
law 2006
subst 2002 1925 1905 2005 2007
+ 1992 1
= 2009 1951
spec 23 1 409
spec 22 17 2011
spec 2010 51 2012
subst 1994 2000 1995 2008 2013
subst 1994 1995 1986 1999 2014
s 42
= 1 1993
+ 42 0
s 2018
+ 1992 0
s 2020
= 2021 170
add0 42
law 2023
refl 2019
law 2025
subst 2022 2018 42 2024 2026
addS 42 0
law 2028
subst 1994 2019 2016 2027 2029
refl 1991
law 2031
subst 2017 1991 2016 2030 2032
= 1988 170
spec 2003 1 2004
refl 1987
law 2036
subst 2034 25 42 2035 2037
subst 1990 2016 1991 2033 2038
subst 1990 1991 1986 2015 2039
subst 1989 1987 1986 2040 2037
+ 1667 5
= 2042 1
+ 51 121
= 2044 193
refl 1917
law 2046
subst 2045 25 42 2035 2047
= 1668 1617
spec 1677 17 1678
spec 2049 1 2050
subst 2043 1917 1986 2048 2051
= 1978 13
= 230 1
= 1 1684
= 1684 1
= 1690 170
refl 1928
law 2058
subst 2057 1725 17 1727 2059
addS 17 0
law 2061
subst 2056 1928 145 2060 2062
refl 1925
law 2064
subst 2055 1925 145 2063 2065
subst 2054 1925 1905 2005 2066
refl 146
law 2068
subst 2053 145 1905 2067 2069
subst 1985 1916 1986 2052 2070
subst 1985 1986 1987 2041 2071
subst 1979 25 5 1984 2072
mp 147 1977 2073
intro 2074
mp 945 409 2075
intro 2076
gen 2077
mp 93 409 2078
intro 2079
dne 2080
intro 2081
gen 2082
gen 2083
mp 153 1976 2084
intro 2085
= 660 132
imp 2087 80
all 2088
imp 2089 80
* 644 113
+ 2091 1
= 2092 659
imp 2093 80
all 2094
imp 2095 80
* 5 98
* 113 1
+ 2097 2098
+ 659 2099
= 2100 132
spec 2094 2099 409
* 17 113
+ 2103 61
+ 2091 2104
= 2105 1113
+ 209 5
+ 644 17
= 1 2108
refl 2107
law 2110
subst 2109 2107 113 409 2111
subst 1078 113 2107 2112 1080
* 2108 5
+ 2103 2114
+ 2091 2115
* 2108 1
= 2116 2117
= 1 1618
refl 99
law 2120
subst 2119 99 17 409 2121
subst 550 17 99 2122 552
= 2116 1
* 98 209
+ 2097 2125
+ 1142 2126
+ 61 2127
* 2107 99
* 2108 1618
= 1 2130
= 2130 1
+ 5 209
* 2133 1608
+ 17 644
+ 5 113
* 2135 2136
= 2137 1
+ 61 2097
+ 1142 2125
+ 2139 2140
* 5 17
+ 2142 2103
* 5 644
* 113 644
+ 2144 2145
+ 2143 2146
= 2147 1
+ 2097 2140
+ 61 2149
+ 2103 2146
+ 2142 2151
+ 2142 1
= 2152 2153
+ 2144 1
+ 2103 2155
+ 2103 1
+ 2144 2157
= 2156 2158
+ 2125 8
+ 2125 1
+ 5 2161
= 2160 2162
all 2163
spec 34 2097 409
spec 2164 1142 2165
spec 2159 2125 2166
refl 2150
law 2168
subst 2154 2149 2127 2167 2169
+ 2143 1
+ 2142 2157
= 2171 2172
* 17 98
+ 2174 5
+ 2175 1
+ 2174 8
= 2176 2177
all 2178
spec 23 61 409
spec 2179 2097 2180
spec 2173 2140 2181
subst 2148 2150 2128 2170 2182
* 5 1608
* 209 1608
+ 2184 2185
* 17 2136
* 644 2136
+ 2187 2188
= 2189 1
+ 2139 2185
+ 2143 2188
= 2192 2171
= 2188 1
* 209 1
+ 2195 659
+ 685 2091
= 2197 1
+ 1142 659
+ 2144 2091
= 2200 2155
* 644 1
* 1 644
= 2202 2203
spec 63 209 409
spec 2204 98 2205
refl 2199
law 2207
subst 2201 659 2125 2206 2208
+ 1 2091
= 2197 2210
spec 2204 1 2205
refl 2196
law 2213
subst 2211 2195 1142 2212 2214
subst 2198 2199 2140 2209 2215
* 644 8
+ 685 2202
= 2217 2218
* 670 8
* 670 1
+ 714 2221
= 2220 2222
all 2223
spec 71 209 409
spec 2224 1 2225
spec 2219 98 2226
subst 2194 2196 2140 2216 2227
refl 2191
law 2229
subst 2193 2185 2140 2228 2230
+ 1 2188
= 2189 2232
= 2187 1
+ 56 2097
+ 66 2103
+ 1 2103
= 2236 2237
* 1 17
= 67 2239
spec 63 5 409
spec 2240 1 2241
refl 2235
law 2243
subst 2238 56 61 2242 2244
* 98 8
* 98 1
+ 134 2247
= 2246 2248
all 2249
spec 71 5 409
spec 2250 1 2251
spec 69 98 2252
subst 2234 2235 2139 2245 2253
refl 2186
law 2255
subst 2233 2184 2139 2254 2256
subst 2190 2191 2141 2231 2257
* 2135 1
+ 67 2202
= 2259 2260
* 121 1
+ 2247 56
= 2262 2263
all 2264
spec 77 5 409
spec 2265 209 2266
spec 2261 1608 2267
subst 2138 2186 2141 2258 2268
subst 2138 2141 2128 2183 2269
* 2133 99
* 2135 1618
= 2272 2259
refl 2271
law 2274
subst 2273 99 1608 1623 2275
* 1 1618
= 2130 2277
+ 1 644
= 928 2279
spec 15 209 409
spec 2280 5 2281
refl 2129
law 2283
subst 2278 2107 2133 2282 2284
subst 2132 2271 2134 2276 2285
subst 2132 2134 2128 2270 2286
subst 2131 2129 2128 2287 2284
+ 1142 2097
+ 61 2289
+ 2125 2290
+ 2144 2103
+ 2142 2292
+ 2145 2293
= 2294 1
+ 2125 2289
+ 61 2296
+ 2145 2292
+ 2142 2298
= 2299 2153
= 2298 1
+ 2125 2097
+ 1142 2302
+ 2145 2103
+ 2144 2304
= 2305 2155
+ 2145 1
+ 1 2145
= 2307 2308
spec 15 2125 409
spec 2309 2097 2310
refl 2303
law 2312
subst 2306 2302 2126 2311 2313
+ 2145 2155
+ 2144 2307
= 2315 2316
* 209 670
+ 2318 8
+ 2318 1
+ 5 2320
= 2319 2321
all 2322
spec 34 2125 409
spec 2323 1142 2324
spec 2317 2097 2325
subst 2301 2303 2127 2314 2326
refl 2297
law 2328
subst 2300 2296 2127 2327 2329
+ 2145 2153
+ 2142 2307
= 2331 2332
spec 2323 61 2324
spec 2333 2289 2334
subst 2295 2297 2128 2330 2335
* 2107 1
+ 2097 2337
+ 2125 2338
+ 2145 2115
= 2340 2307
= 2115 1
+ 61 1142
+ 2097 2343
+ 2142 2144
+ 2103 2345
= 2346 1
+ 2097 1142
+ 61 2348
+ 2103 2144
+ 2142 2350
= 2351 2153
= 2157 2237
spec 15 2097 409
spec 2353 1142 2354
refl 2349
law 2356
subst 2352 2348 2289 2355 2357
+ 2103 2153
= 2359 2172
spec 2164 61 2165
spec 2360 1142 2361
subst 2347 2349 2290 2358 2362
= 2115 2157
= 2114 1
* 2133 1
* 2135 5
= 2367 1
+ 56 2195
+ 66 685
= 2370 1
+ 61 2195
+ 2142 685
= 2373 2153
refl 2372
law 2375
subst 2374 2195 1142 2212 2376
+ 1 685
= 2370 2378
refl 2369
law 2380
subst 2379 56 61 2242 2381
subst 2371 2372 2343 2377 2382
spec 2261 1 2267
subst 2368 2369 2343 2383 2384
= 2114 61
refl 2337
law 2387
subst 2386 2107 2133 2282 2388
subst 2365 2366 2343 2385 2389
refl 2338
law 2391
subst 2364 2337 2343 2390 2392
subst 2342 2344 2290 2363 2393
refl 2339
law 2395
subst 2341 2338 2290 2394 2396
+ 1 2115
= 2116 2398
+ 659 2338
refl 2400
law 2401
subst 2399 659 2125 2206 2402
subst 2124 2339 2291 2397 2403
subst 2124 2291 2128 2336 2404
subst 2124 2128 2129 2288 2405
subst 2118 99 17 2123 2406
subst 2106 2107 113 2113 2407
mp 2101 2102 2408
intro 2409
mp 2096 409 2410
intro 2411
gen 2412
mp 102 409 2413
intro 2414
dne 2415
mp 2090 409 2416
intro 2417
gen 2418
mp 117 409 2419
intro 2420
dne 2421
intro 2422
intro 2423
gen 2424
gen 2425
gen 2426
gen 2427
mp 144 2086 2428
intro 2429
+ 209 98
+ 2431 1
= 2432 119
imp 2433 80
all 2434
imp 2435 80
+ 644 113
+ 2437 1
= 2438 2431
imp 2439 80
all 2440
imp 2441 80
+ 2431 8
= 2443 119
spec 2440 8 409
+ 2437 18
= 2446 1608
+ 2108 1
= 2446 2448
= 2446 1
+ 98 209
+ 5 2451
+ 1 2452
+ 2107 99
+ 2108 1618
= 1 2455
= 2455 1
+ 2133 1608
+ 2135 2136
= 2459 1
+ 1 2451
+ 5 2461
spec 1953 1 1954
spec 32 2451 2463
+ 209 1608
+ 5 2465
+ 644 2136
+ 17 2467
= 2468 25
= 2467 1
+ 1 2431
+ 5 2437
= 2472 8
spec 2280 98 2281
refl 2471
law 2475
subst 2473 2431 2451 2474 2476
+ 644 8
+ 5 928
= 2478 2479
+ 670 8
+ 670 1
+ 5 2482
= 2481 2483
all 2484
spec 34 209 409
spec 2485 1 2486
spec 2480 98 2487
subst 2470 2471 2461 2477 2488
refl 2466
law 2490
subst 2469 2465 2461 2489 2491
+ 2135 1
+ 17 928
= 2493 2494
+ 121 1
= 2496 1950
all 2497
spec 23 5 409
spec 2498 209 2499
spec 2495 1608 2500
subst 2460 2466 2462 2492 2501
subst 2460 2462 2453 2464 2502
+ 2133 99
+ 2135 1618
= 2505 2493
refl 2504
law 2507
subst 2506 99 1608 1623 2508
+ 1 1618
= 2455 2510
refl 2454
law 2512
subst 2511 2107 2133 2282 2513
subst 2457 2504 2458 2509 2514
subst 2457 2458 2453 2503 2515
subst 2456 2454 2453 2516 2513
+ 2451 13
+ 113 644
+ 5 17
+ 2519 2520
= 2521 1
+ 1 2133
+ 98 2523
+ 5 2135
+ 113 2525
= 2526 1
+ 98 2133
+ 1 2528
+ 113 2135
+ 5 2530
= 2531 8
+ 113 25
+ 17 114
= 2533 2534
spec 1633 5 1634
spec 2535 209 2536
refl 2529
law 2538
subst 2532 2528 2452 2537 2539
+ 113 8
+ 5 114
= 2541 2542
spec 1633 1 1634
spec 2543 2133 2544
subst 2527 2529 2453 2540 2545
+ 209 13
+ 98 2547
+ 644 2520
+ 113 2549
= 2550 114
= 2549 1
+ 1 2107
+ 5 2108
= 2554 8
refl 2553
law 2556
subst 2555 2107 2133 2282 2557
spec 2480 5 2487
subst 2552 2553 2523 2558 2559
refl 2548
law 2561
subst 2551 2547 2523 2560 2562
+ 2519 1
+ 113 928
= 2564 2565
+ 2107 1
= 2567 1630
all 2568
spec 23 98 409
spec 2569 209 2570
spec 2566 13 2571
subst 2522 2548 2524 2563 2572
subst 2522 2524 2453 2546 2573
+ 2451 8
+ 2519 18
= 2576 2564
refl 2575
law 2578
subst 2577 8 13 1912 2579
+ 1 18
= 2446 2581
refl 2443
law 2583
subst 2582 2431 2451 2474 2584
subst 2450 2575 2518 2580 2585
subst 2450 2518 2453 2574 2586
subst 2450 2453 2454 2517 2587
subst 2449 99 17 2123 2588
subst 2447 2107 113 2113 2589
mp 2444 2445 2590
intro 2591
mp 2442 409 2592
intro 2593
gen 2594
mp 102 409 2595
intro 2596
dne 2597
mp 2436 409 2598
intro 2599
gen 2600
mp 117 409 2601
intro 2602
dne 2603
intro 2604
intro 2605
gen 2606
gen 2607
gen 2608
gen 2609
mp 131 2430 2610
intro 2611
= 114 17
imp 2613 80
all 2614
imp 2615 80
= 2541 17
spec 925 8 409
+ 209 18
= 2619 1
= 2619 13
= 1 113
+ 209 17
= 1 2623
refl 1618
law 2625
subst 2624 1618 98 409 2626
refl 98
law 2628
subst 2622 98 1618 2627 2629
+ 1 2136
+ 1618 1
+ 2623 5
= 1 2633
= 2633 1
+ 2136 1
+ 17 209
+ 2637 5
= 2638 1
+ 5 1065
spec 32 113 2463
+ 17 2107
= 2642 25
= 923 1068
spec 15 113 409
spec 2644 1 2645
refl 2542
law 2647
subst 2643 114 1065 2646 2648
+ 2637 1
+ 17 923
= 2650 2651
spec 2498 113 2499
spec 2652 1 2653
subst 2639 2542 2640 2649 2654
subst 2639 2640 2631 2641 2655
= 2633 13
spec 2644 5 2645
refl 2632
law 2659
subst 2657 1618 2136 2658 2660
subst 2635 2636 2631 2656 2661
subst 2634 2632 2631 2662 2660
+ 113 13
+ 209 2520
= 2665 1
+ 5 2623
= 2667 8
refl 2510
law 2669
subst 2668 1618 2136 2658 2670
all 2480
spec 34 113 409
spec 2672 1 2673
spec 1632 5 2674
subst 2666 2510 2631 2671 2675
= 2619 923
refl 2541
law 2678
subst 2677 8 13 1912 2679
subst 2620 2664 2631 2676 2680
subst 2620 2631 2632 2663 2681
subst 2621 1618 98 2630 2682
subst 2620 99 17 2123 2683
mp 2617 2618 2684
intro 2685
mp 927 409 2686
intro 2687
gen 2688
mp 102 409 2689
intro 2690
dne 2691
mp 2616 409 2692
intro 2693
gen 2694
mp 102 409 2695
intro 2696
dne 2697
intro 2698
intro 2699
gen 2700
gen 2701
gen 2702
mp 112 2612 2703
intro 2704
= 1647 1
spec 92 0 409
= 1725 1
subst 2708 5 1 409 1898
mp 2706 2707 2709
intro 2710
intro 2711
gen 2712
gen 2713
mp 97 2705 2714
intro 2715
spec 86 1 409
spec 3 1 409
mp 3 2717 2718
intro 2719
gen 2720
mp 89 2716 2721
intro 2722
= 461 1
spec 81 0 409
mp 2724 2725 1651
intro 2726
gen 2727
mp 84 2723 2728
intro 2729
+ 98 17
* 2731 5
= 2732 1
* 1 18
* 5 2731
= 2735 1
+ 2239 61
+ 2097 2142
= 2738 1
+ 67 61
+ 134 2142
= 2741 290
spec 63 1 409
spec 62 5 2743
refl 2740
law 2745
subst 2742 61 56 2744 2746
+ 1 2142
= 2738 2748
spec 62 17 2743
refl 2737
law 2751
subst 2749 2239 67 2750 2752
subst 2739 2740 74 2747 2753
* 5 99
+ 2097 56
= 2755 2756
spec 71 1 409
spec 70 17 2758
spec 2757 5 2759
subst 2736 2737 74 2754 2760
* 2731 1
* 1 2731
= 2762 2763
spec 63 18 409
spec 2764 1 2765
subst 2733 2734 74 2761 2766
gen 2767
gen 2768
gen 2769
mp 78 2730 2770
intro 2771
* 17 1878
* 17 170
+ 66 2774
= 2773 2775
imp 69 2776
all 2777
* 5 461
* 5 0
+ 56 2780
= 2779 2781
ind 69
* 17 1647
= 2784 1
= 66 1
+ 56 0
+ 66 0
= 2788 312
* 17 0
= 1 2790
mul0 5
law 2792
refl 2780
law 2794
subst 2791 2780 0 2793 2795
refl 2787
law 2797
subst 2789 0 2780 2796 2798
= 1 2788
add0 56
law 2801
subst 2800 2787 56 2802 2798
subst 2786 2787 2781 2799 2803
= 2784 67
refl 2779
law 2806
subst 2805 461 1 1651 2807
subst 2785 56 2781 2804 2808
mp 2782 2783 2809
* 98 1892
= 2811 1
* 17 9
s 18
* 98 2814
= 2815 1
+ 65 17
* 98 18
+ 2818 98
= 2819 1
+ 68 17
+ 276 134
+ 2822 98
= 2823 1
+ 67 17
+ 66 2825
+ 134 98
+ 276 2827
= 2828 277
* 98 6
= 1 2830
mulS 17 1
law 2832
refl 2774
law 2834
subst 2831 2774 2825 2833 2835
refl 2826
law 2837
subst 2829 2825 2774 2836 2838
+ 2822 1
+ 276 290
= 2840 2841
+ 639 1
+ 236 8
= 2843 2844
all 2845
spec 23 66 409
spec 2846 67 2847
spec 2842 17 2848
subst 2824 2826 2775 2839 2849
= 2819 1608
refl 2817
law 2852
subst 2851 65 68 409 2853
subst 2820 2821 2775 2850 2854
mulS 17 8
law 2856
subst 2816 2817 2775 2855 2857
= 2811 2247
addS 5 1
law 2860
refl 2773
law 2862
subst 2859 1878 9 2861 2863
subst 2812 2813 2775 2858 2864
intro 2865
gen 2866
mp 2778 2810 2867
gen 2868
gen 2869
mp 72 2772 2870
intro 2871
* 5 170
* 170 5
= 2873 2874
imp 62 2875
all 2876
* 1 0
= 2878 48
ind 62
= 2780 1
* 0 5
= 1 2882
spec 49 1 409
refl 48
law 2885
subst 2883 48 0 2884 2886
mul0 1
law 2888
subst 2881 0 48 2887 2889
mp 2879 2880 2890
* 17 6
= 2892 1
+ 56 5
+ 66 17
= 2895 1
+ 61 5
* 6 17
= 1 2898
spec 59 1 409
spec 58 5 2900
refl 2874
law 2902
subst 2899 2874 2897 2901 2903
= 2895 42
refl 2894
law 2906
subst 2905 56 61 409 2907
subst 2896 2897 2874 2904 2908
mulS 5 1
law 2910
subst 2893 2894 2874 2909 2911
intro 2912
gen 2913
mp 2877 2891 2914
gen 2915
mp 64 2872 2916
intro 2917
* 6 170
+ 2873 170
= 2919 2920
imp 58 2921
all 2922
* 170 0
+ 2878 0
= 2924 2925
ind 58
* 6 0
= 2928 1
+ 2780 0
= 1 2930
add0 2878
law 2932
refl 2925
law 2934
subst 2931 2925 2878 2933 2935
= 1 2780
refl 2878
law 2938
subst 2937 2878 0 2889 2939
subst 520 2878 2925 2936 2940
mul0 170
law 2942
subst 2929 0 2925 2941 2943
mp 2926 2927 2944
* 145 6
= 2946 1
+ 55 6
+ 962 145
= 2949 1
+ 57 6
+ 66 5
+ 2952 145
= 2953 1
+ 57 5
s 2955
+ 2952 17
s 2957
= 2958 1
+ 2894 1
s 2960
+ 2895 5
s 2962
= 2963 1
+ 2894 170
+ 2895 6
= 2966 1880
= 1 2892
refl 2873
law 2969
subst 2968 2873 2894 2911 2970
refl 2965
law 2972
subst 2967 2894 2873 2971 2973
= 1 2966
addS 2894 1
law 2976
subst 2975 2965 2961 2977 2973
subst 2964 2965 2920 2974 2978
= 2958 170
+ 2952 1
+ 312 5
= 2981 2982
+ 276 5
+ 2984 1
+ 277 5
= 2985 2986
all 2987
spec 29 56 409
spec 2988 1 2989
spec 2983 5 2990
refl 2956
law 2992
subst 2980 2955 2960 2991 2993
subst 2959 2961 2920 2979 2994
addS 57 5
law 2996
subst 2954 2956 2920 2995 2997
= 2949 1884
refl 2948
law 3000
subst 2999 55 57 409 3001
subst 2950 2951 2920 2998 3002
mulS 6 1
law 3004
subst 2947 2948 2920 3003 3005
intro 3006
gen 3007
mp 2923 2945 3008
gen 3009
mp 60 2918 3010
intro 3011
* 51 170
= 3013 170
imp 53 3014
all 3015
* 51 0
= 3017 0
ind 53
mul0 51
law 3020
mp 3018 3019 3021
* 51 6
= 3023 1
+ 52 51
* 51 5
+ 3026 51
= 3027 1
+ 52 0
s 3029
+ 3026 0
s 3031
= 3032 1
s 52
s 3026
= 3035 170
refl 3034
law 3037
subst 3036 52 1 409 3038
= 3032 170
add0 52
law 3041
refl 3030
law 3043
subst 3040 3029 52 3042 3044
subst 3033 3034 170 3039 3045
addS 52 0
law 3047
subst 3028 3030 170 3046 3048
mulS 51 1
law 3050
subst 3024 3025 170 3049 3051
intro 3052
gen 3053
mp 3016 3022 3054
mp 54 3012 3055
intro 3056
* 0 170
= 3058 0
imp 49 3059
all 3060
* 0 0
= 3062 0
ind 49
mul0 0
law 3065
mp 3063 3064 3066
* 0 6
= 3068 1
+ 48 0
+ 2882 0
= 3071 1
add0 48
law 3073
subst 3072 48 0 409 3074
mulS 0 1
law 3076
subst 3069 3070 0 3075 3077
intro 3078
gen 3079
mp 3061 3067 3080
mp 50 3057 3081
intro 3082
= 99 25
imp 3084 633
= 114 8
= 113 5
imp 3086 3087
all 3088
spec 40 17 409
spec 3089 5 3090
spec 3085 1 3091
= 121 1
= 1992 1
spec 14 5 1641
subst 3094 13 8 3095 409
subst 3093 42 8 3096 2035
mp 36 3092 3097
intro 3098
gen 3099
gen 3100
gen 3101
mp 47 3083 3102
intro 3103
+ 17 170
= 3105 1878
imp 3106 37
imp 38 3107
all 3108
= 1647 461
imp 3110 90
ind 38
subst 2708 461 1 1651 409
subst 253 1647 1 3113 1901
intro 3114
mp 3111 3112 3115
= 1987 9
inj 25 8
law 3118
+ 98 6
= 3120 1
subst 3121 1878 9 2861 409
= 1 3120
addS 17 1
law 3124
refl 3105
law 3126
subst 3123 3105 1987 3125 3127
subst 1990 3105 9 3122 3128
mp 3117 3119 3129
mp 36 409 3130
intro 3131
intro 3132
gen 3133
mp 3109 3116 3134
gen 3135
gen 3136
mp 41 3104 3137
intro 3138
+ 98 18
= 3140 1
+ 2731 5
= 3142 1
+ 2520 1
+ 17 98
+ 3145 1
+ 17 99
= 3146 3147
spec 2498 17 2499
spec 3148 1 3149
= 3142 13
spec 2003 5 2004
refl 19
law 3153
subst 3151 18 2520 3152 3154
subst 3143 3144 31 3150 3155
= 1 3142
+ 2731 1
+ 98 25
= 3158 3159
= 2632 2541
all 3161
spec 23 17 409
spec 3162 5 3163
spec 3160 1 3164
subst 3157 19 20 3165 3154
subst 3141 19 31 3156 3166
gen 3167
gen 3168
gen 3169
mp 35 3139 3170
intro 3171
+ 17 13
+ 121 17
= 1 3174
spec 3162 1 3163
spec 2497 5 3176
refl 26
law 3178
subst 3175 26 3173 3177 3179
= 3140 99
refl 20
law 3182
subst 3181 8 13 1912 3183
subst 3141 3173 26 3180 3184
subst 3143 20 26 3185 3165
gen 3186
gen 3187
gen 3188
mp 30 3172 3189
intro 3190
+ 18 170
+ 17 1878
= 3192 3193
imp 21 3194
all 3195
+ 8 0
+ 5 461
= 3197 3198
ind 21
+ 18 0
= 3201 1
= 18 25
= 1 1647
refl 461
law 3205
subst 3204 461 1 1651 3206
refl 8
law 3208
subst 3203 1 461 3207 3209
add0 8
law 3211
subst 3202 8 3198 3210 3212
mp 3199 3200 3213
+ 2731 6
= 3215 1
s 19
s 3142
= 3218 1
s 20
s 3140
= 3221 1
+ 17 9
+ 98 2814
= 3224 99
= 1 1892
subst 3226 1878 9 2861 1960
refl 3223
law 3228
subst 3225 9 1878 3227 3229
= 1 3224
addS 17 8
law 3232
subst 3231 3223 3220 3233 3229
subst 3222 3223 3193 3230 3234
= 3218 170
refl 3217
law 3237
subst 3236 19 20 409 3238
subst 3219 3220 3193 3235 3239
addS 18 1
law 3241
subst 3216 3217 3193 3240 3242
intro 3243
gen 3244
mp 3196 3214 3245
gen 3246
gen 3247
mp 24 3191 3248
intro 3249
+ 170 5
= 1878 3251
imp 14 3252
all 3253
= 461 2
ind 14
+ 0 5
= 1 3257
refl 2
law 3259
subst 3258 2 1 2718 3260
subst 2706 1 2 3261 1651
mp 3255 3256 3262
= 2814 1
s 13
+ 6 17
= 1 3266
spec 11 1 409
spec 10 5 3268
refl 3251
law 3270
subst 3267 3251 3265 3269 3271
= 2814 170
refl 9
law 3274
subst 3273 8 13 409 3275
subst 3264 3265 3251 3272 3276
subst 1893 9 3251 3277 2861
intro 3278
gen 3279
mp 3254 3263 3280
gen 3281
mp 16 3250 3282
intro 3283
+ 6 170
s 1878
= 3285 3286
imp 10 3287
all 3288
+ 170 0
= 3290 1646
ind 10
+ 6 0
= 3293 1
subst 1831 1 461 3207 1854
add0 170
law 3296
subst 3294 170 1646 3295 3297
mp 3291 3292 3298
+ 145 6
= 3300 1
s 7
s 1894
= 3303 1
s 9
s 2814
= 3306 170
refl 3305
law 3308
subst 3307 9 1878 3227 3309
= 3303 170
refl 3302
law 3312
subst 3311 7 9 409 3313
subst 3304 3305 3286 3310 3314
addS 6 1
law 3316
subst 3301 3302 3286 3315 3317
intro 3318
gen 3319
mp 3289 3299 3320
gen 3321
mp 12 3284 3322
intro 3323
+ 0 170
= 3325 170
imp 3 3326
all 3327
+ 0 0
= 3329 0
ind 3
add0 0
law 3332
mp 3330 3331 3333
+ 0 6
= 3335 1
s 2
s 3257
= 3338 170
refl 3337
law 3340
subst 3339 2 1 409 3341
addS 0 1
law 3343
subst 3336 3337 170 3342 3344
intro 3345
gen 3346
mp 3328 3334 3347
mp 4 3324 3348"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 2
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 2 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n0 = 0)) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n0) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → False)) → False)) → False)) → False) → (n0 = (Nat.succ 0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n0 = 0)) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0)))) → (∃ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n0) + n1) = (Nat.succ (Nat.succ 0))))))) → (n0 = (Nat.succ 0)))) :=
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
